/-
Charts from compact parametrisations, and parametrised neighbourhoods of boundary points.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.NhdsChart
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Charts from compact parametrisations

A map from a compact set that identifies the same points as a map onto a piece of a model space
gives a chart, when the image is a neighbourhood.  A piece of the boundary of a manifold of
dimension `3` parametrised by a plane domain extends to a parametrised neighbourhood in the
manifold.

## Main results

* `TopManifold.exists_chart_of_isCompact_parametrisation`: the chart of a parametrisation.
* `IsClosedMap.mem_nhds_of_forall_preimage_mem`: neighbourhoods through a closed surjection.
* `TopManifold.IsTopologicalManifold.exists_boundary_parametrisation`: the parametrised
  neighbourhood of a boundary point.
-/

open Set Topology Metric

/-- Under a closed surjection a set is a neighbourhood of a point as soon as its preimage is a
neighbourhood of every point above it. -/
theorem IsClosedMap.mem_nhds_of_forall_preimage_mem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedMap f) (hsurj : Function.Surjective f) {y : Y}
    {W : Set Y} (h : ∀ a, f a = y → f ⁻¹' W ∈ 𝓝 a) : W ∈ 𝓝 y := by
  refine Filter.mem_of_superset ((hf _ (isOpen_interior (s := f ⁻¹' W)).isClosed_compl).isOpen_compl
    |>.mem_nhds ?_) ?_
  · rintro ⟨a, ha, hay⟩
    exact ha (mem_interior_iff_mem_nhds.2 (h a hay))
  · intro z hz
    obtain ⟨a, rfl⟩ := hsurj z
    by_contra hW
    exact hz ⟨a, fun ha => hW (mem_preimage.1 (interior_subset (s := f ⁻¹' W) ha)), rfl⟩

namespace TopManifold

/-- **The chart of a compact parametrisation.**  If two maps `F` and `s` on a compact set `L`
have the same fibres, an open set `V` of the model lies in `s '' L` and the part of `L` over `V`
is sent onto a neighbourhood, then there is a chart at every image of that part. -/
theorem exists_chart_of_isCompact_parametrisation {Z H Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace H] [TopologicalSpace Y] [T2Space H] [T2Space Y] {L : Set Z}
    (hL : IsCompact L) {F : Z → Y} {s : Z → H} (hF : ContinuousOn F L) (hs : ContinuousOn s L)
    (hFs : ∀ a ∈ L, ∀ b ∈ L, F a = F b ↔ s a = s b) {V : Set H} (hV : IsOpen V)
    (hVL : V ⊆ s '' L) {z : Z} (hnhds : F '' (L ∩ s ⁻¹' V) ∈ 𝓝 (F z)) :
    ∃ Φ : OpenPartialHomeomorph Y H, F z ∈ Φ.source := by
  classical
  have := isCompact_iff_compactSpace.1 hL
  have hcF : Continuous (L.domRestrict F) := hF.domRestrict
  have hcs : Continuous (L.domRestrict s) := hs.domRestrict
  let qF : L → range (L.domRestrict F) := rangeFactorization _
  let qs : L → range (L.domRestrict s) := rangeFactorization _
  have hqF : IsQuotientMap qF :=
    (hcF.subtype_mk _).isClosedMap.isQuotientMap (hcF.subtype_mk _) rangeFactorization_surjective
  have hqs : IsQuotientMap qs :=
    (hcs.subtype_mk _).isClosedMap.isQuotientMap (hcs.subtype_mk _) rangeFactorization_surjective
  let E : range (L.domRestrict F) → range (L.domRestrict s) := fun y => qs y.2.choose
  let E' : range (L.domRestrict s) → range (L.domRestrict F) := fun y => qF y.2.choose
  have hE : ∀ a, E (qF a) = qs a := fun a =>
    Subtype.ext ((hFs _ (qF a).2.choose.2 _ a.2).1 (qF a).2.choose_spec)
  have hE' : ∀ a, E' (qs a) = qF a := fun a =>
    Subtype.ext ((hFs _ (qs a).2.choose.2 _ a.2).2 (qs a).2.choose_spec)
  let Θ : range (L.domRestrict F) ≃ₜ range (L.domRestrict s) :=
    { toFun := E
      invFun := E'
      left_inv := fun y => by
        obtain ⟨a, rfl⟩ := hqF.surjective y
        rw [hE, hE']
      right_inv := fun y => by
        obtain ⟨a, rfl⟩ := hqs.surjective y
        rw [hE', hE]
      continuous_toFun := hqF.continuous_iff.2 (by
        rw [show E ∘ qF = qs from funext hE]
        exact hcs.subtype_mk _)
      continuous_invFun := hqs.continuous_iff.2 (by
        rw [show E' ∘ qs = qF from funext hE']
        exact hcF.subtype_mk _) }
  let U : Set Y := F '' (L ∩ s ⁻¹' V)
  have hUr : ∀ y ∈ U, y ∈ range (L.domRestrict F) := by
    rintro _ ⟨a, ⟨ha, -⟩, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hVr : ∀ v ∈ V, v ∈ range (L.domRestrict s) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := hVL hv
    exact ⟨⟨a, ha⟩, rfl⟩
  have h₁ : ∀ y (hy : y ∈ U), (Θ ⟨y, hUr y hy⟩ : H) ∈ V := by
    rintro _ ⟨a, ⟨ha, haV⟩, rfl⟩
    rw [show Θ ⟨F a, _⟩ = qs ⟨a, ha⟩ from hE ⟨a, ha⟩]
    exact haV
  have h₂ : ∀ v (hv : v ∈ V), (Θ.symm ⟨v, hVr v hv⟩ : Y) ∈ U := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := hVL hv
    rw [show Θ.symm ⟨s a, _⟩ = qF ⟨a, ha⟩ from hE' ⟨a, ha⟩]
    exact ⟨a, ⟨ha, hv⟩, rfl⟩
  let G : U ≃ₜ V :=
    { toFun := fun y => ⟨_, h₁ y y.2⟩
      invFun := fun v => ⟨_, h₂ v v.2⟩
      left_inv := fun y => by
        refine Subtype.ext ?_
        simp
      right_inv := fun v => by
        refine Subtype.ext ?_
        simp
      continuous_toFun := ((continuous_subtype_val.comp Θ.continuous).comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp Θ.symm.continuous).comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  obtain ⟨Φ, hΦ, -⟩ := exists_chart_of_nhds_homeomorph hnhds hV G
  exact ⟨Φ, hΦ⟩

/-- **Parametrised neighbourhood of a boundary point.**  A map `e` of a neighbourhood of `0` in
the plane into the boundary of a manifold of dimension `3`, continuous and injective, extends to
a small product `D × [0, 1]` as a continuous injection which sends only `D × {0}` into the
boundary and is a neighbourhood map at `(0, 0)`. -/
theorem IsTopologicalManifold.exists_boundary_parametrisation {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V) {e : EuclideanSpace ℝ (Fin 2) → M}
    (he : ContinuousOn e V) (hinj : InjOn e V) (hbd : MapsTo e V (TopManifold.boundary 3 M)) :
    ∃ (r : ℝ) (P : EuclideanSpace ℝ (Fin 2) × ℝ → M), 0 < r ∧ closedBall 0 r ⊆ V ∧
      ContinuousOn P (closedBall 0 r ×ˢ Icc 0 1) ∧ InjOn P (closedBall 0 r ×ˢ Icc 0 1) ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, P (v, 0) = e v) ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ∀ t ∈ Ioc (0 : ℝ) 1,
        P (v, t) ∉ TopManifold.boundary 3 M) ∧
      ∀ O ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)),
        P '' ((closedBall 0 r ×ˢ Icc 0 1) ∩ O) ∈ 𝓝 (e 0) := by
  have := hM.t2Space
  obtain ⟨Φ, hΦ, -⟩ := hbd h0
  have hV₁ : IsOpen (V ∩ e ⁻¹' Φ.source) := he.isOpen_inter_preimage hV Φ.open_source
  set V₁ := V ∩ e ⁻¹' Φ.source
  have h0₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V₁ := ⟨h0, hΦ⟩
  have hbd₁ : ∀ v ∈ V₁, (Φ (e v)).1 0 = 0 := fun v hv =>
    (mem_boundary_iff_of_mem_source Φ hv.2).1 (hbd hv.1)
  obtain ⟨π, hπ, hπ0, hπ1⟩ : ∃ π : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
      Continuous π ∧ (∀ p, π p 0 = p 1) ∧ ∀ p, π p 1 = p 2 :=
    ⟨fun p => !₂[p 1, p 2], by fun_prop, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨q, hq, hq0, hqπ, hπq⟩ : ∃ q : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) ∧ (∀ h w, q h w 0 = h) ∧
      (∀ h w, π (q h w) = w) ∧ ∀ p, q (p 0) (π p) = p := by
    refine ⟨fun h w => !₂[h, w 0, w 1], by fun_prop, fun _ _ => rfl, fun h w => ?_, fun p => ?_⟩
    · ext i
      fin_cases i
      · simp [hπ0]
      · simp [hπ1]
    · ext i
      fin_cases i
      · simp
      · simp [hπ0]
      · simp [hπ1]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ v, ψ v = π (Φ (e v)).1 := ⟨_, fun _ => rfl⟩
  have hqψ : ∀ v ∈ V₁, q 0 (ψ v) = (Φ (e v)).1 := fun v hv => by
    have h := hπq (Φ (e v)).1
    rw [hbd₁ v hv] at h
    rw [hψdef, h]
  have hψ : ContinuousOn ψ V₁ := (hπ.comp_continuousOn (continuous_subtype_val.comp_continuousOn
    (Φ.continuousOn.comp (he.mono inter_subset_left) fun v hv => hv.2))).congr fun v _ => hψdef v
  have hψi : InjOn ψ V₁ := fun a ha b hb hab =>
    hinj ha.1 hb.1 (Φ.injOn ha.2 hb.2 (Subtype.ext (by rw [← hqψ a ha, ← hqψ b hb, hab])))
  -- a box in the range of the chart
  obtain ⟨T, hT, hTΦ⟩ := isOpen_induced_iff.1 Φ.open_target
  have hmem : q 0 (ψ 0) ∈ T := by
    rw [hqψ 0 h0₁]
    exact (Set.ext_iff.1 hTΦ (Φ (e 0))).2 (Φ.map_source hΦ)
  obtain ⟨A, B, hA, hB, h0A, hψB, hAB⟩ := isOpen_prod_iff.1 (hT.preimage hq) 0 (ψ 0) hmem
  obtain ⟨c, hc, hcA⟩ := Metric.isOpen_iff.1 hA 0 h0A
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1
    ((hψ.isOpen_inter_preimage hV₁ hB).mem_nhds ⟨h0₁, hψB⟩)
  obtain ⟨Q, hQdef⟩ : ∃ Q : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanHalfSpace 3,
      ∀ p, (Q p).1 = q (max (c / 2 * p.2) 0) (ψ p.1) :=
    ⟨fun p => ⟨q (max (c / 2 * p.2) 0) (ψ p.1), by rw [hq0]; exact le_max_right _ _⟩,
      fun _ => rfl⟩
  set L : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 r ×ˢ Icc (0 : ℝ) 1 with hLdef
  have hQval : ∀ p ∈ L, (Q p).1 = q (c / 2 * p.2) (ψ p.1) := fun p hp => by
    rw [hQdef, max_eq_left (mul_nonneg (half_pos hc).le hp.2.1)]
  have hQt : ∀ p ∈ L, Q p ∈ Φ.target := by
    intro p hp
    rw [← hTΦ, mem_preimage, hQval p hp]
    have hh : c / 2 * p.2 ∈ ball (0 : ℝ) c := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (half_pos hc).le hp.2.1)]
      nlinarith [hp.2.2]
    exact hAB (mk_mem_prod (hcA hh) (hrV hp.1).2)
  have hQc : ContinuousOn Q L := by
    refine (IsInducing.subtypeVal
      (t := {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0})).continuousOn_iff.2 ?_
    refine ContinuousOn.congr ?_ fun p _ => hQdef p
    exact hq.comp_continuousOn
      ((by fun_prop : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => max (c / 2 * p.2) 0) L)
        |>.prodMk ((hψ.mono fun v hv => (hrV hv).1).comp continuousOn_fst fun p hp => hp.1))
  obtain ⟨P, hPdef⟩ : ∃ P : EuclideanSpace ℝ (Fin 2) × ℝ → M, ∀ p, P p = Φ.symm (Q p) :=
    ⟨_, fun _ => rfl⟩
  have hPc : ContinuousOn P L :=
    (Φ.continuousOn_symm.comp hQc hQt).congr fun p _ => hPdef p
  have hPi : InjOn P L := by
    intro a ha b hb hab
    rw [hPdef, hPdef] at hab
    have h := congrArg Subtype.val (Φ.symm.injOn (hQt a ha) (hQt b hb) hab)
    rw [hQval a ha, hQval b hb] at h
    have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have hw := congrArg π h
    simp only [hq0] at hh
    rw [hqπ, hqπ] at hw
    exact Prod.ext (hψi (hrV ha.1).1 (hrV hb.1).1 hw) (mul_left_cancel₀ (half_pos hc).ne' hh)
  have hP0 : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, P (v, 0) = e v := by
    intro v hv
    have hp : (v, (0 : ℝ)) ∈ L := ⟨hv, left_mem_Icc.2 zero_le_one⟩
    have hQ : Q (v, 0) = Φ (e v) := Subtype.ext (by
      rw [hQval _ hp, mul_zero, hqψ v (hrV hv).1])
    rw [hPdef, hQ, Φ.left_inv (hrV hv).1.2]
  refine ⟨r, P, hr, fun v hv => (hrV hv).1.1, hPc, hPi, hP0, ?_, ?_⟩
  · intro v hv t ht hmem'
    have hp : (v, t) ∈ L := ⟨hv, ht.1.le, ht.2⟩
    rw [hPdef] at hmem'
    have h := (mem_boundary_iff_of_mem_source Φ (Φ.map_target (hQt _ hp))).1 hmem'
    rw [Φ.right_inv (hQt _ hp), hQval _ hp, hq0] at h
    exact (mul_pos (half_pos hc) ht.1).ne' h
  · intro O hO
    have hL : IsCompact L := (isCompact_closedBall _ _).prod isCompact_Icc
    have h00 : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ L :=
      ⟨mem_closedBall_self hr.le, left_mem_Icc.2 zero_le_one⟩
    -- the image of the whole of `L` is a neighbourhood
    have hball : ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ V₁ :=
      fun v hv => (hrV (ball_subset_closedBall hv)).1
    have hψo : IsOpen (ψ '' ball 0 r) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball (hψ.mono hball)
        (hψi.mono hball)
    let W : Set (EuclideanHalfSpace 3) :=
      {p | p.1 0 < c / 2} ∩ (π ∘ Subtype.val) ⁻¹' (ψ '' ball 0 r)
    have hW : IsOpen W := (isOpen_lt (f := fun p : EuclideanHalfSpace 3 => p.1 0) (by fun_prop)
      continuous_const).inter (hψo.preimage (hπ.comp continuous_subtype_val))
    have he0 : Φ (e 0) ∈ W := by
      refine ⟨?_, 0, mem_ball_self hr, hψdef 0⟩
      rw [mem_ofPred_eq, hbd₁ 0 h0₁]
      exact half_pos hc
    have hall : P '' L ∈ 𝓝 (e 0) := by
      refine Filter.mem_of_superset ((Φ.isOpen_inter_preimage hW).mem_nhds ⟨hΦ, he0⟩) ?_
      rintro y ⟨hy, hlt, v, hv, hvy⟩
      have hlt' : (Φ y).1 0 < c / 2 := hlt
      have hp : (v, (Φ y).1 0 / (c / 2)) ∈ L := ⟨ball_subset_closedBall hv,
        div_nonneg (Φ y).2 (half_pos hc).le, (div_le_one (half_pos hc)).2 hlt'.le⟩
      refine ⟨_, hp, ?_⟩
      have hQ : Q (v, (Φ y).1 0 / (c / 2)) = Φ y := Subtype.ext (by
        rw [hQval _ hp]
        change q (c / 2 * ((Φ y).1 0 / (c / 2))) (ψ v) = (Φ y).1
        rw [mul_div_cancel₀ _ (half_pos hc).ne', hvy]
        exact hπq _)
      rw [hPdef, hQ, Φ.left_inv hy]
    obtain ⟨O', hO', hO'o, h0O'⟩ := _root_.mem_nhds_iff.1 hO
    have hC : IsClosed (P '' (L \ O')) :=
      ((hL.diff hO'o).image_of_continuousOn (hPc.mono sdiff_subset)).isClosed
    refine Filter.mem_of_superset (Filter.inter_mem hall (hC.isOpen_compl.mem_nhds ?_)) ?_
    · rintro ⟨a, ⟨haL, haO⟩, hae⟩
      rw [← hP0 0 (mem_closedBall_self hr.le)] at hae
      exact haO (hPi haL h00 hae ▸ h0O')
    · rintro _ ⟨⟨a, ha, rfl⟩, hn⟩
      exact mem_image_of_mem P ⟨ha, hO' (by_contra fun hO'' => hn ⟨a, ⟨ha, hO''⟩, rfl⟩)⟩

end TopManifold
