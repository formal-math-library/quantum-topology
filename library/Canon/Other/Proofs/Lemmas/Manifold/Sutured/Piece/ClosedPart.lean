import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.BallComplement
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndCompression
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautSpheres
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressEuler
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight

/-!
# Closed components of a part of a taut piece

A closed component of `R₊` of a taut piece that is not the whole edge is incompressible. Otherwise
a compression of its copy pushed into the piece, together with the rest of `R₊` pushed less far, is
a competitor of greater Euler characteristic, unless the compressed copy is a sphere. That sphere
would bound a ball which separates the component from the rest of the edge.

## Main results

* `Canon.Sutured.Piece.connectedComponentIn_edge_eq`
* `Canon.Sutured.Piece.IsTaut.discsRetreat_of_closed_component`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A clopen part of the edge has a level pushed into the piece, the regular zeros of a function
negative on it and positive on the rest of the edge, and the piece retreats beyond that level. -/
private theorem exists_level (P : Piece N) {C : Set N} (hC : IsClosed C) (hCe : C ⊆ P.edge)
    (hCo : IsClosed (P.edge \ C)) :
    ∃ (t : ℝ) (χ ψ : N → ℝ) (push : N → N), 0 < t ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x ∈ C, χ x = 1) ∧ (∀ x ∈ P.edge \ C, ∀ᶠ y in 𝓝 x, χ y = 0) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ x ∈ C, ψ x < 0) ∧ (∀ x ∈ P.edge \ C, ψ x = 1) ∧
      (∀ x ∈ P.side, ψ x = 0 → P.height x = t ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ψ x ≠ 0) ∧
      ContinuousOn push P.side ∧
      (∀ x ∈ P.side, t ≤ P.height (push x) ∧ 0 ≤ ψ (push x)) ∧
      BijOn push C (P.side ∩ ψ ⁻¹' {0}) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide
  obtain ⟨ε, r, c, hε, hc, hr, hrc, hmid⟩ := hh.exists_slab_retraction
  obtain ⟨δ, hδ, hlevel⟩ := hh.exists_pos_sub hc.isOpen_range
    fun s hs => ⟨_, hmid ⟨s, hs⟩⟩
  set t := min δ (ε / 2)
  have ht : 0 < t := lt_min hδ (half_pos hε)
  set A := P.side ∩ {y | P.height y ≤ δ}
  have hAc : IsCompact A := P.isCompact_side.inter_right (isClosed_le P.continuous_height
    continuous_const)
  have hA : ∀ y ∈ A, y ∈ range c := fun y hy => (hlevel δ hδ.le le_rfl).2 hy
  have hrA : ContinuousOn r A := hr.continuousOn.mono hA
  have hre : ∀ y ∈ A, r y ∈ P.edge := fun y hy => by
    obtain ⟨⟨s, u⟩, rfl⟩ := hA y hy
    rw [(hrc s u).1]
    exact s.2
  have hAC : ∀ {D : Set N}, IsClosed D → IsClosed (A ∩ r ⁻¹' D) := fun hD =>
    hrA.preimage_isClosed_of_isClosed hAc.isClosed hD
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (hAC hCo) (hAC hC) (disjoint_left.2 fun y hy hy' => hy.2.2 hy'.2)
  have hedge : ∀ x ∈ P.edge, x ∈ A ∧ r x = x := fun x hx =>
    ⟨⟨hx.ge, show P.height x ≤ δ from (show P.height x = 0 from hx).trans_le hδ.le⟩,
      (congrArg r (hmid ⟨x, hx⟩)).symm.trans (hrc _ _).1⟩
  have hχC : ∀ x ∈ A, r x ∈ C → ∀ᶠ y in 𝓝 x, χ y = 1 := fun x hx h =>
    mem_nhdsSet_iff_forall.1 hχ1 x ⟨hx, h⟩
  have hχo : ∀ x ∈ A, r x ∉ C → ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx h =>
    mem_nhdsSet_iff_forall.1 hχ0 x ⟨hx, hre x hx, h⟩
  let ψ : N → ℝ := fun y => P.height y + 1 - (1 + t) * χ y
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ :=
    (hh.contMDiff.add contMDiff_const).sub (contMDiff_const.mul χ.contMDiff)
  have hψ' : ∀ y, P.height y - t ≤ ψ y := fun y => by
    nlinarith [mul_le_mul_of_nonneg_left (hχ y).2 (by linarith : (0 : ℝ) ≤ 1 + t)]
  have hzero : ∀ x ∈ P.side, ψ x = 0 → x ∈ A ∧ r x ∈ C ∧ P.height x = t := fun x hx h0 => by
    have hxA : x ∈ A := ⟨hx, show P.height x ≤ δ by linarith [hψ' x, min_le_left δ (ε / 2)]⟩
    have hxC : r x ∈ C := by
      by_contra h
      simp only [ψ, (hχo x hxA h).self_of_nhds, mul_zero, sub_zero] at h0
      linarith [show 0 ≤ P.height x from hx]
    simp only [ψ, (hχC x hxA hxC).self_of_nhds, mul_one] at h0
    exact ⟨hxA, hxC, by linarith⟩
  have hu : t / ε ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (div_nonneg ht.le hε.le),
      (div_lt_one hε).2 ((min_le_right _ _).trans_lt (half_lt_self hε))⟩
  classical
  let deep : N → N := fun y => if h : r y ∈ P.edge then c (⟨r y, h⟩, ⟨t / ε, hu⟩) else y
  have hdeep : ∀ y ∈ A, ∃ h, deep y = c (⟨r y, h⟩, ⟨t / ε, hu⟩) ∧ P.height (deep y) = t ∧
      r (deep y) = r y := fun y hy => by
    refine ⟨hre y hy, dif_pos (hre y hy), ?_, ?_⟩ <;> simp only [deep, dif_pos (hre y hy)]
    · rw [(hrc _ _).2]
      show ε * (t / ε) = t
      field_simp
    · exact (hrc _ _).1
  have hdc : ContinuousOn deep A := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hcomp : Continuous fun y : A =>
        c ((⟨r y, hre y y.2⟩ : {x | P.height x = 0}), ⟨t / ε, hu⟩) :=
      hc.continuous.comp ((hrA.domRestrict.subtype_mk _).prodMk continuous_const)
    exact hcomp.congr fun y => (hdeep y y.2).choose_spec.1.symm
  have hfix : ∀ y ∈ A, P.height y = t → deep y = y := fun y hy h => by
    obtain ⟨h', he, -⟩ := hdeep y hy
    obtain ⟨⟨s, u⟩, rfl⟩ := hA y hy
    rw [(hrc s u).2] at h
    rw [he]
    refine congrArg c (Prod.ext (Subtype.ext (hrc s u).1) (Subtype.ext ?_))
    show t / ε = u
    rw [← h]
    field_simp
  let push : N → N := fun y => if P.height y ≤ t then deep y else y
  have hlow : ∀ y ∈ P.side, P.height y ≤ t → y ∈ A := fun y hy h =>
    ⟨hy, show P.height y ≤ δ from h.trans (min_le_left _ _)⟩
  refine ⟨t, χ, ψ, push, ht, χ.contMDiff, fun x hx => ?_, fun x hx => ?_, hψ, fun x hx => ?_,
    fun x hx => ?_, fun x hx h0 => ?_, ?_, fun x hx => ?_, ⟨fun x hx => ?_, ?_, fun y hy => ?_⟩⟩
  · exact (hχC x (hedge x (hCe hx)).1 ((hedge x (hCe hx)).2.symm ▸ hx)).self_of_nhds
  · exact hχo x (hedge x hx.1).1 ((hedge x hx.1).2.symm ▸ hx.2)
  · have hx0 : P.height x = 0 := hCe hx
    show P.height x + 1 - (1 + t) * χ x < 0
    rw [(hχC x (hedge x (hCe hx)).1 ((hedge x (hCe hx)).2.symm ▸ hx)).self_of_nhds, hx0]
    linarith
  · have hx0 : P.height x = 0 := hx.1
    show P.height x + 1 - (1 + t) * χ x = 1
    rw [(hχo x (hedge x hx.1).1 ((hedge x hx.1).2.symm ▸ hx.2)).self_of_nhds, hx0]
    ring
  · obtain ⟨hxA, hxC, hxt⟩ := hzero x hx h0
    refine ⟨hxt, ?_⟩
    have heq : ψ =ᶠ[𝓝 x] fun y => P.height y - t := (hχC x hxA hxC).mono fun y hy => by
      simp only [ψ, hy]
      ring
    rw [heq.mfderiv_eq]
    exact (hlevel t ht.le (min_le_left _ _)).1.regular x (sub_eq_zero.2 hxt)
  · refine ContinuousOn.if (fun a ha => ?_) (hdc.mono fun y hy => ?_) continuousOn_id
    · have hat : P.height a = t := frontier_le_subset_eq P.continuous_height continuous_const ha.2
      exact hfix a (hlow a ha.1 hat.le) hat
    · exact hlow y hy.1 (closure_minimal subset_rfl
        (isClosed_le P.continuous_height continuous_const) hy.2)
  · have : t ≤ P.height (push x) := by
      by_cases h : P.height x ≤ t
      · simp only [push, if_pos h]
        exact (hdeep x (hlow x hx h)).choose_spec.2.1.ge
      · simp only [push, if_neg h]
        exact (not_le.1 h).le
    exact ⟨this, by linarith [hψ' (push x)]⟩
  · obtain ⟨hxA, hrx⟩ := hedge x (hCe hx)
    obtain ⟨-, -, hd1, hd2⟩ := hdeep x hxA
    have hpush : push x = deep x := if_pos ((show P.height x = 0 from hCe hx).trans_le ht.le)
    have hdA : deep x ∈ A := ⟨show 0 ≤ P.height (deep x) by linarith,
      show P.height (deep x) ≤ δ from hd1.trans_le (min_le_left _ _)⟩
    refine ⟨hpush ▸ hdA.1, ?_⟩
    show ψ (push x) = 0
    rw [hpush]
    show P.height (deep x) + 1 - (1 + t) * χ (deep x) = 0
    rw [(hχC _ hdA (by rwa [hd2, hrx])).self_of_nhds, hd1]
    ring
  · intro x hx y hy h
    obtain ⟨hxA, hrx⟩ := hedge x (hCe hx)
    obtain ⟨hyA, hry⟩ := hedge y (hCe hy)
    simp only [push, if_pos ((show P.height x = 0 from hCe hx).trans_le ht.le),
      if_pos ((show P.height y = 0 from hCe hy).trans_le ht.le)] at h
    have := congrArg r h
    rwa [(hdeep x hxA).choose_spec.2.2, (hdeep y hyA).choose_spec.2.2, hrx, hry] at this
  · obtain ⟨hyA, hyC, hyt⟩ := hzero y hy.1 hy.2
    obtain ⟨hrA', hrr⟩ := hedge (r y) (hre y hyA)
    refine ⟨r y, hyC, ?_⟩
    simp only [push, if_pos ((show P.height (r y) = 0 from hre y hyA).trans_le ht.le)]
    obtain ⟨h1, he1, -⟩ := hdeep (r y) hrA'
    obtain ⟨h2, he2, -⟩ := hdeep y hyA
    rw [he1]
    have : (⟨r (r y), h1⟩ : {x | P.height x = 0}) = ⟨r y, h2⟩ := Subtype.ext hrr
    rw [this, ← he2, hfix y hyA hyt]

/-- A closed component of `R₊` is clopen in the edge and its sign is positive. -/
private theorem closed_component_aux {x : N} (hx : x ∈ P.rPlus)
    (hs : Disjoint (connectedComponentIn P.rPlus x) P.sutures) :
    IsCompact (connectedComponentIn P.rPlus x) ∧
      IsClosed (P.edge \ connectedComponentIn P.rPlus x) ∧
      ∀ y ∈ connectedComponentIn P.rPlus x, 0 < P.sign y := by
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_rPlus P
  have := hM.locallyPathConnectedSpace
  have : CompactSpace P.rPlus := isCompact_iff_compactSpace.1 P.isCompact_rPlus
  have hsub := connectedComponentIn_subset P.rPlus x
  have hpos : ∀ y ∈ connectedComponentIn P.rPlus x, 0 < P.sign y := fun y hy =>
    (hsub hy).2.lt_of_ne fun h => disjoint_left.1 hs hy ⟨(hsub hy).1, h.symm⟩
  rw [connectedComponentIn_eq_image hx] at hpos ⊢
  refine ⟨isClosed_connectedComponent.isCompact.image continuous_subtype_val, ?_, hpos⟩
  obtain ⟨V, hV, hVC⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : P.rPlus)))
  have hmem : ∀ y, y ∈ Subtype.val '' connectedComponent (⟨x, hx⟩ : P.rPlus) ↔
      y ∈ P.rPlus ∧ y ∈ V := fun y => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hVC.superset hw⟩
    · exact fun ⟨hy, hyV⟩ => ⟨⟨y, hy⟩, hVC.subset hyV, rfl⟩
  rw [show P.edge \ _ = P.edge ∩ (V ∩ {y | 0 < P.sign y})ᶜ from Set.ext fun y =>
    ⟨fun h => ⟨h.1, fun h' => h.2 ((hmem y).2 ⟨⟨h.1, le_of_lt h'.2⟩, h'.1⟩)⟩,
      fun h => ⟨h.1, fun h' => h.2 ⟨((hmem y).1 h').2, hpos y h'⟩⟩⟩]
  exact P.isCompact_edge.isClosed.inter
    (hV.inter (isOpen_lt continuous_const P.continuous_sign)).isClosed_compl

/-- A component of `R₊` off the sutures is a component of the edge. -/
theorem connectedComponentIn_edge_eq {x : N} (hx : x ∈ P.rPlus)
    (hs : Disjoint (connectedComponentIn P.rPlus x) P.sutures) :
    connectedComponentIn P.edge x = connectedComponentIn P.rPlus x := by
  obtain ⟨hCc, hCo, -⟩ := closed_component_aux hx hs
  refine (connectedComponentIn_mono x fun y hy => hy.1).antisymm' fun y hy => ?_
  by_contra hyC
  obtain ⟨v, -, hv⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    hCc.isClosed hCo (fun v hv => (em (v ∈ connectedComponentIn P.rPlus x)).imp id fun h =>
      ⟨connectedComponentIn_subset _ _ hv, h⟩)
    ⟨x, mem_connectedComponentIn hx.1, mem_connectedComponentIn hx⟩
    ⟨y, hy, connectedComponentIn_subset _ _ hy, hyC⟩
  exact hv.2.2 hv.1

/-- A taut piece has a competitor for `R₊` less a clopen part of it off the sutures, as near the
edge as we like: it is negative on that part and has the signs of the piece on the rest. -/
private theorem exists_competitor_rest (hP : P.IsTaut) {C O : Set N} (hC : C ⊆ P.rPlus)
    (hcomp : ∀ y ∈ P.rPlus \ C, connectedComponentIn P.rPlus y ⊆ P.rPlus \ C)
    {χ : N → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hχC : ∀ y ∈ C, χ y = 1)
    (hχo : ∀ y ∈ P.edge \ C, ∀ᶠ z in 𝓝 y, χ z = 0) (hO : IsOpen O) (hOe : P.edge ⊆ O) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ P.side ∩ g ⁻¹' {0} ⊆ O ∧
      Nonempty (↥(P.side ∩ g ⁻¹' {0}) ≃ₜ ↥(P.rPlus \ C)) ∧
      (∀ y ∈ C, g y < 0) ∧ (∀ y ∈ P.edge \ C, (g y = 0 ↔ P.sign y = 0) ∧
        (0 < g y ↔ 0 < P.sign y)) ∧
      (∀ y ∈ P.side, g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0) ∧
      (∀ y, P.height y = 0 → g y = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, g z)) y)) ∧
      ∀ y ∈ P.side ∩ g ⁻¹' {0}, IsEmpty (connectedComponentIn (P.side ∩ g ⁻¹' {0}) y ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let σ : N → ℝ := fun y => (1 - χ y) * P.sign y - 2 * χ y
  have hσC : ∀ y ∈ C, σ y = -2 := fun y hy => by simp [σ, hχC y hy]
  have hσo : ∀ y ∈ P.edge \ C, σ =ᶠ[𝓝 y] P.sign := fun y hy =>
    (hχo y hy).mono fun z hz => by simp [σ, hz]
  let Q : Piece N :=
    { height := P.height
      sign := σ
      filled := ∅
      isCompactSide := P.isCompactSide
      contMDiff_sign := ((contMDiff_const.sub hχ).mul P.contMDiff_sign).sub
        (contMDiff_const.mul hχ)
      transverse := fun y hy hyσ => by
        by_cases hyC : y ∈ C
        · rw [hσC y hyC] at hyσ
          norm_num at hyσ
        · have h : (fun z => (P.height z, σ z)) =ᶠ[𝓝 y] fun z => (P.height z, P.sign z) :=
            (hσo y ⟨hy, hyC⟩).mono fun z hz => Prod.ext rfl hz
          rw [h.mfderiv_eq]
          exact P.transverse y hy ((hσo y ⟨hy, hyC⟩).eq_of_nhds ▸ hyσ)
      isConnected := P.isConnected
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) }
  have hR : {y | Q.height y = 0 ∧ -1 * Q.sign y ≤ 0} = P.rPlus \ C := by
    ext y
    show P.height y = 0 ∧ -1 * σ y ≤ 0 ↔ (P.height y = 0 ∧ 0 ≤ P.sign y) ∧ y ∉ C
    constructor
    · rintro ⟨hy, h⟩
      have hyC : y ∉ C := fun hc => by
        rw [hσC y hc] at h
        norm_num at h
      rw [(hσo y ⟨hy, hyC⟩).eq_of_nhds] at h
      exact ⟨⟨hy, by linarith⟩, hyC⟩
    · rintro ⟨⟨hy, h⟩, hyC⟩
      rw [(hσo y ⟨hy, hyC⟩).eq_of_nhds]
      exact ⟨hy, by linarith⟩
  have hfree : SphereFree (P.rPlus \ C) := fun y hy => by
    rw [(connectedComponentIn_mono y sdiff_subset).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) (hcomp y hy))]
    exact hP.sphereFree_rPlus y hy.1
  obtain ⟨g, Z₁, Z₂, hg, hgO, -, -, -, hZ, ⟨e₁⟩, ⟨e₂⟩⟩ := Q.exists_isCompetitor_swap_subset
    (a := -1) (by simp) hO hOe isClosed_empty (empty_subset _) (by
      rw [sdiff_empty]
      exact (isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Q.continuous_sign)))
    (fun _ h => absurd h (notMem_empty _)) (by rwa [union_empty, hR])
  have hZ₁ : Z₁ = ∅ := eq_empty_of_forall_notMem fun y hy => (e₁ ⟨y, hy⟩).2
  rw [hZ₁, empty_union] at hZ
  refine ⟨g, hg.contMDiff, hgO, ⟨(Homeomorph.setCongr hZ.symm).trans (e₂.trans
    (Homeomorph.setCongr (by rw [union_empty, hR])))⟩, fun y hy => ?_, fun y hy => ?_,
    hg.regular, hg.transverse, hg.not_sphere⟩
  · have h0 : P.height y = 0 := (hC hy).1
    have h1 := hσC y hy
    exact lt_of_le_of_ne (not_lt.1 fun h => by
      linarith [show 0 < σ y from (hg.pos_iff y h0).1 h]) fun h => by
      linarith [show σ y = 0 from (hg.zero_iff y h0).1 h]
  · have h := (hσo y hy).eq_of_nhds
    exact ⟨(hg.zero_iff y hy.1).trans (by rw [← h]), (hg.pos_iff y hy.1).trans (by rw [← h])⟩

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a product at a zero of the first factor. -/
private theorem mfderiv_mul_of_eq_zero {u v : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v) {x : N} (hx : u x = 0) (w : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (fun y => u y * v y) x w = v x * mvfderiv (𝓡 3) u x w := by
  have hlin : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u x L ∧
        ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = L w := fun hu =>
    ⟨_, ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt, fun _ => rfl⟩
  obtain ⟨Lu, hLu, hu'⟩ := hlin hu
  obtain ⟨Lv, hLv, -⟩ := hlin hv
  refine (DFunLike.congr_fun (hLu.mul hLv).mfderiv w).trans ?_
  rw [show mvfderiv (𝓡 3) u x w = Lu w from hu' w]
  show u x * Lv w + v x * Lu w = v x * Lu w
  rw [hx]
  ring

/-- In a taut piece a loop of a closed component of `R₊` that bounds a disc in the piece bounds
one in the component, unless the component is the whole edge. -/
theorem IsTaut.discsRetreat_of_closed_component (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    {x : N} (hx : x ∈ P.rPlus) (hs : Disjoint (connectedComponentIn P.rPlus x) P.sutures)
    (hne : connectedComponentIn P.rPlus x ≠ P.edge) :
    Chartwise.DiscsRetreat P.side (connectedComponentIn P.rPlus x) := by
  intro f hf hfs hfC
  set C := connectedComponentIn P.rPlus x
  have hCR : C ⊆ P.rPlus := connectedComponentIn_subset _ _
  have hCe : C ⊆ P.edge := fun y hy => (hCR hy).1
  obtain ⟨hCc, hCo, hpos⟩ := closed_component_aux hx hs
  obtain ⟨b, hbe, hbC⟩ := not_subset.1 fun h => hne (hCe.antisymm h)
  obtain ⟨t, χ, ψ, push, ht, hχ, hχC, hχo, hψ, hψC, hψo, hψ0, hpc, hpush, hbij⟩ :=
    exists_level P hCc.isClosed hCe hCo
  -- the copy of the component at the level, and the disc beyond it
  set W := {y | t / 2 < P.height y}
  have hWo : IsOpen W := isOpen_lt continuous_const P.continuous_height
  have hWs : W ⊆ P.side := fun y hy => show 0 ≤ P.height y by
    linarith [show t / 2 < P.height y from hy]
  set S := {y | y ∈ W ∧ ψ y = 0}
  have hS : P.side ∩ ψ ⁻¹' {0} = S := Set.ext fun y =>
    ⟨fun h => ⟨show t / 2 < P.height y by linarith [(hψ0 y h.1 h.2).1], h.2⟩,
      fun h => ⟨hWs h.1, h.2⟩⟩
  rw [hS] at hbij
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  let eC : C ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv push)
    (((hpc.mono (hCe.trans fun y hy => le_of_eq hy.symm)).domRestrict).subtype_mk
      fun y => hbij.mapsTo y.2)
  set L := Complex.orthonormalBasisOneI.repr
  let F : EuclideanSpace ℝ (Fin 2) → N := fun v => push (f (L.symm v))
  have hL : MapsTo L.symm (closedBall 0 1) (closedBall (0 : ℂ) 1) := fun v hv => by
    simpa [L.symm.norm_map] using hv
  have hF : ContinuousOn F (closedBall 0 1) :=
    hpc.comp (hf.comp L.symm.continuous.continuousOn hL) fun v hv => hfs (hL hv)
  have hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ ψ y} := fun v hv => by
    obtain ⟨h1, h2⟩ := hpush _ (hfs (hL hv))
    exact ⟨show t / 2 < P.height (F v) from (half_lt_self ht).trans_le h1, h2⟩
  have hLs : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm v ∈ sphere (0 : ℂ) 1 :=
    fun v => by simp [L.symm.norm_map]
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun v => eC ⟨f (L.symm v), hfC (hLs v)⟩, eC.continuous.comp
      (((hf.mono sphere_subset_closedBall).comp_continuous
        (L.symm.continuous.comp continuous_subtype_val) hLs).subtype_mk _)⟩
  by_cases hnull : γ.Nullhomotopic
  · let ι : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩,
        (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let η : C(S, C) := ⟨eC.symm, eC.symm.continuous⟩
    obtain ⟨f', hf', hf'C, hf'e⟩ :=
      Chartwise.exists_disc_of_nullhomotopic _ ((hnull.comp_right η).comp_left ι)
    refine ⟨f', hf', hf'C, fun z hz => ?_⟩
    refine (hf'e ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩).trans ?_
    show ((eC.symm (eC _) : C) : N) = f z
    rw [eC.symm_apply_apply]
    show f (L.symm (L z)) = f z
    rw [L.symm_apply_apply]
  exfalso
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  -- compress the copy
  obtain ⟨c, k, H, K, δ, hc, -, hcW, hK, hKc, heq, hH, hreg, hzero, hδc, hδ⟩ :=
    exists_compressed_level hWo hψ.contMDiffOn
      (fun y hy h0 => (hψ0 y (hWs hy) h0).2) hF hFW γ (fun v => rfl) hnull
  have hHg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := fun y => by
    by_cases hy : y ∈ W
    · exact hH.contMDiffAt (hWo.mem_nhds hy)
    · exact (hψ y).congr_of_eventuallyEq (heq.eventuallyEq_of_mem
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hy (hcW (hKc h))))
  have hHedge : ∀ y ∈ P.edge, H y = ψ y := fun y hy => heq fun h => by
    linarith [show P.height y = 0 from hy, show t / 2 < P.height y from hcW (hKc h)]
  set S' := compressed S c
  have hS' : P.side ∩ H ⁻¹' {0} = S' := by
    rw [show S' = {y | y ∈ W ∧ H y = 0} from hzero.symm]
    refine Set.ext fun y => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨hWs h.1, h.2⟩⟩
    by_contra hy
    have h0 : ψ y = 0 := (heq fun hk => hy (hcW (hKc hk))).symm.trans h.2
    exact hy (hS.subset ⟨h.1, h0⟩).1
  have hS'c : IsCompact S' := hS' ▸ P.isCompact_side.inter_right
    (isClosed_singleton.preimage hHg.continuous)
  have hS'W : ∀ y ∈ S', y ∈ W ∧ H y = 0 := fun y hy => hzero.superset hy
  have hS'surf : IsSmoothTwoSidedSurface S' := by
    refine ⟨hS'c.isClosed, W, H, hWo, contMDiffOn_spaceHalfCharts hH, hzero.symm, fun y hy => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg y (hS'W y hy).1 (hS'W y hy).2 (ContinuousLinearMap.ext hall)
    exact ⟨_, fun hb => absurd hb (by simp [hbd]),
      fun h0 => hv ((mfderiv_spaceHalfCharts_apply hWo hH (hS'W y hy).1 v).trans h0)⟩
  have hS'M := hS'surf.isTopologicalManifoldWithBoundary
  have hcentre : ∀ y : S', (y : N) ∈ compressionCentres c → y ∈ manifoldInterior 2 S' :=
    fun y _ => not_not.1 fun hb => by
      have hyb := (hS'surf.mem_boundary_iff y).1 hb
      rw [manifoldBoundary_eq_boundary, hbd] at hyb
      exact hyb
  have hSc : IsConnected S := hbij.image_eq ▸
    (isConnected_connectedComponentIn_iff.2 hx).image push
      (hpc.mono (hCe.trans fun y hy => le_of_eq hy.symm))
  have hno : ¬ BoundsDiscIn S (c '' (sphere 0 1 ×ˢ {0})) := by
    rintro ⟨d, hd, hdS, hdrim⟩
    have hzd : ∀ z, (δ z : N) ∈ range d := fun z => by
      obtain ⟨q, -, hq⟩ := hdrim.superset (mem_image_of_mem c
        (show ((z : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ sphere 0 1 ×ˢ {0} from ⟨z.2, rfl⟩))
      exact ⟨q, hq.trans (hδc z).symm⟩
    choose q hq using hzd
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let qc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨q, hd.isInducing.continuous_iff.2 (by
        rw [show d ∘ q = fun z => (δ z : N) from funext hq]
        exact continuous_subtype_val.comp δ.continuous)⟩
    let dc : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
      ⟨fun v => ⟨d v, hdS ⟨v, rfl⟩⟩, hd.continuous.subtype_mk _⟩
    refine hδ ?_
    rw [show δ = dc.comp qc from ContinuousMap.ext fun z => Subtype.ext (hq z).symm]
    exact ((id_nullhomotopic _).comp_left qc).comp_right dc
  -- a compressed sphere bounds a ball which cuts the component off from the rest of the edge
  have hfree : ∀ y ∈ S', IsEmpty (connectedComponentIn S' y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun y hy => ⟨fun φ => by
    have hall := hc.connectedComponentIn_compressed_of_sphere hSc hS'M hcentre hno hy φ
    obtain ⟨Φ, -, -, hΦt, hΦS, hΦO⟩ := hP.spheresBoundBalls W H hWo hH hreg
      (fun z hz => show 0 < P.height z by linarith [show t / 2 < P.height z from hz.1])
      ⟨(Homeomorph.setCongr (hzero.trans hall.symm)).trans φ⟩
    have hpre := Chartwise.isPreconnected_diff_chartBall hΦt P.isConnected.isPreconnected
      P.isCompactSide.isOpen_pos (fun z hz => show 0 ≤ P.height z from le_of_lt hz) hΦO
    have hout : ∀ z ∈ P.edge, z ∈ {z | 0 ≤ P.height z} \ Φ.symm '' closedBall 0 1 :=
      fun z hz => ⟨hz.ge, fun h => ne_of_gt (show 0 < P.height z from hΦO h) hz⟩
    obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value (hout x (hCe (mem_connectedComponentIn hx)))
      (hout b hbe) hHg.continuous.continuousOn (show (0 : ℝ) ∈ Icc (H x) (H b) by
        rw [hHedge x hx.1, hHedge b hbe, hψo b ⟨hbe, hbC⟩]
        exact ⟨(hψC x (mem_connectedComponentIn hx)).le, zero_le_one⟩)
    refine hz.2 (image_mono sphere_subset_closedBall ?_)
    rw [← hΦS]
    exact hzero.superset (hS'.subset ⟨hz.1, hz0⟩)⟩
  -- the competitor
  obtain ⟨g, hg, hgO, ⟨eZ⟩, hgC, hgo, hgreg, hgtr, hgfree⟩ := exists_competitor_rest hP hCR
    (fun y hy z hz => ⟨connectedComponentIn_subset _ _ hz, fun hzC => hy.2 (by
      show y ∈ connectedComponentIn P.rPlus x
      rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hy.1)⟩)
    hχ hχC hχo (O := {y | P.height y < t / 2}) (isOpen_lt P.continuous_height continuous_const)
    (fun y hy => show P.height y < t / 2 by linarith [show P.height y = 0 from hy])
  set Z := P.side ∩ g ⁻¹' {0}
  have hdis : Disjoint Z S' := disjoint_left.2 fun y hy hy' => by
    linarith [show P.height y < t / 2 from hgO hy, show t / 2 < P.height y from (hS'W y hy').1]
  have hunion : P.side ∩ (fun y => g y * H y) ⁻¹' {0} = Z ∪ S' := by
    rw [← hS']
    ext y
    simp [Z, and_or_left]
  have hGH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => g y * H y := hg.mul hHg
  have hHe : ∀ y ∈ P.edge, H y ≠ 0 := fun y hy => by
    rw [hHedge y hy]
    by_cases hyC : y ∈ C
    · exact (hψC y hyC).ne
    · rw [hψo y ⟨hy, hyC⟩]; exact one_ne_zero
  have hG : P.IsCompetitor fun y => g y * H y := by
    refine ⟨hGH, fun y hy h0 hd => ?_, fun y hy h0 => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_⟩
    · rcases mul_eq_zero.1 h0 with hg0 | hH0
      · refine hgreg y hy hg0 (ContinuousLinearMap.ext fun w => ?_)
        have h := mfderiv_mul_of_eq_zero hg hHg hg0 w
        rw [show mvfderiv (𝓡 3) (fun z => g z * H z) y w = 0 from DFunLike.congr_fun hd w] at h
        exact (mul_eq_zero.1 h.symm).resolve_left fun hH0 =>
          disjoint_left.1 hdis ⟨hy, hg0⟩ (hS'.subset ⟨hy, hH0⟩)
      · refine hreg y (hS'W y (hS'.subset ⟨hy, hH0⟩)).1 hH0 (ContinuousLinearMap.ext fun w => ?_)
        have h := mfderiv_mul_of_eq_zero hHg hg hH0 w
        rw [show (fun z => H z * g z) = fun z => g z * H z from funext fun z => mul_comm _ _,
          show mvfderiv (𝓡 3) (fun z => g z * H z) y w = 0 from DFunLike.congr_fun hd w] at h
        exact (mul_eq_zero.1 h.symm).resolve_left fun hg0 =>
          disjoint_left.1 hdis ⟨hy, hg0⟩ (hS'.subset ⟨hy, hH0⟩)
    · have hg0 : g y = 0 := (mul_eq_zero.1 h0).resolve_right (hHe y hy)
      intro w
      obtain ⟨v, hv⟩ := hgtr y hy hg0 (w.1, (H y)⁻¹ * w.2)
      refine ⟨v, ?_⟩
      have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u y := fun hu =>
        (hu y).mdifferentiableAt (by simp)
      refine (mfderiv_pair_apply (hd P.isCompactSide.contMDiff) (hd hGH) v).trans ?_
      have hv' := (mfderiv_pair_apply (hd P.isCompactSide.contMDiff) (hd hg) v).symm.trans hv
      refine Prod.ext (congrArg Prod.fst hv' :) ((mfderiv_mul_of_eq_zero hg hHg hg0 v).trans ?_)
      rw [show mvfderiv (𝓡 3) g y v = (H y)⁻¹ * w.2 from congrArg Prod.snd hv',
        mul_inv_cancel_left₀ (hHe y hy)]
    · rw [mul_eq_zero, or_iff_left (hHe y hy)]
      by_cases hyC : y ∈ C
      · exact iff_of_false (hgC y hyC).ne (hpos y hyC).ne'
      · exact (hgo y ⟨hy, hyC⟩).1
    · show 0 < g y * H y ↔ 0 < P.sign y
      rw [hHedge y hy]
      by_cases hyC : y ∈ C
      · exact iff_of_true (mul_pos_of_neg_of_neg (hgC y hyC) (hψC y hyC)) (hpos y hyC)
      · rw [hψo y ⟨hy, hyC⟩, mul_one]
        exact (hgo y ⟨hy, hyC⟩).2
    · rw [hunion] at hy ⊢
      have hZc : IsClosed Z := P.isCompact_side.isClosed.inter
        (isClosed_singleton.preimage hg.continuous)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (x := y) (F := Z ∪ S')) _ _ hZc hS'c.isClosed
        (connectedComponentIn_subset _ _) (by rw [hdis.inter_eq, inter_empty]) with h | h <;>
        have h' := h (mem_connectedComponentIn hy)
      · rw [(isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy) h).antisymm (connectedComponentIn_mono y subset_union_left)]
        exact hgfree y h'
      · rw [(isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hy) h).antisymm
          (connectedComponentIn_mono y subset_union_right)]
        exact hfree y h'
  -- it is too good
  obtain ⟨w, hw⟩ := hG.exists_hasEulerChar hN
  rw [hunion] at hw
  obtain ⟨gR, hgR, ⟨eR⟩⟩ := P.exists_isCompetitor_part (a := -1) (by simp) (R := P.rPlus)
    (by ext; simp [rPlus]) hP.sphereFree_rPlus
  obtain ⟨r, hr⟩ := hgR.exists_hasEulerChar hN
  have hRr : HasEulerChar P.rPlus r := hr.of_homeomorph eR
  have hRcl : IsClosed (P.rPlus \ C) := by
    rw [show P.rPlus \ C = P.rPlus ∩ (P.edge \ C) from Set.ext fun y =>
      ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩]
    exact P.isCompact_rPlus.isClosed.inter hCo
  have hsum₁ := sum_eulerCharacteristic_of_isClosed (C := fun i : Bool => cond i (P.rPlus \ C) C)
    (fun i => by cases i; exacts [hCc.isClosed, hRcl])
    (fun i j hij => by
      cases i <;> cases j
      exacts [absurd rfl hij, disjoint_sdiff_right, disjoint_sdiff_left, absurd rfl hij])
    (union_eq_iUnion.symm.trans (by rw [sdiff_union_of_subset hCR])) hRr
  obtain ⟨a, ha⟩ : ∃ a, HasEulerChar C a := by
    obtain ⟨-, a, ha, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hψ isOpen_univ
      (show P.side ∩ ψ ⁻¹' {0} = {y | y ∈ univ ∧ 0 ≤ P.height y ∧ ψ y = 0} from
        Set.ext fun y => ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => h.2⟩)
      (P.isCompact_side.inter_right (isClosed_singleton.preimage hψ.continuous))
      (fun y hy => (hψ0 y hy.1 hy.2).2)
      (fun y hy h0 => absurd ((hψ0 y hy.1 hy.2).1.symm.trans h0) ht.ne')
    exact ⟨a, (ha.of_homeomorph (Homeomorph.setCongr hS)).of_homeomorph eC.symm⟩
  have haS' : HasEulerChar S' (a + 2) := hc.hasEulerChar_compressed (ha.of_homeomorph eC)
  have hsum₂ := sum_eulerCharacteristic_of_isClosed (C := fun i : Bool => cond i Z S')
    (fun i => by
      cases i
      exacts [hS'c.isClosed, P.isCompact_side.isClosed.inter
        (isClosed_singleton.preimage hg.continuous)])
    (fun i j hij => by
      cases i <;> cases j
      exacts [absurd rfl hij, hdis.symm, hdis, absurd rfl hij])
    union_eq_iUnion.symm hw
  simp only [Fintype.sum_bool, cond_true, cond_false, ha.eulerCharacteristic_eq] at hsum₁
  simp only [Fintype.sum_bool, cond_true, cond_false, haS'.eulerCharacteristic_eq,
    eulerCharacteristic_eq_of_homotopyEquiv eZ.toHomotopyEquiv] at hsum₂
  have hle := hP.chi_le _ hG
  rw [hunion, hw.eulerCharacteristic_eq, hRr.eulerCharacteristic_eq] at hle
  omega

end Canon.Sutured.Piece

end
