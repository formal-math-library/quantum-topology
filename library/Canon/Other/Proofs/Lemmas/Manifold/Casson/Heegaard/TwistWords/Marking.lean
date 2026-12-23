import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Words
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The marking of a reglued splitting

Two handlebodies glued back along their common surface after a twist about the boundary of a torus
carry a marking: the images of the generators of the surface under the map of the first one, the
free generators of the first and, up to a conjugation, of the second. Its left words are the old
ones and its right words are those conjugated on the first handle.

## Main results

* `Canon.CassonHeegaard.exists_marking_twistRight`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff unitInterval commutatorElement

namespace Canon.CassonHeegaard

/-- Two composites that agree at each point induce the same on fundamental groups. -/
theorem mapOfEq_mapOfEq_congr {X A B Z : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] {f : C(X, A)} {g : C(A, Z)} {f' : C(X, B)}
    {g' : C(B, Z)} {x : X} {a : A} {b : B} {z : Z} (hf : f x = a) (hg : g a = z) (hf' : f' x = b)
    (hg' : g' b = z) (h : ∀ y, g (f y) = g' (f' y)) (c : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf c) =
      FundamentalGroup.mapOfEq g' hg' (FundamentalGroup.mapOfEq f' hf' c) := by
  subst hf hf'
  induction c using Path.Homotopic.Quotient.ind with | mk γ =>
  change FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f rfl
    (FundamentalGroup.fromPath (.mk γ))) = FundamentalGroup.mapOfEq g' hg'
      (FundamentalGroup.mapOfEq f' rfl (FundamentalGroup.fromPath (.mk γ)))
  rw [mapOfEq_fromPath f rfl (δ := γ.map f.continuous) fun _ => rfl,
    mapOfEq_fromPath f' rfl (δ := γ.map f'.continuous) fun _ => rfl,
    mapOfEq_fromPath g hg (δ := ((γ.map f.continuous).map g.continuous).cast hg.symm hg.symm)
      fun _ => rfl]
  exact (mapOfEq_fromPath g' hg' fun t => h (γ t)).symm

/-- The induced map at the image of the base point. -/
theorem map_eq_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} (c : FundamentalGroup X x) :
    FundamentalGroup.map f x c = FundamentalGroup.mapOfEq f (rfl : f x = f x) c :=
  ((FundamentalGroup.mapOfEq_apply f rfl c).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-- A homeomorphism is bijective on fundamental groups. -/
theorem bijective_mapOfEq_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Bijective (FundamentalGroup.mapOfEq (e : C(X, Y)) h) := by
  subst h
  rw [show ⇑(FundamentalGroup.mapOfEq (e : C(X, Y)) (rfl : e x = e x)) =
    ⇑(FundamentalGroup.map (e : C(X, Y)) x) from
      funext fun c => (map_eq_mapOfEq (e : C(X, Y)) c).symm]
  exact fundamentalGroup_map_bijective_of_homeomorph e x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- A positive chart of space carried forward by a positive partial homeomorphism, shrunk into its
source: the new chart keeps the sides and the axes, and contains what the old one has near zero. -/
theorem exists_chart_push {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ)
    (hφo : IsTopologicallyOrientationPreserving (standardOrientation 3) o φ)
    (j : OpenPartialHomeomorph M N) (hj : φ 0 ∈ j.source)
    (hjo : IsTopologicallyOrientationPreservingAt o o' j (φ 0)) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → N) (c : EuclideanSpace ℝ (Fin 3) → ℝ) (δ : ℝ),
      IsOpenEmbedding ψ ∧ IsTopologicallyOrientationPreserving (standardOrientation 3) o' ψ ∧
      0 < δ ∧ (∀ v, 0 < c v ∧ φ (c v • v) ∈ j.source ∧ ψ v = j (φ (c v • v))) ∧
      ∀ i : Fin 3, ∀ s : ℝ, |s| < δ → φ (EuclideanSpace.single i s) ∈ j.source ∧
        ∃ r : ℝ, (0 < s → 0 < r) ∧ (s < 0 → r < 0) ∧
          ψ (EuclideanSpace.single i r) = j (φ (EuclideanSpace.single i s)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (j.open_source.preimage hφ.continuous) 0 hj
  set b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) δ with hb
  have hbt : b.target = Metric.ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbv : ∀ v, b v = (δ * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    rw [hb, OpenPartialHomeomorph.univBall, dif_pos hδ]
    show δ • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ (0 : EuclideanSpace ℝ (Fin 3)) = _
    simp [smul_smul]
  have hbj : ∀ v, φ (b v) ∈ j.source := fun v => hball (hbt ▸ b.map_source (hbs ▸ mem_univ v))
  have hbe : IsOpenEmbedding b := b.isOpenEmbedding hbs
  have hψe : IsOpenEmbedding fun v => j (φ (b v)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (j.continuousOn.comp_continuous (hφ.continuous.comp hbe.continuous) hbj) (fun v w h => ?_)
      fun s hs => ?_
    · exact hbe.injective (hφ.injective (j.injOn (hbj v) (hbj w) h))
    · rw [show (fun v => j (φ (b v))) '' s = j '' ((φ ∘ b) '' s) by rw [image_image]; rfl]
      exact j.isOpen_image_of_subset_source ((hφ.comp hbe).isOpenMap s hs)
        (image_subset_iff.2 fun v _ => hbj v)
  refine ⟨fun v => j (φ (b v)), fun v => δ * (√(1 + ‖v‖ ^ 2))⁻¹, δ, hψe, ?_, hδ,
    fun v => ⟨by positivity, by rw [← hbv]; exact hbj v, by rw [← hbv]⟩, fun i s hs => ?_⟩
  · have hd : HasFDerivAt b (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 0 := by
      have hc : DifferentiableAt ℝ
          (fun v : EuclideanSpace ℝ (Fin 3) => δ * (√(1 + ‖v‖ ^ 2))⁻¹) 0 :=
        ((((contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) 0).const_add 1).sqrt (by simp)
          |>.inv (by simp)).const_mul δ
      exact ((hc.hasFDerivAt.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3)))).congr_fderiv
        (by simp)).congr_of_eventuallyEq (.of_forall hbv)
    have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    have h1 : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
        (standardOrientation 3) b 0 := by
      refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
        (mem_univ 0) hbe.continuous.continuousOn hbe.injective.injOn
        hd.differentiableAt.mdifferentiableAt ?_
      rw [hb0]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [differential, mfderiv_eq_fderiv, hd.fderiv]
      show 0 < LinearMap.det (δ • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))
      simp
      positivity
    have h2 : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o (φ ∘ b) 0 :=
      (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hbe.continuous.continuousOn hbe.injective.injOn isOpen_univ (mem_univ _)
        hφ.continuous.continuousOn hφ.injective.injOn h1).2 (hb0.symm ▸ hφo.at 0)
    have h3 : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o' (j ∘ φ ∘ b) 0 :=
      (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        (hφ.comp hbe).continuous.continuousOn (hφ.comp hbe).injective.injOn j.open_source
        (hbj 0) j.continuousOn j.injOn h2).2
        (by rw [Function.comp_apply, hb0]; exact hjo)
    exact h3.isTopologicallyOrientationPreserving hψe.continuous hψe.injective
  · have hi : EuclideanSpace.single i s ∈ b.target := by
      rw [hbt, mem_ball_zero_iff]
      simpa using hs
    set r : ℝ := b.symm (EuclideanSpace.single i s) i
    have hv : b (b.symm (EuclideanSpace.single i s)) = EuclideanSpace.single i s := b.right_inv hi
    set v := b.symm (EuclideanSpace.single i s)
    have hpos : 0 < δ * (√(1 + ‖v‖ ^ 2))⁻¹ := by positivity
    have hvk : ∀ k, δ * (√(1 + ‖v‖ ^ 2))⁻¹ * v k = EuclideanSpace.single i s k := fun k => by
      rw [← hv, hbv v]
      rfl
    have hvr : v = EuclideanSpace.single i r := by
      refine PiLp.ext fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [r, v]
      · have := hvk k
        simp [hk, hpos.ne'] at this
        simp [hk, this]
    have hri : δ * (√(1 + ‖v‖ ^ 2))⁻¹ * r = s := by simpa [r] using hvk i
    refine ⟨hv ▸ hbj v, r, fun h => ?_, fun h => ?_, ?_⟩
    · nlinarith
    · nlinarith
    · show j (φ (b _)) = _
      rw [← hvr, hv]

variable {K : Set M} {e : (Circle × Circle) × ℝ → M} {g : ℕ} {U V : Set M} {U' V' : Set N}

/-- **The marking of the reglued splitting**: the right words are twisted. -/
theorem exists_marking_twistRight {m : HeegaardMarking o g U V} {φ : ℝ → ℝ} {k : ℤ}
    (hk : k = 1 ∨ k = -1) (he : IsThickSurface o K e) (hs : SplitsAlong U V e)
    (hA : IsAdapted m e) (hO : IsOuterMarking m e) (hg : 0 < g)
    (hsplit : IsHeegaardSplitting g U' V') (jU : ↥U ≃ₜ ↥U') (jV : ↥V ≃ₜ ↥V')
    (hinterU : ∀ x, (jU x : N) ∈ V' ↔ (x : M) ∈ V) (hinterV : ∀ x, (jV x : N) ∈ U' ↔ (x : M) ∈ U)
    (htw : IsTwistPair e φ k (fun x : ↥(U ∩ V) => (jU ⟨x, x.2.1⟩ : N))
      fun x => (jV ⟨x, x.2.2⟩ : N))
    (j : OpenPartialHomeomorph M N) (hj : (m.base : M) ∈ j.source)
    (hjo : IsTopologicallyOrientationPreservingAt o o' j (m.base : M))
    (hjU : ∀ x : ↥U, (x : M) ∈ j.source → (jU x : N) = j x)
    (hjV : ∀ x : ↥V, (x : M) ∈ j.source → (jV x : N) = j x)
    (hjU' : ∀ x ∈ j.source, j x ∈ U' ↔ x ∈ U) (hjV' : ∀ x ∈ j.source, j x ∈ V' ↔ x ∈ V) :
    ∃ m' : HeegaardMarking o' g U' V',
      m'.leftWord = m.leftWord ∧ m'.rightWord = twistRight k m.rightWord := by
  let iU : C(↥(U ∩ V), ↥U) := ⟨Set.inclusion inter_subset_left,
    continuous_inclusion inter_subset_left⟩
  let iV : C(↥(U ∩ V), ↥V) := ⟨Set.inclusion inter_subset_right,
    continuous_inclusion inter_subset_right⟩
  let iU' : C(↥(U' ∩ V'), ↥U') := ⟨Set.inclusion inter_subset_left,
    continuous_inclusion inter_subset_left⟩
  let iV' : C(↥(U' ∩ V'), ↥V') := ⟨Set.inclusion inter_subset_right,
    continuous_inclusion inter_subset_right⟩
  let F : ↥(U ∩ V) ≃ₜ ↥(U' ∩ V') :=
    { toFun := fun x => ⟨jU (iU x), (jU _).2, (hinterU _).2 x.2.2⟩
      invFun := fun y => ⟨jU.symm (iU' y), (jU.symm _).2,
        (hinterU _).1 (by rw [jU.apply_symm_apply]; exact y.2.2)⟩
      left_inv := fun x => Subtype.ext
        (congrArg Subtype.val (jU.symm_apply_apply (iU x)) :)
      right_inv := fun y => Subtype.ext
        (congrArg Subtype.val (jU.apply_symm_apply (iU' y)) :)
      continuous_toFun :=
        (continuous_subtype_val.comp (jU.continuous.comp iU.continuous)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (jU.symm.continuous.comp iU'.continuous)).subtype_mk _ }
  let G : C(↥(U ∩ V), ↥(U' ∩ V')) := ⟨fun x => ⟨jV (iV x), (hinterV _).2 x.2.1, (jV _).2⟩,
    (continuous_subtype_val.comp (jV.continuous.comp iV.continuous)).subtype_mk _⟩
  have hbase : G m.base = F m.base :=
    Subtype.ext ((hjV (iV m.base) hj).trans (hjU (iU m.base) hj).symm)
  set i₀ : Fin g := ⟨0, hg⟩
  set gen : Fin g × Fin 2 → FundamentalGroup ↥(U ∩ V) m.base := fun p => ![m.a p.1, m.b p.1] p.2
  have hFG : IsTwistPair e φ k (F : C(↥(U ∩ V), ↥(U' ∩ V'))) G :=
    ⟨htw.continuous, htw.eq_zero, htw.eq_one, fun x hx => Subtype.ext (htw.eq_off x hx),
      fun x x' R hR θ hx hx' => Subtype.ext (htw.eq_band x x' R hR θ hx hx')⟩
  set h := FundamentalGroup.mapOfEq (F : C(↥(U ∩ V), ↥(U' ∩ V'))) (rfl : F m.base = F m.base)
  have hgenh : ∀ p, h (gen p) = ![h (m.a p.1), h (m.b p.1)] p.2 := by
    rintro ⟨i, a⟩; fin_cases a <;> rfl
  let L : FreeGroup (Fin g) ≃* FundamentalGroup ↥U' (iU' (F m.base)) :=
    m.freeLeft.trans (MulEquiv.ofBijective _ (bijective_mapOfEq_homeomorph jU
      (x := iU m.base) (y := iU' (F m.base)) (Subtype.ext rfl)))
  let R : FreeGroup (Fin g) ≃* FundamentalGroup ↥V' (iV' (F m.base)) :=
    m.freeRight.trans (MulEquiv.ofBijective _ (bijective_mapOfEq_homeomorph jV
      (x := iV m.base) (y := iV' (F m.base)) (Subtype.ext (congrArg Subtype.val hbase :))))
  set c := ⁅m.rightWord (i₀, 0), m.rightWord (i₀, 1)⁆
  have hword : ∀ p, m.rightWord p = m.freeRight.symm (FundamentalGroup.mapOfEq iV rfl (gen p)) :=
    fun p => congrArg m.freeRight.symm (map_eq_mapOfEq iV _)
  have hleft : ∀ p, L.symm (FundamentalGroup.mapOfEq iU' rfl (h (gen p))) = m.leftWord p := by
    intro p
    rw [MulEquiv.symm_apply_eq, show m.leftWord p =
      m.freeLeft.symm (FundamentalGroup.mapOfEq iU rfl (gen p)) from
        congrArg m.freeLeft.symm (map_eq_mapOfEq iU _)]
    simp only [L, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.ofBijective_apply]
    exact mapOfEq_mapOfEq_congr (f := (F : C(↥(U ∩ V), ↥(U' ∩ V')))) (g := iU') (f' := iU)
      (g' := (jU : C(↥U, ↥U'))) _ _ _ _ (fun y => Subtype.ext rfl) _
  have hright : ∀ p, R.symm (FundamentalGroup.mapOfEq iV' rfl (h (gen p))) =
      if (p.1 : ℕ) = 0 then m.rightWord p else c ^ (-k) * m.rightWord p * c ^ k := by
    intro p
    rw [MulEquiv.symm_apply_eq, show h (gen p) = FundamentalGroup.mapOfEq G hbase _ from
      hFG.mapOfEq_generator hk he hs hA hO rfl hbase (i₀ := i₀) rfl p]
    simp only [R, MulEquiv.trans_apply, MulEquiv.ofBijective_apply]
    refine (mapOfEq_mapOfEq_congr (f := G) (g := iV') (f' := iV) (g' := (jV : C(↥V, ↥V')))
      _ _ rfl (Subtype.ext (congrArg Subtype.val hbase :)) (fun y => Subtype.ext rfl) _).trans
      (congrArg _ ?_)
    rw [← MulEquiv.symm_apply_eq]
    simp only [apply_ite (FundamentalGroup.mapOfEq iV rfl), apply_ite m.freeRight.symm, map_mul,
      map_zpow, map_commutatorElement, c, hword, gen, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨{
    splitting := hsplit
    base := F m.base
    a := h ∘ m.a
    b := h ∘ m.b
    generators := m.generators.map (bijective_mapOfEq_homeomorph F rfl)
    crossing := fun i hi => ?_
    freeLeft := L
    freeRight := (MulAut.conj (c ^ (-k))).trans R }, funext fun p => ?_, funext fun p => ?_⟩
  · obtain ⟨χ, P, Q, hχe, hχo, hχU, hχV, hχ0, hP, hQ, hPi, hQi, hPQ, hev⟩ := m.crossing i hi
    obtain ⟨ψ, sc, δ, hψe, hψo, hδ, hψ, hax⟩ := exists_chart_push hχe hχo j (hχ0 ▸ hj)
      (hχ0.symm ▸ hjo)
    have hFj : ∀ x : ↥(U ∩ V), (x : M) ∈ j.source → (F x : N) = j x := fun x hx => hjU (iU x) hx
    refine ⟨ψ, P.map F.continuous, Q.map F.continuous, hψe, hψo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      rw [mem_preimage, (hψ v).2.2, hjU' _ (hψ v).2.1,
        show χ (sc v • v) ∈ U ↔ sc v • v ∈ χ ⁻¹' U from Iff.rfl, hχU]
      simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun hv => nonpos_of_mul_nonpos_right hv (hψ v).1,
        fun hv => mul_nonpos_of_nonneg_of_nonpos (hψ v).1.le hv⟩
    · ext v
      rw [mem_preimage, (hψ v).2.2, hjV' _ (hψ v).2.1,
        show χ (sc v • v) ∈ V ↔ sc v • v ∈ χ ⁻¹' V from Iff.rfl, hχV]
      simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun hv => nonneg_of_mul_nonneg_right hv (hψ v).1,
        fun hv => mul_nonneg (hψ v).1.le hv⟩
    · rw [(hψ 0).2.2, smul_zero, hχ0, hFj _ hj]
    · exact (mapOfEq_fromPath _ rfl fun _ => rfl).symm.trans (congrArg h hP)
    · exact (mapOfEq_fromPath _ rfl fun _ => rfl).symm.trans (congrArg h hQ)
    · exact F.injective.comp_injOn hPi
    · exact F.injective.comp_injOn hQi
    · simp only [Path.map_coe, range_comp, ← image_inter F.injective, hPQ, image_singleton]
    · have key : ∀ (γ : Path m.base m.base) (i : Fin 3) (sw : I → I) (pr : ℝ → Prop),
          Tendsto sw (𝓝[≠] (0 : I)) (𝓝 (sw 0)) → γ (sw 0) = m.base →
          (∀ᶠ t in 𝓝[≠] (0 : I), ∃ s, pr s ∧ (γ (sw t) : M) = χ (EuclideanSpace.single i s)) →
          ∀ᶠ t in 𝓝[≠] (0 : I), ∃ s, pr s ∧ |s| < δ ∧
            (γ (sw t) : M) = χ (EuclideanSpace.single i s) := by
        intro γ i sw pr hsw hsw0 hev'
        have hn : χ '' Metric.ball 0 δ ∈ 𝓝 ((γ (sw 0) : M)) := by
          rw [hsw0, ← hχ0]
          exact (hχe.isOpenMap _ Metric.isOpen_ball).mem_nhds
            ⟨0, Metric.mem_ball_self hδ, rfl⟩
        filter_upwards [hev', ((continuous_subtype_val.comp γ.continuous).continuousAt.tendsto.comp
          hsw).eventually hn] with t ⟨s, hs, hst⟩ ⟨v, hv, hvt⟩
        have : v = EuclideanSpace.single i s := hχe.injective (hvt.trans hst)
        exact ⟨s, hs, by simpa [this] using hv, hst⟩
      have t0 : Tendsto (fun t : I => t) (𝓝[≠] (0 : I)) (𝓝 0) := nhdsWithin_le_nhds
      have t1 : Tendsto unitInterval.symm (𝓝[≠] (0 : I)) (𝓝 (unitInterval.symm 0)) :=
        unitInterval.continuous_symm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [key P 0 id _ t0 P.source (hev.mono fun t ht => ht.1),
        key P 0 _ _ t1 (by simp) (hev.mono fun t ht => ht.2.1),
        key Q 1 id _ t0 Q.source (hev.mono fun t ht => ht.2.2.1),
        key Q 1 _ _ t1 (by simp) (hev.mono fun t ht => ht.2.2.2)] with t h₁ h₂ h₃ h₄
      have move : ∀ {i : Fin 3} {s : ℝ} {x : ↥(U ∩ V)}, |s| < δ →
          (x : M) = χ (EuclideanSpace.single i s) → ∃ r : ℝ, (0 < s → 0 < r) ∧ (s < 0 → r < 0) ∧
            (F x : N) = ψ (EuclideanSpace.single i r) := fun {i s x} hs hx => by
        obtain ⟨hv, r, h1, h2, h3⟩ := hax i s hs
        exact ⟨r, h1, h2, (hFj x (hx ▸ hv)).trans ((congrArg j hx).trans h3.symm)⟩
      obtain ⟨s₁, hs₁, hd₁, e₁⟩ := h₁
      obtain ⟨s₂, hs₂, hd₂, e₂⟩ := h₂
      obtain ⟨s₃, hs₃, hd₃, e₃⟩ := h₃
      obtain ⟨s₄, hs₄, hd₄, e₄⟩ := h₄
      obtain ⟨r₁, p₁, -, q₁⟩ := move hd₁ e₁
      obtain ⟨r₂, -, p₂, q₂⟩ := move hd₂ e₂
      obtain ⟨r₃, p₃, -, q₃⟩ := move hd₃ e₃
      obtain ⟨r₄, -, p₄, q₄⟩ := move hd₄ e₄
      exact ⟨⟨r₁, p₁ hs₁, q₁⟩, ⟨r₂, p₂ hs₂, q₂⟩, ⟨r₃, p₃ hs₃, q₃⟩, ⟨r₄, p₄ hs₄, q₄⟩⟩
  · refine (congrArg L.symm (map_eq_mapOfEq iU' _)).trans ?_
    show L.symm (FundamentalGroup.mapOfEq iU' rfl (![h (m.a p.1), h (m.b p.1)] p.2)) = _
    rw [← hgenh, hleft]
  · refine (congrArg ((MulAut.conj (c ^ (-k))).trans R).symm (map_eq_mapOfEq iV' _)).trans ?_
    show (MulAut.conj (c ^ (-k))).symm
      (R.symm (FundamentalGroup.mapOfEq iV' rfl (![h (m.a p.1), h (m.b p.1)] p.2))) = _
    rw [← hgenh, hright, MulAut.conj_symm_apply, twistRight]
    split_ifs with hp
    · obtain ⟨i, a⟩ := p
      obtain rfl : i = i₀ := Fin.ext hp
      simp [c, zpow_neg]
    · simp [zpow_neg, mul_assoc]

end Canon.CassonHeegaard

end
