/-
Lifts of short paths through a local diffeomorphism of a domain of a vector space.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Lifts of short paths

Let `f` be a local diffeomorphism of an open set `U` of a vector space into a manifold which
shrinks the norms of vectors at most by the factor `a`.  A path of length less than `L` from
`f x` lifts to `U` from `x` as soon as the closed ball of radius `a L` about `x` lies in `U`,
and a lift moves at most `a` times the length of the path.  Lifts are unique.

* `Riemannian.IsExpandingOn`: the hypothesis.
* `Riemannian.IsExpandingOn.eqOn_lift`: uniqueness.
* `Riemannian.IsExpandingOn.contMDiffWithinAt_lift`: lifts are as smooth as the maps.
* `Riemannian.IsExpandingOn.enorm_sub_le`: the length estimate.
* `Riemannian.IsExpandingOn.exists_lift`: existence.
* `Riemannian.IsExpandingOn.exists_preimage_map`: preimages of nearby points correspond.
-/

open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)]

/-- The map `f` is a local diffeomorphism of the open set `U` and shrinks vectors at most by the
factor `a`. -/
structure IsExpandingOn (f : E → M) (U : Set E) (a : ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f U
  /-- The differentials are bijective. -/
  bijective : ∀ z ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z)
  /-- The factor is positive. -/
  pos : 0 < a
  /-- The differentials shrink vectors at most by the factor `a`. -/
  enorm_le : ∀ z ∈ U, ∀ v : E,
    ‖v‖ₑ ≤ ENNReal.ofReal a * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z v‖ₑ

namespace IsExpandingOn

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {f : E → M} {U : Set E} {a : ℝ}
  (hf : IsExpandingOn f U a)
include hf

/-- The map is, near each point, an open partial homeomorphism with smooth inverse. -/
theorem exists_localInverse {z : E} (hz : z ∈ U) :
    ∃ Φ : OpenPartialHomeomorph E M, z ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn f Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ.symm Φ.target := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hf.isOpen.mem_nhds hz) fun w hw =>
      hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hw)) (hf.bijective z hz)
  refine ⟨Φ.toOpenPartialHomeomorph.restrOpen U hf.isOpen, ⟨hzΦ, hz⟩, fun w hw => hw.2,
    fun w hw => hΦ hw.1, ?_⟩
  exact Φ.contMDiffOn_invFun.mono fun w hw => hw.1

/-- **Lifts are unique.** Two continuous lifts on a preconnected set that agree at one point agree
everywhere. -/
theorem eqOn_lift {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {Γ Γ' : X → E} (hΓ : ContinuousOn Γ S) (hΓ' : ContinuousOn Γ' S) (hΓU : MapsTo Γ S U)
    (heq : EqOn (f ∘ Γ) (f ∘ Γ') S) {x₀ : X} (hx₀ : x₀ ∈ S) (h₀ : Γ x₀ = Γ' x₀) :
    EqOn Γ Γ' S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 : Continuous fun x : S => Γ x := continuousOn_iff_continuous_domRestrict.1 hΓ
  have h2 : Continuous fun x : S => Γ' x := continuousOn_iff_continuous_domRestrict.1 hΓ'
  have hclopen : IsClopen {x : S | Γ x = Γ' x} := by
    refine ⟨isClosed_eq h1 h2, isOpen_iff_mem_nhds.2 fun x (hx : Γ x = Γ' x) => ?_⟩
    obtain ⟨Φ, hxΦ, -, hΦ, -⟩ := hf.exists_localInverse (hΓU x.2)
    filter_upwards [h1.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ),
      h2.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds (hx ▸ hxΦ))] with y hy hy'
    refine Φ.injOn hy hy' ?_
    rw [← hΦ hy, ← hΦ hy']
    exact heq y.2
  have := hclopen.eq_univ ⟨⟨x₀, hx₀⟩, h₀⟩
  intro x hx
  exact (Set.ext_iff.1 this ⟨x, hx⟩).2 trivial

/-- A continuous lift is as smooth as the map it lifts. -/
theorem contMDiffWithinAt_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω}
    (hk : k ≤ (∞ : ℕ∞ω)) {s : Set F} {x : F} (hx : x ∈ s) {Γ : F → E} {γ : F → M}
    (hΓ : ContinuousWithinAt Γ s x) (hΓU : Γ x ∈ U)
    (hγ : ContMDiffWithinAt 𝓘(ℝ, F) 𝓘(ℝ, E) k γ s x) (heq : ∀ y ∈ s, f (Γ y) = γ y) :
    ContDiffWithinAt ℝ k Γ s x := by
  obtain ⟨Φ, hxΦ, -, hΦ, hΦs⟩ := hf.exists_localInverse hΓU
  have hmem : γ x ∈ Φ.target := by
    rw [← heq x hx, hΦ hxΦ]
    exact Φ.map_source hxΦ
  refine contMDiffWithinAt_iff_contDiffWithinAt.1
    ((((hΦs.of_le hk).contMDiffAt (Φ.open_target.mem_nhds hmem)).comp_contMDiffWithinAt x
      hγ).congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [hΓ.preimage_mem_nhdsWithin (Φ.open_source.mem_nhds hxΦ), self_mem_nhdsWithin]
      with y hy hys
    rw [Function.comp_apply, ← heq y hys, hΦ hy, Φ.left_inv hy]
  · rw [Function.comp_apply, ← heq x hx, hΦ hxΦ, Φ.left_inv hxΦ]

/-- **The length estimate.** A lift of a `C¹` path moves at most `a` times its length. -/
theorem enorm_sub_le {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → M} {Γ : ℝ → E}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 T)) (hΓ : ContinuousOn Γ (Icc 0 T))
    (hΓU : MapsTo Γ (Icc 0 T) U) (heq : ∀ t ∈ Icc 0 T, f (Γ t) = γ t) :
    ‖Γ T - Γ 0‖ₑ ≤ ENNReal.ofReal a * pathELength 𝓘(ℝ, E) γ 0 T := by
  rcases hT.eq_or_lt with rfl | hT0
  · simp
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hC : ContDiffOn ℝ 1 Γ (Icc 0 T) := fun t ht => hf.contMDiffWithinAt_lift
    (WithTop.coe_le_coe.2 le_top) ht (hΓ t ht) (hΓU ht) (hγ t ht) heq
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hC hT).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 T) t :=
    (uniqueDiffOn_Icc hT0 t ht).uniqueMDiffWithinAt
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ (Icc 0 T) t :=
    (contMDiffWithinAt_iff_contDiffWithinAt.2 (hC t ht)).mdifferentiableWithinAt one_ne_zero
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 T) t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (Γ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ (Icc 0 T) t) := by
    rw [← mfderiv_comp_mfderivWithin t
      ((hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds (hΓU ht))).mdifferentiableAt (by simp))
      hd hu]
    exact mfderivWithin_congr (fun w hw => (heq w hw).symm) (heq t ht).symm
  rw [h1]
  have hpt : ∀ p q : M, p = q → ∀ v : E,
      @enorm (TangentSpace 𝓘(ℝ, E) p) _ v = @enorm (TangentSpace 𝓘(ℝ, E) q) _ v := by
    rintro p _ rfl v
    rfl
  refine le_trans (le_of_eq ?_) ((hf.enorm_le _ (hΓU ht)
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) Γ (Icc 0 T) t (1 : ℝ))).trans_eq
      (congrArg _ (hpt _ _ (heq t ht) _)))
  rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
  rfl

variable [T2Space M]

/-- **Short paths lift.** A path of length less than `L` from `f x` lifts to a path from `x` in
the closed ball of radius `a L`, if this ball lies in the domain. -/
theorem exists_lift {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) {x : E}
    (hx : f x = γ 0) {L : ℝ} (hL : pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal L)
    (hsub : Metric.closedBall x (a * L) ⊆ U) :
    ∃ Γ : ℝ → E, ContinuousOn Γ (Icc 0 1) ∧ Γ 0 = x ∧
      MapsTo Γ (Icc 0 1) (Metric.closedBall x (a * L)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, f (Γ t) = γ t := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hL0 : 0 < L := by
    by_contra h
    simp [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hL
  have hr : 0 < a * L := mul_pos hf.pos hL0
  set K := Metric.closedBall x (a * L)
  set P : Set (ℝ × E) := (Icc 0 1 ×ˢ K) ∩ (fun q => (f q.2, γ q.1)) ⁻¹' diagonal M
  have hP : IsCompact P := by
    refine (isCompact_Icc.prod (isCompact_closedBall x _)).of_isClosed_subset ?_ inter_subset_left
    refine ((hf.contMDiffOn.continuousOn.mono hsub).comp continuousOn_snd fun q hq => hq.2).prodMk
      (hγ.continuousOn.comp continuousOn_fst fun q hq => hq.1)
      |>.preimage_isClosed_of_isClosed (isClosed_Icc.prod Metric.isClosed_closedBall)
        isClosed_diagonal
  -- a common length of the pieces
  obtain ⟨δ, hδ, hstep⟩ : ∃ δ > (0 : ℝ), ∀ q ∈ P, ∃ Φ : OpenPartialHomeomorph E M,
      q.2 ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn f Φ Φ.source ∧
        ∀ s ∈ Icc q.1 (q.1 + δ) ∩ Icc 0 1, γ s ∈ Φ.target := by
    refine hP.induction_on (p := fun S => ∃ δ > (0 : ℝ), ∀ q ∈ S, ∃ Φ : OpenPartialHomeomorph E M,
      q.2 ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn f Φ Φ.source ∧
        ∀ s ∈ Icc q.1 (q.1 + δ) ∩ Icc 0 1, γ s ∈ Φ.target) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun q hq => hq.elim⟩
    · rintro S S' hSS ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, fun q hq => h q (hSS hq)⟩
    · rintro S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', fun q hq => ?_⟩
      rcases hq with hq | hq
      · obtain ⟨Φ, h1, h2, h3, h4⟩ := h q hq
        exact ⟨Φ, h1, h2, h3, fun s hs => h4 s
          ⟨⟨hs.1.1, hs.1.2.trans (by gcongr; exact min_le_left _ _)⟩, hs.2⟩⟩
      · obtain ⟨Φ, h1, h2, h3, h4⟩ := h' q hq
        exact ⟨Φ, h1, h2, h3, fun s hs => h4 s
          ⟨⟨hs.1.1, hs.1.2.trans (by gcongr; exact min_le_right _ _)⟩, hs.2⟩⟩
    rintro ⟨t, z⟩ ⟨⟨ht, hz⟩, htz : f z = γ t⟩
    obtain ⟨Φ, hzΦ, hΦU, hΦ, -⟩ := hf.exists_localInverse (hsub hz)
    have hnh : γ ⁻¹' Φ.target ∈ 𝓝[Icc 0 1] t := (hγ.continuousOn t ht).preimage_mem_nhdsWithin
      (Φ.open_target.mem_nhds (by rw [← htz, hΦ hzΦ]; exact Φ.map_source hzΦ))
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hnh
    refine ⟨Metric.ball t (ε / 2) ×ˢ Φ.source, mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Metric.ball_mem_nhds t (half_pos hε)) (Φ.open_source.mem_nhds hzΦ)),
      ε / 2 / 2, by positivity, fun q hq => ⟨Φ, hq.2, hΦU, hΦ, fun s hs => hεsub ⟨?_, hs.2⟩⟩⟩
    have h1 := abs_lt.1 (Metric.mem_ball.1 hq.1)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1.1, hs.1.2]
  -- lifts of longer and longer pieces
  have hind : ∀ k : ℕ, ∃ Γ : ℝ → E, ContinuousOn Γ (Icc 0 (min (k * δ) 1)) ∧ Γ 0 = x ∧
      MapsTo Γ (Icc 0 (min (k * δ) 1)) K ∧ ∀ t ∈ Icc (0 : ℝ) (min (k * δ) 1), f (Γ t) = γ t := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => x, continuousOn_const, rfl, fun _ _ => Metric.mem_closedBall_self hr.le,
        fun t ht => ?_⟩
      obtain rfl : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      exact hx
    | succ k ih =>
      obtain ⟨Γ, hΓc, hΓ0, hΓK, hΓ⟩ := ih
      set s := min ((k : ℝ) * δ) 1
      set s' := min (((k + 1 : ℕ) : ℝ) * δ) 1
      have hs0 : 0 ≤ s := le_min (by positivity) zero_le_one
      have hss : s ≤ s' := min_le_min (by push_cast; linarith) le_rfl
      have hs'δ : s' ≤ s + δ := by
        rw [← min_add_add_right]
        exact min_le_min (le_of_eq (by push_cast; ring)) (by linarith)
      obtain ⟨Φ, hsΦ, hΦU, hΦ, hΦt⟩ := hstep (s, Γ s)
        ⟨⟨⟨hs0, min_le_right _ _⟩, hΓK ⟨hs0, le_rfl⟩⟩, hΓ s ⟨hs0, le_rfl⟩⟩
      have hsub' : Icc s s' ⊆ Icc 0 1 := fun u hu =>
        ⟨hs0.trans hu.1, hu.2.trans (min_le_right _ _)⟩
      have htar : ∀ u ∈ Icc s s', γ u ∈ Φ.target := fun u hu =>
        hΦt u ⟨⟨hu.1, hu.2.trans hs'δ⟩, hsub' hu⟩
      set Γ' : ℝ → E := fun u => if u ≤ s then Γ u else Φ.symm (γ u) with hΓ'def
      have hr2 : ∀ u ∈ Icc s s', Γ' u = Φ.symm (γ u) := fun u hu => by
        rcases hu.1.eq_or_lt with rfl | hlt
        · simp only [hΓ'def, if_pos le_rfl]
          rw [← hΓ s ⟨hs0, le_rfl⟩, hΦ hsΦ, Φ.left_inv hsΦ]
        · simp [hΓ'def, not_le.2 hlt]
      have hcont : ContinuousOn Γ' (Icc 0 s') := by
        rw [← Icc_union_Icc_eq_Icc hs0 hss]
        refine ContinuousOn.union_of_isClosed (hΓc.congr fun u hu => if_pos hu.2) ?_ isClosed_Icc
          isClosed_Icc
        exact (Φ.continuousOn_symm.comp (hγ.continuousOn.mono hsub') htar).congr hr2
      have hU : MapsTo Γ' (Icc 0 s') U := fun u hu => by
        rcases le_or_gt u s with hus | hus
        · simp only [hΓ'def, if_pos hus]
          exact hsub (hΓK ⟨hu.1, hus⟩)
        · rw [hr2 u ⟨hus.le, hu.2⟩]
          exact hΦU (Φ.map_target (htar u ⟨hus.le, hu.2⟩))
      have hlift : ∀ u ∈ Icc 0 s', f (Γ' u) = γ u := fun u hu => by
        rcases le_or_gt u s with hus | hus
        · simp only [hΓ'def, if_pos hus]
          exact hΓ u ⟨hu.1, hus⟩
        · rw [hr2 u ⟨hus.le, hu.2⟩, hΦ (Φ.map_target (htar u ⟨hus.le, hu.2⟩)),
            Φ.right_inv (htar u ⟨hus.le, hu.2⟩)]
      have h0 : Γ' 0 = x := by simp [hΓ'def, hs0, hΓ0]
      refine ⟨Γ', hcont, h0, fun u hu => ?_, hlift⟩
      have hIsub : Icc 0 u ⊆ Icc 0 s' := Icc_subset_Icc le_rfl hu.2
      have hle := (hf.enorm_sub_le hu.1
        (hγ.mono (Icc_subset_Icc le_rfl (hu.2.trans (min_le_right _ _)))) (hcont.mono hIsub)
        (hU.mono hIsub Subset.rfl) fun v hv => hlift v (hIsub hv)).trans
          (mul_le_mul_right ((pathELength_mono le_rfl (hu.2.trans (min_le_right _ _))).trans
            hL.le) _)
      rw [h0, ← ENNReal.ofReal_mul hf.pos.le, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff hr.le] at hle
      exact mem_closedBall_iff_norm.2 hle
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  obtain ⟨Γ, hΓc, hΓ0, hΓK, hΓ⟩ := hind k
  rw [div_lt_iff₀ hδ] at hk
  rw [min_eq_right hk.le] at hΓc hΓK hΓ
  exact ⟨Γ, hΓc, hΓ0, hΓK, hΓ⟩

/-- **Preimages of a nearby point.** If a path of length less than `L` leads from `p` to `q`, the
preimages of `p` with the closed balls of radius `a L` in the domain go injectively to preimages
of `q` at most `a L` away. -/
theorem exists_preimage_map {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) {L : ℝ}
    (hL : pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal L) {S : Set E}
    (hS : ∀ z ∈ S, f z = γ 0 ∧ Metric.closedBall z (a * L) ⊆ U) :
    ∃ T : E → E, InjOn T S ∧ ∀ z ∈ S, f (T z) = γ 1 ∧ ‖T z - z‖ ≤ a * L := by
  classical
  choose Γ hΓc hΓ0 hΓK hΓ using fun z : S =>
    hf.exists_lift hγ (hS z z.2).1 hL (hS z z.2).2
  refine ⟨fun z => if hz : z ∈ S then Γ ⟨z, hz⟩ 1 else z, fun z hz z' hz' he => ?_, fun z hz => ?_⟩
  · simp only [hz, hz', dite_true] at he
    have heq := hf.eqOn_lift isPreconnected_Icc (hΓc ⟨z, hz⟩) (hΓc ⟨z', hz'⟩)
      (fun t ht => (hS z hz).2 (hΓK ⟨z, hz⟩ ht))
      (fun t ht => (hΓ ⟨z, hz⟩ t ht).trans (hΓ ⟨z', hz'⟩ t ht).symm)
      (right_mem_Icc.2 zero_le_one) he (left_mem_Icc.2 zero_le_one)
    rwa [hΓ0, hΓ0] at heq
  · simp only [hz, dite_true]
    exact ⟨hΓ ⟨z, hz⟩ 1 (right_mem_Icc.2 zero_le_one),
      mem_closedBall_iff_norm.1 (hΓK ⟨z, hz⟩ (right_mem_Icc.2 zero_le_one))⟩

end IsExpandingOn

end Riemannian
