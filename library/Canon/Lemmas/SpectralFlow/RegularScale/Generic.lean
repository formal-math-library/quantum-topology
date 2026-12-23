/-
Generic constants make all solutions of a semilinear equation in a sequence of compact pieces
regular.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.FiniteParameters
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality.Basic
import Canon.Lemmas.SpectralFlow.RegularScale.Separable

/-!
# Generic semilinear equations

Let the constant of a semilinear equation vary linearly with a parameter in a topological vector
space which is a Baire space.  If the solutions in each piece over a convergent sequence of
parameters subconverge and the perturbations reach every obstruction at every solution, the
parameters at which all solutions in all pieces are regular are dense.

## Main results

* `SpectralFlow.SemilinearEquation.isOpen_setOf_regular`: openness for one piece.
* `SpectralFlow.SemilinearEquation.dense_setOf_regular`: density for one piece.
* `SpectralFlow.SemilinearEquation.dense_setOf_forall_regular`: density for all pieces.
* `SpectralFlow.SemilinearEquation.dense_setOf_forall_regular_of_ne_zero`: density for all
  solutions off the kernel of a bounded map.
-/

open Module Filter Topology UniformSpace Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SpectralFlow.SemilinearEquation

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} (D : SemilinearEquation hT)
  {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Continuity of the constant in order three, compactness of the solutions in the piece `K` over
convergent parameters: what makes regularity in the piece an open condition. -/
structure IsProperPiece (q : G →ₗ[ℝ] S) (K : Set S) : Prop where
  /-- The constant is continuous in order three. -/
  continuous_translation : Continuous fun η => D.translation 3 (q η)
  /-- The piece lies in the unknowns. -/
  apply_P : ∀ p ∈ K, D.P p = p
  /-- Solutions in the piece over convergent parameters subconverge in order four. -/
  exists_subseq : ∀ (η : ℕ → G) (η₀ : G) (p : ℕ → S), Tendsto η atTop (𝓝 η₀) →
    (∀ n, p n ∈ K ∧ T (p n) + D.B (p n) (p n) + (D.translate (q (η n))).src = 0) →
      ∃ (φ : ℕ → ℕ) (p₀ : S), StrictMono φ ∧ p₀ ∈ K ∧
        Tendsto (fun n => hT.embed 4 (p (φ n))) atTop (𝓝 (hT.embed 4 p₀))

/-- The parameters at which all solutions in `K` are regular. -/
def regularParameters (q : G →ₗ[ℝ] S) (K : Set S) : Set G :=
  {η | ∀ p ∈ K, T p + D.B p p + (D.translate (q η)).src = 0 → D.IsRegularAt p}

variable {D} {q : G →ₗ[ℝ] S} {K : Set S} (hK : D.IsProperPiece q K)

include hK in
/-- A limit of solutions over convergent parameters solves the equation of the limit. -/
theorem IsProperPiece.apply_eq_zero_of_tendsto {η : ℕ → G} {η₀ : G} (hη : Tendsto η atTop (𝓝 η₀))
    {p : ℕ → S} (hp : ∀ n, p n ∈ K ∧ T (p n) + D.B (p n) (p n) + (D.translate (q (η n))).src = 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {p₀ : S} (hp₀ : p₀ ∈ K)
    (h : Tendsto (fun n => hT.embed 4 (p (φ n))) atTop (𝓝 (hT.embed 4 p₀))) :
    T p₀ + D.B p₀ p₀ + (D.translate (q η₀)).src = 0 := by
  set x : ℕ → D.dom 3 := fun n =>
    ⟨hT.embed 4 (p (φ n)), SolvableOperator.embed_mem_part _ (hK.apply_P _ (hp _).1)⟩
  set x₀ : D.dom 3 := ⟨hT.embed 4 p₀, SolvableOperator.embed_mem_part _ (hK.apply_P _ hp₀)⟩
  have hval : ∀ (ζ : G) (r : S) (hr : D.P r = r),
      ((D.eqMap le_rfl ⟨hT.embed 4 r, SolvableOperator.embed_mem_part _ hr⟩ +
        D.translation 3 (q ζ) : D.cod 3) : Completion S) =
          hT.embed 3 (T r + D.B r r + (D.translate (q ζ)).src) := fun ζ r hr => by
    rw [← D.eqMap_translate]
    exact (D.translate (q ζ)).coe_eqMap_embed le_rfl r hr
  have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.2 h
  have hlim : Tendsto (fun n => D.eqMap le_rfl (x n) + D.translation 3 (q (η (φ n)))) atTop
      (𝓝 (D.eqMap le_rfl x₀ + D.translation 3 (q η₀))) :=
    (((D.contDiff_eqMap le_rfl).continuous.tendsto _).comp hx).add
      ((hK.continuous_translation.tendsto _).comp (hη.comp hφ.tendsto_atTop))
  have h0 : ∀ n, D.eqMap le_rfl (x n) + D.translation 3 (q (η (φ n))) = 0 := fun n =>
    Subtype.ext <| (hval _ _ (hK.apply_P _ (hp _).1)).trans (by rw [(hp _).2, map_zero]; rfl)
  simp only [h0] at hlim
  apply hT.embed_injective 3
  rw [map_zero, ← hval _ _ (hK.apply_P _ hp₀), tendsto_nhds_unique hlim tendsto_const_nhds]
  rfl

variable [FirstCountableTopology G]

include hK in
/-- **Regularity in a piece is open.** -/
theorem isOpen_setOf_regular : IsOpen (D.regularParameters q K) := by
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun η η₀ hη hlim hmem => ?_
  simp only [regularParameters, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hη
  choose p hpK hp0 hpreg using hη
  obtain ⟨φ, p₀, hφ, hp₀, hconv⟩ :=
    hK.exists_subseq η η₀ p hlim fun n => ⟨hpK n, hp0 n⟩
  have hreg : D.IsRegularAt p₀ :=
    hmem p₀ hp₀ (hK.apply_eq_zero_of_tendsto hlim (fun n => ⟨hpK n, hp0 n⟩) hφ hp₀ hconv)
  have : CompleteSpace (D.dom 3) := (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod 3) := (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  set x₀ : D.dom 3 := ⟨hT.embed 4 p₀, SolvableOperator.embed_mem_part _ (hK.apply_P _ hp₀)⟩
  have hsurj : Function.Surjective (D.eqDeriv le_rfl x₀) :=
    (D.surjective_iff_isRegularAt le_rfl (hK.apply_P _ hp₀) rfl).2 hreg
  have hd : Continuous (D.eqDeriv le_rfl) :=
    continuous_const.add ((D.quad le_rfl).continuous.add (D.quad le_rfl).flip.continuous)
  have hx : Tendsto (fun n => (⟨hT.embed 4 (p (φ n)),
      SolvableOperator.embed_mem_part _ (hK.apply_P _ (hpK _))⟩ : D.dom 3)) atTop (𝓝 x₀) :=
    tendsto_subtype_rng.2 hconv
  obtain ⟨n, hn⟩ := (hx.eventually ((hd.tendsto x₀).eventually
    (FloerAnalysis.eventually_surjective_of_closedComplemented hsurj
      (D.isFredholm_eqDeriv le_rfl x₀).closedComplemented_ker))).exists
  exact hpreg (φ n) ((D.surjective_iff_isRegularAt le_rfl (hK.apply_P _ (hpK _)) rfl).1 hn)

variable [ContinuousAdd G] [ContinuousSMul ℝ G]

omit [FirstCountableTopology G] in
include hK in
/-- **Regularity in a piece is dense** when at every solution in it the perturbed linearisation
is onto. -/
theorem dense_setOf_regular
    (honto : ∀ (η : G), ∀ p ∈ K, T p + D.B p p + (D.translate (q η)).src = 0 →
      ∀ z, D.Q z = z → ∃ v η', D.P v = v ∧ D.linearised p v + D.Q (q η') = z) :
    Dense (D.regularParameters q K) := by
  intro η₀
  have : CompleteSpace (D.dom 3) := (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
  have : CompleteSpace (D.cod 3) := (SolvableOperator.isClosed_part _ D.apply_Q).completeSpace_coe
  have := hT.separableSpace_completion
  have : TopologicalSpace.SeparableSpace (D.dom 3) :=
    (TopologicalSpace.IsSeparable.of_separableSpace _).separableSpace
  set E := D.translate (q η₀)
  set F : D.dom 3 → D.cod 3 := fun x => E.eqMap le_rfl x
  set K' : Set (D.dom 3) := {x | ∃ p ∈ K, hT.embed 4 p = (x : Completion S)}
  have hF : ContDiffOn ℝ ∞ F univ := (E.contDiff_eqMap le_rfl).contDiffOn
  have hFd : ∀ x, fderiv ℝ F x = D.eqDeriv le_rfl x := fun x =>
    (E.hasFDerivAt_eqMap le_rfl x).fderiv
  set b : G →ₗ[ℝ] D.cod 3 := (D.translation 3).comp q
  have hval : ∀ (η : G) (x : D.dom 3), F x + b η = (D.translate (q (η₀ + η))).eqMap le_rfl x := by
    intro η x
    simp only [F, E, b, eqMap_translate, LinearMap.comp_apply, map_add, add_assoc]
  have hzero : ∀ (η : G) (x : D.dom 3) (p : S), D.P p = p → hT.embed 4 p = (x : Completion S) →
      (F x + b η = 0 ↔ T p + D.B p p + (D.translate (q (η₀ + η))).src = 0) := by
    intro η x p hp hx
    obtain rfl : (⟨hT.embed 4 p, SolvableOperator.embed_mem_part _ hp⟩ : D.dom 3) = x :=
      Subtype.ext hx
    have hc : ((F ⟨hT.embed 4 p, SolvableOperator.embed_mem_part _ hp⟩ + b η : D.cod 3) :
        Completion S) = hT.embed 3 (T p + D.B p p + (D.translate (q (η₀ + η))).src) :=
      (congrArg Subtype.val (hval η _)).trans
        ((D.translate (q (η₀ + η))).coe_eqMap_embed le_rfl p hp)
    refine Subtype.ext_iff.trans ?_
    rw [hc]
    exact map_eq_zero_iff _ (hT.embed_injective 3)
  obtain ⟨s, hs⟩ := ParametrisedTransversality.exists_small_regular_combination isOpen_univ hF
    (fun x _ => by rw [hFd]; exact D.isFredholm_eqDeriv le_rfl x) b (subset_univ K')
    (fun s x t t₀ hx ht => by
      choose p hpK hpx using fun n => (hx n).1
      have hη : Tendsto (fun n => η₀ + ∑ i, t n i • (i : G)) atTop
          (𝓝 (η₀ + ∑ i, t₀ i • (i : G))) :=
        ((continuous_const.add (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).smul continuous_const)).tendsto t₀).comp ht
      obtain ⟨φ, p₀, hφ, hp₀, hconv⟩ := hK.exists_subseq _ _ p hη fun n =>
        ⟨hpK n, (hzero _ _ _ (hK.apply_P _ (hpK n)) (hpx n)).1 (hx n).2⟩
      refine ⟨φ, ⟨hT.embed 4 p₀, SolvableOperator.embed_mem_part _ (hK.apply_P _ hp₀)⟩, hφ,
        tendsto_subtype_rng.2 ?_, p₀, hp₀, rfl⟩
      simpa only [Function.comp_def, ← hpx] using hconv)
    (fun x ⟨p, hp, hpx⟩ hx f hf hfb => by
      have h0 := (hzero 0 x p (hK.apply_P p hp) hpx).1 (by simp [hx])
      rw [add_zero] at h0
      refine D.eq_zero_of_forall_apply_eq_zero le_rfl (hK.apply_P p hp) hpx (LinearMap.range q)
        (fun z hz => ?_) (fun v => by simpa [hFd] using hf v) fun s ⟨η', hη'⟩ => hη' ▸ hfb η'
      obtain ⟨v, η', hv, hz'⟩ := honto η₀ p hp h0 z hz
      exact ⟨v, q η', hv, ⟨η', rfl⟩, hz'⟩)
  rw [mem_closure_iff_nhds]
  intro O hO
  have hc : Continuous fun t : s → ℝ => η₀ + ∑ i, t i • (i : G) :=
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (t := O) (x := (0 : s → ℝ)) (by simpa using hO))
  obtain ⟨t, ht, hreg⟩ := hs ε hε
  refine ⟨_, hball (mem_ball_zero_iff.2 ht), fun p hp h0 => ?_⟩
  set x : D.dom 3 := ⟨hT.embed 4 p, SolvableOperator.embed_mem_part _ (hK.apply_P p hp)⟩
  refine (D.surjective_iff_isRegularAt le_rfl (hK.apply_P p hp) (x := x) rfl).1 ?_
  rw [← hFd]
  exact hreg x ⟨p, hp, rfl⟩ ((hzero _ x p (hK.apply_P p hp) rfl).2 h0)

omit hK in
/-- **Generic parameters.**  For a sequence of proper pieces with the perturbed linearisation
onto at every solution in them, the parameters at which all solutions in all pieces are regular
are dense. -/
theorem dense_setOf_forall_regular [BaireSpace G] {K : ℕ → Set S}
    (hK : ∀ n, D.IsProperPiece q (K n))
    (honto : ∀ n, ∀ (η : G), ∀ p ∈ K n, T p + D.B p p + (D.translate (q η)).src = 0 →
      ∀ z, D.Q z = z → ∃ v η', D.P v = v ∧ D.linearised p v + D.Q (q η') = z) :
    Dense {η : G | ∀ n, ∀ p ∈ K n,
      T p + D.B p p + (D.translate (q η)).src = 0 → D.IsRegularAt p} := by
  have h := dense_iInter_of_isOpen (f := fun n => D.regularParameters q (K n))
    (fun n => isOpen_setOf_regular (hK n)) fun n => dense_setOf_regular (hK n) (honto n)
  simpa only [regularParameters, Set.iInter_ofPred] using h

omit hK in
/-- A limit of unknowns in order four is an unknown and a limit in square mean. -/
theorem apply_P_and_tendsto_norm {p : ℕ → S} (hp : ∀ n, D.P (p n) = p n) {p₀ : S}
    (h : Tendsto (fun n => hT.embed 4 (p n)) atTop (𝓝 (hT.embed 4 p₀))) :
    D.P p₀ = p₀ ∧ Tendsto (fun n => ‖p n - p₀‖) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have hmem : hT.embed 4 p₀ ∈ SolvableOperator.part (D.isScaleBounded_P 4) :=
      (SolvableOperator.isClosed_part _ D.apply_P).mem_of_tendsto h
        (Eventually.of_forall fun n => SolvableOperator.embed_mem_part _ (hp n))
    rw [SolvableOperator.mem_part_iff _ D.apply_P, SolvableOperator.scaleMap_embed] at hmem
    exact hT.embed_injective 4 hmem
  · have e : ∀ u, (hT.inclusion ^ 4) (hT.embed 4 u) = hT.embed 0 u := hT.inclusion_pow_embed 0 4
    refine (tendsto_iff_norm_sub_tendsto_zero.1
      (((hT.inclusion ^ 4).continuous.tendsto _).comp h)).congr fun n => ?_
    rw [Function.comp_apply, e, e, ← map_sub, hT.norm_embed]
    rfl

omit hK in
/-- **Generic parameters off a kernel.**  Let `R` be a bounded linear map, let solutions bounded in
square mean over convergent parameters subconverge in order four and let the perturbed
linearisation be onto at every solution not killed by `R`.  Then the parameters at which all of
these solutions are regular are dense. -/
theorem dense_setOf_forall_regular_of_ne_zero [BaireSpace G] (R : S →ₗ[ℝ] S) (C : ℝ)
    (hR : ∀ u, ‖R u‖ ≤ C * ‖u‖) (hcont : Continuous fun η => D.translation 3 (q η))
    (hcompact : ∀ (B : ℝ) (η : ℕ → G) (η₀ : G) (p : ℕ → S), Tendsto η atTop (𝓝 η₀) →
      (∀ n, D.P (p n) = p n ∧ ‖p n‖ ≤ B ∧
        T (p n) + D.B (p n) (p n) + (D.translate (q (η n))).src = 0) →
      ∃ (φ : ℕ → ℕ) (p₀ : S), StrictMono φ ∧
        Tendsto (fun n => hT.embed 4 (p (φ n))) atTop (𝓝 (hT.embed 4 p₀)))
    (honto : ∀ η p, D.P p = p → R p ≠ 0 → T p + D.B p p + (D.translate (q η)).src = 0 →
      ∀ z, D.Q z = z → ∃ v η', D.P v = v ∧ D.linearised p v + D.Q (q η') = z) :
    Dense {η : G | ∀ p, D.P p = p → R p ≠ 0 →
      T p + D.B p p + (D.translate (q η)).src = 0 → D.IsRegularAt p} := by
  set K : ℕ → Set S := fun N => {p | D.P p = p ∧ ((N : ℝ) + 1)⁻¹ ≤ ‖R p‖ ∧ ‖p‖ ≤ N + 1}
  have hproper : ∀ N, D.IsProperPiece q (K N) := fun N =>
    { continuous_translation := hcont
      apply_P := fun p hp => hp.1
      exists_subseq := fun η η₀ p hη hp => by
        obtain ⟨φ, p₀, hφ, h4⟩ := hcompact ((N : ℝ) + 1) η η₀ p hη fun n =>
          ⟨(hp n).1.1, (hp n).1.2.2, (hp n).2⟩
        obtain ⟨hP, h0⟩ := apply_P_and_tendsto_norm (D := D) (fun n => (hp (φ n)).1.1) h4
        refine ⟨φ, p₀, hφ, ⟨hP, ?_, ?_⟩, h4⟩
        · refine ge_of_tendsto' (by simpa using (h0.const_mul C).const_add ‖R p₀‖) fun n =>
            (hp (φ n)).1.2.1.trans ?_
          calc ‖R (p (φ n))‖ = ‖R p₀ + R (p (φ n) - p₀)‖ := by
                rw [map_sub, add_sub_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hR _))
        · refine ge_of_tendsto' (by simpa using h0.add_const ((N : ℝ) + 1)) fun n => ?_
          have h := norm_sub_norm_le p₀ (p (φ n))
          rw [norm_sub_rev] at h
          linarith [(hp (φ n)).1.2.2] }
  refine (dense_setOf_forall_regular hproper fun N η p hp => honto η p hp.1 fun h => ?_).mono
    fun η hη p hp hne h0 => ?_
  · have h1 := hp.2.1
    rw [h, norm_zero] at h1
    exact absurd h1 (not_le.2 (inv_pos.2 (by positivity)))
  · obtain ⟨N, hN⟩ := exists_nat_ge (max ‖R p‖⁻¹ ‖p‖)
    exact hη N p ⟨hp, inv_le_of_inv_le₀ (norm_pos_iff.2 hne)
      (((le_max_left _ _).trans hN).trans (by linarith)),
      ((le_max_right _ _).trans hN).trans (by linarith)⟩ h0

end SpectralFlow.SemilinearEquation
