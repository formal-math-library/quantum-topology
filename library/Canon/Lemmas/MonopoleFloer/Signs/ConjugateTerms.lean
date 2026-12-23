/-
Terms of linearised monopole equations which are not complex linear.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
import Canon.Lemmas.MonopoleFloer.Levels.CutTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyExchange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns

/-!
# Terms which are not complex linear

Two three-manifolds contain the same cores, and a complex structure on the fields over both of them
exchanges the cores.  Off the cores it is given by fields of linear maps.  There, the difference
between a term of order zero and its conjugate is bounded, and the bound is the same for all metrics
in a compact set.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_sub_conjugateTerm_le`
-/

open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed (carryDefect coeFn_fieldOp)
open Function Manifold MeasureTheory Set UniformSpace WithLp
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

section Copies

variable {H S H' S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {R : PathOperator H} {G : PathOperator S} {R' : PathOperator H'}
  {G' : PathOperator S'}

omit [CompleteSpace H] [CompleteSpace S] in
private theorem hasCommutator_fstL : HasCommutator (greenSum R G) R (fstL 2 ℝ H S) 0 := fun f => by
  have h1 : (0 : WithLp 2 (H × S) →L[ℝ] H).compLpL 2 volume (greenSum R G f) = 0 := by
    simpa using add_compLpL_apply (0 : WithLp 2 (H × S) →L[ℝ] H) 0 (greenSum R G f)
  rw [h1, map_zero]
  exact sub_eq_zero.2 (congrArg Prod.fst (lpProd_greenSum (R := R) (R' := G) f))

omit [CompleteSpace H] [CompleteSpace S] in
private theorem hasCommutator_sndL : HasCommutator (greenSum R G) G (sndL 2 ℝ H S) 0 := fun f => by
  have h1 : (0 : WithLp 2 (H × S) →L[ℝ] S).compLpL 2 volume (greenSum R G f) = 0 := by
    simpa using add_compLpL_apply (0 : WithLp 2 (H × S) →L[ℝ] S) 0 (greenSum R G f)
  rw [h1, map_zero]
  exact sub_eq_zero.2 (congrArg Prod.snd (lpProd_greenSum (R := R) (R' := G) f))

/-- The parts which do not belong to the strips. -/
private theorem copiesExchange_apply (w : H →L[ℝ] H) (w' : H' →L[ℝ] H') (a : H →L[ℝ] H')
    (K : S →L[ℝ] S) (K' : S' →L[ℝ] S') (A : S →L[ℝ] S') (v : Copies H S H' S') :
    (copiesExchange w w' a K K' A v).fst.snd = K v.fst.snd + (-adjoint A) v.snd.snd ∧
      (copiesExchange w w' a K K' A v).snd.snd = K' v.snd.snd + A v.fst.snd := by
  rw [copiesExchange, exchange, adjoint_blockTerm, map_zero, map_zero]
  refine ⟨?_, ?_⟩
  · change (0 : H →L[ℝ] S) v.fst.fst + K v.fst.snd + -((0 : H' →L[ℝ] S) v.snd.fst +
      adjoint A v.snd.snd) = K v.fst.snd + -adjoint A v.snd.snd
    simp
  · change (0 : H →L[ℝ] S') v.fst.fst + A v.fst.snd + ((0 : H' →L[ℝ] S') v.snd.fst +
      K' v.snd.snd) = K' v.snd.snd + A v.fst.snd
    simp [add_comm]

variable {w b : H →L[ℝ] H} {w' b' : H' →L[ℝ] H'} {a : H →L[ℝ] H'} {K K₀ : S →L[ℝ] S}
  {K' K₀' : S' →L[ℝ] S'} {A A₀ : S →L[ℝ] S'} {A₁ : S' →L[ℝ] S}
  {C : Copies H S H' S' →L[ℝ] Copies H S H' S'}

/-- The commutators of the parts which do not belong to the strips. -/
private theorem apply_of_hasCommutator_exchange
    (h : HasCommutator (copiesGreen R G R' G') (copiesGreen R G R' G')
      (copiesExchange w w' a K K' A) C)
    (hK : HasCommutator G G K K₀) (hK' : HasCommutator G' G' K' K₀') (hA : HasCommutator G G' A A₀)
    (hA₁ : HasCommutator G' G (-adjoint A) A₁) (hR : DenseRange (copiesGreen R G R' G'))
    (hG : Injective G) (hG' : Injective G') (v : Copies H S H' S') :
    (C v).fst.snd = K₀ v.fst.snd + A₁ v.snd.snd ∧ (C v).snd.snd = K₀' v.snd.snd + A₀ v.fst.snd := by
  have h1 : HasCommutator (copiesGreen R G R' G') G (sndL 2 ℝ H S ∘L fstL 2 ℝ _ _) 0 := by
    simpa using hasCommutator_sndL.comp (hasCommutator_fstL (R := greenSum R G)
      (G := greenSum R' G'))
  have h2 : HasCommutator (copiesGreen R G R' G') G' (sndL 2 ℝ H' S' ∘L sndL 2 ℝ _ _) 0 := by
    simpa using hasCommutator_sndL.comp (hasCommutator_sndL (R := greenSum R G)
      (G := greenSum R' G'))
  have h3 : (sndL 2 ℝ H S ∘L fstL 2 ℝ _ _) ∘L copiesExchange w w' a K K' A =
        K ∘L sndL 2 ℝ H S ∘L fstL 2 ℝ _ _ + (-adjoint A) ∘L sndL 2 ℝ H' S' ∘L sndL 2 ℝ _ _ :=
    ContinuousLinearMap.ext fun v => (copiesExchange_apply w w' a K K' A v).1
  have h4 : (sndL 2 ℝ H' S' ∘L sndL 2 ℝ _ _) ∘L copiesExchange w w' a K K' A =
        K' ∘L sndL 2 ℝ H' S' ∘L sndL 2 ℝ _ _ + A ∘L sndL 2 ℝ H S ∘L fstL 2 ℝ _ _ :=
    ContinuousLinearMap.ext fun v => (copiesExchange_apply w w' a K K' A v).2
  have h5 := DFunLike.congr_fun ((h3 ▸ h1.comp h).eq hR hG ((hK.comp h1).add (hA₁.comp h2))) v
  have h6 := DFunLike.congr_fun ((h4 ▸ h2.comp h).eq hR hG' ((hK'.comp h2).add (hA.comp h1))) v
  exact ⟨by simpa using h5, by simpa using h6⟩

/-- Functions on the parts which do not belong to the strips, and the term which is not complex
linear. -/
private theorem norm_sub_conjugateTerm_le_of_parts {γ θ : S →L[ℝ] S} {γ' θ' : S' →L[ℝ] S'} {c : ℝ}
    (hc : 0 ≤ c) (hC : ∀ v, (C v).fst.snd = K₀ v.fst.snd + A₁ v.snd.snd ∧
      (C v).snd.snd = K₀' v.snd.snd + A₀ v.fst.snd)
    (hθ : ∀ x x' y z, ‖θ (γ x + (K (γ (K x + (-adjoint A) x')) + (-adjoint A) y) +
      (K (K₀ x + A₁ x') + (-adjoint A) z))‖ ≤ c * ‖θ x‖)
    (hθ' : ∀ x x' y z, ‖θ' (γ' x + (K' (γ' (K' x + A x')) + A y) +
      (K' (K₀' x + A₀ x') + A z))‖ ≤ c * ‖θ' x‖) (v : Copies H S H' S') :
    ‖termSum (termSum 0 θ) (termSum 0 θ') ((termSum (termSum b γ) (termSum b' γ') -
      conjugateTerm (copiesExchange w w' a K K' A) C (termSum (termSum b γ) (termSum b' γ'))) v)‖ ≤
        c * ‖termSum (termSum 0 θ) (termSum 0 θ') v‖ := by
  set J := copiesExchange w w' a K K' A
  set β := termSum (termSum b γ) (termSum b' γ')
  set M := termSum (termSum (0 : H →L[ℝ] H) θ) (termSum (0 : H' →L[ℝ] H') θ')
  have h1 : (β - conjugateTerm J C β) v = β v + J (β (J v)) + J (C v) := by
    simp only [conjugateTerm, sub_apply, neg_apply, add_apply, ContinuousLinearMap.comp_apply]
    abel
  have h2 := copiesExchange_apply w w' a K K' A
  have h3 (u : Copies H S H' S') : ‖M u‖ ^ 2 = ‖θ u.fst.snd‖ ^ 2 + ‖θ' u.snd.snd‖ ^ 2 := by
    have h3 := prod_norm_sq_eq_of_L2 (M u)
    have h4 := prod_norm_sq_eq_of_L2 (M u).fst
    have h5 := prod_norm_sq_eq_of_L2 (M u).snd
    have h6 : ‖(M u).fst.fst‖ = 0 := norm_zero
    have h7 : ‖(M u).snd.fst‖ = 0 := norm_zero
    rw [h3, h4, h5, h6, h7, zero_pow two_ne_zero, zero_add, zero_add]
    rfl
  have h4 := hθ v.fst.snd v.snd.snd (β (J v)).snd.snd (C v).snd.snd
  have h5 := hθ' v.snd.snd v.fst.snd (β (J v)).fst.snd (C v).fst.snd
  rw [← (h2 v).1, ← (hC v).1] at h4
  rw [← (h2 v).2, ← (hC v).2] at h5
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, h3, h3, mul_add, ← mul_pow, ← mul_pow, h1]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Eq.trans_le ?_ h4) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (Eq.trans_le ?_ h5) 2)
  · exact congrArg (‖θ ·‖) (congrArg₂ (· + ·) (congrArg (_ + ·) (h2 (β (J v))).1) (h2 (C v)).1)
  · exact congrArg (‖θ' ·‖) (congrArg₂ (· + ·) (congrArg (_ + ·) (h2 (β (J v))).2) (h2 (C v)).2)

omit [CompleteSpace S] [CompleteSpace S'] in
/-- The commutator of the negative of an operator. -/
private theorem hasCommutator_neg {A A' a : S' →L[ℝ] S} {β : S →L[ℝ] S} {β' : S' →L[ℝ] S'}
    (hA : A' = A) (h : HasCommutator G' G A (a + β ∘L A - A ∘L β')) :
    HasCommutator (-G') (-G) (-A') (-(-a + β ∘L (-A') - (-A') ∘L β')) := by
  subst hA
  refine (congrArg (HasCommutator _ _ _) ?_).mp h.neg.neg_left
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]
  abel

end Copies

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

/-- The parts which are left when a function cuts the exchange off. -/
private theorem apply_conjugate {S S' : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup S'] [NormedSpace ℝ S'] {θ T K β k : S →L[ℝ] S} {A a : S' →L[ℝ] S}
    {β' : S' →L[ℝ] S'} (hA : θ ∘L A = 0) (ha : θ ∘L a = 0) (hK : θ ∘L K = K ∘L θ)
    (hT : θ ∘L T = T ∘L θ) (hKK : θ ∘L K ∘L K = -θ) (x : S) (x' y z : S') :
    θ ((β - T) x + (K ((β - T) (K x + A x')) + A y) +
      (K ((-(k + β ∘L K - K ∘L β)) x + (-(a + β ∘L A - A ∘L β')) x') + A z)) =
        -θ ((T + K ∘L T ∘L K + K ∘L k) x) := by
  have h1 (x : S') : θ (A x) = 0 := DFunLike.congr_fun hA x
  have h2 (x : S') : θ (a x) = 0 := DFunLike.congr_fun ha x
  have h3 (x : S) : θ (K x) = K (θ x) := DFunLike.congr_fun hK x
  have h4 (x : S) : θ (T x) = T (θ x) := DFunLike.congr_fun hT x
  have h5 (x : S) : K (K (θ x)) = -θ x := by
    rw [← h3, ← h3]
    exact DFunLike.congr_fun hKK x
  simp only [neg_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add, map_sub,
    map_neg, h1, h2, h3, h4, h5, map_zero]
  abel

namespace SliceDatum

/-- Multiplication with a function. -/
private def cut (D : SliceDatum) (θ : C(D.Slice, ℝ)) : D.ZeroTerm := D.fieldTerm (θ • 1)

variable {D D' : SliceDatum}

/-- Products with a function see a field only where the function is not zero. -/
private theorem norm_fieldTerm_fieldTerm_le {θ : C(D.Slice, ℝ)}
    {L : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {c : ℝ}
    (h : ∀ y, θ y ≠ 0 → ∀ p, ‖L y p‖ ≤ c * ‖p‖) (x : Completion (SmoothSection D.pairs)) :
    ‖D.cut θ (D.fieldTerm L x)‖ ≤ c * ‖D.cut θ x‖ := by
  unfold cut
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective x
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 (A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair))
      (f : Lp SpinorPair 2 (frameVolume D.frame)) :
      ∃ g : Lp SpinorPair 2 (frameVolume D.frame), g =ᵐ[frameVolume D.frame] fun y => A y (f y) :=
    ⟨_, coeFn_fieldOp _ A f⟩
  obtain ⟨g, hg⟩ := h1 L f
  obtain ⟨u, hu⟩ := h1 (θ • 1) g
  obtain ⟨w, hw⟩ := h1 (θ • 1) f
  have h2 := (congrArg norm ((congrArg _ (fieldTerm_sliceLp hg)).trans
    (fieldTerm_sliceLp hu))).trans (D.sliceLp.norm_map u)
  have h3 := (congrArg norm (fieldTerm_sliceLp hw)).trans (D.sliceLp.norm_map w)
  refine h2.trans_le (Eq.trans_ge (congrArg (c * ·) h3) ?_)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hg, hu, hw] with y h1 h2 h3
  have h4 (v : SpinorPair) :
      (θ • (1 : C(D.Slice, SpinorPair →L[ℝ] SpinorPair))) y v = θ y • v := rfl
  rw [h2, h3, h1, h4, h4, norm_smul, norm_smul, mul_left_comm]
  by_cases hy : θ y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy _) (norm_nonneg _)

/-- Functions which vanish where fields are carried to. -/
private theorem fieldTerm_comp_carryTerm {j : OpenPartialHomeomorph D'.Slice D.Slice}
    (hj : IsFrameIdentification D'.frame D.frame j) {A : D'.Slice → SpinorPair →L[ℝ] SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A) (hAj : tsupport A ⊆ j.source)
    {θ : C(D'.Slice, ℝ)} (h : ∀ y, θ y ≠ 0 → A y = 0) :
    D'.cut θ ∘L carryTerm hj hA hAj = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  unfold cut
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective x
    have h1 := congrArg (fun s : SmoothSection D'.pairs => (s : Completion (SmoothSection
      D'.pairs))) (map_zero D'.sectionEquiv)
    refine (congrArg _ (carryTerm_coe hj hA hAj v)).trans ((fieldTerm_coe (w := 0)
      fun y => ?_).trans (h1.trans Completion.coe_zero))
    change 0 = θ y • A y (v (j y))
    by_cases hy : θ y = 0
    · rw [hy, zero_smul]
    · rw [h y hy, zero_apply, smul_zero]

/-- Fields of linear maps commute with functions. -/
private theorem fieldTerm_comp_comm (θ : C(D.Slice, ℝ))
    (L : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) :
    D.cut θ ∘L D.fieldTerm L = D.fieldTerm L ∘L D.cut θ := by
  have h : θ • (1 : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) * L = L * θ • 1 := ContinuousMap.ext
    fun y => ContinuousLinearMap.ext fun p => (map_smul (L y) (θ y) p).symm
  rw [cut, ← fieldTerm_mul, ← fieldTerm_mul, h]

private theorem fieldTerm_comp_comp_self {θ : C(D.Slice, ℝ)}
    {K : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (hK : ∀ y ∈ tsupport θ, ∀ p, K y (K y p) = -p) :
    D.cut θ ∘L D.fieldTerm K ∘L D.fieldTerm K = -D.cut θ := by
  have h : θ • (1 : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) * (K * K) = -(θ • 1) := by
    refine ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p => ?_
    change θ y • K y (K y p) = -(θ y • p)
    by_cases hy : θ y = 0
    · simp [hy]
    · rw [hK y (subset_tsupport _ hy), smul_neg]
  rw [cut, ← fieldTerm_mul, ← fieldTerm_mul, h]
  exact map_neg D.fieldTerm _

private theorem fieldTerm_add_add (T K k : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) :
    D.fieldTerm T + D.fieldTerm K ∘L D.fieldTerm T ∘L D.fieldTerm K +
      D.fieldTerm K ∘L D.fieldTerm k = D.fieldTerm (T + K * (T * K) + K * k) := by
  rw [← fieldTerm_mul, ← fieldTerm_mul, ← fieldTerm_mul]
  exact (congrArg (· + _) (map_add D.fieldTerm _ _).symm).trans (map_add D.fieldTerm _ _).symm

/-- The terms over one of the manifolds which are not complex linear. -/
private theorem norm_fieldTerm_conjugate_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : C(D.Slice, ℝ)} {K T k : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {β : D.ZeroTerm}
    {A a : E →L[ℝ] Completion (SmoothSection D.pairs)} {β' : E →L[ℝ] E} {c e : ℝ}
    (hA : D.cut θ ∘L A = 0) (ha : D.cut θ ∘L a = 0)
    (hK : ∀ y ∈ tsupport θ, ∀ p, K y (K y p) = -p) (hk : ∀ y p, ‖K y (k y p)‖ ≤ c * ‖p‖)
    (hT : ∀ y ∈ tsupport θ, ∀ p, ‖T y p + K y (T y (K y p))‖ ≤ e * ‖p‖)
    (x : Completion (SmoothSection D.pairs)) (x' y z : E) :
    ‖D.cut θ ((β - D.fieldTerm T) x +
      (D.fieldTerm K ((β - D.fieldTerm T) (D.fieldTerm K x + A x')) + A y) +
        (D.fieldTerm K ((-(D.fieldTerm k + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β)) x +
          (-(a + β ∘L A - A ∘L β')) x') + A z))‖ ≤ (c + e) * ‖D.cut θ x‖ := by
  have h4 := apply_conjugate hA ha (fieldTerm_comp_comm θ K) (fieldTerm_comp_comm θ T)
    (fieldTerm_comp_comp_self hK) (β := β) (β' := β') (k := D.fieldTerm k) x x' y z
  rw [fieldTerm_add_add T K k] at h4
  rw [h4, norm_neg]
  refine norm_fieldTerm_fieldTerm_le (fun y hy p => ?_) x
  refine (norm_add_le (T y p + K y (T y (K y p))) (K y (k y p))).trans ?_
  rw [add_mul, add_comm]
  exact add_le_add (hk y p) (hT y (subset_tsupport _ hy) p)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
  {H : ι → OpenPartialHomeomorph X D.Slice} {H' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

private theorem comp_sum_sum_eq_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Θ : F →L[ℝ] G} {S : ι → ι → E →L[ℝ] F} (h : ∀ k i, Θ ∘L S k i = 0) :
    Θ ∘L ∑ k, ∑ i, S k i = 0 := by
  simp [ContinuousLinearMap.comp_finsetSum, h]

/-- Functions which vanish in the cores. -/
private theorem AreCores.fieldTerm_comp_eq_zero (h : AreCores D D' H H' B χ χ')
    {θ : C(D'.Slice, ℝ)} (hθ : ∀ y ∈ tsupport θ, χ' y = 0) :
    D'.cut θ ∘L h.coreTerm = 0 ∧ D'.cut θ ∘L h.coreDefect = 0 := by
  have h1 (b : ℝ) (U : Set D'.Slice) {y} (hy : y ∈ tsupport θ) : coreField b U χ' y = 0 := by
    rw [coreField, indicator_apply_eq_zero.2 fun _ => hθ y hy, mul_zero, zero_smul]
  refine ⟨comp_sum_sum_eq_zero fun k i => ?_, comp_sum_sum_eq_zero fun k i => ?_⟩
  · by_cases hB : B k i = 0
    · rw [h.coreEntry_of_eq hB, ContinuousLinearMap.comp_zero]
    · rw [h.coreEntry_of_ne hB]
      exact fieldTerm_comp_carryTerm _ _ _ fun y hy => h1 _ _ (subset_tsupport _ hy)
  · by_cases hB : B k i = 0
    · rw [h.entryDefect_of_eq hB, ContinuousLinearMap.comp_zero]
    · rw [h.entryDefect_of_ne hB]
      refine fieldTerm_comp_carryTerm _ _ _ fun y hy => ?_
      have h2 : y ∉ tsupport (coreField (B k i) (H' k).target χ') := by
        refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [θ.continuous.continuousAt.eventually_ne hy] with z hz
        exact h1 _ _ (subset_tsupport _ hz)
      simp [carriedDefect, carryDefect, frameDeriv_eq_zero_of_notMem_tsupport D'.frame _ h2,
        image_eq_zero_of_notMem_tsupport h2]

/-- The terms over the first slice. -/
private theorem AreCores.norm_left_le (h : AreCores D D' H H' B χ χ')
    {K T k : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {θ : C(D.Slice, ℝ)} {c e : ℝ}
    (hK : ∀ y ∈ tsupport θ, ∀ p, χ y = 0 ∧ K y (K y p) = -p)
    (hk : ∀ y p, ‖K y (k y p)‖ ≤ c * ‖p‖)
    (hT : ∀ y ∈ tsupport θ, ∀ p, ‖T y p + K y (T y (K y p))‖ ≤ e * ‖p‖) {β : D.ZeroTerm}
    {β' : D'.ZeroTerm} (x x' y z) :
    ‖D.cut θ ((β - D.fieldTerm T) x + (D.fieldTerm K ((β - D.fieldTerm T) (D.fieldTerm K x +
      (-adjoint h.coreTerm) x')) + (-adjoint h.coreTerm) y) +
        (D.fieldTerm K ((-(D.fieldTerm k + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β)) x +
          (-(-h.symm.coreDefect + β ∘L (-adjoint h.coreTerm) - (-adjoint h.coreTerm) ∘L β')) x') +
            (-adjoint h.coreTerm) z))‖ ≤ (c + e) * ‖D.cut θ x‖ := by
  have h1 := h.symm.fieldTerm_comp_eq_zero (θ := θ) fun y hy => (hK y hy 0).1
  have h2 : D.cut θ ∘L (-adjoint h.coreTerm) = 0 := by
    rw [ContinuousLinearMap.comp_neg, h.adjoint_coreTerm, h1.1, neg_zero]
  have h3 : D.cut θ ∘L (-h.symm.coreDefect) = 0 := by
    rw [ContinuousLinearMap.comp_neg, h1.2, neg_zero]
  exact norm_fieldTerm_conjugate_le h2 h3 (fun y hy p => (hK y hy p).2) hk hT x x' y z

/-- The terms over the second slice. -/
private theorem AreCores.norm_right_le (h : AreCores D D' H H' B χ χ')
    {K T k : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} {θ : C(D'.Slice, ℝ)} {c e : ℝ}
    (hK : ∀ y ∈ tsupport θ, ∀ p, χ' y = 0 ∧ K y (K y p) = -p)
    (hk : ∀ y p, ‖K y (k y p)‖ ≤ c * ‖p‖)
    (hT : ∀ y ∈ tsupport θ, ∀ p, ‖T y p + K y (T y (K y p))‖ ≤ e * ‖p‖) {β : D.ZeroTerm}
    {β' : D'.ZeroTerm} (x x' y z) :
    ‖D'.cut θ ((β' - D'.fieldTerm T) x + (D'.fieldTerm K ((β' - D'.fieldTerm T) (D'.fieldTerm K x +
      h.coreTerm x')) + h.coreTerm y) +
        (D'.fieldTerm K ((-(D'.fieldTerm k + β' ∘L D'.fieldTerm K - D'.fieldTerm K ∘L β')) x +
          (-(h.coreDefect + β' ∘L h.coreTerm - h.coreTerm ∘L β)) x') + h.coreTerm z))‖ ≤
            (c + e) * ‖D'.cut θ x‖ :=
  have h1 := h.fieldTerm_comp_eq_zero (θ := θ) fun y hy => (hK y hy 0).1
  norm_fieldTerm_conjugate_le h1.1 h1.2 (fun y hy p => (hK y hy p).2) hk hT x x' y z

/-- The commutator with a complex structure which exchanges the cores. -/
private theorem AreCores.apply_of_hasCommutator (h : AreCores D D' H H' B χ χ')
    {K k : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {K' k' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [CompleteSpace E'] {R : PathOperator E} {R' : PathOperator E'} {w : E →L[ℝ] E}
    {w' : E' →L[ℝ] E'} {a : E →L[ℝ] E'} {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    {C : Copies E (Completion (SmoothSection D.pairs)) E' (Completion (SmoothSection D'.pairs))
      →L[ℝ] _} (hR : DenseRange R) (hR' : DenseRange R') (hβ : (D.line (.const ℝ β)).IsInvertible)
    (hβ' : (D'.line (.const ℝ β')).IsInvertible)
    (hk : HasCommutator (-D.green β) (-D.green β) (D.fieldTerm K)
      (-(D.fieldTerm k + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β)))
    (hk' : HasCommutator (-D'.green β') (-D'.green β') (D'.fieldTerm K')
      (-(D'.fieldTerm k' + β' ∘L D'.fieldTerm K' - D'.fieldTerm K' ∘L β')))
    (hJ : HasCommutator (copiesGreen R (-D.green β) R' (-D'.green β'))
      (copiesGreen R (-D.green β) R' (-D'.green β'))
      (copiesExchange w w' a (D.fieldTerm K) (D'.fieldTerm K') h.coreTerm) C) (v) :
    (C v).fst.snd = (-(D.fieldTerm k + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β))
        v.fst.snd + (-(-h.symm.coreDefect + β ∘L (-adjoint h.coreTerm) -
          (-adjoint h.coreTerm) ∘L β')) v.snd.snd ∧
      (C v).snd.snd = (-(D'.fieldTerm k' + β' ∘L D'.fieldTerm K' - D'.fieldTerm K' ∘L β'))
        v.snd.snd + (-(h.coreDefect + β' ∘L h.coreTerm - h.coreTerm ∘L β)) v.fst.snd := by
  have h1 : Injective (-D.green β) := neg_injective.comp (injective_green hβ)
  have h2 : Injective (-D'.green β') := neg_injective.comp (injective_green hβ')
  have h3 : DenseRange (-D.green β) :=
    neg_surjective.denseRange.comp (denseRange_green hβ) continuous_neg
  have h4 : DenseRange (-D'.green β') :=
    neg_surjective.denseRange.comp (denseRange_green hβ') continuous_neg
  have h5 : HasCommutator (-D'.green β') (-D.green β) (-adjoint h.coreTerm)
      (-(-h.symm.coreDefect + β ∘L (-adjoint h.coreTerm) - (-adjoint h.coreTerm) ∘L β')) :=
    hasCommutator_neg h.adjoint_coreTerm (h.symm.hasCommutator_coreTerm hβ' hβ)
  exact apply_of_hasCommutator_exchange hJ hk hk' (h.hasCommutator_coreTerm hβ hβ').neg_left h5
    (denseRange_greenSum (denseRange_greenSum hR h3) (denseRange_greenSum hR' h4)) h1 h2 v

/-- The terms that are not complex linear for two slices. -/
private theorem AreCores.norm_sub_conjugateTerm_le (h : AreCores D D' H H' B χ χ')
    {K T k : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {K' T' k' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} {θ : C(D.Slice, ℝ)} {θ' : C(D'.Slice, ℝ)}
    {c e : ℝ} (hK : ∀ y ∈ tsupport θ, ∀ p, χ y = 0 ∧ K y (K y p) = -p)
    (hK' : ∀ y ∈ tsupport θ', ∀ p, χ' y = 0 ∧ K' y (K' y p) = -p)
    (hk : ∀ y p, ‖K y (k y p)‖ ≤ c * ‖p‖) (hk' : ∀ y p, ‖K' y (k' y p)‖ ≤ c * ‖p‖)
    (hT : ∀ y ∈ tsupport θ, ∀ p, ‖T y p + K y (T y (K y p))‖ ≤ e * ‖p‖)
    (hT' : ∀ y ∈ tsupport θ', ∀ p, ‖T' y p + K' y (T' y (K' y p))‖ ≤ e * ‖p‖) (hce : 0 ≤ c + e)
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] {R : PathOperator E}
    {R' : PathOperator E'} {w b : E →L[ℝ] E} {w' b' : E' →L[ℝ] E'} {a : E →L[ℝ] E'}
    {β γ : D.ZeroTerm} {β' γ' : D'.ZeroTerm} {C} (hR : DenseRange R) (hR' : DenseRange R')
    (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D'.line (.const ℝ β')).IsInvertible)
    (hkβ : HasCommutator (-D.green β) (-D.green β) (D.fieldTerm K)
      (-(D.fieldTerm k + β ∘L D.fieldTerm K - D.fieldTerm K ∘L β)))
    (hkβ' : HasCommutator (-D'.green β') (-D'.green β') (D'.fieldTerm K')
      (-(D'.fieldTerm k' + β' ∘L D'.fieldTerm K' - D'.fieldTerm K' ∘L β')))
    (hJ : HasCommutator (copiesGreen R (-D.green β) R' (-D'.green β'))
      (copiesGreen R (-D.green β) R' (-D'.green β'))
      (copiesExchange w w' a (D.fieldTerm K) (D'.fieldTerm K') h.coreTerm) C)
    (hγ : γ = β - D.fieldTerm T) (hγ' : γ' = β' - D'.fieldTerm T') (v) :
    ‖termSum (termSum 0 (D.cut θ)) (termSum 0 (D'.cut θ')) ((termSum (termSum b γ) (termSum b' γ') -
      conjugateTerm (copiesExchange w w' a (D.fieldTerm K) (D'.fieldTerm K') h.coreTerm) C
        (termSum (termSum b γ) (termSum b' γ'))) v)‖ ≤
          (c + e) * ‖termSum (termSum 0 (D.cut θ)) (termSum 0 (D'.cut θ')) v‖ := by
  subst hγ hγ'
  exact norm_sub_conjugateTerm_le_of_parts (A := h.coreTerm) (K := D.fieldTerm K)
    (K' := D'.fieldTerm K') (γ := β - D.fieldTerm T) (γ' := β' - D'.fieldTerm T') (θ := D.cut θ)
    (θ' := D'.cut θ') hce (h.apply_of_hasCommutator hR hR' hβ hβ' hkβ hkβ' hJ)
      (h.norm_left_le hK hk hT) (h.norm_right_le hK' hk' hT') v

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V)

/-- The terms of order zero of the linearised monopole equations are continuous in the
parameter. -/
private theorem continuous_sliceTerm_datum : Continuous fun p : V × Y =>
    sliceTerm (P.datum p.1).field 0 (P.isLocalFrameOn p.1) p.2 := by
  refine (contMDiff_sliceTerm_family (P.isLocalFrameOn 0) P.isLocalFrameOn
    (P.contMDiff_frameMatrix 0) (u := fun t => (P.datum t).field) ?_).continuous
  refine ((SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero).comp contMDiff_snd).congr fun p => ?_
  exact (P.direction_datum p.1 p.2).trans (P.direction_datum 0 p.2).symm

/-- The commutators with a field of linear maps are fields of linear maps which are bounded. -/
private theorem exists_commutator_field {S : Set V} (hS : IsCompact S)
    {K : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hK : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K p.1 p.2)
    (hKσ : ∀ s i y p, K s y (sliceSymbol i p) = sliceSymbol i (K s y p)) :
    ∃ C : ℝ, ∀ s ∈ S, ∃ k : C(Y, SpinorPair →L[ℝ] SpinorPair),
      (∀ y p, ‖K s y (k y p)‖ ≤ C * ‖p‖) ∧
      ∀ {β : (P.datum s).ZeroTerm}, ((P.datum s).line (.const ℝ β)).IsInvertible →
        HasCommutator (-(P.datum s).green β) (-(P.datum s).green β) ((P.datum s).fieldTerm (K s))
          (-((P.datum s).fieldTerm k + β ∘L (P.datum s).fieldTerm (K s) -
            (P.datum s).fieldTerm (K s) ∘L β)) := by
  have h1 : Continuous fun p : V × Y =>
      SliceDatum.carriedDefect (P.datum p.1) (P.datum p.1) (.refl Y) (K p.1) p.2 :=
    ((continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (SeibergWitten.contMDiff_frameDeriv_family' (P.isLocalFrameOn 0) (P.contMDiff_frameMatrix 0)
        i (F := fun s => K s) hK).continuous).add
      (P.continuous_sliceTerm_datum.clm_comp hK.continuous)).sub
        (hK.continuous.clm_comp P.continuous_sliceTerm_datum)
  obtain ⟨C, hC⟩ := (hS.prod isCompact_univ).exists_bound_of_continuousOn
    (hK.continuous.clm_comp h1).continuousOn
  refine ⟨C, fun s hs => ⟨⟨_, h1.comp (.prodMk_right s)⟩, fun y => ?_, fun hβ => ?_⟩⟩
  · exact ContinuousLinearMap.le_of_opNorm_le _ (hC (s, y) ⟨hs, mem_univ y⟩)
  · exact (SliceDatum.hasCommutator_fieldTerm (D := P.datum s)
      (hK.comp (contMDiff_const.prodMk contMDiff_id)) (hKσ s) (fun _ => rfl) hβ).neg_left

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] {c c' : ι → OpenPartialHomeomorph X Y}
  {χ χ' : Y → ℝ}

/-- **The terms that are not complex linear** off the cores. The complex structures off the cores
may depend on the metric. -/
theorem exists_norm_sub_conjugateTerm_le {S : Set V} (hS : IsCompact S)
    {K K' : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hKs : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K p.1 p.2)
    (hKs' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K' p.1 p.2)
    (hKσ : ∀ s i y p, K s y (sliceSymbol i p) = sliceSymbol i (K s y p))
    (hKσ' : ∀ s i y p, K' s y (sliceSymbol i p) = sliceSymbol i (K' s y p)) {θ θ' : C(Y, ℝ)}
    (hK : ∀ s ∈ S, ∀ y ∈ tsupport θ, ∀ p, χ y = 0 ∧ K s y (K s y p) = -p)
    (hK' : ∀ s ∈ S, ∀ y ∈ tsupport θ', ∀ p, χ' y = 0 ∧ K' s y (K' s y p) = -p) :
    ∃ C₀ : ℝ, ∀ s ∈ S,
      ∀ {B : Matrix ι ι ℝ} (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ') {H H' : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
        [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H} {R' : PathOperator H'}
        {w b : H →L[ℝ] H} {w' b' : H' →L[ℝ] H'} {a : H →L[ℝ] H'} {β : (P.datum s).ZeroTerm}
        {β' : (P'.datum s).ZeroTerm} {C}, DenseRange R → DenseRange R' →
        ((P.datum s).line (.const ℝ β)).IsInvertible →
        ((P'.datum s).line (.const ℝ β')).IsInvertible →
        HasCommutator (copiesGreen R (-(P.datum s).green β) R' (-(P'.datum s).green β'))
          (copiesGreen R (-(P.datum s).green β) R' (-(P'.datum s).green β'))
          (copiesExchange w w' a ((P.datum s).fieldTerm (K s)) ((P'.datum s).fieldTerm (K' s))
            h.coreTerm) C →
        ∀ {T T' : C(Y, SpinorPair →L[ℝ] SpinorPair)} {γ : (P.datum s).ZeroTerm}
          {γ' : (P'.datum s).ZeroTerm} {e : ℝ}, γ = β - (P.datum s).fieldTerm T →
        γ' = β' - (P'.datum s).fieldTerm T' → 0 ≤ e →
        (∀ y ∈ tsupport θ, ∀ p, ‖T y p + K s y (T y (K s y p))‖ ≤ e * ‖p‖) →
        (∀ y ∈ tsupport θ', ∀ p, ‖T' y p + K' s y (T' y (K' s y p))‖ ≤ e * ‖p‖) → ∀ v,
        ‖termSum (termSum 0 (P.functionTerm θ s)) (termSum 0 (P'.functionTerm θ' s))
          ((termSum (termSum b γ) (termSum b' γ') - conjugateTerm (copiesExchange w w' a
            ((P.datum s).fieldTerm (K s)) ((P'.datum s).fieldTerm (K' s)) h.coreTerm) C
              (termSum (termSum b γ) (termSum b' γ'))) v)‖ ≤
          (C₀ + e) * ‖termSum (termSum 0 (P.functionTerm θ s)) (termSum 0 (P'.functionTerm θ' s)) v‖
            :=
  (P.exists_commutator_field hS hKs hKσ).elim fun C₁ h1 =>
    (P'.exists_commutator_field hS hKs' hKσ').elim fun C₂ h2 => ⟨max 0 (max C₁ C₂),
      fun s hs {B} h {H H'} _ _ _ _ _ _ {R R' w b w' b' a β β' C} hR hR' hβ hβ' hJ {T T' γ γ' e} hγ
        hγ' he hT hT' v => (h1 s hs).elim fun k hk => (h2 s hs).elim fun k' hk' =>
          SliceDatum.AreCores.norm_sub_conjugateTerm_le (D := P.datum s) (D' := P'.datum s) h
            (hK s hs) (hK' s hs)
            (fun y p => (hk.1 y p).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg p)))
            (fun y p => (hk'.1 y p).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg p)))
            hT hT' (by positivity) hR hR' hβ hβ' (hk.2 hβ) (hk'.2 hβ') hJ hγ hγ' v⟩

end DataPath

end MonopoleKnot

end FurtherProofs
