/-
Operators that are a term of order zero minus a solvable operator.
-/
import Canon.Lemmas.Analysis.CompactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity

/-!
# Solutions in every order

Let `T` be a solvable operator and `Q` a term which is bounded in every order.  If `Q - T` is
injective on smooth vectors, then it is onto, and its inverse gains one order.  The same holds on
pairs of vectors, which stand for complex vectors.

## Main results

* `RefinedNotions.Monopole.isScaleBounded_of_adjoint`: terms which are bounded in every order.
* `RefinedNotions.Monopole.exists_sub_eq`: the solutions and their bounds.
-/

open Module UniformSpace
open FurtherProofs.InstantonKnot (HasSmoothCore)
open FurtherProofs.MonopoleKnot (HasAdjointLifts norm_apply_le_of_isSymmetric)
open SpectralFlow (SolvableOperator)
open SpectralFlow.SolvableOperator (scaleMap scaleMap_embed ext_embed)
open scoped RealInnerProductSpace

noncomputable section

namespace RefinedNotions.Monopole

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q Q' P : End ℝ S}
  {hT : SolvableOperator T}

/-- **Orders below the second.**  An operator with a formal adjoint is bounded in every order, if
both are bounded in every order from the second on. -/
theorem isScaleBounded_of_adjoint (h : ∀ n, 2 ≤ n → hT.IsScaleBounded n n Q)
    (h' : ∀ n, 2 ≤ n → hT.IsScaleBounded n n Q') (hQ : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) (n : ℕ) :
    hT.IsScaleBounded n n Q := by
  have key {Q Q' : End ℝ S} (h : ∀ n, 2 ≤ n → hT.IsScaleBounded n n Q)
      (h' : ∀ n, 2 ≤ n → hT.IsScaleBounded n n Q') (hQ : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫) :
      ∃ C, 0 ≤ C ∧ ∀ v, ‖Q v‖ ≤ C * ‖v‖ := by
    have h1 : HasAdjointLifts hT Q Q' (scaleMap (h 2 le_rfl), scaleMap (h' 2 le_rfl)) :=
      ⟨hQ, scaleMap_embed (h 2 le_rfl), scaleMap_embed (h' 2 le_rfl)⟩
    exact ⟨_, norm_nonneg (scaleMap (h 2 le_rfl), scaleMap (h' 2 le_rfl)), h1.norm_apply_le⟩
  match n with
  | 0 =>
    obtain ⟨C, -, hC⟩ := key h h' hQ
    exact ⟨C, hC⟩
  | n + 2 => exact h (n + 2) (by omega)
  | 1 =>
    obtain ⟨C, hC0, hC⟩ := key h' h fun v w => by rw [real_inner_comm, ← hQ, real_inner_comm]
    obtain ⟨D, hD⟩ := h 2 le_rfl
    obtain ⟨B, -, hB⟩ := hT.exists_norm_le_shiftEquiv
    let P : End ℝ S := hT.shiftEquiv.symm.toLinearMap ∘ₗ Q' ∘ₗ hT.shiftEquiv.toLinearMap ∘ₗ
      hT.shiftEquiv.toLinearMap ∘ₗ Q ∘ₗ hT.shiftEquiv.symm.toLinearMap
    have hP (v : S) : P v = hT.shiftEquiv.symm (Q' (hT.shiftEquiv (hT.shiftEquiv
      (Q (hT.shiftEquiv.symm v))))) := rfl
    have hi (v w : S) : ⟪P v, w⟫ = ⟪hT.shiftEquiv (Q (hT.shiftEquiv.symm v)),
        hT.shiftEquiv (Q (hT.shiftEquiv.symm w))⟫ := by
      rw [hP, hT.inner_shiftEquiv_symm, real_inner_comm, ← hQ, ← hT.inner_shiftEquiv,
        real_inner_comm]
    have h1 (v : S) : ‖P v‖ ≤ C * |D| * ‖v‖ := by
      refine norm_apply_le_of_isSymmetric (K := P) (fun v w => ?_) (ι := hT.shiftEquiv.toLinearMap)
        (C := B) (by positivity) (fun u => ?_) hB v
      · rw [hi, real_inner_comm, ← hi, real_inner_comm]
      · rw [LinearEquiv.coe_coe, hP, LinearEquiv.apply_symm_apply, mul_assoc]
        refine (hC _).trans (mul_le_mul_of_nonneg_left ((hD _).trans ?_) hC0)
        rw [pow_two, LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply]
        exact mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)
    refine ⟨√(C * |D|), fun v => ?_⟩
    rw [pow_one]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h2 := hi (hT.shiftEquiv v) (hT.shiftEquiv v)
    rw [LinearEquiv.symm_apply_apply] at h2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, ← h2, pow_two,
      ← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _))

/-- **The inverse gains one order.**  On pairs of smooth vectors let `Q - T` be coupled by a term
`P` which is bounded in every order.  If there is no kernel, then every pair has a preimage, which
is bounded in order `k + 1` by the pair in order `k`. -/
theorem exists_sub_eq (hc : HasSmoothCore hT) (hQ : ∀ n, hT.IsScaleBounded n n Q)
    (hP : ∀ n, hT.IsScaleBounded n n P)
    (h0 : ∀ v w, Q v - T v + P w = 0 → Q w - T w - P v = 0 → v = 0 ∧ w = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v' w', ∃ v w, Q v - T v + P w = v' ∧ Q w - T w - P v = w' ∧
      ‖hT.embed (k + 1) v‖ ≤ C * (‖hT.embed k v'‖ + ‖hT.embed k w'‖) ∧
        ‖hT.embed (k + 1) w‖ ≤ C * (‖hT.embed k v'‖ + ‖hT.embed k w'‖) := by
  have h1 {Q : End ℝ S} (hQ : ∀ n, hT.IsScaleBounded n n Q) (n : ℕ) (x : Completion S) :
      scaleMap (hQ k) ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (scaleMap (hQ (k + n)) x) := by
    refine DFunLike.congr_fun (ext_embed (hT := hT) (m := k + n)
      (f := (scaleMap (hQ k)).comp (hT.inclusion ^ n))
      (f' := (hT.inclusion ^ n).comp (scaleMap (hQ (k + n)))) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, scaleMap_embed, hT.inclusion_pow_embed]
  set A : Completion S →L[ℝ] Completion S :=
    hT.shiftConst • ContinuousLinearMap.id ℝ (Completion S) - scaleMap (hQ k) with hA
  set B := scaleMap (hP k)
  let K : Completion S × Completion S →L[ℝ] Completion S × Completion S :=
    (A ∘L hT.inclusion ∘L .fst ℝ _ _ - B ∘L hT.inclusion ∘L .snd ℝ _ _).prod
      (A ∘L hT.inclusion ∘L .snd ℝ _ _ + B ∘L hT.inclusion ∘L .fst ℝ _ _)
  set M := (ContinuousLinearEquiv.refl ℝ (Completion S × Completion S) :
    Completion S × Completion S →L[ℝ] Completion S × Completion S) + K
  have hM (x y : Completion S) : M (x, y) =
      (hT.baseMap x - scaleMap (hQ k) (hT.inclusion x) - B (hT.inclusion y),
        hT.baseMap y - scaleMap (hQ k) (hT.inclusion y) + B (hT.inclusion x)) := by
    refine Prod.ext ?_ ?_
    · simp only [M, K, hA, hT.baseMap_eq]
      simp [add_sub_assoc]
    · simp only [M, K, hA, hT.baseMap_eq]
      simp [add_sub_assoc, add_assoc]
  have hMe (v w : S) : M (hT.embed (k + 1) v, hT.embed (k + 1) w) =
      (hT.embed k (T v - Q v - P w), hT.embed k (T w - Q w + P v)) := by
    rw [hM, hT.baseMap_embed, hT.baseMap_embed, hT.inclusion_embed, hT.inclusion_embed,
      scaleMap_embed, scaleMap_embed, scaleMap_embed, scaleMap_embed, map_sub, map_sub, map_add,
      map_sub]
  -- the solutions for smooth vectors are smooth
  have h2 {x y : Completion S} {v w : S} (h : M (x, y) = (hT.embed k v, hT.embed k w)) :
      ∃ v w, hT.embed (k + 1) v = x ∧ hT.embed (k + 1) w = y := by
    rw [hM] at h
    obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h
    dsimp only at hx hy
    have h3 (n : ℕ) : x ∈ (hT.inclusion ^ n).range ∧ y ∈ (hT.inclusion ^ n).range := by
      induction n with
      | zero => exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      | succ n ih =>
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
        have h4 {a x : Completion S} (h : (hT.inclusion ^ n) a = x) :
            (hT.inclusion ^ (n + 1)) a = hT.inclusion x := by
          rw [← h, pow_succ']
          rfl
        refine ⟨hT.mem_range_inclusion_pow (n + 1) ⟨hT.embed (k + (n + 1)) v +
          scaleMap (hP (k + (n + 1))) b + scaleMap (hQ (k + (n + 1))) a, ?_⟩,
            hT.mem_range_inclusion_pow (n + 1) ⟨hT.embed (k + (n + 1)) w -
              scaleMap (hP (k + (n + 1))) a + scaleMap (hQ (k + (n + 1))) b, ?_⟩⟩
        · change (hT.inclusion ^ (n + 1)) _ = _
          rw [map_add, map_add, hT.inclusion_pow_embed, ← h1, ← h1, h4 ha, h4 hb, ← hx]
          exact (congrArg (· + _) (sub_add_cancel _ _)).trans (sub_add_cancel _ _)
        · change (hT.inclusion ^ (n + 1)) _ = _
          rw [map_add, map_sub, hT.inclusion_pow_embed, ← h1, ← h1, h4 ha, h4 hb, ← hy]
          exact (congrArg (· + _) (add_sub_cancel_right _ _)).trans (sub_add_cancel _ _)
    have h4 {x : Completion S} (hx : ∀ n, x ∈ (hT.inclusion ^ n).range) :
        ∃ v, hT.embed (k + 1) v = x := by
      obtain ⟨s, rfl⟩ := hc x hx
      exact ⟨(hT.shiftEquiv ^ (k + 1)).symm s, by
        rw [hT.embed_apply, LinearEquiv.apply_symm_apply]⟩
    obtain ⟨v, hv⟩ := h4 fun n => (h3 n).1
    obtain ⟨w, hw⟩ := h4 fun n => (h3 n).2
    exact ⟨v, w, hv, hw⟩
  have h3 : Function.Bijective M := by
    have hi := hT.isCompactOperator_inclusion
    refine ContinuousLinearMap.bijective_add_of_isCompactOperator _ ?_
      ((injective_iff_map_eq_zero M).2 fun x hx => ?_)
    · have h4 (L L' : Completion S × Completion S →L[ℝ] Completion S)
          (hL : IsCompactOperator L) (hL' : IsCompactOperator L') :
          IsCompactOperator (L.prod L') := by
        have h5 := (hL.clm_comp (.inl ℝ (Completion S) (Completion S))).add
          (hL'.clm_comp (.inr ℝ (Completion S) (Completion S)))
        refine (congrArg IsCompactOperator (funext fun x => ?_)).mpr h5
        simp
      exact h4 _ _ (((hi.comp_clm _).clm_comp A).sub ((hi.comp_clm _).clm_comp B))
        (((hi.comp_clm _).clm_comp A).add ((hi.comp_clm _).clm_comp B))
    · obtain ⟨x, y⟩ := x
      obtain ⟨v, w, rfl, rfl⟩ := h2 (v := 0) (w := 0)
        (hx.trans (Prod.ext (map_zero _).symm (map_zero _).symm))
      rw [hMe] at hx
      have h4 := hT.embed_injective k ((congrArg Prod.fst hx).trans (map_zero _).symm)
      have h5 := hT.embed_injective k ((congrArg Prod.snd hx).trans (map_zero _).symm)
      obtain ⟨rfl, rfl⟩ := h0 v w (by rw [← neg_eq_zero, ← h4]; abel)
        (by rw [← neg_eq_zero, ← h5]; abel)
      simp
  let R := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.2 h3.1)
    (LinearMap.range_eq_top.2 h3.2)
  set N := R.symm.toContinuousLinearMap
  refine ⟨‖N‖, norm_nonneg _, fun v' w' => ?_⟩
  set z : Completion S × Completion S := (hT.embed k (-v'), hT.embed k (-w'))
  have h4 : M (N z) = z := R.apply_symm_apply _
  obtain ⟨v, w, hv, hw⟩ := h2 (x := (N z).1) (y := (N z).2) h4
  have h5 : ‖N z‖ ≤ ‖N‖ * (‖hT.embed k v'‖ + ‖hT.embed k w'‖) := by
    refine (N.le_opNorm z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp only [z, map_neg, Prod.norm_mk, norm_neg]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have h6 := (hMe v w).symm.trans ((congrArg M (Prod.ext hv hw)).trans h4)
  have h7 := hT.embed_injective k (congrArg Prod.fst h6)
  have h8 := hT.embed_injective k (congrArg Prod.snd h6)
  refine ⟨v, w, ?_, ?_, hv ▸ (norm_fst_le _).trans h5, hw ▸ (norm_snd_le _).trans h5⟩
  · rw [← neg_neg v', ← h7]
    abel
  · rw [← neg_neg w', ← h8]
    abel

end RefinedNotions.Monopole
