/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FibreKoszul
import Canon.Lemmas.OblomkovRozansky.ReducedConvolution
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.Kernel

/-!
# The kernel of the convolution on the reduced space

Without the action of the copies of `B`, the kernel on `𝒳̄_3` of the convolution of two values of
the Knörrer functor is the product of the pullbacks along `π̄₁₂` and `π̄₂₃`, up to homotopy: the
Koszul factors of both values contract the two fibres `𝔫`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `FurtherTheory.tripleProj12`, `FurtherTheory.tripleProj23`: the projections `π̄₁₂` and `π̄₂₃`.
* `FurtherTheory.productDiff`: the differential of the product of the pullbacks.

## Main results

* `FurtherTheory.exists_isRetraction_reducedKernel`: the deformation retraction.
* `FurtherTheory.exists_reducedKernel`: the convolution as a push-forward along `π̄₁₃`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

/-! ### Operators on tensor products -/

section Tensor

variable {V V' U U' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] {d k σ : Module.End ℂ V}
  {d' k' : Module.End ℂ V'} {c : ℂ}

theorem pow_apply_of_anticommute (h : ∀ v, σ (d v) = -d (σ v)) (N : ℕ) (v : V) :
    (σ ^ N) (d v) = (-1 : ℂ) ^ N • d ((σ ^ N) v) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, map_smul, h,
      neg_one_mul, neg_smul, smul_neg]

theorem pow_apply_pow_apply (h : ∀ v, σ (σ v) = v) (N : ℕ) (v : V) :
    (σ ^ N) ((σ ^ N) v) = v := by
  rw [← Module.End.mul_apply, ← (Commute.refl σ).mul_pow, show σ * σ = 1 from LinearMap.ext h,
    one_pow, Module.End.one_apply]

/-- The product of tensor products of operators. -/
theorem prod_map_tensorMap {ι : Type*} (a : ι → Module.End ℂ V) (b : ι → Module.End ℂ V')
    (l : List ι) : (l.map fun i => TensorProduct.map (a i) (b i)).prod =
      TensorProduct.map (l.map a).prod (l.map b).prod := by
  induction l with
  | nil => exact TensorProduct.map_one.symm
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [TensorProduct.map_mul]
    exact congrArg _ ih

theorem rTensor_anticommute {k₁ : Module.End ℂ V} (h : ∀ v, k (k₁ v) = -k₁ (k v))
    (w : V ⊗[ℂ] V') : k.rTensor V' (k₁.rTensor V' w) = -k₁.rTensor V' (k.rTensor V' w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => simp [h, TensorProduct.neg_tmul]
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]

theorem map_anticommute {k₁ : Module.End ℂ V'} (h : ∀ v, k' (k₁ v) = -k₁ (k' v))
    (w : V ⊗[ℂ] V') : TensorProduct.map σ k' (TensorProduct.map σ k₁ w) =
      -TensorProduct.map σ k₁ (TensorProduct.map σ k' w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => simp [h, TensorProduct.tmul_neg]
  | add v w hv hw => simp only [map_add, hv, hw, neg_add]

/-- An anticommutator on the left factor. -/
theorem rTensor_add_rTensor (h : ∀ v, d (k v) + k (d v) = c • v) (hσ : ∀ v, σ (k v) = -k (σ v))
    (w : V ⊗[ℂ] V') : (d.rTensor V' + TensorProduct.map σ d') (k.rTensor V' w) +
      k.rTensor V' ((d.rTensor V' + TensorProduct.map σ d') w) = c • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' =>
    simp only [LinearMap.rTensor_tmul, LinearMap.add_apply, TensorProduct.map_tmul, map_add, hσ,
      TensorProduct.neg_tmul]
    rw [add_add_add_comm, neg_add_cancel, add_zero, ← TensorProduct.add_tmul, h,
      TensorProduct.smul_tmul']
  | add v w hv hw =>
    simp only [map_add, smul_add, ← hv, ← hw]
    abel

/-- An anticommutator on the right factor. -/
theorem map_add_map (h : ∀ v, d' (k' v) + k' (d' v) = c • v) (hσ : ∀ v, σ (d v) = -d (σ v))
    (hσσ : ∀ v, σ (σ v) = v) (w : V ⊗[ℂ] V') :
    (d.rTensor V' + TensorProduct.map σ d') (TensorProduct.map σ k' w) +
      TensorProduct.map σ k' ((d.rTensor V' + TensorProduct.map σ d') w) = c • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' =>
    simp only [LinearMap.rTensor_tmul, LinearMap.add_apply, TensorProduct.map_tmul, map_add, hσ,
      hσσ, TensorProduct.neg_tmul]
    rw [add_add_add_comm, add_neg_cancel, zero_add, ← TensorProduct.tmul_add, h,
      TensorProduct.tmul_smul]
  | add v w hv hw =>
    simp only [map_add, smul_add, ← hv, ← hw]
    abel

/-- A map of the left factors that respects the differentials, and the parities up to a sign, with
an operator of the right factor that makes up for the sign. -/
theorem map_left_diff {q : V →ₗ[ℂ] U} {e σ' : Module.End ℂ U} {τ : Module.End ℂ V'}
    (h : ∀ v, q (d v) = e (q v)) (hσ : ∀ v, q (σ v) = c • σ' (q v))
    (hτ : ∀ v, τ (d' v) = c • d' (τ v)) (hc : c * c = 1) (w : V ⊗[ℂ] V') :
    TensorProduct.map q τ ((d.rTensor V' + TensorProduct.map σ d') w) =
      (e.rTensor V' + TensorProduct.map σ' d') (TensorProduct.map q τ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' =>
    simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_add, h, hσ,
      hτ, TensorProduct.smul_tmul_smul, hc, one_smul]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- A map of the right factors that respects the differentials. -/
theorem lTensor_diff {q : V' →ₗ[ℂ] U'} {e : Module.End ℂ U'} (h : ∀ v, q (d' v) = e (q v))
    (w : V ⊗[ℂ] V') : q.lTensor V ((d.rTensor V' + TensorProduct.map σ d') w) =
      (d.rTensor U' + TensorProduct.map σ e) (q.lTensor V w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => simp [h]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Maps of the factors that respect the parities up to signs. -/
theorem map_map_sign {q : V →ₗ[ℂ] U} {τ : V' →ₗ[ℂ] U'} {σ' : Module.End ℂ V'} {s : Module.End ℂ U}
    {s' : Module.End ℂ U'} {c' : ℂ} (h : ∀ v, q (σ v) = c • s (q v))
    (h' : ∀ v, τ (σ' v) = c' • s' (τ v)) (w : V ⊗[ℂ] V') :
    TensorProduct.map q τ (TensorProduct.map σ σ' w) =
      (c * c') • TensorProduct.map s s' (TensorProduct.map q τ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => simp only [TensorProduct.map_tmul, h, h', TensorProduct.smul_tmul_smul]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

end Tensor

/-! ### The quotient of a factorization of Koszul form -/

variable {n : ℕ} {E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P P' : MixedFactorization (configurationSpace n 2) (potential n)}

namespace KoszulForm

variable (f : KoszulForm E Finset.univ id P)

/-- The operator of an entry of the second column. -/
def lower (b : Root n 1) : Module.End ℂ P.carrier :=
  f.pair (0, Pi.single b 1)

theorem lower_lower (a b : Root n 1) (v : P.carrier) :
    f.lower a (f.lower b v) = -f.lower b (f.lower a v) :=
  killed_anticomm f.pair_pair _ _ v

theorem diff_apply (z : (configurationSpace n 2).Point) (v : P.carrier) :
    P.diff ∅ z v = f.base (reducedPart z) v + f.pair (knorrerColumns z) v :=
  f.diff_empty z v

theorem diff_lower (z : (configurationSpace n 2).Point) (b : Root n 1) (v : P.carrier) :
    P.diff ∅ z (f.lower b v) + f.lower b (P.diff ∅ z v) = dualMatrix z b.row b.col • v := by
  have h := f.pair_add_pair (knorrerColumns z) (0, Pi.single b 1) v
  have e : ∑ a, ((knorrerColumns z).1 a * (Pi.single b 1 : Root n 1 → ℂ) a +
      (0 : Root n 1 → ℂ) a * (knorrerColumns z).2 a) = dualMatrix z b.row b.col := by
    simp [Pi.single_apply, knorrerColumns]
  have h' := f.base_pair (reducedPart z) (0, Pi.single b 1) v
  rw [f.diff_apply, f.diff_apply, lower, map_add, h', add_add_add_comm, neg_add_cancel, zero_add, h]
  exact congrArg (· • v) e

/-- The vectors that the operators kill are images of their product. -/
theorem exists_prod_lower {l : List (Root n 1)} (hl : l.Nodup) {v : P.carrier}
    (hv : ∀ b ∈ l, f.lower b v = 0) : ∃ w, (l.map f.lower).prod w = v := by
  induction l generalizing v with
  | nil => exact ⟨v, rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have h (c : Root n 1) (hc : c ∈ b :: l) : f.lower c (f.pair (Pi.single b 1, 0) v) =
        (Pi.single c 1 : Root n 1 → ℂ) b • v :=
      (single_anticomm f.pair_pair b _ v).trans (by
        rw [show f.pair (0, Pi.single c 1) v = 0 from hv c hc, map_zero, sub_zero])
    obtain ⟨w, hw⟩ := ih hl fun c hc => (h c (List.mem_cons_of_mem b hc)).trans (by
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hc hb).symm, zero_smul])
    refine ⟨w, ?_⟩
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hw, h b List.mem_cons_self,
      Pi.single_eq_same, one_smul]

theorem pair_prod_lower (y : Root n 1 → ℂ) (v : P.carrier) :
    f.pair (0, y) ((Finset.univ.toList.map f.lower).prod v) = 0 := by
  have h := prod_map_apply_of_anticommute (k := f.lower) (l := Finset.univ.toList)
    (x := f.pair (0, y)) (fun b _ v => killed_anticomm f.pair_pair _ _ v) v
  have e : ∑ b, y b • ((0 : Root n 1 → ℂ), (Pi.single b 1 : Root n 1 → ℂ)) = (0, y) :=
    Prod.ext (by simp [Prod.fst_sum]) (funext fun a => by
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply])
  have h₀ : (Finset.univ.toList.map f.lower).prod (f.pair (0, y) v) = 0 := by
    rw [← e, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact (congrArg _ (prod_map_apply_eq_zero f.lower_lower
      (Finset.mem_toList.2 (Finset.mem_univ b)) v)).trans (smul_zero _)
  rw [h₀] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- Where the first column vanishes, a factorization of Koszul form has `E` as a quotient, by the
images of the operators of the second column. -/
theorem exists_quotient : ∃ (q : P.carrier →ₗ[ℂ] E.carrier) (i : E.carrier →ₗ[ℂ] P.carrier),
    Function.Surjective q ∧ Function.Injective i ∧
    (∀ v, i (q v) = (Finset.univ.toList.map f.lower).prod v) ∧
    (∀ (z : (configurationSpace n 2).Point) v, (∀ b : Root n 1, dualMatrix z b.row b.col = 0) →
      q (P.diff ∅ z v) = E.diff ∅ (reducedPart z) (q v)) ∧
    ∀ v, q (P.sign v) = (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • E.sign (q v) := by
  set L := (Finset.univ.toList.map f.lower).prod
  set N := Module.finrank ℂ (strictUpper n)
  have hl : (Finset.univ : Finset (Root n 1)).toList.length = N :=
    (Finset.length_toList _).trans card_root_eq_finrank.symm
  obtain ⟨q, hq⟩ : ∃ q : P.carrier →ₗ[ℂ] E.carrier, ∀ v, f.incl (q v) = L v :=
    ⟨(LinearEquiv.ofInjective f.incl f.incl_injective).symm.toLinearMap ∘ₗ
      L.codRestrict (LinearMap.range f.incl) fun v =>
        (f.mem_range_incl _).2 fun y => f.pair_prod_lower y v,
      fun v => congrArg Subtype.val
        ((LinearEquiv.ofInjective f.incl f.incl_injective).apply_symm_apply ⟨L v, _⟩)⟩
  have hs := pow_apply_pow_apply E.sign_sign N
  refine ⟨(E.sign ^ N) ∘ₗ q, f.incl ∘ₗ (E.sign ^ N), fun w => ?_, fun v w h => ?_, fun v => ?_,
    fun z v hz => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ := f.exists_prod_lower (Finset.nodup_toList _)
      (v := f.incl ((E.sign ^ N) w)) fun b _ => (f.mem_range_incl _).1 ⟨_, rfl⟩ _
    refine ⟨v, ?_⟩
    rw [LinearMap.comp_apply, f.incl_injective ((hq v).trans hv), hs]
  · rw [← hs v, ← hs w, f.incl_injective h]
  · exact (congrArg f.incl (hs _)).trans (hq v)
  · have h : q (P.diff ∅ z v) = (-1 : ℂ) ^ N • E.diff ∅ (reducedPart z) (q v) :=
      f.incl_injective (by
        have hD (w : E.carrier) : P.diff ∅ z (f.incl w) = f.incl (E.diff ∅ (reducedPart z) w) := by
          have hk : knorrerColumns z = (0, (knorrerColumns z).2) := Prod.ext (funext hz) rfl
          rw [f.diff_apply, hk, (f.mem_range_incl _).1 ⟨w, rfl⟩, add_zero]
          exact f.base_incl (reducedPart z) w
        rw [hq, map_smul, ← hD, hq, ← hl]
        exact prod_map_apply_of_anticommute (fun b _ v => eq_neg_of_add_eq_zero_right
          ((f.diff_lower z b v).trans (by rw [hz, zero_smul]))) v)
    have h' := pow_apply_of_anticommute (sign_diff_empty E (reducedPart z)) N (q v)
    rw [LinearMap.comp_apply, h, map_smul, h', smul_smul,
      pow_mul_pow_eq_one N (by norm_num), one_smul, LinearMap.comp_apply]
  · have h : q (P.sign v) = (-1 : ℂ) ^ N • E.sign (q v) := f.incl_injective (by
      rw [hq, map_smul, ← f.sign_incl, hq, ← hl]
      exact prod_map_apply_of_anticommute (fun b _ v =>
        (neg_eq_iff_eq_neg.2 (f.sign_pair (0, Pi.single b 1) v)).symm) v)
    rw [LinearMap.comp_apply, h, map_smul, LinearMap.comp_apply, ← Module.End.mul_apply,
      ← pow_succ, pow_succ', Module.End.mul_apply]

end KoszulForm

/-! ### The projections of the reduced space of three copies -/

variable {T : BorelSpace Unit unitFunctions n 3} {Q : T.Projection (reducedSpace n)}
  {g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ}

section Projections

variable (Q g₁₂)

/-- The projection `π̄₂₃`.  It takes the point `(X, g₁₂, g₁₃, Y)` of `𝒳̄_3` to `(X', g₂₃, Y)`, where
`g₂₃` is `g₁₂⁻¹ g₁₃` and `X'` is `Ad_{g₁₂}⁻¹ X` without the entries below the diagonal. -/
def tripleProj23 (t : T.Point) : ReducedPoint n :=
  .mk (Matrix.of fun i j => if j < i then 0 else
      ((g₁₂ (Q.equiv t).2)⁻¹.val * (Q.equiv t).1.X * (g₁₂ (Q.equiv t).2).val) i j)
    ((g₁₂ (Q.equiv t).2)⁻¹ * (Q.equiv t).1.g) (Q.equiv t).1.Y (fun _ _ h => if_pos h)
    (Q.equiv t).1.strictlyUpper

/-- The point `(X, g₁₂, A)` of `𝒳̄_2`. -/
def triplePair (t : T.Point) (A : strictUpper n) : ReducedPoint n :=
  .mk (Q.equiv t).1.X (g₁₂ (Q.equiv t).2) A.1 (Q.equiv t).1.upper A.2

/-- The projection `π̄₁₂`.  It takes the point `(X, g₁₂, g₁₃, Y)` of `𝒳̄_3` to `(X, g₁₂, Y')`, where
`Y'` is the part of `Ad_{g₂₃} Y` above the diagonal. -/
def tripleProj12 (t : T.Point) : ReducedPoint n :=
  triplePair Q g₁₂ t (zeroFibre (tripleProj23 Q g₁₂ t))

/-- The point `(X, g₁₂, A, g₁₃, Y)` of `𝒳_2`. -/
def lastPoint (t : T.Point) (A : strictUpper n) : (configurationSpace n 2).Point where
  X := (Q.equiv t).1.X
  g := ![g₁₂ (Q.equiv t).2, (Q.equiv t).1.g]
  Y := ![A.1, (Q.equiv t).1.Y]
  Y_strict k i j h := by
    fin_cases k
    exacts [A.2 i j h, (Q.equiv t).1.strictlyUpper i j h]

variable (E E') in
/-- The differential of the product `π̄₁₂^* E ⊗ π̄₂₃^* E'`. -/
def productDiff (t : T.Point) : Module.End ℂ (E.carrier ⊗[ℂ] E'.carrier) :=
  (E.diff ∅ (tripleProj12 Q g₁₂ t)).rTensor E'.carrier +
    TensorProduct.map E.sign (E'.diff ∅ (tripleProj23 Q g₁₂ t))

end Projections

theorem reducedPart_slicePoint (r : ReducedPoint n) (A : strictUpper n) :
    reducedPart (slicePoint r A) = r := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) ?_ rfl
  · show (if j < i then 0 else ((1 : GL (Fin n) ℂ)⁻¹.val * r.X * (1 : GL (Fin n) ℂ).val) i j) = _
    split_ifs with h
    · exact (r.upper h).symm
    · simp
  · show (1 : GL (Fin n) ℂ)⁻¹ * r.g = r.g
    simp

variable (hQ : IsTripleProjection Q g₁₂)

theorem proj12_tripleSlice (q : T.Point × strictUpper n) (A : strictUpper n) :
    (proj12 n).toFun ((tripleSlice hQ).toFun (q, A)) =
      slicePoint (triplePair Q g₁₂ q.1 q.2) A :=
  ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
    (funext fun k => by fin_cases k <;> rfl)

theorem proj23_tripleSlice (q : T.Point × strictUpper n) (A : strictUpper n) :
    (proj23 n).toFun ((tripleSlice hQ).toFun (q, A)) = lastPoint Q g₁₂ q.1 q.2 :=
  ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
    (funext fun k => by fin_cases k <;> rfl)

theorem diff_tripleRestriction (q : (T.Point × strictUpper n) × strictUpper n) :
    (tripleRestriction (convolutionKernel P P') hQ).diff ∅ q =
      (P.diff ∅ (slicePoint (triplePair Q g₁₂ q.1.1 q.1.2) q.2)).rTensor P'.carrier +
        TensorProduct.map P.sign (P'.diff ∅ (lastPoint Q g₁₂ q.1.1 q.1.2)) := by
  refine ((congrFun (congrFun (pull_tripleSlice hQ (convolutionKernel P P').diff) ∅) q).trans
    (FurtherNotions.OblomkovRozansky.diff_convolutionKernel _)).trans ?_
  exact congrArg₂ (fun z z' => (P.diff ∅ z).rTensor P'.carrier +
    TensorProduct.map P.sign (P'.diff ∅ z')) (proj12_tripleSlice hQ q.1 q.2)
      (proj23_tripleSlice hQ q.1 q.2)

/-! ### The retractions -/

/-- The differential of the kernel when only the left factor is contracted. -/
def halfDiff (Q : T.Projection (reducedSpace n)) (g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ)
    (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
    (P' : MixedFactorization (configurationSpace n 2) (potential n))
    (q : T.Point × strictUpper n) : Module.End ℂ (E.carrier ⊗[ℂ] P'.carrier) :=
  (E.diff ∅ (triplePair Q g₁₂ q.1 q.2)).rTensor P'.carrier +
    TensorProduct.map E.sign (P'.diff ∅ (lastPoint Q g₁₂ q.1 q.2))

variable (f : KoszulForm E Finset.univ id P) (f' : KoszulForm E' Finset.univ id P')

theorem isFibreKoszul_left : IsFibreKoszul (prodRing T.ring (strictRing n))
    (fun q => triplePair Q g₁₂ q.1 q.2)
    ((tripleRestriction (convolutionKernel P P') hQ).diff ∅)
    (fun b => (f.lower b).rTensor P'.carrier) fun q => kernelPotential Q q.1 where
  point_mem a ha := (congrArg (· ∈ prodRing T.ring (strictRing n)) (funext fun q => congrArg a
      ((congrArg reducedPart (proj12_tripleSlice hQ q 0)).trans (reducedPart_slicePoint _ _)))).mp
    (comp_prodRing_mem (φ := fun q : T.Point × strictUpper n => (q, (0 : strictUpper n)))
      ((tripleSlice hQ).regular _ ((proj12 n).regular _
        (FurtherNotions.OblomkovRozansky.comp_reducedPart_mem ha))) (fun _ => id)
          fun b _ => Subalgebra.algebraMap_mem _ (b (0 : strictUpper n)))
  diff_mem w := (tripleRestriction (convolutionKernel P P') hQ).homogeneous.regular ∅ w
  diff_diff q w := diff_diff_empty (tripleRestriction (convolutionKernel P P') hQ)
    (const_mem_regularMaps w) q
  anticommute a b w := rTensor_anticommute (f.lower_lower a b) w
  gap q b w := by
    have h := rTensor_add_rTensor (V' := P'.carrier)
      (d' := P'.diff ∅ (lastPoint Q g₁₂ q.1.1 q.1.2)) (f.diff_lower (slicePoint
        (triplePair Q g₁₂ q.1.1 q.1.2) q.2) b) (f.sign_pair (0, Pi.single b 1)) w
    rw [dualMatrix_slicePoint, ← diff_tripleRestriction hQ] at h
    exact h

include f in
/-- The kernel with the values of the left factor only. -/
theorem exists_isRetraction_firstPush : ∃ p j h, IsRetraction (prodRing T.ring (strictRing n))
    ((firstPush (convolutionKernel P P') hQ).diff ∅) (halfDiff Q g₁₂ E P') p j h ∧
    ∀ q u, p q ((firstPush (convolutionKernel P P') hQ).sign u) =
      TensorProduct.map E.sign P'.sign (p q u) := by
  obtain ⟨q, i, hq, hi, hqi, hqD, hqσ⟩ := f.exists_quotient
  set N := Module.finrank ℂ (strictUpper n)
  have hs := pow_apply_pow_apply P'.sign_sign N
  obtain ⟨j, h, r⟩ := (isFibreKoszul_left (P' := P') hQ f).exists_isRetraction
    (q := TensorProduct.map q (P'.sign ^ N)) (i := TensorProduct.map i (P'.sign ^ N))
    (D' := halfDiff Q g₁₂ E P') (TensorProduct.map_surjective hq fun v => ⟨_, hs v⟩)
    (TensorProduct.map_injective_of_flat_flat _ _ hi fun v w h =>
      (hs v).symm.trans ((congrArg _ h).trans (hs w)))
    (fun w => by
      have e : (Finset.univ.toList.map fun b => (f.lower b).rTensor P'.carrier).prod =
          TensorProduct.map (Finset.univ.toList.map f.lower).prod 1 :=
        (prod_map_tensorMap f.lower (fun _ => 1) _).trans (by
          rw [List.map_const', List.prod_replicate, one_pow])
      have h : TensorProduct.map i (P'.sign ^ N) ∘ₗ TensorProduct.map q (P'.sign ^ N) =
          TensorProduct.map (Finset.univ.toList.map f.lower).prod 1 :=
        TensorProduct.ext' fun v v' => by
          rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, hqi, hs]
          rfl
      exact LinearMap.congr_fun (h.trans e.symm) w)
    fun z w => by
      have h := map_left_diff (fun v => hqD (slicePoint (triplePair Q g₁₂ z.1 z.2)
        (zeroFibre (triplePair Q g₁₂ z.1 z.2))) v fun b => (dualMatrix_slicePoint b _ _).trans
          (fibreGap_zeroFibre b _)) hqσ
        (pow_apply_of_anticommute (sign_diff_empty P' (lastPoint Q g₁₂ z.1 z.2)) N)
        (pow_mul_pow_eq_one N (by norm_num)) w
      rw [reducedPart_slicePoint] at h
      exact (congrArg (TensorProduct.map q (P'.sign ^ N)) (LinearMap.congr_fun
        (diff_tripleRestriction hQ (z, zeroFibre (triplePair Q g₁₂ z.1 z.2))) w)).trans h
  refine ⟨_, j, h, r, fun z u => ?_⟩
  set w : P.carrier ⊗[ℂ] P'.carrier := u.1 (zeroFibre (triplePair Q g₁₂ z.1 z.2))
  have e := map_map_sign (τ := P'.sign ^ N) (σ' := P'.sign) (s' := P'.sign) (c' := 1) hqσ
    (fun v => by
      rw [one_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]) w
  refine (map_smul (TensorProduct.map q (P'.sign ^ N)) ((-1 : ℂ) ^ N)
    (TensorProduct.map P.sign P'.sign w)).trans ?_
  rw [e, smul_smul, mul_one, pow_mul_pow_eq_one N (by norm_num), one_smul]
  rfl

include hQ f in
theorem isFibreKoszul_right : IsFibreKoszul T.ring (tripleProj23 Q g₁₂) (halfDiff Q g₁₂ E P')
    (fun b => TensorProduct.map E.sign (f'.lower b)) (kernelPotential Q) := by
  obtain ⟨p, j, h, r, -⟩ := exists_isRetraction_firstPush (P' := P') hQ f
  exact
    { point_mem := fun a ha => (congrArg (· ∈ T.ring) (funext fun t => congrArg (a ∘ reducedPart)
          (proj23_tripleSlice hQ (t, 0) 0))).mp
        (comp_prodRing_mem (φ := fun t : T.Point => ((t, (0 : strictUpper n)), (0 : strictUpper n)))
          ((tripleSlice hQ).regular _ ((proj23 n).regular _
            (FurtherNotions.OblomkovRozansky.comp_reducedPart_mem ha)))
          (fun _ hb => comp_prodRing_mem (φ := fun t : T.Point => (t, (0 : strictUpper n))) hb
            (fun _ => id) fun b _ => Subalgebra.algebraMap_mem _ (b (0 : strictUpper n)))
          fun b _ => Subalgebra.algebraMap_mem _ (b (0 : strictUpper n)))
      diff_mem := r.diff_mem ((firstPush (convolutionKernel P P') hQ).homogeneous.regular ∅)
      diff_diff := r.diff_diff fun q w => diff_diff_empty (firstPush (convolutionKernel P P') hQ)
        (const_mem_regularMaps w) q
      anticommute := fun a b w => map_anticommute (f'.lower_lower a b) w
      gap := fun q b w => map_add_map (f'.diff_lower (lastPoint Q g₁₂ q.1 q.2) b)
        (sign_diff_empty E (triplePair Q g₁₂ q.1 q.2)) E.sign_sign w }

include f f' in
/-- Without the action of the copies of `B`, the kernel of the convolution is `π̄₁₂^* E ⊗ π̄₂₃^* E'`
up to homotopy.  The parity is the other one if the dimension of `𝔫` is odd. -/
theorem exists_isRetraction_reducedKernel : ∃ p j h, IsRetraction T.ring
    ((reducedKernel (convolutionKernel P P') hQ).diff ∅) (productDiff E E' Q g₁₂) p j h ∧
    ∀ t u, p t ((reducedKernel (convolutionKernel P P') hQ).sign u) =
      (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • TensorProduct.map E.sign E'.sign (p t u) := by
  obtain ⟨p, j, h, r, hp⟩ := exists_isRetraction_firstPush (P' := P') hQ f
  have f₂ := isFibreKoszul_right hQ f f'
  obtain ⟨q, i, hq, hi, hqi, hqD, hqσ⟩ := f'.exists_quotient
  set N := Module.finrank ℂ (strictUpper n)
  have hs := pow_apply_pow_apply E.sign_sign N
  obtain ⟨j', h', r'⟩ := f₂.exists_isRetraction (q := q.lTensor E.carrier)
    (i := TensorProduct.map (E.sign ^ N) i) (D' := productDiff E E' Q g₁₂)
    (LinearMap.lTensor_surjective _ hq) (TensorProduct.map_injective_of_flat_flat _ _
      (fun v w h => (hs v).symm.trans ((congrArg _ h).trans (hs w))) hi)
    (fun w => by
      have e : (Finset.univ.toList.map fun b => TensorProduct.map E.sign (f'.lower b)).prod =
          TensorProduct.map (E.sign ^ N) (Finset.univ.toList.map f'.lower).prod :=
        (prod_map_tensorMap (fun _ => E.sign) f'.lower _).trans (by
          rw [List.map_const', List.prod_replicate, Finset.length_toList, Finset.card_univ,
            ← card_root_eq_finrank])
      have h : TensorProduct.map (E.sign ^ N) i ∘ₗ q.lTensor E.carrier =
          TensorProduct.map (E.sign ^ N) (Finset.univ.toList.map f'.lower).prod :=
        TensorProduct.ext' fun v v' => by
          rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul, hqi]
          rfl
      exact LinearMap.congr_fun (h.trans e.symm) w)
    fun t w => lTensor_diff (fun v => hqD (lastPoint Q g₁₂ t (zeroFibre (tripleProj23 Q g₁₂ t))) v
      fun b => fibreGap_zeroFibre b (tripleProj23 Q g₁₂ t)) w
  refine ⟨_, _, _, (r.fibre ((firstPush (convolutionKernel P P') hQ).homogeneous.regular ∅)
    f₂.diff_mem).trans r', fun t u => ?_⟩
  set z := (t, zeroFibre (tripleProj23 Q g₁₂ t))
  refine (congrArg (q.lTensor E.carrier) (hp z (u.1 z.2))).trans ?_
  have e := map_map_sign (q := LinearMap.id) (σ := E.sign) (s := E.sign) (c := 1)
    (fun v => (one_smul ℂ _).symm) hqσ (p z (u.1 z.2))
  rw [one_mul] at e
  exact e

/-! ### The convolution -/

theorem exists_knorrerFunctor_koszulForm
    (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) :
    ∃ P : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj E) ≅ (Quotient.functor _).obj P) ∧
        Nonempty (KoszulForm E Finset.univ id P) :=
  exists_koszulForm Finset.univ isWideClosed_univ entryLocus_univ.symm
    (Finset.compl_univ (α := Root n 1) ▸ upperForm E)
      (upperAdjunction n)

/-- The convolution of two values of the Knörrer functor is its value at the push-forward along
`π̄₁₃` of a kernel on `𝒳̄_3`.  Without the action of the copies of `B`, this kernel is
`π̄₁₂^* E ⊗ π̄₂₃^* E'` up to homotopy and up to a shift of the parity by the dimension of `𝔫`. -/
theorem exists_reducedKernel (hQ : IsTripleProjection Q g₁₂)
    (E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) :
    ∃ K : MixedFactorization T (kernelPotential Q),
      Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj
          (Q.pushObj (F := fun r => -reducedPotential n r) K)) ≅
        (convolution n).obj ((knorrerFunctor n).obj ((Quotient.functor _).obj E),
          (knorrerFunctor n).obj ((Quotient.functor _).obj E'))) ∧
      ∃ p j h, IsRetraction T.ring (K.diff ∅) (productDiff E E' Q g₁₂) p j h ∧
        ∀ t u, p t (K.sign u) = (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) •
          TensorProduct.map E.sign E'.sign (p t u) := by
  obtain ⟨P, ⟨e⟩, ⟨f⟩⟩ := exists_knorrerFunctor_koszulForm E
  obtain ⟨P', ⟨e'⟩, ⟨f'⟩⟩ := exists_knorrerFunctor_koszulForm E'
  obtain ⟨i⟩ := nonempty_knorrerFunctor_reducedKernel hQ P P'
  exact ⟨_, ⟨i ≪≫ (convolution n).mapIso (e.symm.prod e'.symm)⟩,
    exists_isRetraction_reducedKernel hQ f f'⟩

end FurtherTheory
