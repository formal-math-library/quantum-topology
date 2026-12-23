import Canon.QuantumGroup.UhRMatrix
import Canon.Hadic.Module
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Lemmas.QuantumGroup.UhTensorRep

/-!
# The universal R-matrix on the tensor square of a highest weight vector

For a topologically free module `V[[h]]` of a `k⟦X⟧`-algebra `A`, the elements of `A` act on the
`k⟦X⟧`-module `V[[h]]` (`Hadic.TopologicallyFreeModule.rep`) and the elements of the completed
tensor square act on `(V ⊗ W)[[h]]` (`Hadic.TopologicallyFreeModule.rep₂`); a pure tensor acts on
the tensor product of two formal vectors factor by factor.

For the `h`-adic quantum group and a formal vector `m` of integral weight `n` killed by the root
vectors `E_r` of a word, the Cartan part of the universal R-matrix multiplies `m ⊗ m` by
`exp (h s ∑ d_i c_ij d_j n_i n_j)` and the root part fixes `m ⊗ v`; so the universal R-matrix and
its flip multiply `m ⊗ m` by `exp (-t h ∑ d_i c_ij d_j n_i n_j)`
(`QuantumGroup.UhB.rep₂_rMatrix_apply`).
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace TopologicallyFreeModule

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The action of an element of `A` on the `k⟦X⟧`-module `V[[h]]` of a topologically free
module. -/
noncomputable def rep (Y : TopologicallyFreeModule k A) :
    A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (FormalHom.Series Y.V) :=
  (FormalHom.Series.endAlgEquiv (k := k) (V := Y.V)).toAlgHom.comp Y.ρ

/-- The action of an element of `A ⊗̂ A` on `(V ⊗ W)[[h]]`. -/
noncomputable def rep₂ (Y Z : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (FormalHom.Series (Y.V ⊗[k] Z.V)) :=
  (FormalHom.Series.endAlgEquiv (k := k) (V := Y.V ⊗[k] Z.V)).toAlgHom.comp (tensorAction Y Z)

/-- The constant term of the image of a formal vector under an element of the algebra is the
image of its constant term under the constant term of the action. -/
theorem coeff_zero_rep (Y : TopologicallyFreeModule k A) (a : A) (v : FormalHom.Series Y.V) :
    (Y.rep a v).coeff 0 =
      constantCoeff (FormalSeries.toPowerSeries (Y.ρ a)) (v.coeff 0) :=
  FormalHom.Series.coeff_zero_endEquiv _ v

/-- A pure tensor `a ⊗̂ b` acts on the tensor product of two formal vectors factor by
factor. -/
theorem rep₂_tmul (Y Z : TopologicallyFreeModule k A) (a b : A) (v : FormalHom.Series Y.V)
    (w : FormalHom.Series Z.V) :
    rep₂ Y Z (tmul k a b) (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k (Y.rep a v) (Z.rep b w) := by
  change FormalHom.Series.endAlgEquiv (tensorAction Y Z (tmul k a b))
      (FormalHom.Series.tmul k v w) =
    FormalHom.Series.tmul k (FormalHom.Series.endAlgEquiv (Y.ρ a) v)
      (FormalHom.Series.endAlgEquiv (Z.ρ b) w)
  rw [tensorAction_tmul, FormalHom.Series.endAlgEquiv_apply, map_mul,
    FormalSeries.toPowerSeries_map, FormalSeries.toPowerSeries_map]
  exact FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul _ _ v w

/-- If `a i` acts on `v` by the scalar `μ i` and `b j` acts on `w` by the scalar `ν j`, then
`r • ∑ i, ∑ j, c i j • a i ⊗̂ b j` acts on `v ⊗ w` by the scalar
`r * ∑ i, ∑ j, c i j * (μ i * ν j)`. -/
theorem rep₂_smul_sum_tmul_apply {ι κ : Type*} (Y Z : TopologicallyFreeModule k A) (r : k⟦X⟧)
    (s : Finset ι) (u : Finset κ) (c : ι → κ → k⟦X⟧) (a : ι → A) (b : κ → A)
    {v : FormalHom.Series Y.V} {w : FormalHom.Series Z.V} {μ : ι → k⟦X⟧} {ν : κ → k⟦X⟧}
    (ha : ∀ i ∈ s, Y.rep (a i) v = μ i • v) (hb : ∀ j ∈ u, Z.rep (b j) w = ν j • w) :
    rep₂ Y Z (r • ∑ i ∈ s, ∑ j ∈ u, c i j • tmul k (a i) (b j)) (FormalHom.Series.tmul k v w) =
      (r * ∑ i ∈ s, ∑ j ∈ u, c i j * (μ i * ν j)) • FormalHom.Series.tmul k v w := by
  rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, mul_smul, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, LinearMap.smul_apply, rep₂_tmul, ha i hi, hb j hj, FormalHom.Series.smul_tmul,
    FormalHom.Series.tmul_smul, smul_smul, smul_smul, mul_assoc]

/-- A `q`-exponential of a multiple of `h` of `a ⊗̂ b` fixes `v ⊗ w` when `a` kills `v`. -/
theorem rep₂_qExp_smul_tmul_apply_of_left (Y Z : TopologicallyFreeModule k A) (p : k⟦X⟧)
    {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') (a b : A) {v : FormalHom.Series Y.V}
    (ha : Y.rep a v = 0) (w : FormalHom.Series Z.V) :
    rep₂ Y Z (qExp k p (c • tmul k a b)) (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k v w := by
  obtain ⟨c', rfl⟩ := hc
  refine qExp_apply_eq_self (rep₂ Y Z) p ⟨c' • tmul k a b, mul_smul _ _ _⟩ ?_
  rw [map_smul, LinearMap.smul_apply, rep₂_tmul, ha,
    ← zero_smul k⟦X⟧ (0 : FormalHom.Series Y.V), FormalHom.Series.smul_tmul, zero_smul,
    smul_zero]

/-- A `q`-exponential of a multiple of `h` of `a ⊗̂ b` fixes `v ⊗ w` when `b` kills `w`. -/
theorem rep₂_qExp_smul_tmul_apply_of_right (Y Z : TopologicallyFreeModule k A) (p : k⟦X⟧)
    {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') (a b : A) (v : FormalHom.Series Y.V)
    {w : FormalHom.Series Z.V} (hb : Z.rep b w = 0) :
    rep₂ Y Z (qExp k p (c • tmul k a b)) (FormalHom.Series.tmul k v w) =
      FormalHom.Series.tmul k v w := by
  obtain ⟨c', rfl⟩ := hc
  refine qExp_apply_eq_self (rep₂ Y Z) p ⟨c' • tmul k a b, mul_smul _ _ _⟩ ?_
  rw [map_smul, LinearMap.smul_apply, rep₂_tmul, hb,
    ← zero_smul k⟦X⟧ (0 : FormalHom.Series Z.V), FormalHom.Series.tmul_smul, zero_smul,
    smul_zero]

/-- A product of elements of `A ⊗̂ A` each of which fixes a vector fixes that vector. -/
theorem rep₂_list_prod_apply_eq_self (Y Z : TopologicallyFreeModule k A)
    (l : List (completedTensor k A A)) (u : FormalHom.Series (Y.V ⊗[k] Z.V))
    (h : ∀ x ∈ l, rep₂ Y Z x u = u) : rep₂ Y Z l.prod u = u := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, map_mul, Module.End.mul_apply,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), h x List.mem_cons_self]

end TopologicallyFreeModule

end Hadic

namespace QuantumGroup

namespace UhB

open Hadic Hadic.TopologicallyFreeModule

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] [CharZero K]
  (C : CartanDatum I) (t : K⟦X⟧) (Y : TopologicallyFreeModule K (UhB K C t))

/-- On the tensor square of a formal vector of integral weight `n`, the Cartan part
`exp (h s ∑ d_i c_ij d_j H_i ⊗ H_j)` of the universal R-matrix and its flip act by the scalar
`exp (h s ∑ d_i c_ij d_j n_i n_j)`. -/
theorem rep₂_cartan_apply (s : K⟦X⟧) {m : FormalHom.Series Y.V} (n : I → ℤ)
    (hH : ∀ i, Y.rep (H K C t i) m = (n i : K⟦X⟧) • m) :
    rep₂ Y Y (rMatrix.cartan K C t s) (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * s * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j))) •
          FormalHom.Series.tmul K m m ∧
      rep₂ Y Y (completedTensorComm K _ _ (rMatrix.cartan K C t s))
          (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * s * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j))) •
          FormalHom.Series.tmul K m m := by
  have hX : ∃ y : completedTensor K (UhB K C t) (UhB K C t),
      (X * s : K⟦X⟧) • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) •
          Hadic.tmul K (H K C t i) (H K C t j) = (X : K⟦X⟧) • y :=
    ⟨_, mul_smul _ _ _⟩
  have hc : constantCoeff (X * s * PowerSeries.C (algebraMap ℚ K
      (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j)) : K⟦X⟧) = 0 := by
    rw [map_mul, map_mul, constantCoeff_X, zero_mul, zero_mul]
  have hs : ((X * s : K⟦X⟧) * ∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) *
        ((n i : K⟦X⟧) * (n j : K⟦X⟧))) =
      X * s * PowerSeries.C (algebraMap ℚ K
        (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j)) := by
    simp only [map_sum, map_mul, map_intCast, mul_assoc]
  have hs' : ((X * s : K⟦X⟧) * ∑ j, ∑ i,
      (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) *
        ((n j : K⟦X⟧) * (n i : K⟦X⟧))) =
      X * s * PowerSeries.C (algebraMap ℚ K
        (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j)) := by
    rw [← hs, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_comm (n j : K⟦X⟧)]
  have hflip : completedTensorComm K (UhB K C t) (UhB K C t) ((X * s : K⟦X⟧) • ∑ i, ∑ j,
      (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) •
        Hadic.tmul K (H K C t i) (H K C t j)) =
      (X * s : K⟦X⟧) • ∑ j, ∑ i,
        (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) •
          Hadic.tmul K (H K C t j) (H K C t i) := by
    rw [Finset.sum_comm]
    simp only [map_smul, map_sum, completedTensorComm_tmul]
  refine ⟨exp_apply_eq_smul (rep₂ Y Y) hX hc ?_, ?_⟩
  · rw [rep₂_smul_sum_tmul_apply Y Y _ _ _ _ _ _ (fun i _ => hH i) (fun j _ => hH j), hs]
  · rw [rMatrix.cartan, map_exp K (completedTensorComm K (UhB K C t) (UhB K C t)) hX]
    have hX' : ∃ y : completedTensor K (UhB K C t) (UhB K C t),
        completedTensorComm K (UhB K C t) (UhB K C t) ((X * s : K⟦X⟧) • ∑ i, ∑ j,
          (PowerSeries.C (algebraMap ℚ K (C.d i * rMatrix.invPairing C i j * C.d j)) : K⟦X⟧) •
            Hadic.tmul K (H K C t i) (H K C t j)) = (X : K⟦X⟧) • y := by
      obtain ⟨y, hy⟩ := hX
      exact ⟨completedTensorComm K (UhB K C t) (UhB K C t) y, by rw [hy, map_smul]⟩
    refine exp_apply_eq_smul (rep₂ Y Y) hX' hc ?_
    rw [hflip, rep₂_smul_sum_tmul_apply Y Y _ _ _ _ _ _ (fun i _ => hH i) (fun j _ => hH j), hs']

omit [Fintype I] in
/-- If the root vectors `E_r` of a word kill the formal vector `m`, the root part of the
universal R-matrix along that word fixes `m ⊗ v`, and its flip fixes `v ⊗ m`. -/
theorem rep₂_quasi_apply (w : List I) {m : FormalHom.Series Y.V}
    (hE : ∀ r : Fin w.length, Y.rep (rootVectorE (q K (-t)) C (E K C t) (F K C t)
      (fun i => (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t))
      (fun i => ((UhB.K K C t i : (UhB K C t)ˣ) : UhB K C t)) w r) m = 0)
    (v : FormalHom.Series Y.V) :
    rep₂ Y Y (rMatrix.quasi K C t w) (FormalHom.Series.tmul K m v) =
        FormalHom.Series.tmul K m v ∧
      rep₂ Y Y (completedTensorComm K _ _ (rMatrix.quasi K C t w))
          (FormalHom.Series.tmul K v m) = FormalHom.Series.tmul K v m := by
  constructor
  · refine rep₂_list_prod_apply_eq_self Y Y _ _ fun x hx => ?_
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact rep₂_qExp_smul_tmul_apply_of_left Y Y _
      (exists_q_pow_sub_inv_eq K (-t) (C.d (w.get r))) _ _ (hE r) v
  · rw [rMatrix.quasi, map_list_prod, List.map_ofFn]
    refine rep₂_list_prod_apply_eq_self Y Y _ _ fun x hx => ?_
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq K (-t) (C.d (w.get r))
    rw [Function.comp_apply, map_qExp K (completedTensorComm K (UhB K C t) (UhB K C t)) _
      (isUnit_prod_sum_range_q_pow K (-t) _)
      ⟨c' • Hadic.tmul K _ _, by rw [hc', mul_smul]⟩, map_smul, completedTensorComm_tmul]
    exact rep₂_qExp_smul_tmul_apply_of_right Y Y _ ⟨c', hc'⟩ _ _ v (hE r)

/-- The universal R-matrix along a word and its flip multiply the tensor square of a formal
vector `m` of integral weight `n` killed by the root vectors `E_r` of the word by the scalar
`exp (-t h ∑ d_i c_ij d_j n_i n_j)`. -/
theorem rep₂_rMatrix_apply (w : List I) {m : FormalHom.Series Y.V} (n : I → ℤ)
    (hH : ∀ i, Y.rep (H K C t i) m = (n i : K⟦X⟧) • m)
    (hE : ∀ r : Fin w.length, Y.rep (rootVectorE (q K (-t)) C (E K C t) (F K C t)
      (fun i => (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t))
      (fun i => ((UhB.K K C t i : (UhB K C t)ˣ) : UhB K C t)) w r) m = 0) :
    rep₂ Y Y (rMatrix.quasi K C t w * rMatrix.cartan K C t (-t))
          (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j))) •
          FormalHom.Series.tmul K m m ∧
      rep₂ Y Y (completedTensorComm K _ _ (rMatrix.quasi K C t w * rMatrix.cartan K C t (-t)))
          (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * n i * n j))) •
          FormalHom.Series.tmul K m m := by
  obtain ⟨hc, hc'⟩ := rep₂_cartan_apply C t Y (-t) n hH
  obtain ⟨hq, hq'⟩ := rep₂_quasi_apply C t Y w hE m
  constructor
  · rw [map_mul, Module.End.mul_apply, hc, map_smul, hq]
  · rw [map_mul, map_mul, Module.End.mul_apply, hc', map_smul, hq']

end UhB

end QuantumGroup
