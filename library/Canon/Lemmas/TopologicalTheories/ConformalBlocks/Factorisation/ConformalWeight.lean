/-
The conformal weight of the highest vector of an integrable module of affine `sl N`.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule
import Canon.Lemmas.ConformalBlock.Sugawara.SpecialLinear
import Canon.Lemmas.ConformalBlock.Sewing.SpecialLinearDual

/-!
# Conformal weights

On a highest vector of weight `w` and level `K` the Sugawara operator `L 0` is the number
`(w, w + 2ρ) / (2 (K + N))`.  It is written in the coordinates `l` of the weight along the
diagonal, `l i - l (i + 1) = w i` and `∑ l i = 0`, in which `(w, w + 2ρ)` is
`∑ l i ^ 2 + ∑_{i < j} (l i - l j)`.

## Main results

* `FarTopology.ConformalBlocks.sugawara_zero_highestVector`.
* `FarTopology.ConformalBlocks.sugawara_zero_highestVector_slTwo`: `a (a + 2) / (4 (K + 2))`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs (K : ℂ) M}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ (sl (Fin (n + 2)) ℂ))

/-- **The conformal weight of a highest vector.** -/
theorem sugawara_zero_highestVector
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hκn : κ.Nondegenerate)
    {a : Fin (n + 1) → ℕ} {v : M} (h : IsIntegrableModule ρ a v) (hρ : IsSmoothModule ρ)
    (l : Fin (n + 2) → ℂ) (hl : ∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i)
    (hl0 : ∑ i, l i = 0) :
    (currents ρ hρ).sugawara hκn b hκs ((n + 2 : ℕ) : ℂ) 0 v =
      ((2 * ((K : ℂ) + (n + 2 : ℕ)))⁻¹ *
        ∑ i, (l i ^ 2 + ∑ j ∈ Finset.univ.filter (i < ·), (l i - l j))) • v := by
  obtain rfl : κ = (sl (Fin (n + 2)) ℂ).matrixTraceForm :=
    LinearMap.ext fun X => LinearMap.ext fun Y =>
      (htr X Y).trans (LieSubalgebra.matrixTraceForm_apply ..).symm
  set J := currents ρ hρ
  have hkill : ∀ m, 0 < m → ∀ x, J.mode m x v = 0 := fun m hm x =>
    h.pos _ x fun j hj => HahnSeries.coeff_single_of_ne ((hj.trans_lt hm).ne)
  have hmode : ∀ x, J.mode 0 x = ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) := modeMap_zero_apply ρ
  let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] M := (LinearMap.applyₗ v).comp (J.mode 0)
  let T' : sl (Fin (n + 2)) ℂ →ₗ[ℂ] M := (diagonalForm l).smulRight v
  have hle : diagonalPart (n + 2) ≤ LinearMap.eqLocus T T' :=
    diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      change J.mode 0 _ v = diagonalForm l _ • v
      rw [hmode, h.weight i, diagonalForm_singleSubSingle, hl]))
  have hdiag : ∀ i, J.mode 0 (slProjection (Matrix.single i i 1)) v = l i • v := fun i => by
    have hmem : slProjection (Matrix.single i i (1 : ℂ)) ∈ diagonalPart (n + 2) :=
      fun p q hpq => by simp [slProjection, Matrix.single_apply, hpq]; grind
    refine (hle hmem).trans ?_
    change diagonalForm l _ • v = _
    congr 1
    simp [diagonalForm, slProjection, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hl0]
  have hcas := sum_apply_highestWeight (J.mode 0) (fun x y => by simpa using J.commutator 0 0 x y)
    (v := v) (l := l)
    (fun i j hij => by
      have he : slProjection (Matrix.single i j (1 : ℂ)) = single i j hij.ne (1 : ℂ) :=
        Subtype.ext (by simp [slProjection, Matrix.trace_single_eq_of_ne _ _ _ hij.ne])
      rw [hmode, he]
      exact h.upper i j hij.ne hij) hdiag b
  rw [J.sugawara_zero_apply hκn b hκs hkill, hcas, smul_smul]

/-- For `sl 2` the conformal weight of the weight `a` is `a (a + 2) / (4 (K + 2))`. -/
theorem sugawara_zero_highestVector_slTwo {κ : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ)}
    {hκ : κ.lieInvariant (sl (Fin 2) ℂ)} {hκs : κ.IsSymm}
    (htr : ∀ X Y : sl (Fin 2) ℂ, κ X Y = (X.1 * Y.1).trace) (hκn : κ.Nondegenerate)
    {ρ : LevelModule hκ hκs (K : ℂ) M} {a : Fin 1 → ℕ} {v : M} (h : IsIntegrableModule ρ a v)
    (hρ : IsSmoothModule ρ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (sl (Fin 2) ℂ)) :
    (currents ρ hρ).sugawara hκn b hκs (2 : ℂ) 0 v =
      ((a 0 : ℂ) * ((a 0 : ℂ) + 2) / (4 * ((K : ℂ) + 2))) • v := by
  have hl : ∀ i : Fin 1, (![(a 0 : ℂ) / 2, -((a 0 : ℂ) / 2)]) i.castSucc -
      ![(a 0 : ℂ) / 2, -((a 0 : ℂ) / 2)] i.succ = a i := fun i => by
    fin_cases i
    simp
  have hw := sugawara_zero_highestVector (n := 0) b htr hκn h hρ _ hl (by simp)
  simp only [Nat.cast_ofNat, zero_add] at hw
  rw [hw, Fin.sum_univ_two]
  congr 1
  have h2 : (K : ℂ) + 2 ≠ 0 := by exact_mod_cast ((Nat.succ_pos _).ne' : K + 2 ≠ 0)
  rw [show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide,
    show Finset.univ.filter ((1 : Fin 2) < ·) = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

end FarTopology.ConformalBlocks
