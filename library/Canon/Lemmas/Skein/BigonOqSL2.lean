/-
The relations of `O_{q²}(SL(2))` among the single arcs of the bigon.
-/
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Skein.BigonCapProduct
import Canon.Lemmas.QuantumGroup.OqSL2.Basic

/-!
# The homomorphism from `O_{q²}(SL(2))` to the stated skein algebra of the bigon

The bigon is the strip `[0, 1] × ℝ`.  Its four single arcs, with the states `(+, +)`, `(+, -)`,
`(-, +)`, `(-, -)` on the left and on the right edge, satisfy in its stated skein algebra the
seven relations of the generators `a`, `b`, `c`, `d` of `O_{q²}(SL(2))` for `q² = r⁴`.  Four of
them are the state exchange relation at the right edge for a product of two single arcs, in
which the class of the arc joined at the right edge is a scalar, the value of a reflected trivial
arc.  The other three are their images under the rotation of the bigon by a half turn, which
exchanges the two edges.  So the generators may be sent to the four arcs.

## Main statements

* `Skein.Bigon.mk_levelTangle_flat_eq_mul`: two flat parallel arcs are a product of single arcs.
* `Skein.Bigon.arcs_mul_arcs_pos_neg`: the state exchange relation for a product of two single
  arcs.
* `Skein.Bigon.exists_algHom_oqSL2_gen`: a homomorphism of algebras from `O_{q²}(SL(2))` that
  sends the four generators to the four single arcs.
* `Skein.Bigon.algHom_signWord`: such a homomorphism sends the word in the generators of two
  sequences of states to the class of the parallel arcs with these states.
* `Skein.Bigon.exists_algHom_oqSL2`: a homomorphism of algebras from `O_{q²}(SL(2))` that sends
  every such word to the class of the parallel arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

open QuantumGroup

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The levels and heights of two flat parallel arcs. -/
theorem flat_two : flat 2 = ![0, 1] := by
  funext j
  fin_cases j <;> simp [flat]

/-- **Two flat arcs are a product.**  The class of two parallel arcs of the bigon, the second
above the first on both edges, is the product of the class of the upper arc and of the class of
the lower arc. -/
theorem mk_levelTangle_flat_eq_mul (a₀ a₁ m₀ m₁ : ℤˣ) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![a₀, a₁] ![m₀, m₁])) =
      arcs R r ![a₁] ![m₁] * arcs R r ![a₀] ![m₀] := by
  have key : ∀ (y : Fin 2 → ℝ) (hy : Function.Injective y)
      (hL : ∀ i j, i ≠ j → 1 ≤ |y i - y j|), y = ![0, 1] →
      levelTangle y y y hy hL hL (endLabels ![a₀, a₁] ![m₀, m₁]) =
        levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![a₀, a₁] ![m₀, m₁]) := by
    rintro y hy hL rfl
    rfl
  have hT : arcs.tangle 1 ![a₀, a₁] ![m₀, m₁] =
      levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
        (endLabels ![a₀, a₁] ![m₀, m₁]) :=
    (arcs_one_eq_levelTangle (n := 2) _ _).trans (key _ _ _ flat_two)
  have e₀ : (fun j : Fin 1 => (![a₀, a₁] : Fin 2 → ℤˣ) j.castSucc) = ![a₀] := by
    funext j
    fin_cases j
    rfl
  have f₀ : (fun j : Fin 1 => (![m₀, m₁] : Fin 2 → ℤˣ) j.castSucc) = ![m₀] := by
    funext j
    fin_cases j
    rfl
  rw [← hT, mk_arcs_one_succ (n := 1), e₀, f₀]
  rfl

/-- **The state exchange relation for a product of two single arcs.**  In the stated skein
algebra of the bigon, the product of the arc with the states `a₁`, `-` and the arc with the
states `a₀`, `+`, the left state first, is `r⁴` times the product of the arcs with the states
`a₁`, `+` and `a₀`, `-`, plus `r⁻¹` times the class of the reflected trivial arc at the left
edge with the state `a₀` on its lower and `a₁` on its higher end. -/
theorem arcs_mul_arcs_pos_neg (a₀ a₁ : ℤˣ) :
    arcs R r ![a₁] ![-1] * arcs R r ![a₀] ![1] =
      ((r ^ 4 : Rˣ) : R) • (arcs R r ![a₁] ![1] * arcs R r ![a₀] ![-1]) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (reflectedCapTangle fun b => bif b then a₁ else a₀) := by
  have h := mk_levelTangle_pos_neg R r separated_flat₂ a₀ a₁
  rw [mk_levelTangle_flat_eq_mul, mk_levelTangle_flat_eq_mul,
    StatedSkein.mk_eq_of_isotopic (isotopic_joinedTangle_reflectedCapTangle _)] at h
  exact h

/-- **The relations of `O_{q²}(SL(2))` among the single arcs of the bigon.**  There is a
homomorphism of algebras from `O_{q²}(SL(2))`, `q² = r⁴`, to the stated skein algebra of the
bigon that sends the generators `a`, `b`, `c`, `d` to the single arcs with the states `(+, +)`,
`(+, -)`, `(-, +)`, `(-, -)`, the left state first. -/
theorem exists_algHom_oqSL2_gen :
    ∃ ψ : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r,
      ψ OqSL2.a = arcs R r ![1] ![1] ∧ ψ OqSL2.b = arcs R r ![1] ![-1] ∧
        ψ OqSL2.c = arcs R r ![-1] ![1] ∧ ψ OqSL2.d = arcs R r ![-1] ![-1] := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_rotate R r
  set a := arcs R r ![1] ![1] with ha
  set b := arcs R r ![1] ![-1] with hb
  set c := arcs R r ![-1] ![1] with hc
  set d := arcs R r ![-1] ![-1] with hd
  have hρa : ρ a = a := hρ 1 1
  have hρb : ρ b = c := hρ 1 (-1)
  have hρc : ρ c = b := hρ (-1) 1
  have hρd : ρ d = d := hρ (-1) (-1)
  have e5 : ((r⁻¹ : Rˣ) : R) * ((r ^ 5 : Rˣ) : R) = ((r ^ 4 : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    rw [pow_succ' r 4, inv_mul_cancel_left]
  have e1 : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  -- the four state exchange relations at the right edge
  have hba : b * a = ((r ^ 4 : Rˣ) : R) • (a * b) := by
    have h := arcs_mul_arcs_pos_neg R r 1 1
    rwa [mk_reflectedCapTangle_same R r _ rfl, smul_zero, add_zero] at h
  have hdc : d * c = ((r ^ 4 : Rˣ) : R) • (c * d) := by
    have h := arcs_mul_arcs_pos_neg R r (-1) (-1)
    rwa [mk_reflectedCapTangle_same R r _ rfl, smul_zero, add_zero] at h
  have hda : d * a = ((r ^ 4 : Rˣ) : R) • (c * b) + 1 := by
    have h := arcs_mul_arcs_pos_neg R r 1 (-1)
    rwa [mk_reflectedCapTangle_neg_pos R r _ rfl rfl, smul_smul, e1, one_smul] at h
  have hbc' : b * c = ((r ^ 4 : Rˣ) : R) • (a * d) - ((r ^ 4 : Rˣ) : R) • 1 := by
    have h := arcs_mul_arcs_pos_neg R r (-1) 1
    rwa [mk_reflectedCapTangle_pos_neg R r _ rfl rfl, smul_neg, smul_smul, e5, ← sub_eq_add_neg]
      at h
  -- their images under the rotation of the bigon
  have hca : c * a = ((r ^ 4 : Rˣ) : R) • (a * c) := by
    have h := congrArg ρ hba
    rwa [map_mul, map_smul, map_mul, hρa, hρb] at h
  have hdb : d * b = ((r ^ 4 : Rˣ) : R) • (b * d) := by
    have h := congrArg ρ hdc
    rwa [map_mul, map_smul, map_mul, hρc, hρd] at h
  have hda' : d * a = ((r ^ 4 : Rˣ) : R) • (b * c) + 1 := by
    have h := congrArg ρ hda
    rwa [map_mul, map_add, map_smul, map_mul, map_one, hρa, hρb, hρc, hρd] at h
  have hbc : b * c = c * b := by
    have h : ((r ^ 4 : Rˣ) : R) • (b * c) = ((r ^ 4 : Rˣ) : R) • (c * b) :=
      add_right_cancel (hda'.symm.trans hda)
    have h' := congrArg (fun x => (((r ^ 4)⁻¹ : Rˣ) : R) • x) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h'
  have had : a * d - (((r ^ 4)⁻¹ : Rˣ) : R) • (b * c) = 1 := by
    rw [hbc', smul_sub, smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul]
    abel
  refine ⟨OqSL2.lift (r ^ 4) a b c d ?_ ?_ ?_ ?_ hbc ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [Units.smul_def]; exact hca
  · rw [Units.smul_def]; exact hdb
  · rw [Units.smul_def]; exact hba
  · rw [Units.smul_def]; exact hdc
  · rw [Units.smul_def]; exact had
  · rw [Units.smul_def, hda]; abel
  · exact OqSL2.lift_a ..
  · exact OqSL2.lift_b ..
  · exact OqSL2.lift_c ..
  · exact OqSL2.lift_d ..

/-- A homomorphism from `O_{q²}(SL(2))` that sends the four generators to the four single arcs
sends the word in the generators of two sequences of states, the top arc first, to the class of
the parallel arcs with these states, a higher arc ending higher on both edges. -/
theorem algHom_signWord (ψ : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r)
    (hψ : ψ OqSL2.a = arcs R r ![1] ![1] ∧ ψ OqSL2.b = arcs R r ![1] ![-1] ∧
      ψ OqSL2.c = arcs R r ![-1] ![1] ∧ ψ OqSL2.d = arcs R r ![-1] ![-1])
    {n : ℕ} (η μ : Fin n → ℤˣ) : ψ (OqSL2.signWord η μ) = arcs R r η μ := by
  have hone : ∀ s t : ℤˣ, ψ (OqSL2.signGen s t) =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t]) := by
    intro s t
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · exact hψ.1
    · exact hψ.2.1
    · exact hψ.2.2.1
    · exact hψ.2.2.2
  rw [arcs]
  induction n with
  | zero =>
    rw [arcs_zero, OqSL2.signWord_zero, ← StatedSkein.one_def, map_one]
  | succ n ih =>
    rw [mk_arcs_one_succ, OqSL2.signWord_succ, map_mul, hone, ih]

/-- **The homomorphism from `O_{q²}(SL(2))` to the stated skein algebra of the bigon.**  There
is a homomorphism of algebras from `O_{q²}(SL(2))`, `q² = r⁴`, to the stated skein algebra of the
bigon that sends the word in the generators of two sequences of states `η`, `μ` to the class of
the parallel arcs with the states `η` on the left and `μ` on the right. -/
theorem exists_algHom_oqSL2 :
    ∃ ψ : OqSL2 R (r ^ 4) →ₐ[R] StatedSkein orientation R r,
      ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ψ (OqSL2.signWord η μ) = arcs R r η μ := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_oqSL2_gen R r
  exact ⟨ψ, fun n η μ => algHom_signWord R r ψ hψ η μ⟩

end Bigon

end Skein
