/-
A ribbon structure on an Ising category makes it a modular category.
-/
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Ribbon structures on Ising categories

Let `C` be a pre-modular category over an algebraically closed field `k` with the Ising fusion
rules (`TensorCat.IsIsing`).

* `TensorCat.IsPremodular.premodularDim_eq_four`: `C` has dimension `4`, and `2` is not zero
  in `k`.
* `TensorCat.IsPremodular.isModular_of_isIsing`: `C` is modular (Drinfeld, Gelaki, Nikshych
  and Ostrik, Corollary B.12).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A pre-modular category with the Ising fusion rules has dimension `4`, and its ground field
does not have characteristic two. -/
theorem IsPremodular.premodularDim_eq_four (h : IsPremodular k θ) (hI : IsIsing C) :
    premodularDim k θ = 4 ∧ (2 : k) ≠ 0 := by
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  obtain ⟨h1, δ, X, hδ, hX, hδ1, hall, ⟨e⟩, -, -, b, ⟨hb⟩, ⟨i⟩⟩ := hI
  have d1 : ribbonScalarDim k θ (𝟙_ C) = 1 := h.2.1.ribbonScalarDim_unit k (id_nonzero _)
  have dδ : ribbonScalarDim k θ δ ^ 2 = 1 := by
    rw [sq, ← h.2.1.ribbonScalarDim_tensor k hU, ribbonScalarDim_eq_of_iso k θ e, d1]
  have dX : ribbonScalarDim k θ X ^ 2 = 1 + ribbonScalarDim k θ δ := by
    have hs := ribbonDim_eq_sum_of_decomposition θ Finset.univ (X := b.pt)
      (Bool.rec (𝟙_ C) δ) (Bool.rec b.fst b.snd) (Bool.rec b.inl b.inr)
      (by rw [Fintype.sum_bool, add_comm]; exact Limits.IsBilimit.binary_total hb) (by rintro (_ | _) _ <;> simp)
    rw [sq, ← h.2.1.ribbonScalarDim_tensor k hU, ribbonScalarDim_eq_of_iso k θ i, ← d1,
      ribbonScalarDim, hs, endScalar_sum hU, Fintype.sum_bool, add_comm]
    rfl
  have hX0 : ribbonScalarDim k θ X ≠ 0 := ribbonScalarDim_ne_zero k θ X
  have dδ1 : ribbonScalarDim k θ δ = 1 := by
    refine (sq_eq_one_iff.mp dδ).resolve_right fun h' => hX0 ?_
    rw [h', add_neg_cancel] at dX
    exact pow_eq_zero_iff two_ne_zero |>.mp dX
  have d2 : ribbonScalarDim k θ X ^ 2 = 2 := by rw [dX, dδ1, one_add_one_eq_two]
  have hne : ribbonScalarDim k θ X ^ 2 ≠ 1 := by
    rw [d2]
    exact fun h' => one_ne_zero (α := k) (by linear_combination h')
  have hX1 : IsEmpty (X ≅ 𝟙_ C) := ⟨fun j => hne (by
    rw [ribbonScalarDim_eq_of_iso k θ j, d1, one_pow])⟩
  have hXδ : IsEmpty (X ≅ δ) := ⟨fun j => hne (by rw [ribbonScalarDim_eq_of_iso k θ j, dδ])⟩
  have hS : ∀ j, Simple ((![𝟙_ C, δ, X] : Fin 3 → C) j) := by
    intro j
    fin_cases j <;> assumption
  refine ⟨?_, ?_⟩
  · rw [h.premodularDim_eq, premodularDimAux_eq_sum_of_complete k ![𝟙_ C, δ, X] ?_ ?_]
    · simp only [Fin.sum_univ_three, Matrix.cons_val, d1, dδ, d2]
      norm_num
    · rintro a c ⟨j⟩
      fin_cases a <;> fin_cases c <;> first
        | rfl
        | exact (hδ1.false j).elim
        | exact (hδ1.false j.symm).elim
        | exact (hX1.false j).elim
        | exact (hX1.false j.symm).elim
        | exact (hXδ.false j).elim
        | exact (hXδ.false j.symm).elim
    · intro Y hY
      rcases hall Y hY with hY | hY | hY
      exacts [⟨0, hY⟩, ⟨1, hY⟩, ⟨2, hY⟩]
  · rw [← d2]
    exact pow_ne_zero 2 hX0

/-- **An Ising category with a braiding and a ribbon structure is modular** (Drinfeld, Gelaki,
Nikshych and Ostrik, Corollary B.12): the S-matrix of a pre-modular category with the Ising
fusion rules is non-degenerate. -/
theorem IsPremodular.isModular_of_isIsing (h : IsPremodular k θ) (hI : IsIsing C) :
    IsModular k θ := by
  have := h.1
  obtain ⟨h4, h2⟩ := h.premodularDim_eq_four hI
  have : NeZero (2 : k) := ⟨h2⟩
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mpr
      ⟨?_, hasTrivialMugerCenter_of_isIsing k hI⟩
  rw [h4, show (4 : k) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

end TensorCat
