/-
Generation of the metaplectic fusion categories by the object `X`.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Metaplectic.FusionRules
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Retract

/-!
# With the fusion rules of `SO(N)₂` the object `X` generates

Let a fusion category over `ℂ` realise the fusion rules of `SO(N)₂` for an odd `N > 1`, and let
`X` be the object labelled `X 0`.  Every simple object is a retract of a tensor power of `X`:
the unit object is the power `0`; `X` is a summand of `X ⊗ 𝟙`, every `Y i` of `X ⊗ X`, the
second object `X 1` of `X ⊗ Y 1`, and `Z` of `X ⊗ X 1`.

## Main results

* `TensorCat.RealisesFusionRules.nonempty_retract_tensor`: a labelled object that occurs in the
  product of two labelled objects is a retract of that product.
* `Metaplectic.exists_retract_tensorPow_of_hasFusionRules`: every simple object is a retract of a
  tensor power of `X`.
-/

namespace TensorCat.RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C] {ι : Type t} [Zero ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- In a semisimple locally finite category over an algebraically closed field that realises the
fusion rules `N`, a labelled object that occurs in the product of two labelled objects is a
retract of that product. -/
theorem nonempty_retract_tensor (h : RealisesFusionRules k N L) {i j l : ι} (hl : N i j l ≠ 0) :
    Nonempty (Retract (L l) (L i ⊗ L j)) := by
  obtain ⟨n, c, b, -, ⟨e⟩, hc⟩ := h.exists_bicone i j
  have hne : Nonempty {a // c a = l} := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hl (by rw [← hc l, Nat.card_of_isEmpty])
  obtain ⟨⟨a, rfl⟩⟩ := hne
  exact ⟨⟨b.ι a ≫ e.inv, e.hom ≫ b.π a, by simp⟩⟩

end TensorCat.RealisesFusionRules

namespace Metaplectic

open CategoryTheory MonoidalCategory TensorCat

/-- Every object `Y i` occurs in the product `X 0 ⊗ X 0`. -/
theorem fusionCoeff_X_X_Y_ne_zero (N i : ℕ) {hN : Odd N} (hi : IsIndex N i) :
    fusionCoeff N (hN := hN) (Label.X 0) (Label.X 0) (Label.Y i hi) ≠ 0 := by
  have hmem : Label.Y i hi ∈ allY N (hN := hN) := by
    refine Multiset.mem_sum.2 ⟨i, Finset.mem_Icc.2 hi, ?_⟩
    rw [yOf, dif_pos hi]
    exact Multiset.mem_singleton_self _
  rw [fusionCoeff, Multiset.count_ne_zero]
  simp [fusion, hmem]

/-- The object `X 1` occurs in the product `X 0 ⊗ Y i`. -/
theorem fusionCoeff_X_Y_X_ne_zero (N i : ℕ) {hN : Odd N} (hi : IsIndex N i) :
    fusionCoeff N (hN := hN) (Label.X 0) (Label.Y i hi) (Label.X 1) ≠ 0 := by
  rw [fusionCoeff, Multiset.count_ne_zero]
  simp [fusion]

/-- The object `Z` occurs in the product `X 0 ⊗ X 1`. -/
theorem fusionCoeff_X_X_Z_ne_zero (N : ℕ) {hN : Odd N} :
    fusionCoeff N (hN := hN) (Label.X 0) (Label.X 1) Label.Z ≠ 0 := by
  rw [fusionCoeff, Multiset.count_ne_zero]
  simp [fusion]

/-- The object `X 0` occurs in the product `X 0 ⊗ one`. -/
theorem fusionCoeff_X_one_X_ne_zero (N : ℕ) {hN : Odd N} :
    fusionCoeff N (hN := hN) (Label.X 0) Label.one (Label.X 0) ≠ 0 := by
  rw [fusionCoeff, Multiset.count_ne_zero]
  simp [fusion]

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- If the object labelled `b` is a retract of a tensor power of `X` and the label `c` occurs in
the product `X 0 ⊗ b`, then the object labelled `c` is a retract of the next tensor power. -/
theorem exists_retract_tensorPow_of_fusionCoeff_ne_zero {N : ℕ} {hN : Odd N}
    {L : Label N hN → C} (hL : RealisesFusionRules ℂ (fusionCoeff N) L) {b c : Label N hN}
    (hc : fusionCoeff N (Label.X 0) b c ≠ 0)
    (hb : ∃ a : ℕ, Nonempty (Retract (L b) (BraidRep.tensorPow (L (Label.X 0)) a))) :
    ∃ a : ℕ, Nonempty (Retract (L c) (BraidRep.tensorPow (L (Label.X 0)) a)) := by
  obtain ⟨a, ⟨r⟩⟩ := hb
  obtain ⟨s⟩ := hL.nonempty_retract_tensor hc
  exact ⟨a + 1, ⟨s.trans (r.map (tensorLeft (L (Label.X 0))))⟩⟩

/-- With the fusion rules of `SO(N)₂`, `N > 1` odd, every simple object is a retract of a tensor
power of `X`. -/
theorem exists_retract_tensorPow_of_hasFusionRules (N : ℕ) (hN : 1 < N) (hodd : Odd N)
    (L : Label N hodd → C) (hL : RealisesFusionRules ℂ (fusionCoeff N) L) (S : C) (hS : Simple S) :
    ∃ a : ℕ, Nonempty (Retract S (BraidRep.tensorPow (L (Label.X 0)) a)) := by
  have h1 : IsIndex N 1 := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨le_rfl, by omega⟩
  have hone : ∃ a : ℕ,
      Nonempty (Retract (L Label.one) (BraidRep.tensorPow (L (Label.X 0)) a)) := by
    obtain ⟨e⟩ := hL.unit_iso
    exact ⟨0, ⟨Retract.ofIso e⟩⟩
  have hX0 :=
    exists_retract_tensorPow_of_fusionCoeff_ne_zero hL (fusionCoeff_X_one_X_ne_zero N) hone
  have hY := fun (i : ℕ) (hi : IsIndex N i) =>
    exists_retract_tensorPow_of_fusionCoeff_ne_zero hL (fusionCoeff_X_X_Y_ne_zero N i hi) hX0
  have hX1 :=
    exists_retract_tensorPow_of_fusionCoeff_ne_zero hL (fusionCoeff_X_Y_X_ne_zero N 1 h1)
      (hY 1 h1)
  have hZ :=
    exists_retract_tensorPow_of_fusionCoeff_ne_zero hL (fusionCoeff_X_X_Z_ne_zero N) hX1
  obtain ⟨l, ⟨e⟩⟩ := hL.exists_iso S
  have hl : ∃ a : ℕ, Nonempty (Retract (L l) (BraidRep.tensorPow (L (Label.X 0)) a)) := by
    cases l with
    | one => exact hone
    | Z => exact hZ
    | Y i hi => exact hY i hi
    | X a =>
      have h : a = 0 ∨ a = 1 := by omega
      rcases h with rfl | rfl
      · exact hX0
      · exact hX1
  obtain ⟨a, ⟨r⟩⟩ := hl
  exact ⟨a, ⟨(Retract.ofIso e).trans r⟩⟩

end Metaplectic
