import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Trace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor

/-!
# Properties of the Markov trace of the Temperley–Lieb category

The trace is cyclic and multiplicative on juxtapositions.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

namespace PlanarMatching

variable {n m n' : ℕ}

/-- The trace of the colour matrix is two to the number of loops of the closure. -/
theorem trace_colourMatrix (D : PlanarMatching n n) :
    D.colourMatrix.trace = 2 ^ D.closureCount := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, colourMatrix_apply]
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  let s := closureSetoid D
  let e : {a // D.IsColouring a a} ≃ (Quotient s → Bool) :=
    { toFun := fun a => Quotient.lift (Sum.elim a.1 a.1) fun u v huv => by
        refine (Setoid.eqvGen_le (s := Setoid.ker (Sum.elim a.1 a.1)) ?_) huv
        rintro p _ (rfl | rfl)
        · exact (a.2 p).symm
        · cases p <;> rfl
      invFun := fun g => ⟨fun i => g (Quotient.mk s (Sum.inl i)), fun x => by
        have hg : ∀ y, Sum.elim (fun i => g (Quotient.mk s (Sum.inl i)))
            (fun i => g (Quotient.mk s (Sum.inl i))) y = g (Quotient.mk s y) := by
          rintro (i | i)
          · rfl
          · exact congrArg g (Quotient.sound (.rel _ _ (.inr rfl)))
        rw [hg, hg]
        exact congrArg g (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl))))⟩
      left_inv := fun a => rfl
      right_inv := fun g => by
        funext c
        induction c using Quotient.inductionOn with
        | h y =>
          rcases y with i | i
          · rfl
          · exact congrArg g (Quotient.sound (.rel (Sum.inl i) _ (.inr rfl))) }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, closureCount,
    Nat.card_eq_fintype_card]

/-- Stacking in either order closes up to equally many circles. -/
theorem closureCount_comp_comm (D : PlanarMatching n m) (E : PlanarMatching m n) :
    D.loopCount E + (D.comp E).closureCount = E.loopCount D + (E.comp D).closureCount := by
  refine Nat.pow_right_injective le_rfl ?_
  simp only [pow_add, ← trace_colourMatrix, ← smul_eq_mul, ← Matrix.trace_smul, ← colourMatrix_mul]
  exact Matrix.trace_mul_comm _ _

/-- Closures of juxtaposed matchings add their loop numbers. -/
theorem closureCount_tensor (D : PlanarMatching n n) (E : PlanarMatching n' n') :
    (D.tensor E).closureCount = D.closureCount + E.closureCount := by
  refine Nat.pow_right_injective le_rfl ?_
  simp only [pow_add, ← trace_colourMatrix, colourMatrix_tensor]
  rw [← Matrix.trace_kronecker]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (appendEquiv n n').symm.sum_comp fun p =>
    Matrix.kroneckerMap (· * ·) D.colourMatrix E.colourMatrix p p

/-- The closure of `n` straight strands consists of `n` loops. -/
theorem closureCount_id (n : ℕ) : (PlanarMatching.id n).closureCount = n := by
  refine Nat.pow_right_injective le_rfl ?_
  simp only [← trace_colourMatrix, colourMatrix_id, Matrix.trace_one]
  simp

end PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

/-- The closure trace of a diagram is the loop value to the number of loops of its closure. -/
theorem closureTrace_diagram (D : PlanarMatching n n) :
    closureTrace (diagram δ D) = δ ^ D.closureCount := by
  rw [← basis_apply]
  exact (basis δ n n).constr_basis R _ D

/-- The closure trace of the identity on `n` points is `δ ^ n`. -/
theorem closureTrace_id (n : ℕ) : closureTrace (𝟙 (TLCat.of δ n)) = δ ^ n := by
  rw [← diagram_id, closureTrace_diagram, PlanarMatching.closureCount_id]

/-- The trace is cyclic. -/
theorem closureTrace_comp_comm (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (g : TLCat.of δ m ⟶ TLCat.of δ n) : closureTrace (f ≫ g) = closureTrace (g ≫ f) := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  | hsingle D a =>
    simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
    congr 1
    induction g using hom_induction with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ => simp [Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
    | hsingle E b =>
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, diagram_comp,
        closureTrace_diagram, smul_eq_mul, ← pow_add]
      rw [PlanarMatching.closureCount_comp_comm]

/-- The trace of a juxtaposition is the product of the traces. -/
theorem closureTrace_tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ n)
    (g : TLCat.of δ m ⟶ TLCat.of δ m) :
    closureTrace (tensorHom δ f g) = closureTrace f * closureTrace g := by
  induction f using hom_induction with
  | h0 => simp [zero_tensorHom]
  | hadd f₁ f₂ h₁ h₂ => simp [add_tensorHom, add_mul, h₁, h₂]
  | hsingle D a =>
    simp only [smul_tensorHom, map_smul, smul_mul_assoc]
    congr 1
    induction g using hom_induction with
    | h0 => simp [tensorHom_zero]
    | hadd g₁ g₂ h₁ h₂ => simp [tensorHom_add, mul_add, h₁, h₂, -tensorHom_diagram]
    | hsingle E b =>
      simp only [tensorHom_smul, map_smul, mul_smul_comm, tensorHom_diagram,
        closureTrace_diagram, PlanarMatching.closureCount_tensor, pow_add]

end TL

end Canon
