/-
The morphisms of tilting modules of quantum `sl₂` whose composites have quantum trace zero are
stable under tensor products.
-/
import Canon.Lemmas.QuantumSl2.TiltingForget
import Canon.Lemmas.QuantumSl2.TiltingTrace

/-!
# Negligible morphisms of tilting modules and tensor products

Let `f : X ⟶ Y` be a morphism of weight modules of quantum `sl₂` with divided powers such that
the quantum trace of `f ≫ g` vanishes for every morphism `g : Y ⟶ X` commuting with the divided
powers.  Then the same holds for `f ▷ Z`, for every tilting module `Z`: for the fundamental
module `V` the quantum trace of `f ▷ V ≫ g` is that of `f` followed by the partial quantum trace
of `g` over `V`, which commutes with the divided powers; the tensor powers of `V` follow by
induction and their retracts by the cyclicity of the quantum trace
(`QuantumSl2.IsTilting.qTrace_whiskerRight_comp`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

/-- The quantum trace of `f ▷ Z ≫ h` is that of `f` followed by the partial quantum trace of `h`
over `Z`. -/
theorem WeightModuleB.qTrace_whiskerRight_comp {q : kˣ} {X Y Z : WeightModuleB q} (f : X ⟶ Y)
    (h : Y ⊗ Z ⟶ X ⊗ Z) :
    qTrace (f ▷ Z ≫ h) = qTrace (f ≫ (⟨_, partialTrace_mem h⟩ : Y ⟶ X)) := by
  have e1 : (f ▷ Z ≫ h).1 * (X ⊗ Z).K = h.1 * ((f.1 * X.K) ⊗ₖ Z.K) := by
    change h.1 * (f.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k)) * (tensorObj X Z).K = _
    rw [tensorObj_K, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [qTrace, qTrace, e1, ← trace_partialTrace, partialTrace_mul_kronecker,
    ← partialTrace_one_kronecker_mul, comp_val, Matrix.mul_assoc]

namespace LusztigModule

variable {q : kˣ}

/-- The quantum trace of a composite of two morphisms of weight modules with divided powers does
not depend on the order of the factors. -/
theorem qTrace_comp_comm {X Y : LusztigModule q} (f : X ⟶ Y) (g : Y ⟶ X) :
    WeightModuleB.qTrace (f ≫ g).1 = WeightModuleB.qTrace (g ≫ f).1 :=
  WeightModuleB.qTrace_comp_comm f.1 g.1

/-- If the quantum trace of `f ≫ g` vanishes for all `g`, so does that of `(u ≫ f ≫ v) ≫ g`. -/
theorem qTrace_comp_comp_eq_zero {X Y X' Y' : LusztigModule q} {f : X ⟶ Y}
    (hf : ∀ g : Y ⟶ X, WeightModuleB.qTrace (f ≫ g).1 = 0) (u : X' ⟶ X) (v : Y ⟶ Y')
    (g : Y' ⟶ X') : WeightModuleB.qTrace ((u ≫ f ≫ v) ≫ g).1 = 0 := by
  rw [Category.assoc, qTrace_comp_comm, Category.assoc, Category.assoc]
  exact hf (v ≫ g ≫ u)

/-- If the quantum trace of `f ≫ g` vanishes for all `g`, so does that of `f ▷ V ≫ g`, for the
fundamental module `V`. -/
theorem qTrace_whiskerRight_std_comp {X Y : LusztigModule q} {f : X ⟶ Y}
    (hf : ∀ g : Y ⟶ X, WeightModuleB.qTrace (f ≫ g).1 = 0) (g : Y ⊗ std q ⟶ X ⊗ std q) :
    WeightModuleB.qTrace (f ▷ std q ≫ g).1 = 0 := by
  have e := WeightModuleB.qTrace_whiskerRight_comp f.1 g.1
  rw [← whiskerRight_val, ← comp_val] at e
  exact e.trans (hf (partialTraceStd g))

/-- If the quantum trace of `f ≫ g` vanishes for all `g`, so does that of `f ▷ V ^ ⊗ a ≫ g`, for
the tensor powers of the fundamental module `V`. -/
theorem qTrace_whiskerRight_tensorPow_comp (a : ℕ) : ∀ {X Y : LusztigModule q} {f : X ⟶ Y}
    (_ : ∀ g : Y ⟶ X, WeightModuleB.qTrace (f ≫ g).1 = 0)
    (g : Y ⊗ BraidRep.tensorPow (std q) a ⟶ X ⊗ BraidRep.tensorPow (std q) a),
    WeightModuleB.qTrace (f ▷ BraidRep.tensorPow (std q) a ≫ g).1 = 0 := by
  induction a with
  | zero =>
    intro X Y f hf g
    have e : f ▷ BraidRep.tensorPow (std q) 0 = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv :=
      MonoidalCategory.whiskerRight_id f
    rw [e]
    exact qTrace_comp_comp_eq_zero hf _ _ g
  | succ a ih =>
    intro X Y f hf g
    have e : f ▷ BraidRep.tensorPow (std q) (a + 1) =
        (α_ X (std q) (BraidRep.tensorPow (std q) a)).inv ≫
          f ▷ std q ▷ BraidRep.tensorPow (std q) a ≫
            (α_ Y (std q) (BraidRep.tensorPow (std q) a)).hom :=
      MonoidalCategory.whiskerRight_tensor f _ _
    rw [e]
    exact qTrace_comp_comp_eq_zero (ih (qTrace_whiskerRight_std_comp hf)) _ _ g

end LusztigModule

/-- If the quantum trace of `f ≫ g` vanishes for all morphisms `g` commuting with the divided
powers, so does that of `f ▷ Z ≫ g`, for every tilting module `Z`. -/
theorem IsTilting.qTrace_whiskerRight_comp {q : kˣ} {X Y Z : LusztigModule q}
    (hZ : IsTilting q Z) {f : X ⟶ Y} (hf : ∀ g : Y ⟶ X, WeightModuleB.qTrace (f ≫ g).1 = 0)
    (g : Y ⊗ Z ⟶ X ⊗ Z) : WeightModuleB.qTrace (f ▷ Z ≫ g).1 = 0 := by
  obtain ⟨J, _, a, i, p, h⟩ := hZ
  have e : f ▷ Z = ∑ j, X ◁ i j ≫ f ▷ BraidRep.tensorPow (LusztigModule.std q) (a j) ≫
      Y ◁ p j := by
    calc f ▷ Z = f ▷ Z ≫ Y ◁ (∑ j, i j ≫ p j) := by
          rw [h, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = ∑ j, f ▷ Z ≫ Y ◁ (i j ≫ p j) := by
          rw [whiskerLeft_sum, Preadditive.comp_sum]
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
  rw [e]
  refine Finset.sum_induction _ (fun m : X ⊗ Z ⟶ Y ⊗ Z => WeightModuleB.qTrace (m ≫ g).1 = 0)
    (fun m m' hm hm' => ?_) ?_ fun j _ => ?_
  · rw [Preadditive.add_comp, LusztigModule.add_val, WeightModuleB.qTrace_add, hm, hm', add_zero]
  · rw [Limits.zero_comp, LusztigModule.zero_val, WeightModuleB.qTrace_zero]
  · exact LusztigModule.qTrace_comp_comp_eq_zero
      (fun g' => LusztigModule.qTrace_whiskerRight_tensorPow_comp (a j) hf g') _ _ g

end QuantumSl2
