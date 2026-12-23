import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.AlgebraicTopology.ComplexOriented.Periodic

noncomputable section

universe u

namespace ERingSpectrumZero

open CategoryTheory Opposite TopPair

/-- The zero multiplicative cohomology theory: every group `Aⁿ(X, Y)` is trivial. -/
def zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ _ := { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul _ _ _ _ _ := 0
  one _ := 0
  one_mul _ _ _ _ := rfl
  mul_one _ _ _ _ := rfl
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  mul_comm _ _ _ _ _ _ _ _ := rfl
  map_mul := by intros; rfl
  map_one _ := rfl

/-- Every coefficient group of the zero theory is trivial. -/
instance (n : ℤ) : Subsingleton ((zeroTheory.{u}).coeff n) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Every coefficient group of a module over the zero theory is trivial (`x = 1 · x = 0`). -/
theorem coeff_subsingleton_of_module (M : (zeroTheory.{u}).ModuleTheory) (n : ℤ) :
    Subsingleton (M.coeff n) :=
  ⟨fun x y => by
    rw [← M.one_smul _ (zero_add n) x, ← M.one_smul _ (zero_add n) y]
    have h : (zeroTheory.{u}).one (TopCat.of PUnit) = 0 := rfl
    rw [h, map_zero]
    rfl⟩

/-- The trivial action of an operad on the one-point space. -/
def pointAlgebra (C : Operad.{u}) : C.UnbasedAlgebra PUnit.{u + 1} where
  base := PUnit.unit
  toAlgebra :=
    { act _ _ := PUnit.unit
      continuous_act _ := continuous_const
      act_zero := rfl
      act_one _ := rfl
      act_comp _ _ _ _ := rfl
      act_relabel _ _ _ := rfl }

/-- The one-point `E∞` ring space, `τ≥0` of the zero theory. -/
def pointSpace (P : Operad.EInfinityPair.{u}) : EInfinityRingSpace P where
  carrier := PUnit.{u + 1}
  addAct := pointAlgebra _
  mulAct := pointAlgebra _
  act_distrib _ _ _ _ _ := rfl

end ERingSpectrumZero
