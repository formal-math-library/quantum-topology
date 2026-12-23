import Canon.LanglandsStatement.Satake.Cohomology

/-!
# Actions that move degrees move weights and commute with a factor

An endomorphism of the cohomology of the Satake category that raises degrees by `a` raises the
values at `2ρ` of weights by `a`. An endomorphism of a monoidal functor that commutes, on
products with the unit, with `e ⊗ 1` commutes with `e`.

## Main results

* `SatakeTheory.app_mem_biSup_twoRho`
* `SatakeTheory.comp_eq_of_commute_unit_factor`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement

namespace SatakePackage.SatakeTheory

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {R : Type u} [CommRing R] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} R} [F.Monoidal]

/-- An endomorphism that commutes on `A ⊗ 𝟙` with the first factor of `c` commutes with `c`. -/
theorem comp_eq_of_commute_unit_factor (η c : F ⟶ F)
    (h : ∀ A : C, (μ F A (𝟙_ C) ≫ η.app (A ⊗ 𝟙_ C) ≫ δ F A (𝟙_ C)) ≫ (c.app A ▷ F.obj (𝟙_ C)) =
      (c.app A ▷ F.obj (𝟙_ C)) ≫ μ F A (𝟙_ C) ≫ η.app (A ⊗ 𝟙_ C) ≫ δ F A (𝟙_ C)) :
    η ≫ c = c ≫ η := by
  refine NatTrans.ext (funext fun A => ?_)
  let i : F.obj A ⟶ F.obj A ⊗ F.obj (𝟙_ C) := F.map (ρ_ A).inv ≫ δ F A (𝟙_ C)
  let d := μ F A (𝟙_ C) ≫ η.app (A ⊗ 𝟙_ C) ≫ δ F A (𝟙_ C)
  have hη : i ≫ d = η.app A ≫ i := by
    simp only [i, d, Category.assoc, Functor.Monoidal.δ_μ_assoc, η.naturality_assoc]
  have hi : i = (ρ_ (F.obj A)).inv ≫ F.obj A ◁ ε F := by
    simp only [i]
    rw [← cancel_mono (μ F A (𝟙_ C)), ← cancel_mono (F.map (ρ_ A).hom)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.LaxMonoidal.right_unitality F A, ← F.map_comp, Iso.inv_hom_id, Iso.inv_hom_id,
        F.map_id]
  have hc : i ≫ (c.app A ▷ F.obj (𝟙_ C)) = c.app A ≫ i := by
    rw [hi, Category.assoc, whisker_exchange, ← Category.assoc, ← Category.assoc,
      rightUnitor_inv_naturality]
  have key := congrArg (i ≫ ·) (h A)
  change i ≫ d ≫ _ = i ≫ _ ≫ d at key
  rw [reassoc_of% hη, hc, reassoc_of% hc, hη, ← Category.assoc, ← Category.assoc] at key
  exact (cancel_mono i).1 key

end Monoidal

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- An endomorphism raising degrees by `a` moves the weight parts by `a` in the values at `2ρ`. -/
theorem app_mem_biSup_twoRho (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hdeg : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), wt.part A b = (ρ.cohomologyGrading P γ).part A e)
    (η : ρ.cohomology P γ ⟶ ρ.cohomology P γ) (a : ℕ)
    (hη : ∀ (A : ρ.SatakeCategory P) (e : ℤ), ∀ v ∈ (ρ.cohomologyGrading P γ).part A e,
      (η.app A).hom v ∈ (ρ.cohomologyGrading P γ).part A (e + a))
    (A : ρ.SatakeCategory P) (l : X →+ ℤ) {v : (ρ.cohomology P γ).obj A} (hv : v ∈ wt.part A l) :
    (η.app A).hom v ∈ ⨆ (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho + a), wt.part A b := by
  rw [hdeg]
  exact hη A _ v (hdeg A _ ▸ SetLike.le_def.1
    (le_iSup₂ (f := fun (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho) => wt.part A b) l rfl) hv)

end SatakePackage.SatakeTheory

end
