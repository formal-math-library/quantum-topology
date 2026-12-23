/-
Squares of functors on complexes and their total complexes over systems.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AugmentationTwist

/-!
# Squares of functors, term by term

A square of functors gives one on complexes.  Followed by total complexes over systems and pushed
forward along a functor that commutes with endofunctors it gives the composite square.

## Main definitions and results

* `KernelCalculus.FloerLinks.squareMap`
* `KernelCalculus.FloerLinks.pushSquare`,
  `KernelCalculus.FloerLinks.totalOn_map_comp_systemTrans_app` -/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace KernelCalculus.FloerLinks

/-- A square of twists pushed forward along a functor that commutes with them, followed by one. -/
theorem pushSquare {V B : Type*} [Category* V] [Category* B] {π : V ⥤ B} {T : V ⥤ V}
    {T' : B ⥤ B} (r : T ⋙ π ⟶ π ⋙ T') {o₀ o₁ g₀ g₁ : V} {h₀ h₁ : B} {β₀ : o₀ ⟶ g₀}
    {β₁ : o₁ ⟶ g₁} {d : o₁ ⟶ T.obj o₀} {t : g₁ ⟶ T.obj g₀} {pre₀ : π.obj g₀ ⟶ h₀}
    {pre₁ : π.obj g₁ ⟶ h₁} {u : h₁ ⟶ T'.obj h₀} (hin : d ≫ T.map β₀ = β₁ ≫ t)
    (hout : π.map t ≫ r.app g₀ ≫ T'.map pre₀ = pre₁ ≫ u) :
    (π.map β₁ ≫ pre₁) ≫ u = (π.map d ≫ r.app o₀) ≫ T'.map (π.map β₀ ≫ pre₀) := by
  have hr : π.map (T.map β₀) ≫ r.app g₀ = r.app o₀ ≫ T'.map (π.map β₀) := r.naturality β₀
  rw [Category.assoc, ← hout, ← π.map_comp_assoc, ← hin, π.map_comp_assoc, reassoc_of% hr,
    Category.assoc,
    T'.map_comp]

section Systems

open CategoryTheory.AlternatingCech

universe w

variable {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type*} [Category* E] [Preadditive E] {Z : Type*} [Category* Z] [Preadditive Z]
  {A : Type*} [Category* A] [Abelian A] {F : E ⥤ Z} [F.Additive]
  {S : Z ⥤ Finset ι ⥤ A} [S.Additive] {T : E ⥤ E} [T.Additive] {T₁ : Z ⥤ Z} [T₁.Additive]
  {H : A ⥤ A} [H.Additive] (t : T ⋙ F ≅ F ⋙ T₁)
  (r : T₁ ⋙ S ≅ S ⋙ (Functor.whiskeringRight (Finset ι) A A).obj H)

/-- A square of functors on complexes, from one of functors. -/
def squareMap :
    T.mapHomologicalComplex (up ℤ) ⋙ F.mapHomologicalComplex (up ℤ) ⟶
      F.mapHomologicalComplex (up ℤ) ⋙ T₁.mapHomologicalComplex (up ℤ) :=
  (Functor.mapHomologicalComplexCompIso t (up ℤ)).hom

/-- Maps of systems given by two squares, on whole complexes. -/
theorem totalOn_map_comp_systemTrans_app (K : CochainComplex E ℤ) :
    (totalOn S hU).map ((squareMap t).app K) ≫
        (systemTrans hU r.hom).app ((F.mapHomologicalComplex (up ℤ)).obj K) ≫
          (H.mapHomologicalComplex (up ℤ)).map ((totalOnPrecompIso S hU F).hom.app K) =
      (totalOnPrecompIso S hU F).hom.app ((T.mapHomologicalComplex (up ℤ)).obj K) ≫
        (systemTrans hU (composeSquares t r).hom).app K :=
  HomologicalComplex.hom_ext _ _ fun n =>
    (Category.assoc _ _ _).symm.trans (totalOn_map_comp_systemTrans hU t r K n)

end Systems

end KernelCalculus.FloerLinks

end
