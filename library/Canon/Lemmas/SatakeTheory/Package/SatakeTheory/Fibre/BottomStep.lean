import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomRaise
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowClasses

/-!
# The bottom classes at a level and one level up

A class of cohomology comes from a family of classes out of the structure module of the ambient
variety of each level from that of the object on.  The bottom class at the level is the inverse
image of this family, and the one a level up is that of the family raised by the fundamental class.
The varieties, functors and modules are variables equal to those of the graphs, so that the result
can be read in any spelling of these.

## Main results

* `SatakeTheory.exists_bottomClassesOn_heq_and_succ`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

section

variable {c : ℕ} {A : ρ.SatakeCategory P}
  -- the spelling of the bottom classes
  {Y Y₁ : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Y₁.hom]
  (hY : Y = graphAmbient ρ 0 c) (hY₁ : Y₁ = graphAmbient ρ 0 (c + 1))
  {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c))} (hZ : Z ≍ Z₀)
  (hM : M ≍ (graphLift ρ 0 c).obj (StableSystem.obj A.obj c))
  (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 c)).obj (structureModule (ρ.latticeAmbient c k)))
  {Z₁ M₁ : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
  {Z₁₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (c + 1)))}
  (hZ₁ : Z₁ ≍ Z₁₀) (hM₁ : M₁ ≍ (graphLift ρ 0 (c + 1)).obj (StableSystem.obj A.obj (c + 1)))
  (κ₁ : Z₁₀ ⟶ (modulePullback (graphLattice ρ 0 (c + 1))).obj
    (structureModule (ρ.latticeAmbient (c + 1) k)))
  -- the spelling of the families
  {Y' Y₁' : Over (Spec (CommRingCat.of k))} [Smooth Y'.hom] [Smooth Y₁'.hom]
  (hY' : Y' = graphAmbient ρ 0 c) (hY₁' : Y₁' = graphAmbient ρ 0 (c + 1))
  {p : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y')}
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
  (hp : p ≍ modulePullback (graphLattice ρ 0 c))
  {p₁ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (c + 1) k)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y₁')}
  [p₁.Additive] [PreservesFiniteLimits p₁] [PreservesFiniteColimits p₁]
  (hp₁ : p₁ ≍ modulePullback (graphLattice ρ 0 (c + 1)))
  {Z' M' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {κ' : Z' ⟶ p.obj (structureModule (ρ.latticeAmbient c k))} (hZ' : Z' ≍ Z₀) (hκ' : κ' ≍ κ)
  {l : p.obj (StableSystem.obj A.obj c) ⟶ M'}
  (hM' : M' ≍ (graphLift ρ 0 c).obj (StableSystem.obj A.obj c))
  (hMs : supportedModules ρ c (StableSystem.obj A.obj c))
  (hl : l ≍ (bottomTheta ρ c).hom.app ⟨_, hMs⟩)
  {Z₁' M₁' : SheafOfModules.{u} (differentialOperatorSheaf Y₁')}
  {κ₁' : Z₁' ⟶ p₁.obj (structureModule (ρ.latticeAmbient (c + 1) k))} (hZ₁' : Z₁' ≍ Z₁₀)
  (hκ₁' : κ₁' ≍ κ₁) {l₁ : p₁.obj (StableSystem.obj A.obj (c + 1)) ⟶ M₁'}
  (hM₁' : M₁' ≍ (graphLift ρ 0 (c + 1)).obj (StableSystem.obj A.obj (c + 1)))
  (hMs₁ : supportedModules ρ (c + 1) (StableSystem.obj A.obj (c + 1)))
  (hl₁ : l₁ ≍ (bottomTheta ρ (c + 1)).hom.app ⟨_, hMs₁⟩)

set_option maxHeartbeats 1600000

include hY' hY₁' hp hp₁ hZ' hκ' hM' hl hZ₁' hκ₁' hM₁' hl₁ in
/-- **The bottom classes at a level and one level up** come from one family of classes. -/
theorem exists_bottomClassesOn_heq_and_succ (hA : StableSystem.start A.obj ≤ c)
    (x : (ρ.cohomology P γ).obj A) :
    ∃ F : ∀ j, Ext (structureModule (ρ.latticeAmbient c k)) (StableSystem.obj A.obj c) j,
      bottomClassesOn ρ γ hγ hY hZ hM κ x ≍ gradedPre κ' (gradedPost (gradedMap p F) l) ∧
      bottomClassesOn ρ γ hγ hY₁ hZ₁ hM₁ κ₁ x ≍ gradedPre κ₁' (gradedPost (gradedMap p₁
        (gradedPost (gradedComp (gradedSingle (γ c))
          (gradedMap (pushforwardDModule (ρ.ambientInclusion c k)) F))
          (StableSystem.iso A.obj c hA).hom)) l₁) := by
  subst hY hY₁ hY' hY₁'
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hZ₁
  obtain rfl := eq_of_heq hM₁
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hp₁
  obtain rfl := eq_of_heq hZ'
  obtain rfl := eq_of_heq hκ'
  obtain rfl := eq_of_heq hM'
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hZ₁'
  obtain rfl := eq_of_heq hκ₁'
  obtain rfl := eq_of_heq hM₁'
  obtain rfl := eq_of_heq hl₁
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  exact ⟨fun l => classesEquiv (ρ.latticeAmbient c k) (StableSystem.obj A.obj c) y l,
    heq_of_eq (bottomClasses_cohomologyLevel ρ (bottomTheta ρ) _ γ hγ A hA hMs y),
    heq_of_eq (bottomClasses_succ ρ (bottomTheta ρ) γ hγ _ A hA hMs₁ y)⟩

end

end SatakePackage.SatakeTheory

end
