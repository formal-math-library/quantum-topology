import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.LanglandsSatake.Fibre.TargetInjective
import Canon.Lemmas.LanglandsSatake.Pinning.ChernNaturality
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSurjective

/-!
# The inverse images of the functions and the boundary of a section

For `f` smooth of relative dimension `d`, `f^* O = O[-d]` and `f^! O = O[d]`. So `Hom(O, f_* T[1])`
for the part `T` of `f^! O[q]` supported on a closed `B` is de Rham cohomology with supports in `B`
in degree `q + 2 d + 1`, which semipurity kills when `B` is small.

## Main results

* `SatakeTheory.nonempty_holStar_structureModule_iso`, `SatakeTheory.nonempty_holPull_structureModule_iso`
* `SatakeTheory.subsingleton_hom_boundary`
-/

noncomputable section

universe w u v₁ u₁

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

/-- Universality among a class stable under shifts passes to shifts. -/
theorem bijective_comp_shift_map {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
    (P : ObjectProperty C) (hP : ∀ (K : C) (n : ℤ), P K → P (K⟦n⟧)) {G M : C} {ε : G ⟶ M}
    (hε : ∀ K, P K → Function.Bijective fun a : K ⟶ G => a ≫ ε) (n : ℤ) (K : C) (hK : P K) :
    Function.Bijective fun a : K ⟶ G⟦n⟧ => a ≫ ε⟦n⟧' := by
  let adj := (shiftEquiv C n).symm.toAdjunction
  have := (adj.homEquiv K M).bijective.comp ((hε _ (hP K (-n) hK)).comp
    (adj.homEquiv K G).symm.bijective)
  change Function.Bijective fun a : K ⟶ (shiftEquiv C n).symm.inverse.obj G =>
    a ≫ (shiftEquiv C n).symm.inverse.map ε
  convert this using 1
  funext a
  exact ((adj.homEquiv_naturality_right ((adj.homEquiv K G).symm a) ε).trans
    (congrArg (· ≫ (shiftFunctor C n).map ε) ((adj.homEquiv K G).apply_symm_apply a))).symm

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The functions as a holonomic complex. -/
def holStructureModule (X : SmoothVariety k) : Hol.{w} X :=
  haveI := X.property.1
  ⟨(singleFunctor _ 0).obj (structureModule X.obj),
    ProperComparison.holonomicComplexes_single _ isHolonomicDModule_structureModule⟩

variable [IsAlgClosed k] {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {X Y : SmoothVariety k} (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.hom.left]

include I in
/-- `f^* O = O[-d]`. -/
theorem nonempty_holStar_structureModule_iso :
    Nonempty ((P.holStar f).obj (holStructureModule Y) ≅
      (holStructureModule X)⟦(-(d : ℤ))⟧) := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨e⟩ := nonempty_holStar_iso_derivedInverseImage I f d
  exact ⟨(holonomicComplexes X.obj).ι.preimageIso (e.app _ ≪≫ (shiftFunctor _ _).mapIso
      (derivedInverseImageStructureModuleIso f.hom) ≪≫
    (((holonomicComplexes X.obj).ι.commShiftIso (-(d : ℤ))).app (holStructureModule X)).symm)⟩

omit [IsAlgClosed k] in
/-- `f^! O = O[d]`. -/
theorem nonempty_holPull_structureModule_iso :
    Nonempty ((P.holPull f).obj (holStructureModule Y) ≅
      (holStructureModule X)⟦(d : ℤ)⟧) := by
  have := X.property.1
  have := Y.property.1
  have := X.property.2.2
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨e⟩ := nonempty_shriekPullback_structureModule_iso f.hom d
  exact ⟨(holonomicComplexes X.obj).ι.preimageIso (e ≪≫
    (((holonomicComplexes X.obj).ι.commShiftIso (d : ℤ)).app (holStructureModule X)).symm)⟩

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]

include I in
/-- **The boundary receives nothing in degree one** when it has no classes in degree
`q + 2 d + 1`. -/
theorem subsingleton_hom_boundary (q : ℕ) (V W : X.obj.left.Opens) {T : Hol.{w} X}
    {θ : T ⟶ (I.operations.pull f).obj ((holStructureModule Y)⟦(q : ℤ)⟧)}
    (hTV : I.operations.vanishesOn X V T) (hTW : I.operations.vanishesOn X W T)
    (hθ : ∀ K, I.operations.vanishesOn X V K → I.operations.vanishesOn X W K →
      Function.Bijective fun a : K ⟶ T => a ≫ θ)
    {B : Set X.obj.left} (hB : IsClosed B) (hVW : ((V ⊔ W : X.obj.left.Opens) : Set X.obj.left) = Bᶜ)
    [Subsingleton (Ext.{u} ((extendByZero hB.isLocallyClosed).obj (structureModule X.obj))
      (structureModule X.obj) (q + 2 * d + 1))] :
    Subsingleton (holStructureModule Y ⟶ ((I.operations.push f).obj T)⟦(1 : ℤ)⟧) := by
  have := X.property.1
  let O := I.operations
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing (V ⊔ W) (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  have hsup : O.vanishesOn X (V ⊔ W) T := O.vanishesOn_of_le_iSup
    (U := fun b : Bool => cond b V W)
    (fun p (hp : p ∈ (V : Set X.obj.left) ∪ W) => hp.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    fun b => by cases b <;> assumption
  let m : ℤ := 1 + d
  have hst : ∀ (K : Hol.{w} X) (n : ℤ), O.vanishesOn X (V ⊔ W) K → O.vanishesOn X (V ⊔ W) (K⟦n⟧) :=
    fun K n hK => ((shiftFunctor _ n).map_isZero hK).of_iso
      (((O.pull (openInclusion X (V ⊔ W))).commShiftIso n).app K)
  obtain ⟨eX⟩ := nonempty_holPull_structureModule_iso (P := P) f d
  obtain ⟨eS⟩ := nonempty_holStar_structureModule_iso I f d
  let eM : (((O.pull f).obj ((holStructureModule Y)⟦(q : ℤ)⟧))⟦m⟧).obj ≅
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦((q + 2 * d + 1 : ℕ) : ℤ)⟧ :=
    (holonomicComplexes X.obj).ι.mapIso ((shiftFunctor _ m).mapIso
        (((O.pull f).commShiftIso (q : ℤ)).app _ ≪≫ (shiftFunctor _ (q : ℤ)).mapIso eX ≪≫
          ((shiftFunctorAdd' _ (d : ℤ) (q : ℤ) ((d : ℤ) + q) rfl).app _).symm) ≪≫
      ((shiftFunctorAdd' _ ((d : ℤ) + q) m ((q + 2 * d + 1 : ℕ) : ℤ)
        (by simp only [m]; push_cast; ring)).app _).symm) ≪≫
    ((holonomicComplexes X.obj).ι.commShiftIso _).app _
  have key : Subsingleton ((singleFunctor _ 0).obj (structureModule X.obj) ⟶ (T⟦m⟧).obj) :=
    subsingleton_hom_of_subsingleton_ext P hB hVW (hst T m hsup)
      (bijective_comp_shift_map _ hst (fun K hK =>
        hθ K (O.vanishesOn_mono le_sup_left hK) (O.vanishesOn_mono le_sup_right hK)) m) eM
  have key' : Subsingleton (holStructureModule X ⟶ T⟦m⟧) :=
    ⟨fun a b => ObjectProperty.hom_ext _ (key.elim _ _)⟩
  let adj := (shiftEquiv (Hol.{w} X) (d : ℤ)).symm.toAdjunction
  let e₁ : (holStructureModule Y ⟶ ((O.push f).obj T)⟦(1 : ℤ)⟧) ≃
      ((holStructureModule X)⟦(-(d : ℤ))⟧ ⟶ T⟦(1 : ℤ)⟧) :=
    ((((O.push f).commShiftIso (1 : ℤ)).app T).symm.homToEquiv).trans
      (((O.starAdj f).homEquiv _ _).symm.trans eS.homFromEquiv)
  exact (e₁.trans ((adj.homEquiv _ _).trans
    ((shiftFunctorAdd' _ (1 : ℤ) (d : ℤ) m rfl).app T).symm.homToEquiv)).subsingleton

end SatakeTheory

end
