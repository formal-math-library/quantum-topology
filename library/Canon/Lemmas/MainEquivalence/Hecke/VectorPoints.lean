import Canon.Lemmas.LanglandsTheory.Grassmannian.GluedFamily
import Canon.Lemmas.MainEquivalence.Hecke.SpinorMoves
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart

/-!
# Loops that move the sections of a trivial bundle by spinors

The points of the group on the punctured disc translate the adjoint sections of the trivial bundle
there.  Those that move the sections on the disc as products of vectors of invertible length do form
a subgroup.  It contains the points on the disc, and the chain of trivial bundles glued by such a
point has a chart with spinors.

## Main definitions

* `SatakeTheory.MainEquivalence.vectorPoints D 𝒜 F i`: the subgroup.

## Main results

* `SatakeTheory.MainEquivalence.comp_mem_vectorPoints`: it contains the points on the disc.
* `SatakeTheory.MainEquivalence.isSpinorChart_gluedChain`,
  `SatakeTheory.MainEquivalence.mem_vectorPoints`: charts with spinors of glued chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral
open LanglandsTheory.Grassmannian (endAround familyMap_refl familyTuple gluedChain gluingPoint
  offLabel oneStep startAround stepsAt translateMap translateMap_comp unitSectionAt_proj)
open LanglandsTheory.Hecke (le_topNode topNode)
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Disc

variable {D : PuncturedDiscData X}

variable (H D) in
/-- The adjoint sections of the trivial bundle on a disc. -/
abbrev TrivialSections : Type u :=
  DiscSections D (SchemeTorsor.trivial (hopfGroup k H) (testScheme (functionsFunctor.obj D)))

/-- The parameters act on the sections on the punctured disc. -/
local instance trivialModule : Module D.algebra (TrivialSections H (punctureAll D)) :=
  DiscSections.moduleAlgebra (D := punctureAll D)

omit [IsSmoothProjectiveCurve X.hom] in
/-- The identity on functions of a disc. -/
theorem testHom_map_id [IsProper X.hom] (E : PuncturedDiscData X) :
    testHom (functionsFunctor.map (𝟙 E)) = 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

variable (c c' : testScheme (functionsFunctor.obj (punctureAll D)) ⟶ hopfGroup k H)

/-- Sections on the disc, translated off the point. -/
def discLatticeMap : TrivialSections H D →ₗ[D.algebra] TrivialSections H (punctureAll D) where
  toFun := DiscSections.pullback (toPunctureAll D) (translateMap _ c)
  map_add' := map_add _
  map_smul' := (DiscSections.pullbackₛₗ (toPunctureAll D) (translateMap _ c)).map_smulₛₗ

/-- Translation of sections off the point. -/
def discTranslation : TrivialSections H (punctureAll D) →ₗ[D.algebra]
    TrivialSections H (punctureAll D) where
  toFun := DiscSections.pullback (𝟙 (punctureAll D)) (translateMap _ c)
  map_add' := map_add _
  map_smul' := (DiscSections.pullbackₛₗ (𝟙 (punctureAll D)) (translateMap _ c)).map_smulₛₗ

/-- The translated sections of the disc. -/
def discLattice : Submodule D.algebra (TrivialSections H (punctureAll D)) :=
  LinearMap.range (discLatticeMap c)

/-- Translations multiply. -/
theorem map_discLattice : (discLattice c).map (discTranslation c') = discLattice (c * c') := by
  have h (s : TrivialSections H D) :
      discTranslation c' (discLatticeMap c s) = discLatticeMap (c * c') s :=
    DiscSections.pullback_pullback (translateMap _ c) (translateMap _ c') (translateMap _ (c * c'))
      (translateMap_comp ((congrArg (· ≫ _) (testHom_map_id _)).trans (Category.id_comp _))
        (congrArg (· * c') ((congrArg (· ≫ c) (testHom_map_id _)).trans (Category.id_comp c)))) s
  rw [discLattice, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext h)

/-- Translation by a point on the disc keeps the sections there. -/
theorem discLattice_comp_le (a : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H) :
    discLattice (testHom (functionsFunctor.map (toPunctureAll D)) ≫ a) ≤ discLattice 1 := by
  rintro _ ⟨s, rfl⟩
  refine ⟨DiscSections.pullback (𝟙 D) (translateMap _ a) s,
    DiscSections.pullback_pullback _ _ _ (translateMap_comp ?_ (mul_one _)) s⟩
  exact (congrArg (_ ≫ ·) (testHom_map_id D)).trans (Category.comp_id _)

variable [CharZero k] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (i : 𝒜.Chart)

variable (D) in
/-- The quadratic form of a chart on the sections off the point. -/
def trivialForm : QuadraticForm D.algebra (TrivialSections H (punctureAll D)) :=
  residueForm 𝒜 i _ F.basis F.invariant

variable {c c' 𝒜 F i}

/-- Translations keep the relation given by spinors. -/
theorem AreMoved.translate (h : AreMoved (trivialForm D 𝒜 F i) (discLattice c) (discLattice c'))
    (a : testScheme (functionsFunctor.obj (punctureAll D)) ⟶ hopfGroup k H) :
    AreMoved (trivialForm D 𝒜 F i) (discLattice (c * a)) (discLattice (c' * a)) := by
  let _ := (isUnit_two D).invertible
  rw [← map_discLattice, ← map_discLattice]
  refine h.map fun s => (isUnit_two D).mul_left_cancel ?_
  rw [trivialForm, two_mul_residueForm, two_mul_residueForm]
  refine congrArg (residue 𝒜 i D)
    ((discForm_pullback _ F.basis F.invariant (translateMap _ a) s s).trans ?_)
  rw [CategoryTheory.Functor.map_id]
  rfl

variable (D 𝒜 F i) in
/-- **The points of the group off the point that move the sections on the disc as spinors do.** -/
def vectorPoints :
    Subgroup (testScheme (functionsFunctor.obj (punctureAll D)) ⟶ hopfGroup k H) where
  carrier := {c | AreMoved (trivialForm D 𝒜 F i) (discLattice 1) (discLattice c)}
  one_mem' := .refl _ _
  mul_mem' {c c'} h h' := by
    have h := AreMoved.translate h c'
    rw [one_mul] at h
    exact h'.trans h
  inv_mem' {c} h := by
    have h := AreMoved.translate h c⁻¹
    rw [one_mul, mul_inv_cancel] at h
    exact h.symm

/-- **The points on the disc** are of this kind. -/
theorem comp_mem_vectorPoints (a : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H) :
    testHom (functionsFunctor.map (toPunctureAll D)) ≫ a ∈ vectorPoints D 𝒜 F i := by
  have h : discLattice 1 =
      discLattice (testHom (functionsFunctor.map (toPunctureAll D)) ≫ a) := by
    refine le_antisymm ?_ (discLattice_comp_le a)
    have h := Submodule.map_mono (f := discTranslation
      (testHom (functionsFunctor.map (toPunctureAll D)) ≫ a)) (discLattice_comp_le a⁻¹)
    rwa [map_discLattice, map_discLattice, one_mul, ← MonObj.comp_mul, inv_mul_cancel,
      MonObj.comp_one] at h
  exact (congrArg (AreMoved (trivialForm D 𝒜 F i) (discLattice 1)) h).mp (.refl _ _)

/-- Powers of such a point. -/
theorem areMoved_discLattice_zpow (hc : c ∈ vectorPoints D 𝒜 F i) (m n : ℤ) :
    AreMoved (trivialForm D 𝒜 F i) (discLattice (c ^ m)) (discLattice (c ^ n)) :=
  AreMoved.trans (AreMoved.symm (zpow_mem hc m)) (zpow_mem hc n)

/-- Over the zero algebra all points are of this kind. -/
theorem mem_vectorPoints_of_subsingleton [Subsingleton D.algebra] : c ∈ vectorPoints D 𝒜 F i :=
  have := Module.subsingleton D.algebra (TrivialSections H (punctureAll D))
  (congrArg (AreMoved (trivialForm D 𝒜 F i) (discLattice 1))
    (Subsingleton.elim (discLattice 1) (discLattice c))).mp (.refl _ _)

/-- A criterion. -/
theorem mem_vectorPoints_of_areMoved
    (h : AreMoved (trivialForm D 𝒜 F i) (discLattice (c ^ (-0 : ℤ)))
      (discLattice (c ^ (-1 : ℤ)))) :
    c ∈ vectorPoints D 𝒜 F i := by
  rw [neg_zero, zpow_zero, zpow_neg_one] at h
  exact inv_mem_iff.1 h

end Disc

section Chain

variable {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {b : testScheme (functionsFunctor.obj (offLabel.disc (familyTuple x))) ⟶ hopfGroup k H}

variable (b) in
/-- The sections of the bundles of a glued chain. -/
theorem outerRange_gluedChain (n : ChainNode oneStep.{u}) : outerRange (A := gluedChain b) rfl n =
    discLattice (D := startAround.disc (familyTuple x)) (b ^ (-stepsAt n)) := by
  have h (s : NodeSections (gluedChain b) (n.around Set.univ)) :
      nodeRestrict (A := gluedChain b) (le_topNode rfl n ∅) s =
        discLatticeMap (D := startAround.disc (familyTuple x)) (b ^ (-stepsAt n)) s := by
    have h : gluingPoint b (topNode rfl) ^ (stepsAt (topNode rfl) - stepsAt (n.around Set.univ)) =
        b ^ (-stepsAt n) := by
      rw [gluingPoint, dif_pos subset_rfl, ← zero_sub]
      exact congrArg₂ (· ^ ·) ((congrArg (· ≫ b) (familyMap_refl offLabel)).trans
        (Category.id_comp b)) (congrArg (· - stepsAt n) (if_neg fun h => h.elim))
    rw [← h]
    rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, (h s).symm⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, h s⟩

variable [CharZero k] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {i : 𝒜.Chart}

/-- **A chain glued by such a point has a chart with spinors.** -/
theorem isSpinorChart_gluedChain (hi : 𝒜.mem i (startAround.disc (familyTuple x)))
    (hb : b ∈ vectorPoints (startAround.disc (familyTuple x)) 𝒜 F i) :
    IsSpinorChart 𝒜 F (gluedChain b) i where
  subsingleton := inferInstanceAs (Subsingleton (Fin 1))
  isHecke := rfl
  mem := hi
  exists_frame n := ⟨_, unitSectionAt_proj b _⟩
  exists_spinor (n n' : ChainNode oneStep.{u}) := by
    have h := areMoved_discLattice_zpow hb (-stepsAt n) (-stepsAt n')
    rw [← outerRange_gluedChain, ← outerRange_gluedChain] at h
    exact h

/-- **Only such chains have one.** -/
theorem mem_vectorPoints (h : IsSpinorChart 𝒜 F (gluedChain b) i) :
    b ∈ vectorPoints (startAround.disc (familyTuple x)) 𝒜 F i := by
  have h' := h.exists_spinor startAround endAround
  refine mem_vectorPoints_of_areMoved ?_
  rw [show (0 : ℤ) = stepsAt startAround.{u} from (if_neg fun h => h.elim).symm,
    show (1 : ℤ) = stepsAt endAround.{u} from (if_pos ⟨rfl, rfl⟩).symm,
    ← outerRange_gluedChain, ← outerRange_gluedChain]
  exact h'

end Chain

end SatakeTheory.MainEquivalence
