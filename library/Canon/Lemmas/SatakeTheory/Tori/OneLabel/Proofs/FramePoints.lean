import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DescendedUnit
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FrameFunctions

/-!
# The points of chains in one position with sections

For a torus the chains on discs in one position, with a section of the first bundle, are the points
of the curve.  So functions on families of sections are constant, and a class of crystals on the
chains in the position is trivial if it is so with a section.

## Main definitions and results

* `SatakeTheory.Tori.positionDiscs`, `SatakeTheory.Tori.positionFrames`: the chains and the sections.
* `SatakeTheory.Tori.isEquivalence_dmodPullback_framedPoint`: the crystals on them.
* `SatakeTheory.Tori.eq_one_of_frames`: trivial classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory
open LanglandsStatement.FactorisationOperation (identity colour labelMap Label)
open SatakeTheory.OneLabel (chainsOver)
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj deRham deRhamMap
  restrictPoints ofFunctor)

namespace SatakeTheory.Tori

section Point

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  (ρ : FactorisationOperation.{u + 1}) [Subsingleton (Label ρ)]

/-- **The point of the curve** of a chain with one label. -/
def labelPoint : (chainsOver k H X ρ).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory where
  obj b := ⟨b.1.algebra, fun _ => b.1.points 0⟩
  map {b b'} m := ⟨ChainPoint.Hom.map m.1, funext fun _ => by
    have : Subsingleton (Label b.1.operation) := by
      rw [show b.1.operation = ρ from b.2]
      infer_instance
    exact ((ChainPoint.Hom.points_eq m.1 0).trans (congrArg (fun i => _ ≫ b.1.points i)
      (Subsingleton.elim _ _))).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

end Point

section Frame

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}}

theorem isConnectedHecke_of_eq (hρ : ρ = identity (FactorisationColour.whole 0 true)) :
    IsConnectedHecke ρ := by
  subst hρ
  exact ⟨rfl, fun _ _ => trivial⟩

theorem aroundAll_startNode {σ : FactorisationOperation.{u + 1}} (e : ρ = σ)
    (h : (colour ρ).isHecke = true) (h' : (colour σ).isHecke = true) :
    aroundAll (LoopFamilies.nodeAt e (ChainPoint.startNode h)) ∅ =
      (ChainPoint.startNode h').around Set.univ := by
  subst e
  exact ChainNode.ext rfl rfl rfl

/-- **Sections of the first bundle exist smooth locally.** -/
theorem exists_startFrame [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (hρ : IsConnectedHecke ρ) : OneLabel.HoldsSmoothLocally (X := chainsOver k H X ρ)
      fun b => Nonempty (StartFrame b.1) := fun b p => by
  obtain ⟨y, m, h, hm⟩ := OneLabel.holdsSmoothLocally_hasFrame
    (ChainPoint.startNode hρ.isHecke) b p
  have hb : IsConnectedHecke y.1.operation :=
    (congrArg IsConnectedHecke (show ρ = y.1.operation from y.2.symm)).mp hρ
  obtain ⟨s, hs⟩ := (congrArg (OneLabel.HasFrame y.1) (aroundAll_startNode
    (show ρ = y.1.operation from y.2.symm) hρ.isHecke hb.isHecke)).mp h
  exact ⟨y, m, ⟨⟨hb, s, hs⟩⟩, hm⟩

end Frame

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  {ρ : FactorisationOperation.{u + 1}} (hρ : ρ = identity (FactorisationColour.whole 0 true))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) (μ : Λ →+ ℤ)

/-- The chains on discs in a given position. -/
abbrev positionDiscs : ClassicalPrestack k :=
  restrictPoints (chainsOver k H X ρ) (IsAtPosition hH hρ P μ) fun m h => h.map m

/-- The sections of their first bundles. -/
abbrev positionFrames : (positionDiscs (X := X) hH hρ P μ).obj ⥤ Type u :=
  framesOn (IsAtPosition hH hρ P μ) fun m h => h.map m

variable {hH hρ P μ}

/-- **One map with sections over every map of the points of the curve.** -/
theorem existsUnique_positionMap [IsCommMonObj (hopfGroup k H)]
    {b b' : (positionDiscs (X := X) hH hρ P μ).obj} (s : (positionFrames hH hρ P μ).obj b)
    (s' : (positionFrames hH hρ P μ).obj b') (g : b.obj.1.algebra ⟶ b'.obj.1.algebra)
    (hp : b'.obj.1.points 0 = testHom g ≫ b.obj.1.points 0) :
    ∃! m : b ⟶ b', (positionDiscs (X := X) hH hρ P μ).p.map m = g ∧
      (positionFrames hH hρ P μ).map m s = s' := by
  obtain ⟨m, ⟨hm, hs⟩, hu⟩ := existsUnique_frameMap b.property b'.property s s' g hp
  exact ⟨ObjectProperty.homMk m, ⟨hm, hs⟩, fun m' hm' => ObjectProperty.hom_ext _ (hu m'.hom hm')⟩

variable (hH hρ P μ) in
/-- Smooth locally every point of the curve over a reduced algebra is that of a chain in the
position with a section. -/
def ReachesPoints : Prop :=
  ∀ (A : CommAlgCat.{u} k) (x : testScheme A ⟶ X), IsReduced A → ∀ p : PrimeSpectrum A,
    ∃ (b : (positionDiscs (X := X) hH hρ P μ).obj) (_ : (positionFrames hH hρ P μ).obj b)
      (g : A ⟶ b.obj.1.algebra), b.obj.1.points 0 = testHom g ≫ x ∧ g.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom)

variable [Subsingleton (Label ρ)]

variable (hH hρ P μ) in
/-- The point of the curve of a chain in a position. -/
def positionPoint : (positionDiscs (X := X) hH hρ P μ).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin 1))).toBasedCategory :=
  (ClassicalPrestack.restrictPointsι _ _ _).comp (labelPoint k H X ρ)

/-- **Crystals on chains in a position with sections are those on the curve.** -/
theorem isEquivalence_dmodPullback_framedPoint [IsCommMonObj (hopfGroup k H)]
    (h : ReachesPoints (X := X) hH hρ P μ) :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
      ((elementsProj _ (positionFrames (X := X) hH hρ P μ)).comp (positionPoint hH hρ P μ))) := by
  refine isEquivalence_dmodPullback_of_reached _ (fun z z' _ _ => ⟨fun m n e => ?_, fun g => ?_⟩)
    fun x hx p => ?_
  · have key := existsUnique_positionMap z.2 z'.2 ((positionDiscs hH hρ P μ).p.map m.1)
      (congrFun ((positionPoint hH hρ P μ).map m.1).2 ⟨0⟩).symm
    exact Subtype.ext (key.unique ⟨rfl, m.2⟩ ⟨(congrArg Subtype.val e).symm, n.2⟩)
  · obtain ⟨m, ⟨hm, hs⟩, -⟩ := existsUnique_positionMap z.2 z'.2 g.1 (congrFun g.2 ⟨0⟩).symm
    exact ⟨⟨m, hs⟩, Subtype.ext hm⟩
  · obtain ⟨b, s, g, hb, hg, hp⟩ := h x.1 (x.2 ⟨0⟩) hx p
    refine ⟨(positionPoint hH hρ P μ).obj b, ⟨g, funext fun i => ?_⟩, ⟨⟨b, s⟩, ⟨𝟙 _⟩⟩, hg, hp⟩
    rw [Subsingleton.elim i ⟨0⟩]
    exact hb.symm

variable (hH hρ P μ) in
/-- The point of the curve of a chain in a position, with units. -/
def unitPoint (I : Type) : (elementsPrestack (positionDiscs (X := X) hH hρ P μ)
    (withUnits (positionFrames hH hρ P μ) I)).toBasedCategory ⥤ᵇ
      (ofFunctor (unitPoints I X (ULift.{u} (Fin 1)))).toBasedCategory where
  obj z := ⟨z.1.obj.1.algebra, (z.2.2, fun _ => z.1.obj.1.points 0)⟩
  map m := ⟨(positionDiscs hH hρ P μ).p.map m.1,
    Prod.ext (congrArg Prod.snd m.2) ((positionPoint hH hρ P μ).map m.1).2⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- **Functions on chains in a position with sections and units are constant.** -/
theorem hasConstantFunctions_withUnits [IsCommMonObj (hopfGroup k H)]
    (h : ReachesPoints (X := X) hH hρ P μ) (I : Type) [Finite I] :
    HasConstantFunctions (deRham (elementsPrestack (positionDiscs (X := X) hH hρ P μ)
      (withUnits (positionFrames hH hρ P μ) I))) := by
  refine HasConstantFunctions.of_reached (unitPoint hH hρ P μ I)
    (fun z z' _ _ => ⟨fun m n e => ?_, fun g => ?_⟩) (fun x hx p => ?_)
    (hasConstantFunctions_unitPoints I X (ULift.{u} (Fin 1)))
  · have key := existsUnique_positionMap z.2.1 z'.2.1 ((positionDiscs hH hρ P μ).p.map m.1)
      (congrFun ((positionPoint hH hρ P μ).map m.1).2 ⟨0⟩).symm
    exact Subtype.ext (key.unique ⟨rfl, congrArg Prod.fst m.2⟩
      ⟨(congrArg Subtype.val e).symm, congrArg Prod.fst n.2⟩)
  · obtain ⟨m, ⟨hm, hs⟩, -⟩ := existsUnique_positionMap z.2.1 z'.2.1 g.1
      (congrFun (congrArg Prod.snd g.2) ⟨0⟩).symm
    exact ⟨⟨m, Prod.ext hs ((congrArg (fun g => (unitFamilies k I).map g z.2.2) hm).trans
      (congrArg Prod.fst g.2))⟩, Subtype.ext hm⟩
  · obtain ⟨b, s, g, hb, hg, hp⟩ := h x.1 (x.2.2 ⟨0⟩) hx p
    refine ⟨⟨b.obj.1.algebra, ((unitFamilies k I).map g x.2.1, fun _ => b.obj.1.points 0)⟩,
      ⟨g, Prod.ext rfl (funext fun i => ?_)⟩, ⟨⟨b, s, (unitFamilies k I).map g x.2.1⟩, ⟨𝟙 _⟩⟩,
        hg, hp⟩
    rw [Subsingleton.elim i ⟨0⟩]
    exact hb.symm

/-- **Classes that are trivial on sections are trivial.** -/
theorem eq_one_of_frames [IsCommMonObj (hopfGroup k H)] (hT : Function.Injective P.torus)
    (h : ReachesPoints (X := X) hH hρ P μ)
    {c : Prestack.SheafClasses (deRham (positionDiscs (X := X) hH hρ P μ))}
    (hc : Prestack.pullbackClass (deRhamMap (elementsProj _ (positionFrames hH hρ P μ))) c = 1) :
    c = 1 := by
  refine eq_one_of_constantFunctions (positionFrames hH hρ P μ) (fun x hx p => ?_)
    (fun m => hasConstantFunctions_families hT (hasConstantFunctions_withUnits h _)) hc
  obtain ⟨y, m, hy, hm⟩ := exists_startFrame (isConnectedHecke_of_eq hρ) x.obj p
  exact ⟨⟨y, x.property.map m⟩, ObjectProperty.homMk m, hy, hm⟩

end SatakeTheory.Tori
