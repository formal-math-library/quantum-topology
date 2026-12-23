import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.MainEquivalence.Kernels.FrameSections
import Canon.Lemmas.MainEquivalence.Uniformisation.TransitionLoop
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.MainEquivalence.MovedCovector

/-!
# Loops over the slice of a bundle

Loops and bundles under a given one `b` are the points of the product of the loops with the slice of
`b`.  Such a point is given by a map of algebras and a loop.  If `b` is the point of a root over a
bundle with a section on the disc, it has a section on the disc, too.

## Main definitions

* `SatakeTheory.MainEquivalence.loopPoint`: the point of a map of algebras and a loop.
* `SatakeTheory.MainEquivalence.frameUnder`: the section of a bundle under a glued one.
* `SatakeTheory.MainEquivalence.RegluedRoot.loopPoint`: the point under a root.
* `SatakeTheory.MainEquivalence.RegluedRoot.discSection`: the section of a root over the disc.
* `SatakeTheory.MainEquivalence.RegluedRoot.HasValues`: roots with the values of crystals on loops.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.PointFibre
open LanglandsSpectral (sliceBase)
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback)
open Opposite (op)
open scoped MonObj

namespace ClassicalLanglands.OffPoint

variable {J : Type*} [Category* J] {k : Type u} [Field k] {Φ : J ⥤ CommAlgCat.{u} k}
  {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscFamily Φ X}

/-- The map to the point moved by a trivial loop. -/
def toMove (P : OffPoint G C) {g : C.meet.obj (op P.algebra) ⟶ G} (hg : g = 1) : P ⟶ P.move g where
  map := 𝟙 P.algebra
  torsor := .idMap P.torsor (by simp)
  point := by
    show (lift P.point g ≫ P.torsor.act) ≫ 𝟙 _ = C.meet.map (𝟙 P.algebra).op ≫ P.point
    rw [hg, P.torsor.action.act_one_point, op_id, C.meet.map_id, Category.id_comp, Category.comp_id]

end ClassicalLanglands.OffPoint

namespace SatakeTheory.MainEquivalence

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {Z : ClassicalPrestack k}
  {b : Z.obj}

/-- The map of algebras of a point under `b` with a loop. -/
def loopBase (v : ((framedChains k H 1).prod (sliceBase b)).obj) : Z.p.obj b ⟶ v.fst.base :=
  Z.p.map v.snd.2 ≫ eqToHom v.base_eq

theorem exists_slicePoint {S : CommAlgCat.{u} k} (f : Z.p.obj b ⟶ S) :
    ∃ (y : (sliceBase b).obj) (h : (sliceBase b).p.obj y = S), Z.p.map y.2 ≫ eqToHom h = f := by
  obtain ⟨y, m, hm⟩ := Z.exists_lift b f
  obtain rfl := IsHomLift.codomain_eq Z.p f m
  exact ⟨⟨y, m⟩, rfl, (Category.comp_id _).trans (IsHomLift.eq_of_isHomLift Z.p f m).symm⟩

variable (b) in
/-- The point under `b` with a given map of algebras and a given loop. -/
def loopPoint {S : CommAlgCat.{u} k} (f : Z.p.obj b ⟶ S) (g : LoopGroup k H S) :
    ((framedChains k H 1).prod (sliceBase b)).obj where
  fst := ⟨S, fun _ => g⟩
  snd := (exists_slicePoint f).choose
  iso := eqToIso (exists_slicePoint f).choose_spec.choose.symm
  isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (exists_slicePoint f).choose_spec.choose
    ((Category.id_comp _).trans (Category.id_comp _)).symm

theorem loopBase_loopPoint {S : CommAlgCat.{u} k} (f : Z.p.obj b ⟶ S) (g : LoopGroup k H S) :
    loopBase (loopPoint b f g) = f :=
  (exists_slicePoint f).choose_spec.choose_spec

theorem loopSection_one (R : CommAlgCat.{u} k) : loopSection k H R 1 = 1 :=
  mul_eq_left.1 ((loopSection_mul k H R 1 1).symm.trans (congrArg _ (mul_one 1)))

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Frame

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {Q : OffPoint (hopfGroup k H) (pointCover ht)} (F : Glueing Q) {E : BunPoint X (hopfGroup k H)}
  (m : F.toBun ⟶ E)

/-- The section on the disc of a bundle under a glued one. -/
def frameUnder : DiscFrame ht E where
  hom := m.torsor.isPullback.lift ((pointCover ht).disc.map m.map.op ≫ F.frame)
    ((pointCover ht).discMap.app (op E.algebra)) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) F.frame_proj).trans ((pointCover ht).discMap.naturality m.map.op)))
  hom_proj := IsPullback.lift_snd _ _ _ _

/-- A glued bundle restricts to those under it. -/
def toFrameUnder : Q ⟶ (frameUnder F m).offPoint :=
  F.restrictHom (Glueing.ofFrame (C := pointCover ht) E (frameUnder F m).hom
    (frameUnder F m).hom_proj) m (IsPullback.lift_fst _ _ _ _)

end Frame

namespace RegluedRoot

variable {L : StackLine (bunStack X (hopfGroup k H))}

section Cover

variable {C : DiscCover X} {P Q : OffPoint (hopfGroup k H) C} {A S : CommAlgCat.{u} k}

/-- A root over a bundle that is glued after a change of the algebra. -/
def ofHom (n : P ⟶ Q) {f : Q.algebra ⟶ A} {g : C.meet.obj (op A) ⟶ hopfGroup k H}
    (c : RegluedRoot L Q f g) : RegluedRoot L P (n.map ≫ f) g where
  point := c.point
  glueing := Glueing.ofHom (n ≫ Q.toPush f) c.glueing
  hom := c.hom
  isIso := c.isIso

variable {f : P.algebra ⟶ A} {g : C.meet.obj (op A) ⟶ hopfGroup k H} (c : RegluedRoot L P f g)

/-- The algebra of a root is that of its bundle. -/
def inv : (squareRootGerbe L).p.obj c.point ⟶ A :=
  @CategoryTheory.inv _ _ _ _ c.hom.map c.isIso

/-- The point under a root with a given map of algebras and a given loop. -/
def loopPoint (h : A ⟶ S) (l : LoopGroup k H S) :
    ((framedChains k H 1).prod (sliceBase c.point)).obj :=
  MainEquivalence.loopPoint c.point (c.inv ≫ h) l

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
theorem hom_loopBase (h : A ⟶ S) (l : LoopGroup k H S) :
    c.hom.map ≫ loopBase (c.loopPoint h l) = h :=
  (congrArg (c.hom.map ≫ ·) (loopBase_loopPoint _ _)).trans
    (@IsIso.hom_inv_id_assoc _ _ _ _ c.hom.map c.isIso _ h)

end Cover

variable {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
  {E : OffPoint (hopfGroup k H) (pointCover ht)}

/-- The section of a root over the disc at the point. -/
def discSection {A : CommAlgCat.{u} k} {f : E.algebra ⟶ A}
    {g : (pointCover ht).meet.obj (op A) ⟶ hopfGroup k H} (c : RegluedRoot L E f g) :
    DiscSection x ((squareRootGerbeProj L).obj c.point) :=
  (frameUnder c.glueing c.hom).discSection

variable (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1))

/-- The restriction of a root at the trivial loop. -/
def toFrame : E ⟶ (frameUnder c₀.glueing c₀.hom).offPoint :=
  OffPoint.factor (𝟙 E) (E.toPush (𝟙 E.algebra) ≫ (E.push (𝟙 E.algebra)).toMove
    (loopSection_one E.algebra) ≫ toFrameUnder c₀.glueing c₀.hom) c₀.hom.map rfl

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {𝒟 : Type*} [Category* 𝒟]

/-- The crystals `Θ` on loops over the slice of a root `c₀` have the values of the crystals `Ξ` at a
root `c` over the bundle that a loop makes. -/
def HasValues (Θ : 𝒟 ⥤ StableHomotopy (Prestack.isStableCategory_qcoh
      ((framedChains k H 1).prod (sliceBase c₀.point)).deRham))
    (Ξ : 𝒟 ⥤ StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham))
    {S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S] {f : E.algebra ⟶ S} {g : LoopGroup k H S}
    (c : RegluedRoot L E f (loopSection k H S g))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] : Prop :=
  haveI : Algebra.Smooth k
    (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj (c₀.loopPoint f g)) := hS
  Nonempty (Θ ⋙ chartComplex (c₀.loopPoint f g) ⋙ derivedPullback c.hom.map.hom ≅
    Ξ ⋙ chartComplex c.point)

end RegluedRoot

end SatakeTheory.MainEquivalence

end
