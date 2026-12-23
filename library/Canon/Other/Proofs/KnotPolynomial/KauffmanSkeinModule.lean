import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The Kauffman skein module of the three-sphere

It is the free module on the types of unoriented framed links, the empty one included, modulo
Kauffman's crossing relation, the framing relation and the value of a split trivial knot. The
local pictures are read on diagrams with their blackboard framing.
-/

noncomputable section

namespace Canon

/-- The set of types of unoriented framed links: framed links up to isotopy and change of
direction of components.
-/
def UnorientedFramedLinkType : Type := Quot SpatialFramedLink.IsIsotopicUnoriented

/-- The standard unlink of `n` flat circles with its blackboard framing; for `n = 1` the trivial
framed knot and for `n = 0` the empty link.
-/
def SpatialFramedLink.flatUnlink (n : ℕ) : SpatialFramedLink :=
  (Link.unlink n).blackboard (KnotExample.circles_isProjectionOf_unlink n).1.immersed

namespace SphereKauffmanSkeinModule

/-- The type of a framed link, as a generator of the free module. -/
def linkClass (F : SpatialFramedLink) : UnorientedFramedLinkType := Quot.mk _ F

end SphereKauffmanSkeinModule

open SphereKauffmanSkeinModule (linkClass)

variable {R : Type*} [CommRing R]

/-- The relations of the Kauffman skein module of the three-sphere: `L₊ + L₋ - x (L₀ + L_∞)` for the four pictures at
a crossing, `L⁽¹⁾ - a L` for an added positive kink, and `L ⊔ T₁ - ((a + a⁻¹)/x - 1) L` for an
added flat trivial knot, `L` possibly empty.

-/
def sphereKauffmanSkeinRelations (a x : Rˣ) : Submodule R (UnorientedFramedLinkType →₀ R) :=
  Submodule.span R
    ({y | ∃ (D : UnorientedDiagram) (c : Fin D.numCrossings)
        (Lp Lm LA LB : SpatialFramedLink),
        D.RepresentsFramed Lp ∧ (D.switchCrossing c).RepresentsFramed Lm ∧
        (D.smooth c false).RepresentsFramed LA ∧ (D.smooth c true).RepresentsFramed LB ∧
        y = Finsupp.single (linkClass Lp) 1 + Finsupp.single (linkClass Lm) 1
          - (x : R) • (Finsupp.single (linkClass LA) 1 + Finsupp.single (linkClass LB) 1)} ∪
      {y | ∃ (D : LinkDiagram) (D' : UnorientedDiagram) (c : Fin D.numCrossings) (s : Fin 4)
        (e : Fin D'.numCrossings → Fin D.numCrossings) (L₁ L : SpatialFramedLink),
        D.IsKink c s ∧ D.isPositive c = true ∧ D.IsErasure {c} D' e ∧
        D.toUnorientedDiagram.RepresentsFramed L₁ ∧ D'.RepresentsFramed L ∧
        y = Finsupp.single (linkClass L₁) 1 - (a : R) • Finsupp.single (linkClass L) 1} ∪
      {y | ∃ (D : UnorientedDiagram) (L L' : SpatialFramedLink),
        D.RepresentsFramed L ∧ D.addCircle.RepresentsFramed L' ∧
        y = Finsupp.single (linkClass L') 1
          - ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) • Finsupp.single (linkClass L) 1})

/-- The Kauffman skein module `S₃,∞(S³)` of the oriented three-sphere with parameters `a` and `x`,
the module of Theorem IX.10.2 (i) of the source: the free module on types of unoriented framed
links in the sphere, the empty link included, modulo the skein relation, the framing relation and
the value of an added trivial knot.

-/
abbrev SphereKauffmanSkeinModule (a x : Rˣ) : Type _ :=
  (UnorientedFramedLinkType →₀ R) ⧸ sphereKauffmanSkeinRelations a x

namespace SphereKauffmanSkeinModule

/-- The class of an unoriented framed link in the Kauffman skein module.
-/
def mk (a x : Rˣ) (F : SpatialFramedLink) : SphereKauffmanSkeinModule a x :=
  Submodule.Quotient.mk (Finsupp.single (linkClass F) 1)

variable {a x : Rˣ}

lemma mk_eq_mk_of_isIsotopicUnoriented {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) : mk a x F = mk a x G :=
  congrArg Submodule.Quotient.mk (congrArg (Finsupp.single · 1) (Quot.sound h))

lemma mk_skein {D : UnorientedDiagram} {c : Fin D.numCrossings}
    {Lp Lm LA LB : SpatialFramedLink} (hp : D.RepresentsFramed Lp)
    (hm : (D.switchCrossing c).RepresentsFramed Lm)
    (hA : (D.smooth c false).RepresentsFramed LA) (hB : (D.smooth c true).RepresentsFramed LB) :
    mk a x Lp + mk a x Lm = (x : R) • (mk a x LA + mk a x LB) :=
  sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (.inl (.inl ⟨D, c, Lp, Lm, LA, LB, hp, hm, hA, hB, rfl⟩))))

lemma mk_kink {D : LinkDiagram} {D' : UnorientedDiagram} {c : Fin D.numCrossings} {s : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} {L₁ L : SpatialFramedLink}
    (hk : D.IsKink c s) (hs : D.isPositive c = true) (he : D.IsErasure {c} D' e)
    (h₁ : D.toUnorientedDiagram.RepresentsFramed L₁) (h : D'.RepresentsFramed L) :
    mk a x L₁ = (a : R) • mk a x L :=
  sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (.inl (.inr ⟨D, D', c, s, e, L₁, L, hk, hs, he, h₁, h, rfl⟩))))

lemma mk_addCircle {D : UnorientedDiagram} {L L' : SpatialFramedLink}
    (h : D.RepresentsFramed L) (h' : D.addCircle.RepresentsFramed L') :
    mk a x L' = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) • mk a x L :=
  sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span (.inr ⟨D, L, L', h, h', rfl⟩)))

/-- A linear map out of the skein module is a function of framed link types that satisfies the
three relations. -/
def lift {V : Type*} [AddCommGroup V] [Module R V] (f : UnorientedFramedLinkType → V)
    (hskein : ∀ (D : UnorientedDiagram) (c : Fin D.numCrossings)
      (Lp Lm LA LB : SpatialFramedLink), D.RepresentsFramed Lp →
      (D.switchCrossing c).RepresentsFramed Lm → (D.smooth c false).RepresentsFramed LA →
      (D.smooth c true).RepresentsFramed LB →
      f (linkClass Lp) + f (linkClass Lm) = (x : R) • (f (linkClass LA) + f (linkClass LB)))
    (hkink : ∀ (D : LinkDiagram) (D' : UnorientedDiagram) (c : Fin D.numCrossings) (s : Fin 4)
      (e : Fin D'.numCrossings → Fin D.numCrossings) (L₁ L : SpatialFramedLink),
      D.IsKink c s → D.isPositive c = true → D.IsErasure {c} D' e →
      D.toUnorientedDiagram.RepresentsFramed L₁ → D'.RepresentsFramed L →
      f (linkClass L₁) = (a : R) • f (linkClass L))
    (hcircle : ∀ (D : UnorientedDiagram) (L L' : SpatialFramedLink),
      D.RepresentsFramed L → D.addCircle.RepresentsFramed L' →
      f (linkClass L') = ((↑x⁻¹ : R) * ((a : R) + ↑a⁻¹) - 1) • f (linkClass L)) :
    SphereKauffmanSkeinModule a x →ₗ[R] V :=
  Submodule.liftQ (sphereKauffmanSkeinRelations a x) (Finsupp.linearCombination R f) <| by
    rw [sphereKauffmanSkeinRelations, Submodule.span_le]
    rintro y ((⟨D, c, Lp, Lm, LA, LB, hp, hm, hA, hB, rfl⟩ |
      ⟨D, D', c, s, e, L₁, L, hk, hs, he, h₁, h, rfl⟩) | ⟨D, L, L', h, h', rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    · exact hskein D c Lp Lm LA LB hp hm hA hB
    · exact hkink D D' c s e L₁ L hk hs he h₁ h
    · exact hcircle D L L' h h'

lemma lift_mk {V : Type*} [AddCommGroup V] [Module R V] (f : UnorientedFramedLinkType → V)
    (h₁ h₂ h₃) (F : SpatialFramedLink) :
    lift (a := a) (x := x) f h₁ h₂ h₃ (mk a x F) = f (linkClass F) := by
  rw [lift, mk, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end SphereKauffmanSkeinModule

end Canon

end
