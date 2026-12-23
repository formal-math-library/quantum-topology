/-
Bordisms out of the empty surface under a cobordism with empty incoming base.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism

/-!
# The manifold of a filling as a bordism out of the empty surface

A cobordism with empty incoming base is a bordism from the empty surface to its outgoing base,
and to the empty surface when that base is empty as well.

## Main definitions

* `ShortProofs.SurgeryHQFT.Outlet`: collars of the whole boundary by a closed surface.
* `ShortProofs.SurgeryHQFT.baseOutlet`, `ShortProofs.SurgeryHQFT.emptyOutlet`: the two cases.
-/

open Set Function HQFT AlgebraicTopology BordismB DGGPR DefectTQFT DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

universe v'

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} (V : XCobordism.{0} X x 2)

/-- A collar of the whole boundary of a cobordism by a closed surface, the outgoing end. -/
structure Outlet (F : BordismB.ClosedOrientedManifold 2) where
  /-- The collar. -/
  collar : EuclideanHalfSpace 1 × F.carrier → V.W
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ collar
  injective : Injective collar
  reverses : (BordismB.halfLine.prod F.orientation).Preserves
    (-V.orientation.toOrientation) collar
  boundary_eq : (𝓡∂ (2 + 1)).boundary V.W = collar '' {p | p.1.1 0 = 0}

variable {V}

/-- The bordism from the empty surface given by an outlet. -/
@[reducible]
def Outlet.bordism {F : BordismB.ClosedOrientedManifold 2} (O : Outlet V F) :
    BordismB ExtendedSurface.empty.surface F :=
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := PUnit.{1})
  have : IsEmpty (EuclideanHalfSpace 1 × ExtendedSurface.empty.surface.carrier) :=
    Prod.isEmpty_right
  { carrier := V.W
    orientation := V.orientation.toOrientation
    inCollar := isEmptyElim
    outCollar := O.collar
    isLocalDiffeomorph_inCollar := isEmptyElim
    injective_inCollar := isEmptyElim
    preserves_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := O.isLocalDiffeomorph
    injective_outCollar := O.injective
    reverses_outCollar := O.reverses
    disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p
    boundary_eq := by
      rw [eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × ExtendedSurface.empty.surface.carrier |
        p.1.1 0 = 0}, image_empty, empty_union]
      exact O.boundary_eq }

variable (V)

/-- The outgoing base is an outlet when the incoming one is empty. -/
def baseOutlet [IsEmpty V.base₀.M] : Outlet V (toClosedSurface V.xBase₁) where
  collar := (cobordismBordism V).outCollar
  isLocalDiffeomorph := (cobordismBordism V).isLocalDiffeomorph_outCollar
  injective := (cobordismBordism V).injective_outCollar
  reverses := (cobordismBordism V).reverses_outCollar
  boundary_eq := by
    have : IsEmpty (EuclideanHalfSpace 1 × (toClosedSurface V.xBase₀).carrier) :=
      @Prod.isEmpty_right _ _ ‹IsEmpty V.base₀.M›
    refine (cobordismBordism V).boundary_eq.trans ?_
    rw [eq_empty_of_isEmpty
      {p : EuclideanHalfSpace 1 × (toClosedSurface V.xBase₀).carrier | p.1.1 0 = 0}, image_empty,
      empty_union]
    rfl

/-- The bottom of the outgoing collar is the outgoing base. -/
theorem baseOutlet_collar [IsEmpty V.base₀.M] (m : V.xBase₁.M) :
    (baseOutlet V).collar (Manifold.halfLineMk 0, m) = V.incl₁ m :=
  cobordismBordism_outCollar V m

/-- A cobordism between empty bases has the empty surface as outlet. -/
def emptyOutlet [IsEmpty V.base₀.M] [IsEmpty V.base₁.M] :
    Outlet V ExtendedSurface.empty.surface :=
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := PUnit.{1})
  have : IsEmpty (EuclideanHalfSpace 1 × ExtendedSurface.empty.surface.carrier) :=
    Prod.isEmpty_right
  { collar := isEmptyElim
    isLocalDiffeomorph := isEmptyElim
    injective := isEmptyElim
    reverses := isEmptyElim
    boundary_eq := by
      rw [eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × ExtendedSurface.empty.surface.carrier |
        p.1.1 0 = 0}, image_empty]
      refine (baseOutlet V).boundary_eq.trans ?_
      have : IsEmpty (EuclideanHalfSpace 1 × (toClosedSurface V.xBase₁).carrier) :=
        @Prod.isEmpty_right _ _ ‹IsEmpty V.base₁.M›
      rw [eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 × (toClosedSurface V.xBase₁).carrier |
        p.1.1 0 = 0}, image_empty] }

/-- The bordism of the outgoing base is that of the cobordism with its empty incoming end read
on the empty surface. -/
theorem bordism_baseOutlet [IsEmpty V.base₀.M]
    (e : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (toClosedSurface V.xBase₀).carrier)
    (he : ExtendedSurface.empty.surface.orientation.Preserves
      (toClosedSurface V.xBase₀).orientation e) :
    (baseOutlet V).bordism = (cobordismBordism V).relabelIn e he := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty (C := PUnit.{1})
  have h : (baseOutlet V).bordism.inCollar = ((cobordismBordism V).relabelIn e he).inCollar :=
    funext fun p => isEmptyElim p.2
  simp only [Outlet.bordism, BordismB.relabelIn, baseOutlet] at h ⊢
  congr 1

end ShortProofs.SurgeryHQFT

end
