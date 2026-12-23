/-
The monodromy of a cover by the plane times the circle.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy

The fundamental group acts on the points over the base point on the right and the deck group on
the left, so the deck transformation of a class, inverted, is a homomorphism.  For a marked cover
it is, read through the presentation, the map to the orbifold group.

## Main definitions

* `NormalSurfaces.SeifertClass.FibreCover.monodromyHom`: the homomorphism.

## Main results

* `NormalSurfaces.SeifertClass.MarkedCover.monodromyHom_presentation`: it forgets the fibre.
-/

open Manifold3
open scoped Manifold unitInterval

universe u

noncomputable section

namespace NormalSurfaces.SeifertClass

namespace FibreCover

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G)

/-- The inverse of the deck transformation that carries a point to the end of the lift of a
class, as a homomorphism. -/
def monodromyHom (a : ℂ × Circle) : FundamentalGroup M (P.proj a) →* G :=
  letI := P.action
  (MulEquiv.inv' G).symm.toMonoidHom.comp
    (P.isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨a, rfl⟩)

/-- The end of the lift of a class. -/
theorem deck_monodromyHom (a : ℂ × Circle) (c : FundamentalGroup M (P.proj a)) :
    P.deck (P.monodromyHom a c)⁻¹ a = (P.isCoveringMap.monodromy c ⟨a, rfl⟩ : ℂ × Circle) := by
  let := P.action
  refine Eq.trans ?_ P.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul
  simp [monodromyHom, deck]

/-- The homomorphism is determined by the end of a lift. -/
theorem monodromyHom_eq {a : ℂ × Circle} {c : FundamentalGroup M (P.proj a)} {q : G}
    (h : (P.isCoveringMap.monodromy c ⟨a, rfl⟩ : ℂ × Circle) = P.deck q a) :
    P.monodromyHom a c = q⁻¹ := by
  rw [← inv_eq_iff_eq_inv]
  exact P.deck_left_injective a ((P.deck_monodromyHom a c).trans h)

/-- The lift of a path ends where a path over it ends. -/
theorem monodromy_eq_of_lift {x y : M} (γ : Path x y) {e : P.proj ⁻¹' {x}} {z : ℂ × Circle}
    (L : Path (e : ℂ × Circle) z) (h : ∀ t : I, γ t = P.proj (L t)) :
    (P.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e : ℂ × Circle) = z := by
  have hγ : γ.toContinuousMap 0 = P.proj e := γ.source.trans e.2.symm
  have hL : L.toContinuousMap = P.isCoveringMap.liftPath γ.toContinuousMap e hγ :=
    (P.isCoveringMap.eq_liftPath_iff' hγ).2 ⟨funext fun t => (h t).symm, L.source⟩
  exact (DFunLike.congr_fun hL 1).symm.trans L.target

/-- A lifted loop gives the deck transformation at its end. -/
theorem monodromyHom_fromPath {a : ℂ × Circle} {q : G} (L : Path a (P.deck q a))
    (γ : Path (P.proj a) (P.proj a)) (h : ∀ t : I, γ t = P.proj (L t)) :
    P.monodromyHom a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = q⁻¹ :=
  P.monodromyHom_eq (P.monodromy_eq_of_lift γ L h)

/-- Monodromy commutes with the deck group. -/
theorem monodromy_deck {x y : M} (γ : Path.Homotopic.Quotient x y) (q : G)
    (e : P.proj ⁻¹' {x}) :
    (P.isCoveringMap.monodromy γ ⟨P.deck q e, (P.proj_deck q e).trans e.2⟩ : ℂ × Circle) =
      P.deck q (P.isCoveringMap.monodromy γ e) := by
  let := P.action
  exact congrArg Subtype.val
    (P.isQuotientCoveringMap.monodromy_toPermFiber (γ := γ) (g := q) (e := e))

end FibreCover

namespace MarkedCover

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {ε : Bool}
  {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- **The monodromy forgets the fibre.** -/
theorem monodromyHom_presentation (P : MarkedCover o S ε g α β b) (x : SeifertGroup ε g α β b) :
    P.monodromyHom P.basePoint (P.presentation x) = toOrbifold ε g α β b x := by
  suffices (P.monodromyHom P.basePoint).comp P.presentation.toMonoidHom =
      toOrbifold ε g α β b from DFunLike.congr_fun this x
  refine PresentedGroup.ext fun a => ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, toOrbifold, PresentedGroup.toGroup.of]
  rcases a with - | a
  · obtain ⟨γ, hγ, he⟩ := P.presentation_fibre
    have hend : ((P.basePoint.1, P.basePoint.2 * Circle.exp (2 * Real.pi * ((1 : I) : ℝ))) :
        ℂ × Circle) = P.toFibreCover.deck 1 P.basePoint := by simp
    let L : Path P.basePoint (P.toFibreCover.deck 1 P.basePoint) :=
      { toFun := fun t => (P.basePoint.1, P.basePoint.2 * Circle.exp (2 * Real.pi * (t : ℝ)))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := hend }
    rw [he, P.toFibreCover.monodromyHom_fromPath L γ hγ]
    simp
  · obtain ⟨γ, hγ, he⟩ := P.presentation_gen a
    rw [← inv_inj, ← map_inv, he, P.toFibreCover.monodromyHom_fromPath (P.edge a) γ hγ]
    simp

end MarkedCover

end NormalSurfaces.SeifertClass
