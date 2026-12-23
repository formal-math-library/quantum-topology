import Canon.Lemmas.Quasicategory.CurryEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Values of the mapping space functor

How the Yoneda functor of the ∞-category of spaces evaluates, and that the space of self-maps of
`B(ℤ/2)` is neither `B(ℤ/2)` nor the space of maps into it from the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SimplicialCategory

noncomputable section

namespace SSet

/-- The space of self-maps of `B(ℤ/2)` has two vertices, the identity and the constant map. -/
theorem exists_ne_vertex_sHom_nerve_zmod_two :
    ∃ p q : (sHom (nerve (SingleObj (Multiplicative (ZMod 2))))
      (nerve (SingleObj (Multiplicative (ZMod 2))))) _⦋0⦌, p ≠ q := by
  refine ⟨homEquiv' _ _ (𝟙 _), homEquiv' _ _
    (nerveMap ((Functor.const _).obj (SingleObj.star _))), fun h => ?_⟩
  have h' := (homEquiv' _ _).injective h
  let M := Multiplicative (ZMod 2)
  have h'' := congrArg (fun φ : nerve (SingleObj M) ⟶ nerve (SingleObj M) =>
    φ.app (Opposite.op ⦋1⦌) (nerve.edgeMk (x := SingleObj.star M) (y := SingleObj.star M)
      (Multiplicative.ofAdd (1 : ZMod 2))).edge) h'
  have h₃ := congrArg (fun c : ComposableArrows (SingleObj M) 1 =>
    (c.map' 0 1 : M) = (1 : M)) h''
  exact absurd (h₃.mpr rfl) (show ¬ Multiplicative.ofAdd (1 : ZMod 2) = (1 : M) by decide)

/-- A space with at most one vertex is not the space of self-maps of `B(ℤ/2)`. -/
theorem sHom_nerve_zmod_two_ne {Y : SSet.{0}} [Subsingleton (Y _⦋0⦌)] :
    Y ≠ sHom (nerve (SingleObj (Multiplicative (ZMod 2))))
      (nerve (SingleObj (Multiplicative (ZMod 2)))) := by
  rintro rfl
  obtain ⟨p, q, h⟩ := exists_ne_vertex_sHom_nerve_zmod_two
  exact h (Subsingleton.elim p q)

/-- The nerve of a one-object category has one vertex. -/
theorem subsingleton_nerve_singleObj (M : Type u) [Monoid M] :
    Subsingleton ((nerve (SingleObj M)) _⦋0⦌) :=
  ⟨fun _ _ => nerveEquiv.injective (Subsingleton.elim (α := SingleObj M) _ _)⟩

/-- The maps from the point to a space with one vertex form a space with one vertex. -/
theorem subsingleton_sHom_point (Y : SSet.{u}) [Subsingleton (Y _⦋0⦌)] :
    Subsingleton ((sHom (Δ[0] : SSet.{u}) Y) _⦋0⦌) :=
  ((homEquiv' (Δ[0] : SSet.{u}) Y).symm.trans yonedaEquiv).subsingleton

end SSet
