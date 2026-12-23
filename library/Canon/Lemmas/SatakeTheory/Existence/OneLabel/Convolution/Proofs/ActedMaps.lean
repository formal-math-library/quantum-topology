import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ActedAtlas
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TorsorPoints

/-!
# Maps of crystals on a quotient by a connected group

Let a functor of groups that is represented by a smooth connected affine scheme act on a functor.
The points of the functor are a torsor over those of the quotient prestack.  So a map from a crystal
on the quotient to another one is a map of their pullbacks to the functor, if the second lies there
in a class that is closed under coproducts and loops, and the first has no maps to the loops of this
class.

## Main results

* `SatakeTheory.bijective_hoPullback_actedAtlas`: maps of crystals on the quotient.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack

namespace SatakeTheory

/-- **Maps of crystals on the quotient by a connected group are maps upstairs.** -/
theorem bijective_hoPullback_actedAtlas {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {C : CommAlgCat.{u} k} [Algebra.Smooth k C]
    [ConnectedSpace (PrimeSpectrum C)] (g : G.obj C)
    (hg : ∀ R : CommAlgCat.{u} k, Function.Bijective fun φ : C ⟶ R => G.map φ g)
    (A : ActedFunctor G) {𝒩 : Set ((QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh (ofFunctor A.space).deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh (quotient A).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (actedAtlas A)).app _ M ∈ leftOrthogonal _ 𝒩)
    (hN : (dmodPullback (actedAtlas A)).app _ N ∈ 𝒩) :
    Function.Bijective ((hoPullback (actedAtlas A)).map : (hoObj M ⟶ hoObj N) → _) := by
  have := isEquivalence_framedAtlas A
  refine bijective_hoPullback_comp_elementsProj (smallFrames A) (fun x _ p => ?_) C
    (ContractsToSmooth.of_smooth (A := k) C)
    (fun (b : ActedFunctor.QuotientPoint A) (s : G.obj b.base) (γ : C ⟶ b.base) => s * G.map γ g)
    (fun b s => ?_) (fun {b c} m s γ => ?_) (r := framedAtlas A)
    (isEquivalence_dmodPullback_of_isEquivalence (framedAtlas A)) hsum hloop hM hN
  · refine ⟨x, 𝟙 x, ⟨(1 : G.obj (ActedFunctor.QuotientPoint.base x))⟩, ?_, ?_⟩
    · exact RingHom.Smooth.of_bijective Function.bijective_id
    · exact ⟨p, rfl⟩
  · exact (Group.mulLeft_bijective (G := G.obj (ActedFunctor.QuotientPoint.base b)) s).comp (hg _)
  · have h : ∀ {b c : ActedFunctor.QuotientPoint A} (m : b ⟶ c) (s : G.obj b.base)
        (γ : C ⟶ b.base), m.elem * G.map m.base (s * G.map γ g) =
          m.elem * G.map m.base s * G.map (γ ≫ m.base) g := fun m s γ => by
      rw [Functor.map_comp_apply, map_mul, mul_assoc]
    exact h m s γ

end SatakeTheory
