/-
The point at infinity and the framing for an alternating sum of Y-graphs.
-/
import Canon.Lemmas.Manifold.StandardFraming.Proofs.Exists
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces

/-!
# The base data of an alternating sum

A point outside the neighbourhoods of all members, a parametrisation of a ball round it off all
supports and a framing standard at infinity there give turned framings, standard at infinity, of
all manifolds of the alternating sum.

## Main results

* `Manifold3.KKT.exists_baseData`.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier} {U O : Fin d → Set M.carrier}

/-- **The base data**: a framing standard at a point outside all neighbourhoods, for a
parametrisation off all supports, with turned framings of all manifolds of the family, standard
at the images of the point. -/
theorem exists_baseData [ConnectedSpace M.carrier]
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hW : ∀ s, Nonempty (W s).carrier)
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    {K : Fin d → Set M.carrier} (hK : ∀ i, IsMemberSupport (S i) (U i) (κ i) (K i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) (hOU : ∀ i, O i ⊆ U i) :
    ∃ (P : GluedFamily κ O) (e : E₃ → M.carrier) (r : ℝ)
      (τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (D : MemberTurns κ U τ),
      P.manifold = W ∧ P.support = K ∧ D.support = P.support ∧
      IsStandardAtInfinity M.orientation e r τ ∧ (∀ i, e 0 ∉ U i) ∧
      (∀ i w, e w ∉ P.support i) ∧
      ∀ s, IsStandardAtInfinity (P.manifold s).orientation ((P.gluing s).map ∘ e) r
        (D.framing (P.gluing s)) := by
  obtain ⟨P, hPW, hPK, hD⟩ := exists_gluedFamily hW (fun i => (hS i).1) hK hU hsurg hO hKO hOU
  obtain ⟨x₀, hx₀⟩ := exists_notMem_neighbourhoods hS hU
  obtain ⟨e, r, τ, he0, heO, hτ⟩ := M.exists_isStandardAtInfinity_mem
    (isCompact_iUnion P.isCompact_support).isClosed.isOpen_compl (x₀ := x₀) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hx₀ i (hOU i (P.support_subset i hi))
  have he : ∀ i w, e w ∉ P.support i := fun i w h => heO w (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨D, hDK⟩ := hD τ {e 0}ᶜ isOpen_compl_singleton
    (fun i => subset_compl_singleton_iff.2 (he0 ▸ hx₀ i)) hτ.2.2.2.1 hτ.2.2.2.2.1
  exact ⟨P, e, r, τ, D, hPW, hPK, hDK, hτ, fun i => he0 ▸ hx₀ i, he, fun s =>
    D.isStandardAtInfinity_framing (P.gluing s) hU hτ fun i _ w _ => hDK ▸ he i w⟩

end Manifold3.KKT

end
