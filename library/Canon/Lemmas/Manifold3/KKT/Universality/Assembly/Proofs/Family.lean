/-
The propagators in pieces of an alternating sum of Y-graphs.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Proofs.FamilyData
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Proofs.MemberPropagators
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.MemberNodeForms
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.FamilySum

/-!
# Propagators in pieces of an alternating sum

The manifolds of every alternating sum of Y-graphs in a rational homology sphere carry propagators
in pieces with framing numbers whose alternating sum vanishes.

## Main results

* `Manifold3.KKT.exists_family_splitPropagators`.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold Node

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U : Fin k → Set M.carrier}
  {W : Finset (Fin k) → BordismB.ClosedOrientedManifold 3}

/-- Closed one-forms of a rational homology sphere are exact. -/
theorem exists_extDeriv_eq_of_isRationalHomologySphere
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (ν : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (hν : IsSmoothForm (𝓡 3) ν)
    (hd : Manifold.extDeriv (𝓡 3) ν = 0) :
    ∃ g, IsSmoothForm (𝓡 3) g ∧ Manifold.extDeriv (𝓡 3) g = ν := by
  obtain ⟨-, -, -, -, _, _⟩ := hM
  have : LocallyPathConnectedSpace M.carrier := ChartedSpace.locallyPathConnectedSpace E₃ M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact exists_extDeriv_eq_of_finite_homology hν hd

/-- **Propagators in pieces of an alternating sum.** -/
theorem exists_family_splitPropagators (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hW : ∀ t, IsRationalHomologySphere (𝓡 3) (W t).carrier)
    (hsurg : ∀ t : Finset (Fin k), IsTubeSurgery M.orientation
      (fun p : (Σ i : t, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W t).orientation) :
    ∃ P : SplitPropagators k, ∀ t, P.manifold t = W t := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  choose ends twist χ hχ hUχ hκ using fun i => (hS i).2
  have hK : ∀ i, IsMemberSupport (S i) (U i) (κ i) (atlasSupport (χ i)) := fun i =>
    ⟨ends i, twist i, χ i, hχ i, hUχ i, hκ i, rfl⟩
  have hne : ∀ t, Nonempty (W t).carrier := fun t => by
    have := (hW t).2.2.2.2.1
    infer_instance
  obtain ⟨P, e, r, τ, D, hPW, hPK, hDK, hstd, heU, heK, hframe⟩ :=
    exists_baseData (O := U) hne hS hK hU hsurg (fun i => (hK i).spec.1)
      (fun i => (hK i).spec.2.2.1) fun i => Subset.rfl
  obtain ⟨S₀, β, G, N, hsplit⟩ :=
    hstd.exists_splitPropagator (exists_extDeriv_eq_of_isRationalHomologySphere hM)
  choose v l hl hall using fun i => exists_node_leaves (hχ i) (hS i).1
  choose f g θ hf hf0 hfv hrest using fun i =>
    exists_memberForms (hχ i) (hκ i) (hl i) (hall i) (a := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨η, hη, hloc, -⟩ := exists_memberPropagators hM hU (fun i => Subset.rfl) P D hDK hχ hUχ hκ
    (fun i => congrFun hPK i) (fun i => (hS i).1) hl heU heK hframe hsplit
    (a := 1 / 12) (by norm_num) f hf
    (fun i p y hy => hf0 i p y (congrFun hPK i ▸ hy))
    (fun i p x => angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) x -
      Manifold.extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x)
    (fun _ _ _ => rfl) hfv
  subst hPW
  obtain ⟨number, hnum, hsum⟩ := P.exists_asymptoticNumber_of_isYGraph D hU hDK hS hsurg hstd
    fun i w _ => heK i w
  obtain ⟨Q, -, hQ⟩ := P.exists_splitPropagators D η hloc e r hη number hnum hsum
  exact ⟨Q, hQ⟩

end Manifold3.KKT

end
