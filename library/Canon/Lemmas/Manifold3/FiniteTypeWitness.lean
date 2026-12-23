/-
Alternating sums with one member: a framed knot and a Y-graph of the 3-sphere which have one.
-/
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Clasper.SphereYSimplyConnected

/-!
# Alternating sums with one member

The alternating sum of a framed knot `K` in a homology sphere `M` is the class of `M` minus the
class of the surgered manifold, when this is a homology sphere; the same holds for one Y-graph.
The trefoil of the 3-sphere with framing `1` and the Y-clasper of the 3-sphere are examples.

## Main statements

* `Manifold3.isLinkBracket_knot`: the alternating sum of a framed knot.
* `Manifold3.isYBracket_one`: the alternating sum of one Y-graph.
* `Manifold3.exists_isLinkBracket_trefoil_tube`: the tube of the trefoil `T(2, 3)` twisted `-5`
  times with respect to the Clifford torus, which has framing `1`, has an alternating sum.
* `Manifold3.exists_isYBracket_unitSphere`: the Y-clasper of the 3-sphere has an alternating
  sum, for suitable solid tori around its framed link.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable (R : Type*) [CommRing R] {M W : BordismB.ClosedOrientedManifold 3}

/-- **The alternating sum of a framed knot.**  Let `T` be a tube around a knot in the homology
sphere `M`, and let the homology sphere `W` be obtained from `M` by the surgery with coefficient
`0 / 1` along `T`.  Then the class of `M` minus the class of `W` is the alternating sum of the
knot framed by `T`. -/
theorem isLinkBracket_knot (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {L : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube L)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    IsLinkBracket R T (Finsupp.single (HomologySphereClass.mk M hM) 1 -
      Finsupp.single (HomologySphereClass.mk W hW) 1) := by
  classical
  have key : ∀ P : BordismB.ClosedOrientedManifold 3, P = M ∨ P = W →
      IsIntegralHomologySphere (𝓡 3) P.carrier := by
    rintro P (rfl | rfl)
    exacts [hM, hW]
  have key0 : ∀ P : BordismB.ClosedOrientedManifold 3, P = M →
      Clasper.IsTubeSurgery M.orientation (fun i : ((∅ : Finset (Fin 1)) : Type) => T i)
        P.orientation := by
    rintro P rfl
    have : IsEmpty ↥(∅ : Finset (Fin 1)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    exact Clasper.isTubeSurgery_of_isEmpty_self _ _
  have key1 : ∀ P : BordismB.ClosedOrientedManifold 3, P = W →
      Clasper.IsTubeSurgery M.orientation (fun i : (({0} : Finset (Fin 1)) : Type) => T i)
        P.orientation := by
    rintro P rfl
    exact ⟨1, ⟨fun _ => ⟨0, Finset.mem_singleton_self 0⟩, fun _ => 0,
      fun _ => Subsingleton.elim _ _, fun i => Subtype.ext (Subsingleton.elim _ _)⟩, L, T,
      fun j => by rw [Subsingleton.elim j 0]; rfl, hS⟩
  refine ⟨fun s => if s = ∅ then M else W, fun s => key _ ?_, fun s => ?_, ?_⟩
  · by_cases hs : s = ∅
    · exact Or.inl (if_pos hs)
    · exact Or.inr (if_neg hs)
  · have hs : s = ∅ ∨ s = {0} := by
      revert s
      decide
    rcases hs with rfl | rfl
    · exact key0 _ (if_pos rfl)
    · exact key1 _ (if_neg (by decide))
  · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
    rfl

/-- **The alternating sum of one Y-graph.**  Let `G` be a Y-graph in the homology sphere `M`
with solid tori `κ` around its framed link, inside a neighbourhood `U`, and let the homology
sphere `W` be obtained from `M` by surgery along these solid tori.  Then the class of `M` minus
the class of `W` is the alternating sum of the family with the one member `G`. -/
theorem isYBracket_one (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    {U : Set M.carrier} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M.carrier}
    (hκ : G.IsSurgeryTube U κ) (hS : Clasper.IsTubeSurgery M.orientation κ W.orientation) :
    IsYBracket R (fun _ : Fin 1 => G) (fun _ => κ)
      (Finsupp.single (HomologySphereClass.mk M hM) 1 -
        Finsupp.single (HomologySphereClass.mk W hW) 1) := by
  classical
  let hu : Unique ↥({0} : Finset (Fin 1)) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  have hemp : IsEmpty (Σ _ : ((∅ : Finset (Fin 1)) : Type), Fin G.numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  have key : ∀ P : BordismB.ClosedOrientedManifold 3, P = M ∨ P = W →
      IsIntegralHomologySphere (𝓡 3) P.carrier := by
    rintro P (rfl | rfl)
    exacts [hM, hW]
  have key0 : ∀ P : BordismB.ClosedOrientedManifold 3, P = M →
      Clasper.IsTubeSurgery M.orientation
        (fun p : (Σ _ : ((∅ : Finset (Fin 1)) : Type), Fin G.numEdges × Bool) => κ p.2)
        P.orientation := by
    rintro P rfl
    exact Clasper.isTubeSurgery_of_isEmpty_self _ _
  have key1 : ∀ P : BordismB.ClosedOrientedManifold 3, P = W →
      Clasper.IsTubeSurgery M.orientation
        (fun p : (Σ _ : (({0} : Finset (Fin 1)) : Type), Fin G.numEdges × Bool) => κ p.2)
        P.orientation := by
    rintro P rfl
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun p : (Σ _ : (({0} : Finset (Fin 1)) : Type), Fin G.numEdges × Bool) => κ p.2)
      (Equiv.uniqueSigma
        (fun _ : (({0} : Finset (Fin 1)) : Type) => Fin G.numEdges × Bool)).symm).1 hS
  refine ⟨fun _ => U, fun s => if s = ∅ then M else W, fun s => key _ ?_, fun _ => ⟨hG, hκ⟩,
    fun i j h => absurd (Subsingleton.elim i j) h, fun s => ?_, ?_⟩
  · by_cases hs : s = ∅
    · exact Or.inl (if_pos hs)
    · exact Or.inr (if_neg hs)
  · have hs : s = ∅ ∨ s = {0} := by
      revert s
      decide
    rcases hs with rfl | rfl
    · exact key0 _ (if_pos rfl)
    · exact key1 _ (if_neg (by decide))
  · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
    rfl

/-- **A framed knot with an alternating sum.**  The tube of the trefoil `T(2, 3)` of the
3-sphere twisted `-5` times with respect to the Clifford torus has framing `1`, so surgery along
it gives an integral homology sphere, and the framed trefoil has an alternating sum. -/
theorem exists_isLinkBracket_trefoil_tube (h : Int.gcd 2 3 = 1) :
    ∃ x : HomologySphereClass →₀ R, IsLinkBracket R
      (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
              orientation := Manifold.sphereOrientation 3 })
      (Knot.TorusKnotTube.tube 2 3 h (-5)) x := by
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    ({ carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
       orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3)
    (Knot.TorusKnotTube.tube 2 3 h (-5)) (Knot.TorusKnotTube.preservesOrientation_tube 2 3 h _)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  have hH : IsIntegralHomologySphere (𝓡 3) N.carrier :=
    hN.isIntegralHomologySphere_torusKnot_iff.2 (by norm_num)
  exact ⟨_, isLinkBracket_knot R isIntegralHomologySphere_unitSphere hH _ hN⟩

/-- **A Y-graph with an alternating sum.**  The Y-clasper of the 3-sphere has an alternating
sum, for suitable solid tori around its framed link: surgery along them gives an integral
homology sphere. -/
theorem exists_isYBracket_unitSphere :
    ∃ (κ : Fin Clasper.sphereY.numEdges × Bool → ℝ × ℂ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : HomologySphereClass →₀ R),
      IsYBracket R
        (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                orientation := Manifold.sphereOrientation 3 })
        (fun _ : Fin 1 => Clasper.sphereY) (fun _ => κ) x := by
  obtain ⟨N, hN, U, κ, hκ, hT⟩ := Clasper.exists_isIntegralHomologySphere_isSurgeryResult_sphereY
  exact ⟨κ, _, isYBracket_one R
    (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
            orientation := Manifold.sphereOrientation 3 })
    isIntegralHomologySphere_unitSphere hN
    ⟨rfl, rfl, rfl, Clasper.isConnected_sphereY_carrier⟩ hκ hT⟩

end Manifold3
