/-
The products of sums of tube classes in the trivial system.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TrivialSystem
import Canon.Lemmas.TopologicalTheories.Rank.Base.TubeValues

/-!
# Products of sums of tube classes

The product of a sum of primitives of tube classes, each at a group element, with a sum of tube
classes is the sum of the linking numbers of the cores at the quotients of the elements, weighted
by the signs of the tubes and the values of the classes.

## Main results

* `FarTopology.Rank.Base.exists_forall_cupValue_sum`: the sum formula.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology GroupRing Knot Knot.HalfSolvable
open TopologicalFour TopologicalFour.InfiniteRank
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [Subsingleton (singularCohomologyB ℚ X ℚ 1)] {Γ : Type} [Group Γ]

/-- A tube with an integral class on its core: a value on a meridian disc and a primitive. -/
def IsTubeClass (e : C(EuclideanSpace ℝ (Fin 3), X))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) (w : singularCochain X ℤ 2) (d : ℤ)
    (l : singularCochain X ℂ 1) : Prop :=
  IsVanishingOn w (tubeBall e T 0)ᶜ ∧ singularCoboundary ℂ X ℂ 2 (intCochain w) = 0 ∧
    singularCoboundary ℂ X ℂ 1 l = intCochain w ∧
      ∃ A : singularChain (EuclideanSpace ℝ (Fin 3)) 2,
        singularChainBoundary _ 2 A = loopChain (meridianLoop T 1) ∧
          Finsupp.linearCombination ℤ (intCochain w) (singularChainPush 2 e A) = d

/-- **Products of sums of tube classes.** -/
theorem exists_forall_cupValue_sum {O : singularChain X 3 → X → Prop} (hO : IsOrientation O)
    {e : C(EuclideanSpace ℝ (Fin 3), X)} (he : Topology.IsOpenEmbedding e) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ {ι ι' : Type} [Fintype ι] [Fintype ι']
      {K : ι → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      {K' : ι' → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      (T : ∀ i, Tube (K i)) (T' : ∀ j, Tube (K' j))
      (w : ι → singularCochain X ℤ 2) (w' : ι' → singularCochain X ℤ 2)
      (d : ι → ℤ) (d' : ι' → ℤ) (l : ι → singularCochain X ℂ 1) (g : ι → Γ) (g' : ι' → Γ),
      (∀ i, IsTubeClass e (T i) (w i) (d i) (l i)) →
      (∀ j, ∃ l', IsTubeClass e (T' j) (w' j) (d' j) l') →
      (∀ i j, Disjoint (tubeBall e (T i) 0) (tubeBall e (T' j) 0)) →
      ∀ z : singularChain X 3, IsOrientedFundamentalChain O univ z →
      z ∈ singularChainsIn X (⋃ i, tubeBall e (T i) 0)ᶜ 3 ⊔
        singularChainsIn X (⋃ j, tubeBall e (T' j) 0)ᶜ 3 →
      cupValue (fun _ => (1 : Γ)) 1 2 3 z (∑ i, fun σ => MonoidAlgebra.single (g i) (l i σ))
          (∑ j, fun σ => MonoidAlgebra.single (g' j) (intCochain (w' j) σ)) =
        ∑ i, ∑ j, MonoidAlgebra.single ((g i)⁻¹ * g' j) ((k : ℂ) *
          (tubeSign (T i) * (d i : ℂ)) * (tubeSign (T' j) * (d' j : ℂ)) *
          (curveLinkingNumber (K i 0) (K' j 0) : ℂ)) := by
  obtain ⟨k, hk, hkey⟩ := exists_forall_cupValue_tubePairing (Γ := Γ) hO he
  refine ⟨k, hk, fun {ι ι'} _ _ {K K'} T T' w w' d d' l g g' hw hw' hdisj z hz hzs => ?_⟩
  classical
  set Φ : ι → singularCochain X (MonoidAlgebra ℂ Γ) 1 :=
    fun i σ => MonoidAlgebra.single (g i) (l i σ)
  set Ψ : ι' → singularCochain X (MonoidAlgebra ℂ Γ) 2 :=
    fun j σ => MonoidAlgebra.single (g' j) (intCochain (w' j) σ)
  rw [map_sum]
  have hleft : ∀ ψ, cupValue (fun _ => (1 : Γ)) 1 2 3 z (∑ i, Φ i) ψ =
      ∑ i, cupValue (fun _ => (1 : Γ)) 1 2 3 z (Φ i) ψ := fun ψ =>
    map_sum (AddMonoidHom.mk' (fun φ => cupValue (fun _ => (1 : Γ)) 1 2 3 z φ ψ)
      fun φ φ' => cupValue_add_left z φ φ' ψ) Φ Finset.univ
  simp only [hleft]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hw0, hwc, hl, A, hA, hd⟩ := hw i
  obtain ⟨_, hw0', hwc', -, A', hA', hd'⟩ := hw' j
  refine (hkey (K i) (K' j) (T i) (T' j) 0 1 0 1 le_rfl one_pos le_rfl one_pos (hdisj i j)
    _ _ A A' hwc (isVanishingOn_intCochain hw0) hA hwc' (isVanishingOn_intCochain hw0') hA' _ hl z
    hz ?_ (g i) (g' j)).trans ?_
  · have h : (⋃ i, tubeBall e (T i) 0)ᶜ ⊆ (tubeBall e (T i) 0)ᶜ :=
      compl_subset_compl.2 (subset_iUnion (fun i => tubeBall e (T i) 0) i)
    have h' : (⋃ j, tubeBall e (T' j) 0)ᶜ ⊆ (tubeBall e (T' j) 0)ᶜ :=
      compl_subset_compl.2 (subset_iUnion (fun j => tubeBall e (T' j) 0) j)
    exact sup_le_sup (singularChainsIn_mono h 3) (singularChainsIn_mono h' 3) hzs
  · rw [hd, hd', map_intCast]

end FarTopology.Rank.Base

end
