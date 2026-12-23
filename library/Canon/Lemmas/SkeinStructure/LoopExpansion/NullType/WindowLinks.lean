/-
The links of the states with the layers confined to windows.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowArcs
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBump

/-!
# The links of the states in their windows

The link of a knot and the cores of a state is isotopic to the link in which every core at a
node is lifted inside the window only, fully in a trivial state and not at all in a Borromean
one.  Where the chart of a node reaches no slot, nothing else of this link appears in it.

## Main results

* `SkeinStructure.NullType.eq_of_node_eq_windowed`: what a chart of a node shows of the link.
* `SkeinStructure.NullType.exists_windowLinks`: the links of all states.
-/

open Set Function Real
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The lift by nothing changes nothing. -/
theorem windowLift_zero (k : Fin 3) (p : ℝ × ℂ) : windowLift k 0 p = p := by
  simp [windowLift]

variable {m : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {node : Fin m → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {leaf : Fin m → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {twist : Fin m → Fin 3 → Bool} {S : Finset (Fin m)}

/-- A core at a node, lifted in the window in the state of `S`. -/
theorem blendedCore_windowBump_node (i : Fin m) (k : Fin 3) (t : ℝ) :
    blendedCore windowBump 1 node leaf S (i, k, false) t =
      node i (windowLift k (if i ∈ S then 0 else 1) (nodeCore k t)) := by
  by_cases h : i ∈ S
  · rw [blendedCore, if_neg (fun h' => h'.2 h), if_pos h, windowLift_zero]
    simp [stateTubes, stateTube, h, nodeCore]
  · rw [blendedCore, if_pos ⟨rfl, h⟩, if_neg h, blendCore_windowBump_one]
    rfl

/-- A core at a leaf is that of the state. -/
theorem blendedCore_windowBump_leaf (i : Fin m) (k : Fin 3) (t : ℝ) :
    blendedCore windowBump 1 node leaf S (i, k, true) t = leaf i k (stdTube (t, 0)) := by
  simp [blendedCore, stateTubes, stateTube]

/-- The cores lifted in the window stay in the domain of the node. -/
theorem windowLift_nodeCore_mem_nodeDomain (i : Fin m) (k : Fin 3) (t : ℝ) :
    windowLift k (if i ∈ S then 0 else 1) (nodeCore k t) ∈ nodeDomain := by
  by_cases h : i ∈ S
  · rw [if_pos h, windowLift_zero]
    exact (layeredTube_mem_nodeDomain k t (w := 0) (by simp)).2
  · rw [if_neg h, nodeCore, ← blendCore_windowBump_one]
    exact blendCore_mem_nodeDomain isWindowBump_windowBump ⟨zero_le_one, le_rfl⟩ k t

/-- **The chart of a node off the slots shows only its own lifted cores.** -/
theorem eq_of_node_eq_windowed
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    {n : ℕ} (e : Fin n ≃ Fin m × Fin 3 × Bool)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (hL0 : ∀ t, L 0 t = K 0 t)
    (hL : ∀ a t, L a.succ t = blendedCore windowBump 1 node leaf S (e a) t)
    {i : Fin m} {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hre : ∀ k, ((starRingEnd ℂ) (slotDir k) * p.2).re < 11 / 5) {c : Fin (n + 1)} {t : ℝ}
    (heq : node i p = L c t) :
    ∃ k, c = (e.symm (i, k, false)).succ ∧
      p = windowLift k (if i ∈ S then 0 else 1) (nodeCore k t) := by
  cases c using Fin.cases with
  | zero =>
    rw [hL0] at heq
    exact absurd (show node i p ∈ K.carrier from mem_iUnion.2 ⟨0, t, heq.symm⟩)
      ((hF i).notMem_node p hp)
  | succ a =>
    rw [hL] at heq
    obtain ⟨i', k, q, hx⟩ : ∃ i' k q, e a = (i', k, q) := ⟨_, _, _, rfl⟩
    have hi : i' = i := by
      by_contra hne
      have h := blendedCore_mem (S := S) isWindowBump_windowBump (u := 1) ⟨zero_le_one, le_rfl⟩ hn
        (e a) t
      rw [← heq, hx] at h
      exact disjoint_left.1 (hU hne) h ((hn i).1 (mem_image_of_mem _ hp))
    subst hi
    rw [hx] at heq
    cases q with
    | false =>
      rw [blendedCore_windowBump_node] at heq
      exact ⟨k, congrArg Fin.succ (e.eq_symm_apply.2 hx),
        (hF i').injOn_node hp (windowLift_nodeCore_mem_nodeDomain i' k t) heq⟩
    | true =>
      rw [blendedCore_windowBump_leaf] at heq
      obtain ⟨r, -, rfl, hr⟩ := ((hF i').meet k p hp _
        (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1).1 heq
      refine absurd (hre k) (not_lt.2 ?_)
      have e2 : r = stdFlip (twist i' k) (stdTube (t, 0)) := by rw [hr, stdFlip_stdFlip]
      have hr2 : 11 / 5 ≤ r.2.re := by
        obtain ⟨-, h2, -⟩ := stdTube_coords t (0 : ℂ)
        have := Real.cos_le_one t
        simp only [Complex.zero_re, zero_div, add_zero] at h2
        rw [e2, stdFlip]
        split <;> simp <;> linarith
      show 11 / 5 ≤ ((starRingEnd ℂ) (slotDir k) * (slotDir k * r.2)).re
      rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
      simpa using hr2

/-- **The windowed links of all states.**  For every choice of trivial states `b` the link of
the knot and the cores of the state is isotopic to a link with the cores at the nodes lifted in
their windows, and off the slots the chart of a node shows only these cores of its own. -/
theorem exists_windowLinks
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hK : ∀ i t, K 0 t ∉ U i)
    (hT : ∀ S, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S))
    {n : ℕ} (e : Fin n ≃ Fin m × Fin 3 × Bool)
    (L : Finset (Fin m) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (hL0 : ∀ S t, L S 0 t = K 0 t)
    (hL : ∀ S a t, L S a.succ t = stateTubes node leaf S (e a) (t, 0)) :
    ∃ L' : (Fin m → Bool) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      ∀ b, (∀ t, L' b 0 t = K 0 t) ∧
        (∀ i k t, L' b (e.symm (i, k, false)).succ t =
          node i (windowLift k (if b i then 1 else 0) (nodeCore k t))) ∧
        (∀ i k t, L' b (e.symm (i, k, true)).succ t = leaf i k (stdTube (t, 0))) ∧
        (L (Finset.univ.filter fun i => b i = false)).IsotopicB (L' b) ∧
        ∀ i (p : ℝ × ℂ), p ∈ nodeDomain →
          (∀ k, ((starRingEnd ℂ) (slotDir k) * p.2).re < 11 / 5) → ∀ c t, node i p = L' b c t →
            ∃ k, c = (e.symm (i, k, false)).succ ∧
              p = windowLift k (if b i then 1 else 0) (nodeCore k t) := by
  choose L' h0 h1 hiso using fun b : Fin m → Bool =>
    exists_isotopicB_windowed isWindowBump_windowBump hF hU hn hK
      (hT (Finset.univ.filter fun i => b i = false)) e _ (hL0 _) (hL _)
  have hv : ∀ (b : Fin m → Bool) i,
      (if i ∈ Finset.univ.filter (fun i => b i = false) then (0 : ℝ) else 1) =
        if b i then 1 else 0 := fun b i => by cases hb : b i <;> simp [hb]
  refine ⟨L', fun b => ⟨h0 b, fun i k t => ?_, fun i k t => ?_, hiso b,
    fun i p hp hre c t heq => ?_⟩⟩
  · rw [h1, e.apply_symm_apply, blendedCore_windowBump_node, hv]
  · rw [h1, e.apply_symm_apply, blendedCore_windowBump_leaf]
  · simp only [← hv]
    exact eq_of_node_eq_windowed hF hU hn e (h0 b) (h1 b) hp hre heq

end SkeinStructure.NullType

end
