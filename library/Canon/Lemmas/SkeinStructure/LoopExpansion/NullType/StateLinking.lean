/-
The linking numbers in the states of a family of null claspers.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperLinking
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperStates
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.FrameAtlas
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.HyperbolicLinking

/-!
# The linking numbers of a state

The charts of a frame are an atlas of a Y-clasper, so the linking numbers of an atlas pass to the
states: in every state a component at a node has linking number zero with the others at the nodes,
with the knot and with the leaves, except the leaf at the other end of its edge, which it links
once, and its framing is zero.

## Main results

* `SkeinStructure.NullType.sphereLinkingNumber_stateTubes_node`: a component at a node and any
  other component of a state.
* `SkeinStructure.NullType.sphereLinkingNumber_stateTubes_parallel`: its framing.
* `SkeinStructure.NullType.sphereLinkingNumber_stateTubes_node_curve`: curves off the claspers.
* `SkeinStructure.NullType.isUnit_det_linkingMatrix_stateTubes`: the matrix is unimodular.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

section General

variable {M : Type*} {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M}

/-- The amount of the lift of a component at a node in a state. -/
def stateLift (on : Bool) (k : Fin 3) : ℝ := bif on then 0 else layer k

/-- The lifts are at most `5/8`. -/
theorem abs_stateLift_le (on : Bool) (k : Fin 3) : |stateLift on k| ≤ 5 / 8 := by
  cases on
  · exact abs_layer_le k
  · norm_num [stateLift]

/-- A solid torus at a node in a state is the lifted one. -/
theorem stateTube_false_eq (on : Bool) (k : Fin 3) (q : ℝ × ℂ) :
    stateTube node leaf on (k, false) q =
      node (slotRot k (liftHeight (stateLift on k) (stdTube q))) := by
  cases on
  · rfl
  · show node (slotRot k (stdTube q)) = node (slotRot k (liftHeight 0 (stdTube q)))
    rw [liftHeight_zero]

end General

variable {m : ℕ} {γ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {U : Fin m → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {node : Fin m → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {leaf : Fin m → Fin 3 → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {twist : Fin m → Fin 3 → Bool}

/-- No edge of a Y joins two slots of the node. -/
theorem frameEnds_edge_ne (v : Fin 1) (k k' : Fin 3) (hk : k ≠ k') :
    (frameEnds (Sum.inr (Sum.inr (v, k)))).1 ≠ (frameEnds (Sum.inr (Sum.inr (v, k')))).1 :=
  hk

/-- **A component at a node does not link a curve off the neighbourhood of its clasper.** -/
theorem sphereLinkingNumber_stateTubes_node_curve
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i) (S : Finset (Fin m)) (i : Fin m) (k : Fin 3)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = stateTubes node leaf S (i, k, false) (t, 0)) (h1 : ∀ t, L 1 t ∉ U i) :
    L.sphereLinkingNumber 0 1 = 0 := by
  rw [L.sphereLinkingNumber_symm]
  have h := sphereLinkingNumber_liftedCore_outside (hF i).isAtlas (0 : Fin 1) k
    (abs_stateLift_le (decide (i ∈ S)) k) (L.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding)
    (fun t hmem => h1 t (hn i hmem))
    fun t => (h0 t).trans (stateTube_false_eq _ k _)
  rwa [Knot.Link.sphereLinkingNumber_sublink] at h

/-- **A component at a node and another component of a state**: the linking number is `±1` for
the leaf at the other end of the edge, and `0` otherwise; the same in all states. -/
theorem sphereLinkingNumber_stateTubes_node
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (S : Finset (Fin m)) {i : Fin m} {k : Fin 3} {y : Fin m × Fin 3 × Bool}
    (hy : y ≠ (i, k, false))
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = stateTubes node leaf S (i, k, false) (t, 0))
    (h1 : ∀ t, L 1 t = stateTubes node leaf S y (t, 0)) :
    L.sphereLinkingNumber 0 1 =
      if y = (i, k, true) then (if twist i k then 1 else -1) else 0 := by
  obtain ⟨j, k', b⟩ := y
  rcases eq_or_ne j i with rfl | hj
  · have hA := (hF j).isAtlas
    set on := decide (j ∈ S)
    have e0 : ∀ t, L 0 t = frameChart (node j) (leaf j) (Sum.inr (Sum.inr 0))
        (liftedCore k (stateLift on k) t) :=
      fun t => (h0 t).trans (stateTube_false_eq _ k _)
    cases b
    · have hk : k ≠ k' := fun e => hy (by rw [e])
      rw [if_neg (by simp)]
      cases hon : on
      · rw [hon] at e0
        refine sphereLinkingNumber_layeredCore hA 0 (frameEnds_edge_ne 0) hk L e0 fun t => ?_
        rw [h1]
        show stateTube (node j) (leaf j) on (k', false) (t, 0) = _
        rw [hon]
        rfl
      · rw [hon] at e0
        refine (sphereLinkingNumber_nodeCore hA 0 k (Sum.inr (Sum.inr (0, k'))) (w := 0)
          (Or.inl ⟨rfl, fun e => hk (by simpa using e.symm)⟩) L
          (fun t => by rw [e0, show stateLift true k = 0 from rfl, liftedCore_zero])
          fun t => ?_).trans
          (if_neg fun h => hk (show k' = k from h.2).symm)
        rw [h1]
        show stateTube (node j) (leaf j) on (k', false) (t, 0) = _
        rw [hon]
        rfl
    · refine (sphereLinkingNumber_liftedCore_leaf hA 0 k k' (abs_stateLift_le on k) L e0
        fun t => h1 t).trans ?_
      by_cases hk : k' = k
      · subst hk
        rw [if_pos (show (frameEnds (Sum.inl k')).1 =
            (frameEnds (Sum.inr (Sum.inr (0, k')))).1 from rfl),
          if_pos rfl]
        rfl
      · simp [frameEnds, hk]
  · rw [if_neg (fun e => hj (congrArg Prod.fst e))]
    refine sphereLinkingNumber_stateTubes_node_curve hF (fun i => (hn i).1) S i k L h0
      fun t hmem => ?_
    rw [h1] at hmem
    exact disjoint_left.1 (hU hj)
      (stateTube_mem (hn j).1 (hn j).2 _ _ t (by simp)) hmem

/-- **The framing of a component at a node is zero in every state.** -/
theorem sphereLinkingNumber_stateTubes_parallel
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (S : Finset (Fin m)) (i : Fin m) (k : Fin 3)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, L 0 t = stateTubes node leaf S (i, k, false) (t, 0))
    (h1 : ∀ t, L 1 t = stateTubes node leaf S (i, k, false) (t, 1)) :
    L.sphereLinkingNumber 0 1 = 0 :=
  sphereLinkingNumber_liftedCore_parallel (hF i).isAtlas 0 (frameEnds_edge_ne 0) k
    (abs_stateLift_le (decide (i ∈ S)) k) L
    (fun t => (h0 t).trans (stateTube_false_eq _ k _))
    fun t => (h1 t).trans (stateTube_false_eq _ k _)

/-- Two components of a link as a link. -/
def pairEmb {n : ℕ} {a b : Fin n} (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], fun i j e => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The rows of the components at the nodes in the linking matrix of a state: zero, except the
leaf at the other end of the edge. -/
theorem linkingMatrix_stateTubes_node
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (S : Finset (Fin m)) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (e : Fin n ≃ Fin m × Fin 3 × Bool)
    (hL : ∀ a t, L a t = stateTubes node leaf S (e a) (t, 0)) (f : Fin n → ℤ)
    (hf : ∀ a, (e a).2.2 = false → f a = 0) {a : Fin n} (ha : (e a).2.2 = false) (b : Fin n) :
    L.linkingMatrix f a b = (if e b = ((e a).1, (e a).2.1, true) then
      (if twist (e a).1 (e a).2.1 then 1 else -1) else 0) ∧
    L.linkingMatrix f b a = L.linkingMatrix f a b := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨?_, rfl⟩
    rw [if_neg (fun h => Bool.false_ne_true (ha.symm.trans (congrArg (fun z => z.2.2) h)))]
    simp [Knot.Link.linkingMatrix, hf a ha]
  · have hea : e a = ((e a).1, (e a).2.1, false) := by rw [← ha]
    refine ⟨?_, by simp [Knot.Link.linkingMatrix, hab, hab.symm, L.sphereLinkingNumber_symm a b]⟩
    have h := sphereLinkingNumber_stateTubes_node hF hU hn S (y := e b)
      (fun h => hab (e.injective (hea.trans h.symm))) (L.sublink (pairEmb hab))
      (fun t => (hL a t).trans (by rw [← hea])) fun t => hL b t
    rw [Knot.Link.sphereLinkingNumber_sublink] at h
    rw [show L.linkingMatrix f a b = L.sphereLinkingNumber a b by
      simp [Knot.Link.linkingMatrix, hab]]
    exact h

/-- **The linking matrix of a state is unimodular**, whatever the framings of the leaves. -/
theorem isUnit_det_linkingMatrix_stateTubes
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) γ (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (S : Finset (Fin m)) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (e : Fin n ≃ Fin m × Fin 3 × Bool)
    (hL : ∀ a t, L a t = stateTubes node leaf S (e a) (t, 0)) (f : Fin n → ℤ)
    (hf : ∀ a, (e a).2.2 = false → f a = 0) : IsUnit (L.linkingMatrix f).det := by
  rw [Int.isUnit_iff_natAbs_eq, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  let ε : Fin m × Fin 3 → ℤ := fun c => if twist c.1 c.2 then 1 else -1
  let φ := Int.castRingHom (ZMod p)
  refine det_ne_zero_of_hyperbolic ((L.linkingMatrix f).map φ)
    (e.trans (Equiv.prodAssoc _ _ _).symm) (fun c => φ (ε c)) (fun c => ?_) (fun c c' => ?_)
    (fun c c' => ?_) (fun c c' => ?_) ?_
  · cases h : twist c.1 c.2 <;> simp [ε, φ, h]
  · rw [Matrix.map_apply]
    show φ (L.linkingMatrix f (e.symm (c.1, c.2, false)) (e.symm (c'.1, c'.2, false))) = _
    rw [(linkingMatrix_stateTubes_node hF hU hn S L e hL f hf
      (a := e.symm (c.1, c.2, false)) (by simp) _).1]
    simp
  · rw [Matrix.map_apply]
    show φ (L.linkingMatrix f (e.symm (c.1, c.2, false)) (e.symm (c'.1, c'.2, true))) = _
    rw [(linkingMatrix_stateTubes_node hF hU hn S L e hL f hf
      (a := e.symm (c.1, c.2, false)) (by simp) _).1]
    by_cases hc : c = c'
    · subst hc; simp [ε]
    · rw [if_neg hc, if_neg fun h => hc ?_]
      · simp
      · simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h
        exact Prod.ext h.1.symm h.2.1.symm
  · rw [Matrix.map_apply]
    show φ (L.linkingMatrix f (e.symm (c'.1, c'.2, true)) (e.symm (c.1, c.2, false))) = _
    rw [(linkingMatrix_stateTubes_node hF hU hn S L e hL f hf
      (a := e.symm (c.1, c.2, false)) (by simp) _).2, (linkingMatrix_stateTubes_node hF hU hn S L e
      hL f hf (a := e.symm (c.1, c.2, false)) (by simp) _).1]
    by_cases hc : c = c'
    · subst hc; simp [ε]
    · rw [if_neg hc, if_neg fun h => hc ?_]
      · simp
      · simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h
        exact Prod.ext h.1.symm h.2.1.symm
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 hdvd)

end SkeinStructure.NullType

end
