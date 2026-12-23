/-
The connected pieces of a space completed by circles.
-/
import Canon.Lemmas.Surface.CircleCompletion

/-!
# The pieces of a completion by circles

The completion of an open space by circles has one piece for each connected component of the open
space, and each piece is the completion of its component by some of the circles.

## Main results

* `Surface.IsCircleCompletion.restrict`: a part of a completion is a completion.
* `Surface.IsCircleCompletion.exists_pieces`: the pieces of a completion.
-/

open Set Function Topology
open scoped NNReal

namespace Surface.IsCircleCompletion

variable {S F κ : Type*} [TopologicalSpace S] [TopologicalSpace F] [TopologicalSpace κ]
  {j : S → F} {c : κ × Circle × ℝ≥0 → F}

/-- The open piece is dense. -/
theorem denseRange (hF : IsCircleCompletion j c) : DenseRange j := fun x => by
  by_cases hx : x ∈ range j
  · exact subset_closure hx
  · rw [hF.mem_range_iff] at hx
    push Not at hx
    obtain ⟨k, u, rfl⟩ := hx
    have h1 : Filter.Tendsto (fun t : ℝ≥0 => c (k, u, t)) (𝓝[>] 0) (𝓝 (c (k, u, 0))) :=
      ((hF.collar.continuous.comp (by fun_prop : Continuous fun t : ℝ≥0 => (k, u, t))).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    exact hF.apply_mem_range_iff.2 (ne_of_gt ht)

/-- **A part of a completion is a completion**: an open set that contains, with a point of a circle,
the whole collar. -/
theorem restrict {S' F' κ' : Type*} [TopologicalSpace S'] [TopologicalSpace F']
    [TopologicalSpace κ'] (hF : IsCircleCompletion j c) {g : F' → F} (hg : IsOpenEmbedding g)
    {i : S' → S} (hi : IsOpenEmbedding i) {e : κ' → κ} (he : IsOpenEmbedding e) {j' : S' → F'}
    (hj : ∀ x, g (j' x) = j (i x)) {c' : κ' × Circle × ℝ≥0 → F'}
    (hc : ∀ k q, g (c' (k, q)) = c (e k, q)) (hgi : ∀ x, j x ∈ range g → x ∈ range i)
    (hge : ∀ k u, c (k, u, 0) ∈ range g → k ∈ range e) : IsCircleCompletion j' c' where
  interior := .of_comp _ hg (by
    rw [show g ∘ j' = j ∘ i from funext hj]
    exact hF.interior.comp hi)
  collar := .of_comp _ hg (by
    rw [show g ∘ c' = c ∘ Prod.map e id from funext fun q => hc q.1 q.2]
    exact hF.collar.comp (he.prodMap .id))
  mem_range_iff x := by
    have h1 : x ∈ range j' ↔ g x ∈ range j := by
      refine ⟨fun ⟨y, hy⟩ => ⟨i y, (hj y).symm.trans (congrArg g hy)⟩, fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨y, rfl⟩ := hgi y (hy ▸ mem_range_self x)
      exact ⟨y, hg.injective ((hj y).trans hy)⟩
    rw [h1, hF.mem_range_iff]
    refine ⟨fun h k u hx => h (e k) u ((hc k (u, 0)).symm.trans (congrArg g hx)),
      fun h k u hx => ?_⟩
    obtain ⟨k, rfl⟩ := hge k u (hx ▸ mem_range_self x)
    exact h k u (hg.injective ((hc k (u, 0)).trans hx))

variable {X : Type*} [TopologicalSpace X] [T2Space X] {V W : Set X} {j : X → X} {hj : MapsTo j V W}
  {c : κ × Circle × ℝ≥0 → W}

/-- **The pieces of a completion.**  Each point of the completion belongs to one component of the
open piece, and the points that belong to a component complete it. -/
theorem exists_pieces [Finite κ] [DiscreteTopology κ] [LocallyConnectedSpace V]
    (hF : IsCircleCompletion (hj.restrict j V W) c) :
    ∃ f : W → Set X, IsLocallyConstant f ∧ (∀ y, ∃ x ∈ V, f y = connectedComponentIn V x) ∧
      (∀ x : V, f (hj.restrict j V W x) = connectedComponentIn V x) ∧
      ∀ x ∈ V, ∃ (hx : MapsTo j (connectedComponentIn V x)
          (Subtype.val '' (f ⁻¹' {connectedComponentIn V x}))) (n : ℕ)
        (c' : Fin n × Circle × ℝ≥0 → ↥(Subtype.val '' (f ⁻¹' {connectedComponentIn V x}))),
        IsCircleCompletion (hx.restrict j _ _) c' ∧ ∀ i, ∃ k, ∀ q, (c' (i, q) : X) = c (k, q) := by
  obtain ⟨ρ, -, ⟨H⟩, -⟩ := hF.exists_homotopic_id
  have h1 : IsLocallyConstant fun x : V => connectedComponentIn V (x : X) :=
    .of_constant_on_connected_components fun x y hy => by
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2,
        connectedComponent_eq hy]
  have hf := h1.comp_continuous ρ.continuous
  set f : W → Set X := (fun x : V => connectedComponentIn V (x : X)) ∘ ρ with hfdef
  have hfj : ∀ x : V, f (hj.restrict j V W x) = connectedComponentIn V x := fun x => by
    have h2 := (h1.comp_continuous (f := fun t => H (t, x))
      (by fun_prop)).apply_eq_of_preconnectedSpace 0 1
    exact (congrArg (fun y : V => connectedComponentIn V (y : X)) (H.apply_zero x)).symm.trans
      (h2.trans (congrArg (fun y : V => connectedComponentIn V (y : X)) (H.apply_one x)))
  refine ⟨f, hf, fun y => ⟨ρ y, (ρ y).2, rfl⟩, hfj, fun x₀ hx₀ => ?_⟩
  set C := connectedComponentIn V x₀ with hC
  have hCV : C ⊆ V := connectedComponentIn_subset V x₀
  have hCf : ∀ x : V, f (hj.restrict j V W x) = C ↔ (x : X) ∈ C := fun x => by
    rw [hfj]
    refine ⟨fun h => h ▸ mem_connectedComponentIn x.2, fun h => (connectedComponentIn_eq h).symm⟩
  have hx : MapsTo j C (Subtype.val '' (f ⁻¹' {C})) := fun x hx =>
    ⟨_, (hCf ⟨x, hCV hx⟩).2 hx, rfl⟩
  have hfc : ∀ k q, f (c (k, q)) = f (c (k, 1, 0)) := fun k q =>
    (hf.comp_continuous (f := fun q => c (k, q))
      (hF.collar.continuous.comp (by fun_prop))).apply_eq_of_preconnectedSpace q (1, 0)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {k // f (c (k, 1, 0)) = C}
  refine ⟨hx, n, fun q => ⟨c (e.symm q.1, q.2), _, (hfc _ _).trans (e.symm q.1).2, rfl⟩,
    ?_, fun i => ⟨e.symm i, fun q => rfl⟩⟩
  have hQ : Subtype.val '' (f ⁻¹' {C}) ⊆ W := Subtype.coe_image_subset W _
  refine hF.restrict (g := inclusion hQ) (i := inclusion hCV) (e := fun i => e.symm i)
    (.inclusion hQ ?_) (.inclusion hCV ?_) (.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (Subtype.val_injective.comp e.symm.injective)
      fun _ _ => isOpen_discrete _) (fun x => rfl) (fun k q => rfl) (fun x h => ?_)
      fun k u h => ?_
  · rw [preimage_image_eq _ Subtype.val_injective]
    exact hf {C}
  · rw [hC, connectedComponentIn_eq_image hx₀, preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  · rw [range_inclusion] at h ⊢
    obtain ⟨w, hw, hwx⟩ := h
    exact (hCf x).1 (Subtype.ext hwx ▸ hw)
  · rw [range_inclusion] at h
    obtain ⟨w, hw, hwx⟩ := h
    exact ⟨e ⟨k, (hfc k (u, 0)).symm.trans (Subtype.ext hwx ▸ hw)⟩, by simp⟩

end Surface.IsCircleCompletion
