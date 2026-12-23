/-
The paths of a braiding after forward moves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidSteps
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceTurns

/-!
# The paths of a braiding after forward moves

Let six paths cover the spine, with the cyclic orders of the arcs of the braiding among the spine
darts.  When forward moves leave exactly the spine, the paths below have these orders outright.

## Main definitions

* `IsNextIn`: the next dart of the spine round a vertex.
* `IsBraidTurns`: the six paths on a spine.

## Main results

* `IsBraidTurns.exists_isBraidSteps`: the paths after forward moves.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Turning from `x`, the first dart on the spine is `y`. -/
def IsNextIn {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (Γ : Set E) (x y : D) :
    Prop :=
  ∃ n, M.rot^[n + 1] x = y ∧ ∀ m < n, M.edge (M.rot^[m + 1] x) ∉ Γ

/-- Six paths with the orders of `IsBraidSteps` among the darts of the spine `Γ`, all of whose
darts are steps or reversed steps. -/
structure IsBraidTurns {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (Γ : Set E)
    {N : ℕ} (p : Fin 6 → Fin (N + 1) → D) : Prop where
  injective : Function.Injective fun x : Fin 6 × Fin (N + 1) × Bool =>
    cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1))
  edge_mem : ∀ d, M.edge d ∈ Γ ↔ ∃ i a, d = p i a ∨ d = M.flip (p i a)
  inner : ∀ i (a : Fin N), IsNextIn M Γ (M.flip (p i a.castSucc)) (p i a.succ) ∧
    IsNextIn M Γ (p i a.succ) (M.flip (p i a.castSucc))
  next_outer : IsNextIn M Γ (p 0 0) (p 3 0) ∧ IsNextIn M Γ (p 3 0) (p 4 0) ∧
    IsNextIn M Γ (p 4 0) (p 5 0) ∧ IsNextIn M Γ (p 5 0) (M.flip (p 0 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 0 (Fin.last N))) (p 0 0)
  next_left : IsNextIn M Γ (p 1 0) (M.flip (p 4 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 4 (Fin.last N))) (M.flip (p 1 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 1 (Fin.last N))) (p 1 0)
  next_right : IsNextIn M Γ (p 2 0) (M.flip (p 5 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 5 (Fin.last N))) (M.flip (p 3 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 3 (Fin.last N))) (M.flip (p 2 (Fin.last N))) ∧
    IsNextIn M Γ (M.flip (p 2 (Fin.last N))) (p 2 0)

attribute [local instance] Reduction.finite

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {N : ℕ} {p : Fin 6 → Fin (N + 1) → D}

/-- **The paths after forward moves.** -/
theorem IsBraidTurns.exists_isBraidSteps (h : IsBraidTurns M Γ p) (X : Reduction M A Γ)
    (hX : ∀ y, y ∈ Set.range X.dartBelow ↔ M.edge y ∈ Γ) :
    ∃ p' : Fin 6 → Fin (N + 1) → X.Dart,
      (∀ i a, X.dartBelow (p' i a) = p i a) ∧ IsBraidSteps X.map p' := by
  choose p' hp' using fun i a => (hX (p i a)).2 ((h.edge_mem _).2 ⟨i, a, Or.inl rfl⟩)
  have hf : ∀ i a, X.dartBelow (X.map.flip (p' i a)) = M.flip (p i a) := fun i a => by
    rw [X.flip_apply, hp']
  have hr : ∀ {x y : X.Dart} {d d' : D}, X.dartBelow x = d → X.dartBelow y = d' →
      IsNextIn M Γ d d' → X.map.rot x = y := by
    rintro x y d d' rfl rfl ⟨n, hn, hm⟩
    exact X.rot_eq_of_turn hX hn hm
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := h.next_outer
  obtain ⟨l₁, l₂, l₃⟩ := h.next_left
  obtain ⟨r₁, r₂, r₃, r₄⟩ := h.next_right
  refine ⟨p', hp', ⟨⟨fun x y e => h.injective ?_, fun z => ?_⟩, fun i a =>
    ⟨hr (hf _ _) (hp' _ _) (h.inner i a).1, hr (hp' _ _) (hf _ _) (h.inner i a).2⟩,
    ⟨hr (hp' _ _) (hp' _ _) o₁, hr (hp' _ _) (hp' _ _) o₂, hr (hp' _ _) (hp' _ _) o₃,
      hr (hp' _ _) (hf _ _) o₄, hr (hf _ _) (hp' _ _) o₅⟩,
    ⟨hr (hp' _ _) (hf _ _) l₁, hr (hf _ _) (hf _ _) l₂, hr (hf _ _) (hp' _ _) l₃⟩,
    ⟨hr (hp' _ _) (hf _ _) r₁, hr (hf _ _) (hf _ _) r₂, hr (hf _ _) (hf _ _) r₃,
      hr (hf _ _) (hp' _ _) r₄⟩⟩⟩
  · have e' := congrArg X.dartBelow e
    obtain ⟨i, a, s⟩ := x
    obtain ⟨j, b, s'⟩ := y
    cases s <;> cases s' <;> simpa only [cond_true, cond_false, hp', hf] using e'
  · obtain ⟨i, a, e | e⟩ := (h.edge_mem _).1 ((hX _).1 ⟨z, rfl⟩)
    · exact ⟨(i, a, true), X.reduces.injective ((hp' i a).trans e.symm)⟩
    · exact ⟨(i, a, false), X.reduces.injective ((hf i a).trans e.symm)⟩

end ShortProofs.TuraevViroExtended
