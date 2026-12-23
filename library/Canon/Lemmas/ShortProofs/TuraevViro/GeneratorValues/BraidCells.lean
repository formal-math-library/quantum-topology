/-
The cells and ends of the arcs of a braiding on subdivided paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidBranches

/-!
# The cells of the paths of a braiding

The six paths of a braiding cut the sphere into the discs of the three circles and two further
cells, which lie on the two sides of either outer arc; the middle arc has two different ends.

## Main results

* `IsBraidSteps.vert_ne_middle`: the ends of the middle arc.
* `IsBraidSteps.face_eq_or`: the cells that are no discs.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type w) [Field k] [Preadditive C]
  [Linear k C] [RightRigidCategory C] {D V E F : Type t} [Finite D] {N : ℕ}
  {M : CombinatorialMapB D V E F} {p : Fin 6 → Fin (N + 1) → D} {o : Orientation M} {base : F → D}

namespace IsBraidSteps

variable (h : IsBraidSteps M p) (ho : ∀ i (a : Fin N), o.1 (p i a.succ) = o.1 (p i a.castSucc))
  (hb : ∀ f, M.face (base f) = f)
  (hbS : ∀ f, base f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
    M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
    M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
  (Z : F → Option (Center C))

include k h ho hb hbS Z in
/-- **The two ends of the middle arc are different.** -/
theorem vert_ne_middle : M.vert (p 4 0) ≠ M.vert (M.flip (p 4 (Fin.last N))) := by
  obtain ⟨D', V', E', F', _, M', o', base', Z', ι, T, P⟩ :=
    h.exists_vertexChain k ho hb hbS Z (List.nodup_finRange 6)
  obtain ⟨U, E₀, E₁, E₂, L, R, -, -, hE₁, -, -, -, ⟨-, -, f₁, -, -, -⟩, hK⟩ :=
    h.isBraidPaths.isBraidMap_of_chain P fun x => by
      rw [P.mem_range_iff k, h.mem_ends_iff]
      simp only [List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
      exact forall_comm
  rw [← hE₁, ← f₁, Ne, ← P.vert_eq_iff k]
  obtain ⟨-, -, hv, -⟩ := hK.vertices
  obtain ⟨-, -, h3, -⟩ := hK.rot_outer
  refine fun e => hv (e.symm.trans ?_)
  rw [← h3, M'.vert_rot_eq]

include k h ho hb hbS in
/-- **The cells that are no discs lie at either outer arc.** -/
theorem face_eq_or {i : Fin 6} (hi : i = 3 ∨ i = 5) (hY : ∀ j : Fin 6, j < 3 → ∀ a,
      Z (M.face (M.flip (p j a))) ≠ none) {x : D} (hx : Z (M.face x) = none) :
    M.face x = M.face (p i 0) ∨ M.face x = M.face (M.flip (p i (Fin.last N))) := by
  obtain ⟨D', V', E', F', _, M', o', base', Z', ι, T, P⟩ :=
    h.exists_vertexChain k ho hb hbS Z (List.nodup_finRange 6)
  have hr : ∀ z, z ∈ Set.range ι ↔ z ∈ [p 0 0, p 3 0, p 4 0, p 5 0,
      M.flip (p 0 (Fin.last N)), p 1 0, M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)),
      p 2 0, M.flip (p 5 (Fin.last N)), M.flip (p 3 (Fin.last N)),
      M.flip (p 2 (Fin.last N))] := fun z => by
    rw [P.mem_range_iff k, h.mem_ends_iff]
    simp only [List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
    exact forall_comm
  obtain ⟨U, E₀, E₁, E₂, L, R, -, hE₀, -, hE₂, -, -, ⟨fU, f₀, -, f₂, fL, fR⟩, hK⟩ :=
    h.isBraidPaths.isBraidMap_of_chain P hr
  obtain ⟨z, hz⟩ := (hr _).2 (hbS (M.face x))
  obtain ⟨hne, hcell⟩ := hK.cells
  obtain ⟨s1, s2, -, -, s5, s6, s7, s8, -⟩ := hK.steps
  have hface : ∀ y, M'.face ((M'.rot⁻¹ * M'.flip) y) = M'.face y := fun y =>
    ((M'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have e₁ : M'.face E₂ = M'.face (M'.flip E₀) := by rw [← s2, hface, ← s1, hface]
  have e₂ : M'.face (M'.flip E₂) = M'.face E₀ := by
    rw [← s8, hface, ← s7, hface, ← s6, hface, ← s5, hface]
  have hzx : M.face (ι z) = M.face x := by rw [hz, hb]
  rw [← hzx] at hx ⊢
  rcases hcell (M'.face z) with e | e | ⟨y, hy, e⟩
  · rcases hi with rfl | rfl
    · exact Or.inr (((P.face_eq_iff k _ _).1 (e.trans e₁)).trans (congrArg _ f₀))
    · exact Or.inl (((P.face_eq_iff k _ _).1 e).trans (congrArg _ hE₂))
  · rcases hi with rfl | rfl
    · exact Or.inl (((P.face_eq_iff k _ _).1 (e.trans e₂)).trans (congrArg _ hE₀))
    · exact Or.inr (((P.face_eq_iff k _ _).1 e).trans (congrArg _ f₂))
  · rw [← (P.face_eq_iff k _ _).1 e] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    exacts [absurd (fR ▸ hx) (hY 2 (by decide) _), absurd (fL ▸ hx) (hY 1 (by decide) _),
      absurd (fU ▸ hx) (hY 0 (by decide) _)]

end IsBraidSteps

end ShortProofs.TuraevViroExtended
