/-
The decomposition of the pair of pants by the three arcs of the braiding, with single edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidErasures

/-!
# The arcs of the braiding as a decomposition

Three circles with one vertex each and the three arcs of the braiding between them decompose the
sphere into three monogons and two further cells.  The cyclic orders at the three vertices give
the words of these cells: the arc to the right circle that passes on one side of the left one, and
the one that passes on the other side, are the edges `L` and `K` of a braiding configuration, the
arc to the left circle is its edge `U`.

## Main definitions

* `IsBraidMap`: the twelve darts and the orders at the vertices.

## Main results

* `IsBraidMap.walks`, `IsBraidMap.period_root`, `IsBraidMap.period_back`: the sides of the two
  cells, `IsBraidMap.discs` those of the monogons.
* `IsBraidMap.sphereData`: the discs, the cells and the far ends.
* `IsBraidMap.exists_erasures`: the two erasures of this configuration.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet TreeShape

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- At the outer vertex the circle, the arcs `e₀`, `e₁`, `e₂` and the circle again follow each
other, at the left vertex the circle, `e₁` and the circle, at the right vertex the circle, `e₂`,
`e₀` and the circle. -/
structure IsBraidMap (M : CombinatorialMapB D V E F) (u e₀ e₁ e₂ l r : D) : Prop where
  rot_outer : M.rot u = e₀ ∧ M.rot e₀ = e₁ ∧ M.rot e₁ = e₂ ∧ M.rot e₂ = M.flip u ∧
    M.rot (M.flip u) = u
  rot_left : M.rot l = M.flip e₁ ∧ M.rot (M.flip e₁) = M.flip l ∧ M.rot (M.flip l) = l
  rot_right : M.rot r = M.flip e₂ ∧ M.rot (M.flip e₂) = M.flip e₀ ∧
    M.rot (M.flip e₀) = M.flip r ∧ M.rot (M.flip r) = r
  nodup : [u, e₀, e₁, e₂, M.flip u, l, M.flip e₁, M.flip l, r, M.flip e₂, M.flip e₀,
    M.flip r].Nodup
  mem : ∀ d, d ∈ [u, e₀, e₁, e₂, M.flip u, l, M.flip e₁, M.flip l, r, M.flip e₂, M.flip e₀,
    M.flip r]

/-- A set kept by a permutation of a finite type contains the cycles of its members. -/
theorem mem_of_sameCycle {α : Type*} [Finite α] {π : Equiv.Perm α} {S : Set α}
    (h : ∀ x ∈ S, π x ∈ S) {x y : α} (hxy : π.SameCycle x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact h _ (ih ⟨(n : ℤ), rfl⟩)

/-- The period of a point from its first returns. -/
theorem minimalPeriod_eq_of_returns {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (h : f^[n + 1] x = x) (h' : ∀ m < n, f^[m + 1] x ≠ x) :
    Function.minimalPeriod f x = n + 1 := by
  have hp : Function.IsPeriodicPt f (n + 1) x := h
  refine le_antisymm (hp.minimalPeriod_le n.succ_pos) ?_
  by_contra hlt
  have hpos := hp.minimalPeriod_pos n.succ_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 hpos
  refine h' m (by omega) ?_
  rw [← hm]
  exact Function.iterate_minimalPeriod

namespace IsBraidMap

variable {u e₀ e₁ e₂ l r : D} (h : IsBraidMap M u e₀ e₁ e₂ l r)

include h

/-- The steps along the sides. -/
theorem steps :
    (M.rot⁻¹ * M.flip) e₂ = r ∧ (M.rot⁻¹ * M.flip) r = M.flip e₀ ∧
      (M.rot⁻¹ * M.flip) (M.flip e₀) = u ∧ (M.rot⁻¹ * M.flip) u = e₂ ∧
      (M.rot⁻¹ * M.flip) (M.flip e₂) = e₁ ∧ (M.rot⁻¹ * M.flip) e₁ = l ∧
      (M.rot⁻¹ * M.flip) l = M.flip e₁ ∧ (M.rot⁻¹ * M.flip) (M.flip e₁) = e₀ ∧
      (M.rot⁻¹ * M.flip) e₀ = M.flip e₂ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.rot_outer
  obtain ⟨h6, h7, -⟩ := h.rot_left
  obtain ⟨h9, h10, h11, -⟩ := h.rot_right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, M.flip_flip]
  exacts [h9.symm, h11.symm, h1.symm, h4.symm, h3.symm, h6.symm, h7.symm, h2.symm, h10.symm]

/-- The monogons. -/
theorem loops :
    (M.rot⁻¹ * M.flip) (M.flip u) = M.flip u ∧ (M.rot⁻¹ * M.flip) (M.flip l) = M.flip l ∧
      (M.rot⁻¹ * M.flip) (M.flip r) = M.flip r := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, M.flip_flip]
  exacts [h.rot_outer.2.2.2.2.symm, h.rot_left.2.2.symm, h.rot_right.2.2.2.symm]

/-- The period of the cell at `e₂`. -/
theorem period_root :
    Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) e₂ =
      (leaf nil).len ((leaf nil).len 0 + 1) + 1 := by
  obtain ⟨s1, s2, s3, s4, -⟩ := h.steps
  refine minimalPeriod_eq_of_returns (n := 3) ?_ ?_
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s1, s2, s3, s4]
  · have hN := h.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hN
    intro m hm
    interval_cases m <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      s1, s2, s3] <;> grind

/-- The period of the cell at the reverse of `e₂`. -/
theorem period_back :
    Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip e₂) = (leaf nil).len 2 + 2 := by
  obtain ⟨-, -, -, -, s5, s6, s7, s8, s9⟩ := h.steps
  refine minimalPeriod_eq_of_returns (n := 4) ?_ ?_
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s5, s6, s7, s8, s9]
  · have hN := h.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hN
    intro m hm
    interval_cases m <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      s5, s6, s7, s8] <;> grind

/-- The discs are bounded by one loop each. -/
theorem discs :
    walk M (M.flip u) = [M.flip u] ∧ walk M (M.flip l) = [M.flip l] ∧
      walk M (M.flip r) = [M.flip r] := by
  obtain ⟨h1, h2, h3⟩ := h.loops
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [walk, minimalPeriod_eq_of_returns (n := 0) (by assumption) fun m hm => absurd hm (by omega)]
      <;> rfl

/-- The words in front of and behind the two edges. -/
theorem words :
    (leaf nil).last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) e₂) = M.flip e₀ ∧
      (leaf nil).last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) e₁) = M.flip e₁ ∧
      crossingLeaves M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁ = [r, l, u] ∧
      crossingEnds M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁ = [] := by
  obtain ⟨s1, s2, s3, -, -, s6, s7, -⟩ := h.steps
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [crossingLeaves, crossingEnds, TreeShape.last, TreeShape.leaves, TreeShape.spikes,
      s1, s2, s3, s6, s7, List.cons_append, List.nil_append, List.map_nil]

/-- The vertices are those of the three circles. -/
theorem vertices :
    M.vert (M.flip e₂) ≠ M.vert (M.flip e₁) ∧ M.vert (M.flip e₂) ≠ M.vert e₂ ∧
      M.vert (M.flip e₁) ≠ M.vert e₂ ∧
      ∀ p, p = M.vert (M.flip e₂) ∨ p = M.vert (M.flip e₁) ∨ p = M.vert e₂ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.rot_outer
  obtain ⟨h6, h7, h8⟩ := h.rot_left
  obtain ⟨h9, h10, h11, h12⟩ := h.rot_right
  have hN := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hN
  have hR : ∀ x ∈ ({r, M.flip e₂, M.flip e₀, M.flip r} : Set D),
      M.rot x ∈ ({r, M.flip e₂, M.flip e₀, M.flip r} : Set D) := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp [*]
  have hL : ∀ x ∈ ({l, M.flip e₁, M.flip l} : Set D),
      M.rot x ∈ ({l, M.flip e₁, M.flip l} : Set D) := by
    rintro x (rfl | rfl | rfl) <;> simp [*]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun p => ?_⟩
  · have := mem_of_sameCycle hR ((M.vert_eq_iff _ _).1 e) (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    grind
  · have := mem_of_sameCycle hR ((M.vert_eq_iff _ _).1 e) (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    grind
  · have := mem_of_sameCycle hL ((M.vert_eq_iff _ _).1 e) (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    grind
  · obtain ⟨d, rfl⟩ := M.vert_surjective p
    have hd := h.mem d
    have v : ∀ x, M.vert (M.rot x) = M.vert x := M.vert_rot_eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have v1 := v u; have v2 := v e₀; have v3 := v e₁; have v4 := v e₂
    have v6 := v l; have v7 := v (M.flip e₁)
    have v9 := v r; have v10 := v (M.flip e₂); have v11 := v (M.flip e₀)
    rw [h1] at v1; rw [h2] at v2; rw [h3] at v3; rw [h4] at v4
    rw [h6] at v6; rw [h7] at v7; rw [h9] at v9; rw [h10] at v10; rw [h11] at v11
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      grind

/-- The two cells at `e₂` are different, and every cell is one of them or a monogon. -/
theorem cells :
    M.face e₂ ≠ M.face (M.flip e₂) ∧
      ∀ f, f = M.face e₂ ∨ f = M.face (M.flip e₂) ∨ ∃ i ∈ [r, l, u], M.face (M.flip i) = f := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := h.steps
  have hN := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hN
  have hK : ∀ x ∈ ({e₂, r, M.flip e₀, u} : Set D),
      (M.rot⁻¹ * M.flip) x ∈ ({e₂, r, M.flip e₀, u} : Set D) := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp [*]
  refine ⟨fun e => ?_, fun f => ?_⟩
  · have := mem_of_sameCycle hK ((M.face_eq_iff _ _).1 e) (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    grind
  · obtain ⟨d, rfl⟩ := M.face_surjective f
    have hd := h.mem d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have v : ∀ x, M.face ((M.rot⁻¹ * M.flip) x) = M.face x := fun x =>
      ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
    have v1 := v e₂; have v2 := v r; have v3 := v (M.flip e₀)
    have v5 := v (M.flip e₂); have v6 := v e₁; have v7 := v l; have v8 := v (M.flip e₁)
    rw [s1] at v1; rw [s2] at v2; rw [s3] at v3; rw [s5] at v5; rw [s6] at v6; rw [s7] at v7
    rw [s8] at v8
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] <;>
      grind

/-- The discs, the cells and the far ends in the form that the tree spheres need. -/
theorem sphereData :
    (∀ i ∈ crossingLeaves M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁,
      walk M (M.flip i) = [M.flip i]) ∧
    (∀ f, f = M.face e₂ ∨ f = M.face (M.flip e₂) ∨
      ∃ i ∈ crossingLeaves M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁, M.face (M.flip i) = f) ∧
    (M.vert (M.flip e₂) :: M.vert (M.flip e₁) ::
      crossingEnds M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁).Nodup ∧
    ∀ p, p ∈ M.vert (M.flip e₂) :: M.vert (M.flip e₁) ::
      crossingEnds M (leaf nil) (leaf nil) (leaf nil) e₂ e₀ e₁ ↔ p ≠ M.vert e₂ := by
  obtain ⟨-, -, hleaves, hends⟩ := h.words
  obtain ⟨hd₁, hd₂, hd₃⟩ := h.discs
  obtain ⟨hne₁, hne₂, hne₃, hall⟩ := h.vertices
  rw [hleaves, hends]
  refine ⟨?_, h.cells.2, by simp [hne₁], fun p => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hd₃, hd₂, hd₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hall p with rfl | rfl | rfl <;> simp [hne₂, hne₃, hne₂.symm, hne₃.symm]

end IsBraidMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : Orientation M}
  {base : F → D} {u e₀ e₁ e₂ l r : D}

/-- **The two erasures of the arcs of the braiding**: erasing `e₀` leaves the tree sphere with the
circles in the order right, left, outer, erasing `e₂` the one with the order left, right, outer. -/
theorem IsBraidMap.exists_erasures (h : IsBraidMap M u e₀ e₁ e₂ l r)
    (hb : ∀ f, M.face (base f) = f) (hb₂ : base (M.face e₂) = e₂)
    (hb₂' : base (M.face (M.flip e₂)) = M.flip e₂) (Y : F → Option (Center C))
    (hY : Y (M.face e₂) = none) (hY' : Y (M.face (M.flip e₂)) = none) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (ι₁ : D₁ → D)
      (o₁ : Orientation M₁) (baseB : F → D) (base₁ base₁' : F₁ → D₁)
      (Y₁ : F₁ → Option (Center C)) (hc₁ : EraseCompatible M M₁ ι₁ e₀ o o₁ baseB base₁)
      (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (ι₂ : D₂ → D)
      (o₂ : Orientation M₂) (base₂ : F₂ → D₂) (Y₂ : F₂ → Option (Center C))
      (hc₂ : EraseCompatible M M₂ ι₂ (M.flip e₂) o o₂ base base₂),
      (∀ f, Y₁ (hc₁.1.faceMap f) = Y f) ∧ (∀ f, Y₂ (hc₂.1.faceMap f) = Y f) ∧
      IsTreeSphere M₁ base₁' Y₁ (hc₁.1.faceMap (M.face e₀))
        (spike (leaf nil) (spike (leaf nil) (leaf nil))) ∧
      IsTreeSphere M₂ base₂ Y₂ (hc₂.1.faceMap (M.face (M.flip e₂)))
        (spike (leaf nil) (spike (leaf nil) (leaf nil))) ∧
      ι₁ (base₁' (hc₁.1.faceMap (M.face e₀))) = e₂ ∧
      (∀ f, Y f ≠ none → base f = baseB f) ∧
      (∀ f, f ≠ M.face e₀ → f ≠ M.face (M.flip e₀) → base f = baseB f) ∧
      ∀ f, Y₁ f ≠ none → base₁ f = base₁' f := by
  obtain ⟨hw₁, hw₂, -⟩ := h.words
  obtain ⟨hd, hcov, hnd, hfar⟩ := h.sphereData
  obtain ⟨-, -, -, -, s5, -, -, s8, -⟩ := h.steps
  exact exists_braidErasures h.period_root hw₁ h.period_back s5 hw₂ s8 trivial trivial trivial
    hd hcov hnd hfar h.cells.1 hb hb₂ hb₂' Y hY hY'

end ShortProofs.TuraevViroExtended
