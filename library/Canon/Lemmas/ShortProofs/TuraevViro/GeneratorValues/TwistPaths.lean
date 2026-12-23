/-
The annulus with a straight and a wound arc as paths of edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidPaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ChainTurns

/-!
# Paths in the configuration of a twist

In a decomposition of an annulus by its two circles, a straight arc and an arc wound once around,
all subdivided, four first or last darts of paths lie at each of the two marked points.  A chain of
erasures that keeps exactly these eight darts ends in two loops and two edges between them that
cut the annulus into two triangles.

## Main definitions

* `IsTwistPaths`: the orders and the paths.

## Main results

* `IsTwistPaths.walks_of_chain`: the cells at the end of such a chain.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

/-- The darts `c₁, l, q, c₁'` and `c₀, l', q', c₀'` are the first and last darts of the paths of
two circles and of two arcs, in the orders of the straight and the wound arc at the two marked
points. -/
structure IsTwistPaths {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (c₁ l q c₁' c₀ l' q' c₀' : D) : Prop where
  rot_first : M.rot c₁ = l ∧ M.rot l = q ∧ M.rot q = c₁' ∧ M.rot c₁' = c₁
  rot_second : M.rot c₀ = l' ∧ M.rot l' = q' ∧ M.rot q' = c₀' ∧ M.rot c₀' = c₀
  nodup : [c₁, l, q, c₁', c₀, l', q', c₀'].Nodup
  circles : IsPathEnd M [c₁, l, q, c₁', c₀, l', q', c₀'] c₁ c₁' ∧
    IsPathEnd M [c₁, l, q, c₁', c₀, l', q', c₀'] c₀ c₀'
  arcs : IsPathEnd M [c₁, l, q, c₁', c₀, l', q', c₀'] l l' ∧
    IsPathEnd M [c₁, l, q, c₁', c₀, l', q', c₀'] q q'

/-- The walk around a cell with three sides. -/
theorem walk_eq_of_three {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {a b c : D}
    (h₁ : (M.rot⁻¹ * M.flip) a = b) (h₂ : (M.rot⁻¹ * M.flip) b = c)
    (h₃ : (M.rot⁻¹ * M.flip) c = a) (hab : a ≠ b) (hac : a ≠ c) : walk M a = [a, b, c] := by
  have hp : Function.IsPeriodicPt (⇑(M.rot⁻¹ * M.flip)) 3 a := by
    show (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a)) = a
    rw [h₁, h₂, h₃]
  have hpos := hp.minimalPeriod_pos (by norm_num)
  have hle := hp.minimalPeriod_le (by norm_num)
  have hit := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := a)
  have hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) a = 3 := by
    interval_cases hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) a
    · exact absurd (hit.symm.trans h₁) hab
    · refine absurd (hit.symm.trans ?_) hac
      show (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a) = c
      rw [h₁, h₂]
    · rfl
  rw [walk, hn]
  show [a, (M.rot⁻¹ * M.flip) a, (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) a)] = _
  rw [h₁, h₂]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l₀ : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  {c₁ l q c₁' c₀ l' q' c₀' : D}

/-- **The cells at the end of a chain.** -/
theorem IsTwistPaths.walks_of_chain (h : IsTwistPaths M c₁ l q c₁' c₀ l' q' c₀')
    (P : VertexChain k M o base Z M' o' base' Z' ι l₀ T)
    (hι : ∀ x, x ∈ Set.range ι ↔ x ∈ [c₁, l, q, c₁', c₀, l', q', c₀']) :
    ∃ L x Q y : D', (ι L = l ∧ ι (M'.flip L) = l' ∧ ι Q = q ∧ ι (M'.flip Q) = q') ∧
      (ι x = c₀ ∧ ι (M'.flip x) = c₀' ∧ ι y = c₁ ∧ ι (M'.flip y) = c₁') ∧
      walk M' L = [L, x, M'.flip Q] ∧ walk M' (M'.flip L) = [M'.flip L, y, Q] ∧
      walk M' (M'.flip x) = [M'.flip x] ∧ walk M' (M'.flip y) = [M'.flip y] ∧
      (∀ f, f = M'.face L ∨ f = M'.face (M'.flip L) ∨ f = M'.face (M'.flip x) ∨
        f = M'.face (M'.flip y)) ∧ ∀ p, p = M'.vert L ∨ p = M'.vert (M'.flip L) := by
  have hinj := VertexChain.injective k P
  have hex : ∀ x ∈ [c₁, l, q, c₁', c₀, l', q', c₀'], ∃ z, ι z = x := fun x hx => (hι x).2 hx
  obtain ⟨y, hy⟩ := hex c₁ (by simp)
  obtain ⟨L, hL⟩ := hex l (by simp)
  obtain ⟨Q, hQ⟩ := hex q (by simp)
  obtain ⟨x, hx⟩ := hex c₀ (by simp)
  have hflip : ∀ {a : D'} {x y : D}, ι a = x →
      IsPathEnd M [c₁, l, q, c₁', c₀, l', q', c₀'] x y →
      y ∈ [c₁, l, q, c₁', c₀, l', q', c₀'] → ι (M'.flip a) = y := by
    rintro a x y rfl ⟨n, hn, hm⟩ hy
    obtain ⟨b, rfl⟩ := hex y hy
    rw [P.flip_eq_of_path hn fun m hm' e => hm m hm' ((hι _).1 e)]
  have fy := hflip hy h.circles.1 (by simp)
  have fx := hflip hx h.circles.2 (by simp)
  have fL := hflip hL h.arcs.1 (by simp)
  have fQ := hflip hQ h.arcs.2 (by simp)
  have hrot : ∀ {a b : D'} {x y : D}, ι a = x → ι b = y → M.rot x = y → M'.rot a = b :=
    fun ha hb e => hinj ((VertexChain.rot_apply k P _).trans (by rw [ha, hb, e]))
  obtain ⟨h1, h2, h3, h4⟩ := h.rot_first
  obtain ⟨h5, h6, h7, h8⟩ := h.rot_second
  have r₁ := hrot hy hL h1
  have r₂ := hrot hL hQ h2
  have r₃ := hrot hQ fy h3
  have r₄ := hrot fy hy h4
  have r₅ := hrot hx fL h5
  have r₆ := hrot fL fQ h6
  have r₇ := hrot fQ fx h7
  have r₈ := hrot fx hx h8
  have hs : ∀ {a b : D'}, M'.rot b = M'.flip a → (M'.rot⁻¹ * M'.flip) a = b := fun e => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, e]
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hne : ∀ {a b : D'} {x y : D}, ι a = x → ι b = y → x ≠ y → a ≠ b :=
    fun ha hb e h' => e (by rw [← ha, ← hb, h'])
  have s₁ : (M'.rot⁻¹ * M'.flip) L = x := hs r₅
  have s₂ : (M'.rot⁻¹ * M'.flip) x = M'.flip Q := hs r₇
  have s₃ : (M'.rot⁻¹ * M'.flip) (M'.flip Q) = L := hs (by rw [M'.flip_flip, r₂])
  have s₄ : (M'.rot⁻¹ * M'.flip) (M'.flip L) = y := hs (by rw [M'.flip_flip, r₁])
  have s₅ : (M'.rot⁻¹ * M'.flip) y = Q := hs r₃
  have s₆ : (M'.rot⁻¹ * M'.flip) Q = M'.flip L := hs r₆
  have t₁ : (M'.rot⁻¹ * M'.flip) (M'.flip x) = M'.flip x := hs (by rw [M'.flip_flip, r₈])
  have t₂ : (M'.rot⁻¹ * M'.flip) (M'.flip y) = M'.flip y := hs (by rw [M'.flip_flip, r₄])
  have hone : ∀ {a : D'}, (M'.rot⁻¹ * M'.flip) a = a → walk M' a = [a] := fun e => by
    rw [walk, Function.minimalPeriod_eq_one_iff_isFixedPt.2 e]
    rfl
  have hw₁ := walk_eq_of_three s₁ s₂ s₃ (hne hL hx hnd.2.1.2.2.1) (hne hL fQ hnd.2.1.2.2.2.2.1)
  have hw₂ := walk_eq_of_three s₄ s₅ s₆ (hne fL hy (Ne.symm hnd.1.2.2.2.2.1))
    (hne fL hQ (Ne.symm hnd.2.2.1.2.2.1))
  have hall : ∀ z, z = y ∨ z = L ∨ z = Q ∨ z = M'.flip y ∨ z = x ∨ z = M'.flip L ∨
      z = M'.flip Q ∨ z = M'.flip x := fun z => by
    have := (hι (ι z)).1 ⟨z, rfl⟩
    simp only [← hy, ← hL, ← hQ, ← fy, ← hx, ← fL, ← fQ, ← fx, List.mem_cons, List.not_mem_nil,
      or_false, hinj.eq_iff] at this
    exact this
  have hface : ∀ {a b : D'}, (M'.rot⁻¹ * M'.flip) a = b → M'.face b = M'.face a := fun e =>
    e ▸ face_next M' _
  have hvert : ∀ {a b : D'}, M'.rot a = b → M'.vert b = M'.vert a := fun e =>
    e ▸ M'.vert_rot_eq _
  refine ⟨L, x, Q, y, ⟨hL, fL, hQ, fQ⟩, ⟨hx, fx, hy, fy⟩, hw₁, hw₂, hone t₁, hone t₂, fun f => ?_,
    fun p => ?_⟩
  · obtain ⟨z, rfl⟩ := M'.face_surjective f
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (hface s₄))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((hface s₅).trans (hface s₄)))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (hface s₁)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ((hface s₂).trans (hface s₁))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨z, rfl⟩ := M'.vert_surjective p
    rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (hvert r₁).symm
    · exact Or.inl rfl
    · exact Or.inl (hvert r₂)
    · exact Or.inl ((hvert r₃).trans (hvert r₂))
    · exact Or.inr (hvert r₅).symm
    · exact Or.inr rfl
    · exact Or.inr (hvert r₆)
    · exact Or.inr ((hvert r₇).trans (hvert r₆))

end ShortProofs.TuraevViroExtended
