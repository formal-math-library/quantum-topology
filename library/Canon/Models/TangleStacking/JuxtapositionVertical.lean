import Canon.Models.TangleStacking.JuxtapositionUnique
import Canon.Models.TangleStacking.VerticalTangle

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A band of `verticalOn (x ++ y)` over a slot of `x` is the band of `verticalOn x`. -/
theorem verticalOn_append_left (x y : List (Lab × Bool)) {b : ℕ} (hb : b < x.length)
    (h : b < (verticalOn (x ++ y)).bands) (t s : I) :
    (verticalOn (x ++ y)).toFun (.inl (⟨b, h⟩, t, s)) =
      (verticalOn x).toFun (.inl (⟨b, hb⟩, t, s)) := by
  show wordMap (x ++ y) (.inl (⟨b, h⟩, t, s)) = wordMap x (.inl (⟨b, hb⟩, t, s))
  have e : (x ++ y).get ⟨b, h⟩ = x.get ⟨b, hb⟩ := by
    simp [List.getElem_append_left hb]
  simp only [wordMap, Sum.elim_inl, e]

/-- A band of `verticalOn (x ++ y)` over a slot of `y` is the band of `verticalOn y` shifted
right by `|x|`. -/
theorem verticalOn_append_right (x y : List (Lab × Bool)) {k : ℕ} (hk : k < y.length)
    (h : x.length + k < (verticalOn (x ++ y)).bands) (t s : I) :
    (verticalOn (x ++ y)).toFun (.inl (⟨x.length + k, h⟩, t, s)) =
      (((verticalOn y).toFun (.inl (⟨k, hk⟩, t, s))).1 + x.length,
        ((verticalOn y).toFun (.inl (⟨k, hk⟩, t, s))).2.1,
        ((verticalOn y).toFun (.inl (⟨k, hk⟩, t, s))).2.2) := by
  show wordMap (x ++ y) (.inl (⟨x.length + k, h⟩, t, s)) =
    ((wordMap y (.inl (⟨k, hk⟩, t, s))).1 + x.length, (wordMap y (.inl (⟨k, hk⟩, t, s))).2.1,
      (wordMap y (.inl (⟨k, hk⟩, t, s))).2.2)
  have e : (x ++ y).get ⟨x.length + k, h⟩ = y.get ⟨k, hk⟩ := by
    simp
  simp only [wordMap, Sum.elim_inl, e, ribbonEnd]
  refine Prod.ext ?_ rfl
  push_cast
  ring

/-- The label of a band of `verticalOn (x ++ y)` over a slot of `x`. -/
theorem verticalOn_label_left (x y : List (Lab × Bool)) {b : ℕ} (hb : b < x.length)
    (h : b < (verticalOn (x ++ y)).bands) :
    (verticalOn (x ++ y)).label (.inl ⟨b, h⟩) = (verticalOn x).label (.inl ⟨b, hb⟩) := by
  show ((x ++ y).get ⟨b, h⟩).1 = (x.get ⟨b, hb⟩).1
  simp [List.getElem_append_left hb]

/-- The label of a band of `verticalOn (x ++ y)` over a slot of `y`. -/
theorem verticalOn_label_right (x y : List (Lab × Bool)) {k : ℕ} (hk : k < y.length)
    (h : x.length + k < (verticalOn (x ++ y)).bands) :
    (verticalOn (x ++ y)).label (.inl ⟨x.length + k, h⟩) = (verticalOn y).label (.inl ⟨k, hk⟩) := by
  show ((x ++ y).get ⟨x.length + k, h⟩).1 = (y.get ⟨k, hk⟩).1
  simp

/-- The vertical tangle on `x ++ y` is a juxtaposition of the vertical tangles on `x` and `y`:
horizontal maps `x ↦ x` and `x ↦ x + |x|`, separated by the line `x = |x| - ½`. -/
theorem isJuxtaposition_verticalOn (x y : List (Lab × Bool)) :
    (verticalOn x).IsJuxtaposition (verticalOn y) (verticalOn (x ++ y)) := by
  have hlen : ∀ k, k < (verticalOn (x ++ y)).bands ↔ k < x.length + y.length := fun k => by
    show k < (x ++ y).length ↔ _
    rw [List.length_append]
  refine ⟨fun p => p.1, fun p => p.1 + x.length,
    ContinuousMap.const ℝ ((x.length : ℝ) - 1 / 2), contDiff_fst,
    contDiff_fst.add contDiff_const, ?_, ?_, ?_, ?_, isAssembledFrom_of_subset' ?_ ?_⟩
  · rintro ⟨u, h⟩
    exact fderiv_pos_of_hasDerivAt contDiff_fst (hasDerivAt_id u) one_pos
  · rintro ⟨u, h⟩
    exact fderiv_pos_of_hasDerivAt (contDiff_fst.add contDiff_const)
      ((hasDerivAt_id u).add_const _) one_pos
  · rintro (⟨b, t, s⟩ | ⟨j, -⟩)
    · have hb : (b : ℝ) + 1 ≤ x.length := by exact_mod_cast b.2
      have := (ribbonEnd_fst_mem b (x.get b).2 (dirHeight (x.get b).2 t) s).2
      show (ribbonEnd b (x.get b).2 (dirHeight (x.get b).2 t) s).1 < (x.length : ℝ) - 1 / 2
      linarith
    · exact j.elim0
  · rintro (⟨k, t, s⟩ | ⟨j, -⟩)
    · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have := (ribbonEnd_fst_mem k (y.get k).2 (dirHeight (y.get k).2 t) s).1
      show (x.length : ℝ) - 1 / 2 < (ribbonEnd k (y.get k).2 (dirHeight (y.get k).2 t) s).1 +
        x.length
      linarith
    · exact j.elim0
  · rintro q (⟨q₀, hq₀, rfl⟩ | ⟨q₀, hq₀, rfl⟩)
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₀
      rcases c with ⟨b, hb⟩ | j
      · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
        change b < x.length at hb
        have hb' : b < (verticalOn (x ++ y)).bands := (hlen b).2 (by omega)
        refine mem_iUnion.2 ⟨.inl ⟨b, hb'⟩, fun u => .inl (⟨b, hb'⟩, t u, s u),
          ⟨t, s, ht, hs, rfl⟩, Prod.ext (funext fun u => ?_) ?_⟩
        · show _ = (verticalOn (x ++ y)).toFun (.inl (⟨b, hb'⟩, t u, s u))
          rw [verticalOn_append_left x y hb hb']
          rfl
        · exact (verticalOn_label_left x y hb hb').symm
      · exact j.elim0
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₀
      rcases c with ⟨k, hk⟩ | j
      · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
        change k < y.length at hk
        have hk' : x.length + k < (verticalOn (x ++ y)).bands := (hlen _).2 (by omega)
        refine mem_iUnion.2 ⟨.inl ⟨x.length + k, hk'⟩,
          fun u => .inl (⟨x.length + k, hk'⟩, t u, s u), ⟨t, s, ht, hs, rfl⟩,
          Prod.ext (funext fun u => ?_) ?_⟩
        · show _ = (verticalOn (x ++ y)).toFun (.inl (⟨x.length + k, hk'⟩, t u, s u))
          rw [verticalOn_append_right x y hk hk']
          rfl
        · exact (verticalOn_label_right x y hk hk').symm
      · exact j.elim0
  · intro q hq
    obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
    rcases c with ⟨b, hbl⟩ | j
    · obtain ⟨t, s, ht, hs, rfl⟩ := hγ
      by_cases hb : b < x.length
      · refine Or.inl ⟨((verticalOn x).toFun ∘ fun u => .inl (⟨b, hb⟩, t u, s u),
          (verticalOn x).label (.inl ⟨b, hb⟩)),
          mem_iUnion.2 ⟨.inl ⟨b, hb⟩, _, ⟨t, s, ht, hs, rfl⟩, rfl⟩,
          Prod.ext (funext fun u => ?_) ?_⟩
        · show _ = (verticalOn (x ++ y)).toFun (.inl (⟨b, hbl⟩, t u, s u))
          rw [verticalOn_append_left x y hb hbl]
          rfl
        · exact (verticalOn_label_left x y hb hbl).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hb)
        have hk : k < y.length := by
          have := (hlen _).1 hbl
          omega
        refine Or.inr ⟨((verticalOn y).toFun ∘ fun u => .inl (⟨k, hk⟩, t u, s u),
          (verticalOn y).label (.inl ⟨k, hk⟩)),
          mem_iUnion.2 ⟨.inl ⟨k, hk⟩, _, ⟨t, s, ht, hs, rfl⟩, rfl⟩,
          Prod.ext (funext fun u => ?_) ?_⟩
        · show _ = (verticalOn (x ++ y)).toFun (.inl (⟨x.length + k, hbl⟩, t u, s u))
          rw [verticalOn_append_right x y hk hbl]
          rfl
        · exact (verticalOn_label_right x y hk hbl).symm
    · exact j.elim0

/-- `id ⊗ id = id`: a juxtaposition of the vertical tangles on `x` and on `y`, with the ends
`x ++ y`, is isotopic to the vertical tangle on `x ++ y`. -/
theorem IsJuxtaposition.isotopic_verticalOn {x y : List (Lab × Bool)} {T : RibbonTangle Lab}
    (hs : T.source = x ++ y) (ht : T.target = x ++ y)
    (h : (verticalOn x).IsJuxtaposition (verticalOn y) T) : T.Isotopic (verticalOn (x ++ y)) :=
  IsJuxtaposition.isotopic hs ht rfl rfl h (isJuxtaposition_verticalOn x y)

end TangleStacking
