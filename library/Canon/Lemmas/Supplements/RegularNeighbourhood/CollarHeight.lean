/-
The parts of a collar up to two heights are isotopic.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Collar
import Canon.Lemmas.Surface.IntersectionOpens

/-!
# Heights in a collar

Let `X` be a compact set with a collar around it.  The neighbourhoods of `X` that consist of `X` and
the points of the collar up to a height are all isotopic.

## Main results

* `Supplements.RegularNeighbourhood.isotopic_prod_height`: the parts of a product with the real
  line up to two heights are isotopic.
* `Supplements.RegularNeighbourhood.IsCollarAround.isotopic`: the neighbourhoods of a set with a
  collar are isotopic.
-/

open Filter Function Set Surface Topology

namespace Supplements.RegularNeighbourhood

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]

/-- In the product of a compact space with the real line, the parts up to two heights are isotopic
with compact support. -/
theorem isotopic_prod_height [CompactSpace S] (a b : ℝ) :
    IsotopicWithCompactSupport {z : S × ℝ | z.2 ≤ a} {z : S × ℝ | z.2 ≤ b} := by
  -- a bump of slope less than one
  set R := 2 * |b - a| + 1 with hR
  have hR0 : 0 < R := by positivity
  set m : ℝ → ℝ := fun x => max (1 - |x - a| / R) 0
  have hm : Continuous m := by fun_prop
  have hm0 : ∀ x, R ≤ |x - a| → m x = 0 := fun x hx =>
    max_eq_right (sub_nonpos.2 ((one_le_div hR0).2 hx))
  have hlip : ∀ x y, |m x - m y| ≤ |x - y| / R := fun x y => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hR0, abs_sub_comm x y]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    simpa using abs_abs_sub_abs_le (y - a) (x - a)
  -- the motion of the line
  set f : ℝ → ℝ → ℝ := fun t x => x + t * (b - a) * m x
  have hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by fun_prop
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (f t) := fun t ht x y hxy => by
    have h1 : |t * (b - a) * (m x - m y)| ≤ |b - a| * (|x - y| / R) := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg ht.1]; exact ht.2)
      · exact hlip x y
    have h2 : |b - a| * (|x - y| / R) < y - x := by
      rw [abs_sub_comm x, abs_of_pos (sub_pos.2 hxy), mul_div_assoc', div_lt_iff₀ hR0, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith [abs_nonneg (b - a)]) (sub_pos.2 hxy)
    have h3 := (abs_lt.1 (h1.trans_lt h2)).2
    simp only [f]
    linarith
  have hfix : ∀ t x, R ≤ |x - a| → f t x = x := fun t x hx => by simp [f, hm0 x hx]
  have hsurj : ∀ t, Surjective (f t) := fun t => by
    have h1 : Continuous (f t) := hfc.comp (Continuous.prodMk_right t)
    refine h1.surjective (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop (a + R)] with x hx
      exact (hfix t x (by rw [abs_of_nonneg] <;> linarith)).symm
    · filter_upwards [eventually_le_atBot (a - R)] with x hx
      exact (hfix t x (by rw [abs_of_nonpos] <;> linarith)).symm
  let h : unitInterval → S × ℝ ≃ₜ S × ℝ := fun t => (Homeomorph.refl S).prodCongr
    ((hf t t.2).orderIsoOfSurjective (f t) (hsurj t)).toHomeomorph
  have hh : ∀ t z, h t z = (z.1, f t z.2) := fun _ _ => rfl
  refine ⟨h, ?_, ?_, ⟨univ ×ˢ Icc (a - R) (a + R), isCompact_univ.prod isCompact_Icc, ?_⟩, ?_⟩
  · simp only [hh]
    fun_prop
  · ext z <;> simp [hh, f]
  · intro t z hz
    refine Prod.ext rfl (hfix t z.2 ?_)
    by_contra! h1
    exact hz ⟨mem_univ _, by linarith [neg_abs_le (z.2 - a)], by linarith [le_abs_self (z.2 - a)]⟩
  · have hab : f 1 a = b := by simp [f, m]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ((hf 1 (by simp)).monotone hw).trans_eq hab
    · intro hz
      refine ⟨(h 1).symm z, ?_, (h 1).apply_symm_apply z⟩
      have h1 : f 1 ((h 1).symm z).2 = z.2 := congrArg Prod.snd ((h 1).apply_symm_apply z)
      exact (hf 1 (by simp)).le_iff_le.1 (h1.trans_le (hz.trans_eq hab.symm))

/-- **The neighbourhoods in a collar are isotopic.**  A set with the points of a collar around it up
to one height is isotopic with compact support to the set with the points up to another height. -/
theorem IsCollarAround.isotopic [T2Space M] {X : Set M} {G : S × ℝ → M}
    (h : IsCollarAround X G) (a b : ℝ) :
    IsotopicWithCompactSupport (X ∪ G '' {z | z.2 ≤ a}) (X ∪ G '' {z | z.2 ≤ b}) := by
  have := h.compactSpace
  let U : TopologicalSpace.Opens M := ⟨range G, h.isOpenEmbedding.isOpen_range⟩
  let e : S × ℝ ≃ₜ U := h.isOpenEmbedding.toIsEmbedding.toHomeomorph
  have h1 := ((isotopic_prod_height a b).image e).image_opens_union (P := X)
    (disjoint_right.2 fun x ⟨z, hz⟩ hx => h.notMem z (hz ▸ hx))
  rwa [image_image, image_image, union_comm _ X, union_comm _ X] at h1

end Supplements.RegularNeighbourhood
