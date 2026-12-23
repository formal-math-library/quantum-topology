/-
Examples of homeomorphisms of intervals.
-/
import Canon.Lemmas.StatementNotions.OneBall.Contraction
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Mathlib.Topology.Algebra.Order.UpperLower

/-!
# Homeomorphisms of intervals

An increasing piecewise-linear map of intervals that preserves the ends is a homeomorphism; so not
every homeomorphism of the unit interval is affine.

## Main results

* `PLBlob.OneBall.exists_hom`: the criterion.
* `PLBlob.OneBall.exists_restrict`: the restrictions of a homeomorphism to the sides of a point.
* `PLBlob.OneBall.exists_map_half`: a homeomorphism that moves the midpoint.
* `PLBlob.OneBall.exists_reassociation`: a homeomorphism that lengthens the first quarter.
-/

open CategoryTheory Set

namespace PLBlob.OneBall

/-- An increasing piecewise-linear map of intervals that preserves the ends is a morphism. -/
theorem exists_hom {a b a' b' : ℝ} (h : a < b) (h' : a' < b') (f : Icc a b → Icc a' b')
    (hf : IsPL f) (hm : StrictMono f) (h0 : (f ⟨a, left_mem_Icc.2 h.le⟩ : ℝ) = a')
    (h1 : (f ⟨b, right_mem_Icc.2 h.le⟩ : ℝ) = b') :
    ∃ g : OneBall.mk h ⟶ .mk h', ∀ x, g.1 x = f x := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsurj : Function.Surjective f := fun y =>
    mem_range_of_exists_le_of_exists_ge hf.continuous ⟨_, h0.trans_le y.2.1⟩ ⟨_, h1.ge.trans' y.2.2⟩
  let e : Icc a b ≃o Icc a' b' := hm.orderIsoOfSurjective f hsurj
  refine ⟨⟨⟨e.toHomeomorph, hf, ?_⟩, hm.monotone⟩, fun _ => rfl⟩
  refine isPL_of_forall_comp (ι := Unit) (C := fun _ => Icc a b) (q := fun _ => f)
    (fun _ => convex_Icc _ _) (fun _ => ?_) (fun _ => isCompact_Icc) (fun _ => hf)
    (fun y => ⟨(), hsurj y⟩) fun _ => ?_
  · rw [interior_Icc]
    exact nonempty_Ioo.2 h
  · have : e.symm ∘ f = id := funext fun x => e.symm_apply_apply x
    exact this ▸ isPL_id

/-- A homeomorphism of intervals restricts to homeomorphisms of the parts at both sides of a point
to the parts at both sides of its image. -/
theorem exists_restrict {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') (h : OneBall.mk (hab.trans hbc) ⟶ .mk (hab'.trans hbc'))
    (hb : (h.1 ⟨b, hab.le, hbc.le⟩ : ℝ) = b') :
    ∃ (f : OneBall.mk hab ⟶ .mk hab') (g : OneBall.mk hbc ⟶ .mk hbc'),
      (∀ (x : Icc a b) (y : Icc a c), (x : ℝ) = y → (f.1 x : ℝ) = h.1 y) ∧
        ∀ (x : Icc b c) (y : Icc a c), (x : ℝ) = y → (g.1 x : ℝ) = h.1 y := by
  have hm := h.2.strictMono_of_injective (EquivLike.injective h.1)
  let i : Icc a b → Icc a c := inclusion (Icc_subset_Icc_right hbc.le)
  let j : Icc b c → Icc a c := inclusion (Icc_subset_Icc_left hab.le)
  have hi (x) : (h.1 (i x) : ℝ) ≤ b' :=
    (Subtype.coe_le_coe.2 (h.2 (show i x ≤ ⟨b, hab.le, hbc.le⟩ from x.2.2))).trans hb.le
  have hj (x) : b' ≤ (h.1 (j x) : ℝ) :=
    hb.ge.trans (Subtype.coe_le_coe.2 (h.2 (show ⟨b, hab.le, hbc.le⟩ ≤ j x from x.2.1)))
  obtain ⟨f, hf⟩ := exists_hom hab hab' (fun x => ⟨h.1 (i x), (h.1 (i x)).2.1, hi x⟩)
    ((isPL_iff_val fun _ => rfl).1 (h.1.isPL.comp (isPL_inclusion _)))
    (fun _ _ hxy => hm hxy) (congrArg Subtype.val (map_first h)) hb
  obtain ⟨g, hg⟩ := exists_hom hbc hbc' (fun x => ⟨h.1 (j x), hj x, (h.1 (j x)).2.2⟩)
    ((isPL_iff_val fun _ => rfl).1 (h.1.isPL.comp (isPL_inclusion _)))
    (fun _ _ hxy => hm hxy) hb (congrArg Subtype.val (map_last h))
  refine ⟨f, g, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain rfl : i x = y := Subtype.ext hxy
    exact congrArg Subtype.val (hf x)
  · obtain rfl : j x = y := Subtype.ext hxy
    exact congrArg Subtype.val (hg x)

/-- There is a homeomorphism of the unit interval that sends `1 / 2` to `1 / 3`. -/
theorem exists_map_half : ∃ f : OneBall.unit ⟶ .unit,
    ∀ x : Icc (0 : ℝ) 1, (x : ℝ) = 1 / 2 → (f.1 x : ℝ) = 1 / 3 := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨max (2 / 3 * x) ((4 * x - 1) / 3), le_max_of_le_left (mul_nonneg (by norm_num) x.2.1),
      max_le (by linarith [x.2.2]) (by linarith [x.2.2])⟩
  have h1 : IsPL fun x : Icc (0 : ℝ) 1 => (⟨2 / 3 * x, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) ((2 / 3 : ℝ) • AffineMap.id ℝ ℝ) fun x => by simp
  have h2 : IsPL fun x : Icc (0 : ℝ) 1 => (⟨(4 * x - 1) / 3, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) ((4 / 3 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 / 3))
      fun x => by simp; ring
  have hm : StrictMono f := fun x y (hxy : (x : ℝ) < y) =>
    max_lt_max (show 2 / 3 * (x : ℝ) < 2 / 3 * y by linarith)
      (show (4 * (x : ℝ) - 1) / 3 < (4 * y - 1) / 3 by linarith)
  obtain ⟨g, hg⟩ := exists_hom zero_lt_one zero_lt_one f
    (.of_eq_or h1 h2 (by fun_prop) fun _ => max_choice _ _) hm
    (show max (2 / 3 * (0 : ℝ)) ((4 * 0 - 1) / 3) = 0 by norm_num)
    (show max (2 / 3 * (1 : ℝ)) ((4 * 1 - 1) / 3) = 1 by norm_num)
  exact ⟨g, fun x hx => (congrArg Subtype.val (hg x)).trans
    (show max (2 / 3 * (x : ℝ)) ((4 * x - 1) / 3) = 1 / 3 by rw [hx]; norm_num)⟩

/-- There is a homeomorphism of the unit interval that carries its decomposition at `1 / 4` and
`1 / 2` to the one at `1 / 2` and `3 / 4`. -/
theorem exists_reassociation : ∃ f : OneBall.unit ⟶ .unit, ∀ x : Icc (0 : ℝ) 1,
    ((x : ℝ) ≤ 1 / 4 → (f.1 x : ℝ) = 2 * x) ∧
      (1 / 4 ≤ (x : ℝ) → (x : ℝ) ≤ 1 / 2 → (f.1 x : ℝ) = x + 1 / 4) ∧
        (1 / 2 ≤ (x : ℝ) → (f.1 x : ℝ) = (x + 1) / 2) := by
  let g (x : Icc (0 : ℝ) 1) : (univ : Set ℝ) := ⟨min (x + 1 / 4 : ℝ) ((x + 1) / 2 : ℝ), mem_univ _⟩
  let f (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 := ⟨min (2 * x : ℝ) (g x), by
    have := x.2.1
    exact le_min (by linarith) (le_min (by linarith) (by linarith)), by
    have := x.2.2
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))⟩
  have h1 : IsPL fun x : Icc (0 : ℝ) 1 => (⟨2 * x, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) ((2 : ℝ) • AffineMap.id ℝ ℝ) fun x => by simp
  have h2 : IsPL fun x : Icc (0 : ℝ) 1 => (⟨x + 1 / 4, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / 4)) fun x => by simp
  have h3 : IsPL fun x : Icc (0 : ℝ) 1 => (⟨(x + 1) / 2, mem_univ _⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) ((1 / 2 : ℝ) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / 2))
      fun x => by simp; ring
  have hm : StrictMono f := fun x y (hxy : (x : ℝ) < y) =>
    min_lt_min (show 2 * (x : ℝ) < 2 * y by linarith) (min_lt_min
      (show (x : ℝ) + 1 / 4 < y + 1 / 4 by linarith)
      (show ((x : ℝ) + 1) / 2 < (y + 1) / 2 by linarith))
  have hg : IsPL g := .of_eq_or h2 h3 (by fun_prop) fun _ => min_choice _ _
  obtain ⟨k, hk⟩ := exists_hom zero_lt_one zero_lt_one f
    (.of_eq_or h1 hg (by fun_prop) fun _ => min_choice _ _) hm
    (show min (2 * 0 : ℝ) (min (0 + 1 / 4 : ℝ) ((0 + 1) / 2 : ℝ)) = 0 by norm_num)
    (show min (2 * 1 : ℝ) (min (1 + 1 / 4 : ℝ) ((1 + 1) / 2 : ℝ)) = 1 by norm_num)
  refine ⟨k, fun x => ?_⟩
  rw [show (k.1 x : ℝ) = min (2 * x : ℝ) (min (x + 1 / 4 : ℝ) ((x + 1) / 2 : ℝ)) from
    congrArg Subtype.val (hk x)]
  refine ⟨fun h => min_eq_left (le_min ?_ ?_), fun h h' => ?_, fun h => ?_⟩
  · linarith
  · linarith
  · rw [min_eq_left (a := (x + 1 / 4 : ℝ)) (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right (b := ((x + 1) / 2 : ℝ)) (by linarith), min_eq_right (by linarith)]

/-- Halving is a homeomorphism of the unit interval to its lower half. -/
theorem exists_lowerHalf : ∃ e : OneBall.unit ⟶ .mk one_half_pos,
    ∀ x : Icc (0 : ℝ) 1, (e.1 x : ℝ) = x / 2 := by
  obtain ⟨e, he⟩ := exists_hom zero_lt_one one_half_pos
    (fun x => ⟨x / 2, by linarith [x.2.1], by linarith [x.2.2]⟩)
    (isPL_of_affine (by fun_prop) ((1 / 2 : ℝ) • AffineMap.id ℝ ℝ) fun x => by simp; ring)
    (fun x y (hxy : (x : ℝ) < y) => show (x : ℝ) / 2 < y / 2 by linarith) (zero_div _) rfl
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

/-- The unit interval is homeomorphic to its upper half by an affine map. -/
theorem exists_upperHalf : ∃ e : OneBall.unit ⟶ .mk one_half_lt_one,
    ∀ x : Icc (0 : ℝ) 1, (e.1 x : ℝ) = (x + 1) / 2 := by
  obtain ⟨e, he⟩ := exists_hom zero_lt_one one_half_lt_one
    (fun x => ⟨(x + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩)
    (isPL_of_affine (by fun_prop) ((1 / 2 : ℝ) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / 2))
      fun x => by simp; ring)
    (fun x y (hxy : (x : ℝ) < y) => show ((x : ℝ) + 1) / 2 < (y + 1) / 2 by linarith)
    (by simp) (by norm_num)
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

end PLBlob.OneBall
