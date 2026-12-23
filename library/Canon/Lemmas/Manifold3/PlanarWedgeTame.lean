/-
Planar wedges of circles are tame.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Cube
import Canon.Lemmas.Manifold3.PlanarWedgeFunction
import Mathlib.Order.Monotone.Odd

/-!
# Planar wedges of circles are tame

A homeomorphism of three-space carries every wedge of round circles in a plane onto the polyhedron
of a finite simplicial complex.  In coordinates about the common point, in which the centres lie
on the first axis, one map of the plane straightens all the circles `x² + y² = 2ax` at once: it
keeps the first coordinate and carries each circle to the kite `|y| + |a| |x - a| = a²`.

## Main results

* `PlanarWedge.kite_iff`: circles go to kites.
* `PlanarWedge.exists_graph`: planar wedges are tame graphs.
* `PlanarWedge.exists_polyhedron`: planar wedges are tame.
-/

open Set Geometry

noncomputable section

namespace PlanarWedge

/-- The second coordinate of the map of the plane that carries the circles tangent to the second
axis at the origin to kites. -/
def kiteHeight (x y : ℝ) : ℝ := y * |y| * (x ^ 2 + y ^ 2) / (2 * max (x ^ 2) (y ^ 2))

/-- The distance of the image from the first axis. -/
theorem abs_kiteHeight (x y : ℝ) :
    |kiteHeight x y| = y ^ 2 * (x ^ 2 + y ^ 2) / (2 * max (x ^ 2) (y ^ 2)) := by
  have h : 0 ≤ max (x ^ 2) (y ^ 2) := (sq_nonneg x).trans (le_max_left _ _)
  rw [kiteHeight, abs_div, abs_mul, abs_mul, abs_abs, abs_mul_abs_self, ← sq,
    abs_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)), abs_of_nonneg (mul_nonneg two_pos.le h)]

/-- The map is odd in the second coordinate. -/
theorem kiteHeight_neg (x y : ℝ) : kiteHeight x (-y) = -kiteHeight x y := by
  simp only [kiteHeight, abs_neg, neg_sq]
  ring

/-- The map is increasing on each vertical line. -/
theorem strictMono_kiteHeight (x : ℝ) : StrictMono (kiteHeight x) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (kiteHeight_neg x) fun y (hy : 0 ≤ y) z _ hyz => ?_
  have hz : 0 < z := hy.trans_lt hyz
  have hyz2 : y ^ 2 < z ^ 2 := by nlinarith
  have hx := sq_nonneg x
  have hy2 := sq_nonneg y
  simp only [kiteHeight, abs_of_nonneg hy, abs_of_pos hz, ← sq]
  rcases le_or_gt (x ^ 2) (y ^ 2) with h | h
  · rw [max_eq_right h, max_eq_right (h.trans hyz2.le)]
    rcases hy.eq_or_lt with rfl | hy0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div]
      positivity
    · rw [show y ^ 2 * (x ^ 2 + y ^ 2) / (2 * y ^ 2) = (x ^ 2 + y ^ 2) / 2 by field_simp,
        show z ^ 2 * (x ^ 2 + z ^ 2) / (2 * z ^ 2) = (x ^ 2 + z ^ 2) / 2 by field_simp]
      linarith
  · rw [max_eq_left h.le]
    have hx0 : 0 < x ^ 2 := hy2.trans_lt h
    rcases le_or_gt (x ^ 2) (z ^ 2) with h' | h'
    · rw [max_eq_right h',
        show z ^ 2 * (x ^ 2 + z ^ 2) / (2 * z ^ 2) = (x ^ 2 + z ^ 2) / 2 by field_simp,
        div_lt_iff₀ (by positivity)]
      nlinarith
    · rw [max_eq_left h'.le]
      gcongr

/-- The map is continuous in the first coordinate. -/
theorem continuous_kiteHeight (y : ℝ) : Continuous fun x => kiteHeight x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [kiteHeight] using continuous_const
  · unfold kiteHeight
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    have : 0 < max (x ^ 2) (y ^ 2) := lt_max_of_lt_right (by positivity)
    positivity

/-- The map is onto on each vertical line. -/
theorem surjective_kiteHeight (x : ℝ) : Function.Surjective (kiteHeight x) := by
  have hcont : Continuous (kiteHeight x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · have : kiteHeight 0 = fun y => y * |y| / 2 := by
        ext y
        rcases eq_or_ne y 0 with rfl | hy
        · simp [kiteHeight]
        · rw [kiteHeight, max_eq_right (by simpa using sq_nonneg y)]
          field_simp
          simp
      rw [this]
      fun_prop
    · unfold kiteHeight
      refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
      have : 0 < max (x ^ 2) (y ^ 2) := lt_max_of_lt_left (by positivity)
      positivity
  have hle : ∀ z, |z| ≤ kiteHeight x (|z| + 1) := fun z => by
    have hz : 0 < |z| + 1 := by positivity
    have hm : 0 < max (x ^ 2) ((|z| + 1) ^ 2) := lt_max_of_lt_right (by positivity)
    have hs : max (x ^ 2) ((|z| + 1) ^ 2) ≤ x ^ 2 + (|z| + 1) ^ 2 :=
      max_le (by nlinarith) (by nlinarith [sq_nonneg x])
    rw [kiteHeight, abs_of_pos hz, le_div_iff₀ (by positivity)]
    calc |z| * (2 * max (x ^ 2) ((|z| + 1) ^ 2))
        = (2 * |z|) * max (x ^ 2) ((|z| + 1) ^ 2) := by ring
      _ ≤ (|z| + 1) * (|z| + 1) * (x ^ 2 + (|z| + 1) ^ 2) :=
        mul_le_mul (by nlinarith [sq_nonneg |z|]) hs hm.le (by positivity)
  refine fun z => mem_range_of_exists_le_of_exists_ge hcont ⟨-(|z| + 1), ?_⟩
    ⟨|z| + 1, (le_abs_self z).trans (hle z)⟩
  rw [kiteHeight_neg]
  linarith [hle z, neg_abs_le z]

/-- For `a > 0` the circle `x² + y² = 2ax` is carried to a kite. -/
theorem kite_iff_of_pos {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |kiteHeight x y| + a * |x - a| = a ^ 2 ↔ x ^ 2 + y ^ 2 = 2 * a * x := by
  rw [abs_kiteHeight]
  rcases le_or_gt (x ^ 2) (y ^ 2) with h | h
  · rw [max_eq_right h]
    rcases eq_or_ne y 0 with rfl | hy
    · obtain rfl : x = 0 := by nlinarith [sq_nonneg x]
      simp [abs_of_pos ha, sq]
    rw [show y ^ 2 * (x ^ 2 + y ^ 2) / (2 * y ^ 2) = (x ^ 2 + y ^ 2) / 2 by field_simp]
    rcases le_total x a with hxa | hxa
    · rw [abs_of_nonpos (sub_nonpos.2 hxa)]
      constructor <;> intro e <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hxa)]
      constructor <;> intro e
      · obtain rfl : x = a := le_antisymm (by nlinarith) hxa
        linarith
      · obtain rfl : x = a := le_antisymm (by nlinarith) hxa
        linarith
  · rw [max_eq_left h.le]
    have hx2 : 0 < x ^ 2 := (sq_nonneg y).trans_lt h
    rw [div_add' _ _ _ (by positivity), div_eq_iff (by positivity)]
    have key : (y ^ 2 + x ^ 2 - 2 * a * x) * (y ^ 2 + 2 * a * x) =
      y ^ 2 * (x ^ 2 + y ^ 2) + a * (x - a) * (2 * x ^ 2) - a ^ 2 * (2 * x ^ 2) := by ring
    rcases lt_or_ge a x with hxa | hxa
    · rw [abs_of_pos (sub_pos.2 hxa)]
      have hx : 0 < x := ha.trans hxa
      constructor <;> intro e
      · rw [e, sub_self] at key
        linarith [(mul_eq_zero.1 key).resolve_right (by positivity)]
      · rw [show y ^ 2 + x ^ 2 - 2 * a * x = 0 by linarith, zero_mul] at key
        linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hxa)]
      refine iff_of_false (fun e => ?_) fun e => ?_
      · have e' : y ^ 2 * (x ^ 2 + y ^ 2) = 2 * a * x * x ^ 2 := by linarith
        have h1 : y ^ 2 * (x ^ 2 + y ^ 2) < x ^ 2 * (2 * x ^ 2) := by nlinarith [sq_nonneg y]
        have hx : 0 < x := by
          by_contra hn
          nlinarith [mul_nonneg (sq_nonneg y) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
            mul_pos ha hx2]
        have h2 : a * x < x ^ 2 := by
          refine lt_of_mul_lt_mul_right (a := x ^ 2) ?_ hx2.le
          linarith
        nlinarith
      · have hx : 0 < x := by
          by_contra hn
          nlinarith [sq_nonneg y]
        nlinarith

/-- The circle `x² + y² = 2ax` is carried to a kite. -/
theorem kite_iff {a : ℝ} (ha : a ≠ 0) (x y : ℝ) :
    |kiteHeight x y| + |a| * |x - a| = a ^ 2 ↔ x ^ 2 + y ^ 2 = 2 * a * x := by
  rcases lt_or_gt_of_ne ha with h | h
  · have := kite_iff_of_pos (neg_pos.2 h) (-x) y
    rw [abs_of_neg h, abs_sub_comm, ← neg_sq a]
    rw [show -x - -a = a - x by ring, neg_sq, show 2 * -a * -x = 2 * a * x by ring] at this
    simpa [kiteHeight] using this
  · rw [abs_of_pos h, kite_iff_of_pos h]

/-- If the maps of a family of increasing maps of the line depend continuously on the parameter at
every point, their inverses are continuous in both variables. -/
theorem continuous_inverse_family {X : Type*} [TopologicalSpace X] {f h : X → ℝ → ℝ}
    (hf : ∀ y, Continuous fun x => f x y) (hmono : ∀ x, StrictMono (f x))
    (hfh : ∀ x y, f x (h x y) = y) : Continuous fun p : X × ℝ => h p.1 p.2 := by
  refine OrderTopology.continuous_iff.2 fun b => ⟨?_, ?_⟩
  · convert isOpen_lt ((hf b).comp continuous_fst) continuous_snd using 1
    ext p
    exact ((hmono p.1).lt_iff_lt.symm.trans (by rw [hfh]) :
      b < h p.1 p.2 ↔ f p.1 b < p.2)
  · convert isOpen_lt continuous_snd ((hf b).comp continuous_fst) using 1
    ext p
    exact ((hmono p.1).lt_iff_lt.symm.trans (by rw [hfh]) :
      h p.1 p.2 < b ↔ p.2 < f p.1 b)

/-- The map of three-space that carries circles to kites is a homeomorphism. -/
theorem exists_kiteHomeomorph :
    ∃ s : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ x, s x = !₂[x 0, kiteHeight (x 0) (x 1), x 2] := by
  choose h hh using surjective_kiteHeight
  have hh' : ∀ x y, h x (kiteHeight x y) = y := fun x y =>
    (strictMono_kiteHeight x).injective (hh x _)
  have hc := continuous_inverse_family continuous_kiteHeight strictMono_kiteHeight hh
  have hc' : Continuous fun p : ℝ × ℝ => kiteHeight p.1 p.2 :=
    continuous_inverse_family (f := h)
      (fun y => hc.comp (by fun_prop : Continuous fun x : ℝ => (x, y)))
      (fun x y z hyz => (strictMono_kiteHeight x).lt_iff_lt.1 (by rwa [hh, hh])) hh'
  have key : ∀ f : ℝ → ℝ → ℝ, (Continuous fun p : ℝ × ℝ => f p.1 p.2) →
      Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        (!₂[x 0, f (x 0) (x 1), x 2] : EuclideanSpace ℝ (Fin 3)) := fun f hf => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0)
    · exact hf.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1))
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2)
  exact ⟨{ toFun := fun x => !₂[x 0, kiteHeight (x 0) (x 1), x 2]
           invFun := fun x => !₂[x 0, h (x 0) (x 1), x 2]
           left_inv := fun x => by ext j; fin_cases j <;> simp [hh']
           right_inv := fun x => by ext j; fin_cases j <;> simp [hh]
           continuous_toFun := key _ hc'
           continuous_invFun := key _ hc }, fun _ => rfl⟩

/-- A segment has a triangulation. -/
theorem exists_segment_triangulation {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = segment ℝ x y ∧
      ∀ c ∈ T.faces, c.card ≤ 2 := by
  classical
  have hind : AffineIndependent ℝ ((↑) : ({x, y} : Finset E) → E) := by
    have h : (({x, y} : Finset E) : Set E) = {x, y} := by simp
    have : AffineIndependent ℝ ((↑) : ({x, y} : Set E) → E) := by
      rcases eq_or_ne x y with rfl | hxy
      · rw [pair_eq_singleton]
        exact affineIndependent_of_subsingleton ℝ _
      · have := (affineIndependent_of_ne ℝ hxy).range
        rwa [Matrix.range_cons_cons_empty] at this
    rw [← h] at this
    exact this
  obtain ⟨T, hT, hsp, hc⟩ := HandleCalculus.exists_simplexComplex hind ⟨x, by simp⟩
  exact ⟨T, hT, by rw [hsp]; simp [convexHull_pair],
    fun c h => (Finset.card_le_card (hc c h)).trans Finset.card_le_two⟩

/-- A kite in the plane `z = 0` has a triangulation. -/
theorem exists_kite_triangulation {a : ℝ} (ha : a ≠ 0) :
    ∃ T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), T.faces.Finite ∧
      T.space = {x | x 2 = 0 ∧ |x 1| + |a| * |x 0 - a| = a ^ 2} ∧ ∀ c ∈ T.faces, c.card ≤ 2 := by
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨T, hT, hsp, hc⟩ := HandleCalculus.exists_biUnion_triangulation_card_le
    (({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ))
    (fun s => segment ℝ (!₂[a, s.1 * a ^ 2, 0] : EuclideanSpace ℝ (Fin 3)) !₂[a + s.2 * |a|, 0, 0])
    fun _ _ => exists_segment_triangulation _ _
  refine ⟨T, hT, hsp.trans (Set.ext fun x => ?_), hc⟩
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨s, r⟩, hs, α, β, hα, hβ, hαβ, rfl⟩
    have habs : ∀ t ∈ ({1, -1} : Finset ℝ), |t| = 1 := by simp
    have h1 := habs s (Finset.mem_product.1 hs).1
    have h2 := habs r (Finset.mem_product.1 hs).2
    refine ⟨by simp, ?_⟩
    have e0 : (α • (!₂[a, s * a ^ 2, 0] : EuclideanSpace ℝ (Fin 3)) +
        β • !₂[a + r * |a|, 0, 0]) 0 - a = β * r * |a| := by
      simp
      linear_combination a * hαβ
    have e1 : (α • (!₂[a, s * a ^ 2, 0] : EuclideanSpace ℝ (Fin 3)) +
        β • !₂[a + r * |a|, 0, 0]) 1 = α * s * a ^ 2 := by
      simp
      ring
    rw [e0, e1, abs_mul, abs_mul, abs_mul, abs_mul, h1, h2, abs_abs, abs_of_nonneg hα,
      abs_of_nonneg hβ, abs_of_nonneg (sq_nonneg a), ← sq_abs a]
    linear_combination |a| ^ 2 * hαβ
  · rintro ⟨h2, h⟩
    obtain ⟨s, hs, hs1⟩ : ∃ s ∈ ({1, -1} : Finset ℝ), x 1 = s * |x 1| := by
      rcases abs_choice (x 1) with h | h
      · exact ⟨1, by simp, by rw [h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [h]; ring⟩
    obtain ⟨r, hr, hr1⟩ : ∃ r ∈ ({1, -1} : Finset ℝ), x 0 - a = r * |x 0 - a| := by
      rcases abs_choice (x 0 - a) with h | h
      · exact ⟨1, by simp, by rw [h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [h]; ring⟩
    refine ⟨(s, r), Finset.mem_product.2 ⟨hs, hr⟩, |x 1| / a ^ 2, |x 0 - a| / |a|, by positivity,
      by positivity, ?_, ?_⟩
    · rw [← sq_abs a] at h ⊢
      field_simp
      linarith
    · ext j
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      fin_cases j
      · simp
        have h3 : |x 1| / a ^ 2 + |x 0 - a| / |a| = 1 := by
          rw [← sq_abs a] at h ⊢
          field_simp
          linarith
        have h4 : |x 0 - a| / |a| * |a| = |x 0 - a| := div_mul_cancel₀ _ ha'.ne'
        linear_combination a * h3 + r * h4 - hr1
      · simp
        field_simp
        linarith
      · simp [h2]

/-- In coordinates about the common point, in which the circles that meet in it alone are tangent to
the second axis, every homeomorphism that carries these circles to the kites carries the wedge onto
the polyhedron of one and the same finite complex, which consists of points and segments. -/
theorem exists_frame_kites {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    {c : Fin g → EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    ∃ (F : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (a : Fin g → ℝ)
      (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), (∀ i, a i ≠ 0) ∧ K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧ (∀ i x, x ∈ circle p (c i) ↔ F (x - p) 2 = 0 ∧
        F (x - p) 0 ^ 2 + F (x - p) 1 ^ 2 = 2 * a i * F (x - p) 0) ∧
      ∀ s : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), s 0 = 0 →
        (∀ i x, (s x 2 = 0 ∧ |s x 1| + |a i| * |s x 0 - a i| = a i ^ 2) ↔
          x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 2 * a i * x 0) →
        ((Homeomorph.subRight p).trans (F.toHomeomorph.trans s)) ''
          insert p (⋃ i, circle p (c i)) = K.space := by
  obtain ⟨u₀, u₁, a, hu, ha0, ha⟩ : ∃ (u₀ u₁ : ℝ) (a : Fin g → ℝ), u₀ ^ 2 + u₁ ^ 2 = 1 ∧
      (∀ i, a i ≠ 0) ∧ ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁ := by
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨1, 0, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0⟩
    · exact exists_axis hg hp hc hcc
  have hu' : u₀ ^ 2 + (-u₁) ^ 2 = 1 := by rwa [neg_sq]
  obtain ⟨T, hT, hsp, hcard⟩ := HandleCalculus.exists_biUnion_triangulation_card_le
    (Finset.univ : Finset (Option (Fin g)))
    (fun i => i.elim ({0} : Set (EuclideanSpace ℝ (Fin 3)))
      fun i => {x | x 2 = 0 ∧ |x 1| + |a i| * |x 0 - a i| = a i ^ 2})
    (n := 2) fun i _ => by
      cases i with
      | none => simpa using exists_segment_triangulation (0 : EuclideanSpace ℝ (Fin 3)) 0
      | some i => exact exists_kite_triangulation (ha0 i)
  have hcirc : ∀ i x, x ∈ circle p (c i) ↔ planeFrame u₀ u₁ (x - p) 2 = 0 ∧
      planeFrame u₀ u₁ (x - p) 0 ^ 2 + planeFrame u₀ u₁ (x - p) 1 ^ 2 =
        2 * a i * planeFrame u₀ u₁ (x - p) 0 := fun i x => by
    rw [mem_circle_iff hp, (ha i).1, (ha i).2]
    simp only [planeSq, planeFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.sub_apply, hp]
    simp
    refine fun _ => ?_
    constructor <;> intro e
    · linear_combination e + ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * hu
    · linear_combination e - ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * hu
  refine ⟨.equivOfInverse (planeFrame u₀ u₁) (planeFrame u₀ (-u₁))
    (fun x => by simpa using planeFrame_comp hu' x) (planeFrame_comp hu), a, T, ha0, hT, hcard,
    hcirc, fun s hs0 hs => ?_⟩
  set h := (Homeomorph.subRight p).trans ((ContinuousLinearEquiv.equivOfInverse
    (planeFrame u₀ u₁) (planeFrame u₀ (-u₁)) (fun x => by simpa using planeFrame_comp hu' x)
      (planeFrame_comp hu)).toHomeomorph.trans s)
  have hh : ∀ x, h x = s (planeFrame u₀ u₁ (x - p)) := fun _ => rfl
  have hp0 : h p = 0 := by rw [hh, sub_self, map_zero, hs0]
  rw [← h.surjective.image_preimage T.space, hsp]
  congr 1
  ext x
  simp only [mem_insert_iff, mem_iUnion, mem_preimage, Finset.mem_univ, exists_prop, true_and,
    Option.exists, Option.elim, mem_singleton_iff, mem_ofPred_eq, hcirc, ← hs, ← hh, ← hp0,
    h.injective.eq_iff]

/-- **Planar wedges of circles are tame graphs.**  A homeomorphism of three-space carries a wedge of
round circles in a plane onto the polyhedron of a finite simplicial complex of points and
segments. -/
theorem exists_graph {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    {c : Fin g → EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), K.faces.Finite ∧
        (∀ s ∈ K.faces, s.card ≤ 2) ∧ h '' insert p (⋃ i, circle p (c i)) = K.space := by
  obtain ⟨F, a, K, ha, hK, hcard, -, h⟩ := exists_frame_kites hp hc hcc
  obtain ⟨s, hs⟩ := exists_kiteHomeomorph
  refine ⟨_, K, hK, hcard, h s ?_ fun i x => ?_⟩
  · rw [hs]
    ext j
    fin_cases j <;> simp [kiteHeight]
  · simp [hs, kite_iff (ha i)]

/-- **Planar wedges of circles are tame.**  A homeomorphism of three-space carries a wedge of round
circles in a plane onto the polyhedron of a finite simplicial complex. -/
theorem exists_polyhedron {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    {c : Fin g → EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p}) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), K.faces.Finite ∧
        h '' insert p (⋃ i, circle p (c i)) = K.space := by
  obtain ⟨h, K, hK, -, hh⟩ := exists_graph hp hc hcc
  exact ⟨h, K, hK, hh⟩

end PlanarWedge
