/-
The unit law of the tensor product of tangles: the empty tangle placed beside a tangle gives a
tangle isotopic to it (Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants,
§1.7.2; Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Example 2.3.14).
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# The empty tangle is a unit of the tensor product

## Main results

* `TangleB.mem_orientedCarrier_rescale_width`: the oriented image of a tangle whose box is
  rescaled in the direction of its width.
* `TangleB.isotopic_of_image_add`: a tangle whose oriented image is that of `T` moved sideways
  is isotopic to `T`, if some rescaling of the widths moves it back.
* `TangleB.IsTensor.isotopic_of_strands_nil_left`, `TangleB.IsTensor.isotopic_of_strands_nil_right`:
  a tensor product of the empty tangle `strands []` with a tangle `T`, on either side, is
  isotopic to `T`.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Rescaling the width -/

/-- The oriented image of a tangle whose widths are rescaled by an increasing diffeomorphism
`Φ`: the points are moved to the new places, and the first components of the directions are
multiplied by the derivative of `Φ`. -/
theorem mem_orientedCarrier_rescale_width (S : TangleB a c) {Φ : ℝ → ℝ} (hΦ : IsIncrDiffeo Φ)
    (h0 : Φ 0 = 0) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    q ∈ (S.rescale Φ (fun z => z) hΦ isIncrDiffeo_id h0 rfl).orientedCarrier ↔
      ∃ p ∈ S.orientedCarrier, q = ((Φ p.1.1, p.1.2.1, p.1.2.2),
        (deriv Φ p.1.1 * p.2.1, p.2.2.1, p.2.2.2)) := by
  have hd : ∀ {γ : ℝ → ℝ × ℝ × ℝ} (t : ℝ), DifferentiableAt ℝ γ t →
      deriv (fun s => (Φ (γ s).1, (γ s).2.1, (γ s).2.2)) t =
        (deriv Φ (γ t).1 * (deriv γ t).1, (deriv γ t).2.1, (deriv γ t).2.2) := by
    intro γ t hγ
    have h := hasDerivAt_scale (g := fun z : ℝ => z) (hΦ.hasDerivAt (γ t).1)
      (hasDerivAt_id (γ t).2.2) hγ.hasDerivAt
    rw [one_mul] at h
    exact h.deriv
  have ha : ∀ i t, deriv ((S.rescale Φ (fun z => z) hΦ isIncrDiffeo_id h0 rfl).arc i) t =
      (deriv Φ (S.arc i t).1 * (deriv (S.arc i) t).1, (deriv (S.arc i) t).2.1,
        (deriv (S.arc i) t).2.2) := fun i t =>
    hd t ((S.arc_contDiff i).differentiable (by simp)).differentiableAt
  have hc : ∀ j t, deriv ((S.rescale Φ (fun z => z) hΦ isIncrDiffeo_id h0 rfl).circle j) t =
      (deriv Φ (S.circle j t).1 * (deriv (S.circle j) t).1, (deriv (S.circle j) t).2.1,
        (deriv (S.circle j) t).2.2) := fun j t =>
    hd t ((S.circle_contDiff j).differentiable (by simp)).differentiableAt
  have key : ∀ (k d : ℝ) (v : ℝ × ℝ × ℝ), k • ((d * v.1, v.2.1, v.2.2) : ℝ × ℝ × ℝ) =
      (d * (k • v).1, (k • v).2.1, (k • v).2.2) := by
    intro k d v
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, smul_eq_mul]
    ring
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · refine ⟨_, S.mem_orientedCarrier_arc i ht hk, ?_⟩
      rw [ha, key]
      rfl
    · refine ⟨_, S.mem_orientedCarrier_circle j t hk, ?_⟩
      rw [hc, key]
      rfl
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, k, hk, rfl⟩ := hp
      refine Or.inl ⟨i, t, ht, k, hk, ?_⟩
      rw [ha, key]
      rfl
    · obtain ⟨j, t, k, hk, rfl⟩ := hp
      refine Or.inr ⟨j, t, k, hk, ?_⟩
      rw [hc, key]
      rfl

/-- A tangle `P` whose oriented image is that of the tangle `T` moved sideways by `u`, in a box
of the same height, is isotopic to `T`, if some increasing diffeomorphism `f` of the line that
fixes `0` carries the width of `P` to that of `T` and moves the points back by `u` near the
places of the points of `P`: the rescaling of the widths by `f` carries `P` to a tangle with the
oriented image of `T`. -/
theorem isotopic_of_image_add {P T : TangleB a c} {u : ℝ} {f : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hf0 : f 0 = 0) (hfw : f P.width = T.width) (hh : P.height = T.height)
    (hP : P.orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (u, 0, 0), q.2)) '' T.orientedCarrier)
    (hfu : ∀ p ∈ T.carrier, ∀ᶠ x in 𝓝 (p.1 + u), f x = x - u) : P.IsotopicB T := by
  have hval : ∀ p ∈ T.orientedCarrier, f (p.1.1 + u) = p.1.1 ∧ deriv f (p.1.1 + u) = 1 := by
    intro p hp
    have hc : p.1 ∈ T.carrier := by
      rw [← T.image_fst_orientedCarrier]
      exact ⟨p, hp, rfl⟩
    have hev : f =ᶠ[𝓝 (p.1.1 + u)] fun x => x - u := hfu p.1 hc
    refine ⟨by rw [hev.self_of_nhds]; ring, ?_⟩
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id _).sub_const u).deriv
  suffices r : (P.rescale f (fun z => z) hf isIncrDiffeo_id hf0 rfl).IsReparam T from
    IsotopicB.of_rescaling ⟨f, fun z => z, isRescalingVia_rescale P hf isIncrDiffeo_id hf0 rfl⟩
      r.fixedEndIsotopic
  refine isReparam_iff_orientedCarrier_eq.2 ⟨hfw, hh, ?_⟩
  ext q
  rw [mem_orientedCarrier_rescale_width]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hP] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := hval p₀ hp₀
    show ((f (p₀.1.1 + u), p₀.1.2.1 + 0, p₀.1.2.2 + 0),
      (deriv f (p₀.1.1 + u) * p₀.2.1, p₀.2.2.1, p₀.2.2.2)) ∈ T.orientedCarrier
    rw [h1, h2, add_zero, add_zero, one_mul]
    exact hp₀
  · intro hq
    obtain ⟨h1, h2⟩ := hval q hq
    refine ⟨(q.1 + (u, 0, 0), q.2), by rw [hP]; exact ⟨q, hq, rfl⟩, ?_⟩
    show q = ((f (q.1.1 + u), q.1.2.1 + 0, q.1.2.2 + 0),
      (deriv f (q.1.1 + u) * q.2.1, q.2.2.1, q.2.2.2))
    rw [h1, h2, add_zero, add_zero, one_mul]

/-! ### The empty tangle -/

/-- The box of the empty tangle has width `1`. -/
theorem strands_nil_width : (strands []).width = 1 := by
  show max 1 ((0 : ℕ) : ℝ) = 1
  norm_num

/-- The oriented image of the empty tangle is empty. -/
theorem orientedCarrier_strands_nil : (strands []).orientedCarrier = ∅ := by
  have : IsEmpty (Fin ([] : List Bool).length) := inferInstanceAs (IsEmpty (Fin 0))
  rw [orientedCarrier_eq_iUnion, iUnion_of_empty, iUnion_of_empty, union_empty]

/-- The empty tangle is a left unit of the tensor product: a tensor product of the empty tangle
`strands []` and a tangle `T`, in this order, is isotopic to `T`. -/
theorem IsTensor.isotopic_of_strands_nil_left {T P : TangleB a c}
    (h : (strands []).IsTensor T P) : P.IsotopicB T := by
  obtain ⟨δ, hδ, hδw, hm⟩ := T.exists_margin
  obtain ⟨f, hf, hfa, hfb⟩ := IsIncrDiffeo.exists_glue isIncrDiffeo_id
    (isIncrDiffeo_add_const (-1)) (a := 0) (b := 1 + δ / 2) (by linarith)
    (show (0 : ℝ) < 1 + δ / 2 + -1 by linarith)
  have hPw : P.width = 1 + T.width := by rw [h.width_eq, strands_nil_width]
  refine isotopic_of_image_add (u := 1) hf (hfa 0 le_rfl) ?_ h.height_right ?_ ?_
  · rw [hPw, hfb _ (by linarith)]
    ring
  · rw [h.orientedCarrier_eq_union, orientedCarrier_strands_nil, empty_union, strands_nil_width]
  · intro p hp
    filter_upwards [Ioi_mem_nhds (show 1 + δ / 2 < p.1 + 1 by linarith [(hm p hp).1])] with x hx
    rw [hfb x (le_of_lt hx)]
    ring

/-- The empty tangle is a right unit of the tensor product: a tensor product of a tangle `T`
and the empty tangle `strands []`, in this order, is isotopic to `T`. -/
theorem IsTensor.isotopic_of_strands_nil_right {T P : TangleB a c}
    (h : T.IsTensor (strands []) P) : P.IsotopicB T := by
  obtain ⟨δ, hδ, hδw, hm⟩ := T.exists_margin
  obtain ⟨f, hf, hfa, hfb⟩ := IsIncrDiffeo.exists_glue isIncrDiffeo_id
    (isIncrDiffeo_add_const (-1)) (a := T.width - δ / 2) (b := T.width + 1 - δ / 4)
    (by linarith) (show T.width - δ / 2 < T.width + 1 - δ / 4 + -1 by linarith)
  have hPw : P.width = T.width + 1 := by rw [h.width_eq, strands_nil_width]
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((0 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) =
      id := by
    funext q
    show (q.1 + (0 : ℝ × ℝ × ℝ), q.2) = q
    rw [add_zero]
  refine isotopic_of_image_add (u := 0) hf (hfa 0 (by linarith)) ?_ h.height_left ?_ ?_
  · rw [hPw, hfb _ (by linarith)]
    ring
  · rw [h.orientedCarrier_eq_union, orientedCarrier_strands_nil, image_empty, union_empty, e,
      image_id]
  · intro p hp
    filter_upwards [Iio_mem_nhds (show p.1 + 0 < T.width - δ / 2 by
      linarith [(hm p hp).2])] with x hx
    rw [hfa x (le_of_lt hx)]
    ring

/-- The empty tangle can be placed to the left of every tangle of height `1`. -/
theorem exists_isTensor_strands_nil_left (T : TangleB a c) (hT : T.height = 1) :
    ∃ P : TangleB a c, (strands []).IsTensor T P := by
  have key : ∀ (a' c' : ℕ) (Q : TangleB a' c'), a' = a → c' = c →
      (strands []).IsTensor T Q → ∃ P : TangleB a c, (strands []).IsTensor T P := by
    rintro a' c' Q rfl rfl hQ
    exact ⟨Q, hQ⟩
  obtain ⟨P', h⟩ := exists_isTensor (strands []) T hT.symm
  exact key _ _ P' (Nat.zero_add a) (Nat.zero_add c) h

/-- The empty tangle can be placed to the right of every tangle of height `1`. -/
theorem exists_isTensor_strands_nil_right (T : TangleB a c) (hT : T.height = 1) :
    ∃ P : TangleB a c, T.IsTensor (strands []) P :=
  exists_isTensor T (strands []) hT

end TangleB
