/-
Compressing the image of a lifted edge into the collar of the edge and straightening it.
-/
import Canon.Lemmas.Covering.EquivariantPush
import Canon.Lemmas.Surface.IdealRealization.Incidence
import Canon.Lemmas.Surface.IdealRealization.StripStraighten

/-!
# Straightening the image of a lifted edge inside its square

Let `X = Surface.IdealRealization side'` be glued from copies `(g, f)` of ideal triangles, one
copy of every triangle for every element of a group `G` which acts on `X` by translation of the
copies, and let `p : X → S` be the quotient covering map of this action.  Let the side `k` of
the copy `a` be glued to the side `l` of another copy `b`, and let `Φ` be a homeomorphism of `X`
which commutes with `G`, is the identity near the cusps (where the sum of the squares of the
barycentric coordinates is more than some `r < 1`), and maps the common side `ẽ` of `a` and `b`
into their open square.

The main theorem, `Surface.IdealRealization.exists_homeomorph_straighten_edge`, gives a
homeomorphism `Ψ` of `X` which commutes with `G`, covers a homeomorphism of `S` isotopic to the
identity, is the identity near the cusps and off the translates of the open square, and carries
`Φ(ẽ)` back onto `ẽ`.  It is obtained in three steps:

* `Φ(ẽ)` is pushed, inside the interior of `a`, into a collar of `ẽ`
  (`Surface.IdealRealization.exists_homeomorph_compress`, an application of
  `IsQuotientCoveringMap.exists_homeomorph_push_out` in the chart
  `Surface.IdealRealization.collarChart` of the interior of `a`);
* the same is done in the interior of `b`, by exchanging the roles of `a` and `b`
  (`Surface.IdealRealization.stripChart_swap`);
* the resulting line, which lies in the collar, is straightened
  (`Surface.IdealRealization.exists_homeomorph_straighten`).

The collar is chosen so thin that the other translates of `Φ(ẽ)` do not enter it
(`Surface.IdealRealization.exists_pos_forall_lt_abs_im`); this rests on the compactness of the
truncated collar (`Surface.IdealRealization.exists_isCompact_collar`).

This file contains lemmas only; its definitions are auxiliary charts for them.
-/

open Set Topology

namespace Surface

namespace IdealRealization

/-! ### The open square and its two halves -/

section Square

variable {F E : Type*} {side : F → Fin 3 → E} {a : F} {k : Fin 3} {b : F} {l : Fin 3}

/-- The open square of two faces consists of the points of the two faces with positive
coordinates at the two ends of the common side. -/
theorem mem_image_inner_iff (hne : a ≠ b) (hab : side a k = side b l)
    {x : IdealRealization side} :
    x ∈ squareChart side a k b l '' SquareChart.inner ↔
      (∃ u : idealTriangle, 0 < (u : Fin 3 → ℝ) k ∧ 0 < (u : Fin 3 → ℝ) (k + 1) ∧
        mk side a u = x) ∨
      ∃ u : idealTriangle, 0 < (u : Fin 3 → ℝ) l ∧ 0 < (u : Fin 3 → ℝ) (l + 1) ∧
        mk side b u = x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases SquareChart.exists_eq_upper_or_lower (k₁ := k) (k₂ := l) z with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨h0, h1⟩ := SquareChart.upper_mem_inner.1 hz
      exact Or.inl ⟨u, h0, h1, (squareChart_upper u).symm⟩
    · obtain ⟨h0, h1⟩ := SquareChart.lower_mem_inner.1 hz
      exact Or.inr ⟨u, h0, h1, (squareChart_lower hne hab u).symm⟩
  · rintro (⟨u, h0, h1, rfl⟩ | ⟨u, h0, h1, rfl⟩)
    · exact mk_left_mem h0 h1
    · exact mk_right_mem hne hab h0 h1

/-- The open square of two faces does not depend on their order. -/
theorem image_squareChart_swap (hne : a ≠ b) (hab : side a k = side b l) :
    squareChart side b l a k '' SquareChart.inner =
      squareChart side a k b l '' SquareChart.inner := by
  ext x
  rw [mem_image_inner_iff hne hab, mem_image_inner_iff hne.symm hab.symm, or_comm]

/-- The strip chart of the square of two faces taken in the other order is the opposite of the
strip chart. -/
theorem stripChart_swap (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {x : IdealRealization side} (h : x ∈ squareChart side a k b l '' SquareChart.inner)
    (h' : x ∈ squareChart side b l a k '' SquareChart.inner) :
    stripChart hs hne.symm hab.symm ⟨x, h'⟩ = -stripChart hs hne hab ⟨x, h⟩ := by
  rcases (mem_image_inner_iff hne hab).1 h with ⟨u, h0, h1, rfl⟩ | ⟨u, h0, h1, rfl⟩
  · rw [stripChart_mk_left hs hne hab h0 h1, stripChart_mk_right hs hne.symm hab.symm h0 h1]
    push_cast
    ring
  · rw [stripChart_mk_right hs hne hab h0 h1, stripChart_mk_left hs hne.symm hab.symm h0 h1]
    push_cast
    ring

/-- The interior of the first face lies in the open square of the two faces. -/
theorem faceNhd_subset_image_inner :
    faceNhd side a ⊆ squareChart side a k b l '' SquareChart.inner := by
  rintro _ ⟨u, rfl, hu⟩
  exact mk_left_mem (hu k) (hu (k + 1))

/-- **The interior of the first face is the open upper half plane.**  A point of the open square
of two faces lies in the interior of the first face exactly when its strip chart has positive
imaginary part. -/
theorem im_stripChart_pos_iff (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    (x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side))) :
    0 < (stripChart hs hne hab x).im ↔ (x : IdealRealization side) ∈ faceNhd side a := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (im_stripChart_nonneg_iff hs hne hab x).1 h.le
    have hx : mk side a u ∈ squareChart side a k b l '' SquareChart.inner := hu ▸ x.2
    obtain ⟨h0, h1⟩ := (mk_left_mem_iff hs hne hab).1 hx
    have hxe : x = ⟨mk side a u, mk_left_mem h0 h1⟩ := Subtype.ext hu.symm
    rw [hxe, stripChart_mk_left hs hne hab h0 h1, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at h
    have h2 : 0 < (u : Fin 3 → ℝ) (k + 2) := by
      by_contra hcon
      have h3 : (u : Fin 3 → ℝ) (k + 2) = 0 :=
        le_antisymm (not_lt.1 hcon) (idealTriangle_nonneg u.2 _)
      rw [h3, zero_div] at h
      exact lt_irrefl _ h
    refine ⟨u, hu, fun i => ?_⟩
    have key : i = k ∨ i = k + 1 ∨ i = k + 2 := by
      fin_cases i <;> fin_cases k <;> simp
    rcases key with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨u, hu, hpos⟩
    have hxe : x = ⟨mk side a u, mk_left_mem (hpos k) (hpos (k + 1))⟩ := Subtype.ext hu.symm
    rw [hxe, stripChart_mk_left hs hne hab (hpos k) (hpos (k + 1)), Complex.add_im,
      Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact div_pos (hpos _) (mul_pos (hpos _) (hpos _))

/-- A side of a face does not meet the interior of a face. -/
theorem disjoint_sideSet_faceNhd (hs : SideLeTwo side) (c : F) (m : Fin 3) (f : F) :
    Disjoint (sideSet side c m) (faceNhd side f) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hx
  have h := ((mk_mem_faceNhd_iff hs).1 hx).2 (m + 2)
  rw [show (u : Fin 3 → ℝ) (m + 2) = 0 from hu] at h
  exact lt_irrefl _ h

/-- **The open square of two faces meets no other side.**  A point of the open square of two
faces that lies on a side of a face lies on their common side. -/
theorem mem_sideSet_of_mem_image_inner (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {x : IdealRealization side}
    (hx : x ∈ squareChart side a k b l '' SquareChart.inner) {c : F} {m : Fin 3}
    (hxc : x ∈ sideSet side c m) : x ∈ sideSet side a k := by
  by_contra hcon
  rw [← im_stripChart_eq_zero_iff_mem_sideSet hs hne hab ⟨x, hx⟩] at hcon
  rcases lt_or_gt_of_ne hcon with h | h
  · -- the point is in the interior of the second face
    have h' : x ∈ squareChart side b l a k '' SquareChart.inner :=
      (image_squareChart_swap hne hab).symm ▸ hx
    have h2 : 0 < (stripChart hs hne.symm hab.symm ⟨x, h'⟩).im := by
      rw [stripChart_swap hs hne hab hx h', Complex.neg_im]
      linarith
    exact Set.disjoint_left.1 (disjoint_sideSet_faceNhd hs c m b) hxc
      ((im_stripChart_pos_iff hs hne.symm hab.symm ⟨x, h'⟩).1 h2)
  · exact Set.disjoint_left.1 (disjoint_sideSet_faceNhd hs c m a) hxc
      ((im_stripChart_pos_iff hs hne hab ⟨x, hx⟩).1 h)

end Square

/-! ### Compact parts of the collar -/

section Compact

variable {F E : Type*} {side : F → Fin 3 → E} {a : F} {k : Fin 3} {b : F} {l : Fin 3}

/-- **The truncated collar is compact.**  For `r < 1`, the points of the open square of two
faces whose strip chart has imaginary part at most `1` in absolute value and at which the sum
of the squares of the barycentric coordinates is at most `r` lie in a compact subset of the
open square. -/
theorem exists_isCompact_collar (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {r : ℝ} (hr : r < 1) :
    ∃ M : Set (IdealRealization side), IsCompact M ∧
      M ⊆ squareChart side a k b l '' SquareChart.inner ∧
      ∀ x : (squareChart side a k b l '' SquareChart.inner : Set (IdealRealization side)),
        |(stripChart hs hne hab x).im| ≤ 1 → sumSq side (x : IdealRealization side) ≤ r →
        (x : IdealRealization side) ∈ M := by
  have hc : ∀ i : Fin 3, Continuous fun u : idealTriangle => (u : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  -- the compact part of the collar of the side `m` in one triangle
  have hcomp : ∀ m : Fin 3, IsCompact {u : idealTriangle | (u : Fin 3 → ℝ) 0 ^ 2 +
      (u : Fin 3 → ℝ) 1 ^ 2 + (u : Fin 3 → ℝ) 2 ^ 2 ≤ r ∧
      (u : Fin 3 → ℝ) (m + 2) ≤ (u : Fin 3 → ℝ) m * (u : Fin 3 → ℝ) (m + 1)} := fun m =>
    (isCompact_setOf_sum_sq_le hr).inter_right (isClosed_le (hc _) ((hc _).mul (hc _)))
  -- a point of the collar has positive coordinates at the two ends of the side
  have hpos : ∀ (m : Fin 3) (u : idealTriangle),
      (u : Fin 3 → ℝ) (m + 2) ≤ (u : Fin 3 → ℝ) m * (u : Fin 3 → ℝ) (m + 1) →
      0 < (u : Fin 3 → ℝ) m ∧ 0 < (u : Fin 3 → ℝ) (m + 1) := by
    intro m u hu
    have hsum := idealTriangle_sum u.2 m
    have a0 := idealTriangle_nonneg u.2 m
    have a1 := idealTriangle_nonneg u.2 (m + 1)
    have a2 := idealTriangle_nonneg u.2 (m + 2)
    have b0 := idealTriangle_lt_one u.2 m
    have b1 := idealTriangle_lt_one u.2 (m + 1)
    constructor
    · by_contra hcon
      have h0 : (u : Fin 3 → ℝ) m = 0 := le_antisymm (not_lt.1 hcon) a0
      rw [h0, zero_mul] at hu
      linarith
    · by_contra hcon
      have h0 : (u : Fin 3 → ℝ) (m + 1) = 0 := le_antisymm (not_lt.1 hcon) a1
      rw [h0, mul_zero] at hu
      linarith
  refine ⟨mk side a '' {u : idealTriangle | (u : Fin 3 → ℝ) 0 ^ 2 +
      (u : Fin 3 → ℝ) 1 ^ 2 + (u : Fin 3 → ℝ) 2 ^ 2 ≤ r ∧
      (u : Fin 3 → ℝ) (k + 2) ≤ (u : Fin 3 → ℝ) k * (u : Fin 3 → ℝ) (k + 1)} ∪
    mk side b '' {u : idealTriangle | (u : Fin 3 → ℝ) 0 ^ 2 +
      (u : Fin 3 → ℝ) 1 ^ 2 + (u : Fin 3 → ℝ) 2 ^ 2 ≤ r ∧
      (u : Fin 3 → ℝ) (l + 2) ≤ (u : Fin 3 → ℝ) l * (u : Fin 3 → ℝ) (l + 1)},
    ((hcomp k).image (continuous_mk side a)).union ((hcomp l).image (continuous_mk side b)),
    ?_, ?_⟩
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨h0, h1⟩ := hpos k u hu.2
      exact mk_left_mem h0 h1
    · obtain ⟨h0, h1⟩ := hpos l u hu.2
      exact mk_right_mem hne hab h0 h1
  · intro x hx hxr
    rcases (mem_image_inner_iff hne hab).1 x.2 with ⟨u, h0, h1, hu⟩ | ⟨u, h0, h1, hu⟩
    · have hxe : x = ⟨mk side a u, mk_left_mem h0 h1⟩ := Subtype.ext hu.symm
      rw [hxe, stripChart_mk_left hs hne hab h0 h1, Complex.add_im, Complex.ofReal_im,
        Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at hx
      rw [← hu] at hxr ⊢
      refine Or.inl ⟨u, ⟨hxr, ?_⟩, rfl⟩
      have h2 := (abs_le.1 hx).2
      rwa [div_le_one (mul_pos h0 h1)] at h2
    · have hxe : x = ⟨mk side b u, mk_right_mem hne hab h0 h1⟩ := Subtype.ext hu.symm
      rw [hxe, stripChart_mk_right hs hne hab h0 h1, Complex.add_im, Complex.ofReal_im,
        Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, abs_neg] at hx
      rw [← hu] at hxr ⊢
      refine Or.inr ⟨u, ⟨hxr, ?_⟩, rfl⟩
      have h2 := (abs_le.1 hx).2
      rwa [div_le_one (mul_pos h0 h1)] at h2

/-- **The ends of the collar go to the cusps.**  For `r < 1` there is a bound `R₀` such that
the sum of the squares of the barycentric coordinates is more than `r` at every point of the
open square of two faces whose strip chart has imaginary part at most `1` in absolute value
and norm at least `R₀`. -/
theorem exists_forall_lt_sumSq (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {r : ℝ} (hr : r < 1) :
    ∃ R₀ : ℝ, ∀ w : ℂ, |w.im| ≤ 1 → R₀ ≤ ‖w‖ →
      r < sumSq side ((stripChart hs hne hab).symm w : IdealRealization side) := by
  obtain ⟨M, hM, hMU, hMc⟩ := exists_isCompact_collar hs hne hab hr
  have hcs : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hf : Continuous fun x : M => stripChart hs hne hab ⟨x.1, hMU x.2⟩ :=
    (stripChart hs hne hab).continuous.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  refine ⟨C + 1, fun w hw hwC => ?_⟩
  by_contra hcon
  have hmem := hMc ((stripChart hs hne hab).symm w)
    (by rwa [Homeomorph.apply_symm_apply]) (not_lt.1 hcon)
  have h : ‖stripChart hs hne hab ((stripChart hs hne hab).symm w)‖ ≤ C :=
    hC _ ⟨⟨_, hmem⟩, rfl⟩
  rw [Homeomorph.apply_symm_apply] at h
  linarith

/-- The sum of the squares of the barycentric coordinates is bounded by a number less than `1`
on a compact subset of the glued space. -/
theorem exists_lt_one_forall_sumSq_le {K : Set (IdealRealization side)} (hK : IsCompact K) :
    ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ x ∈ K, sumSq side x ≤ r₀ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, -, hmax⟩ := hK.exists_isMaxOn hne (continuous_sumSq (side := side)).continuousOn
    exact ⟨sumSq side x₀, sumSq_lt_one x₀, fun x hx => hmax hx⟩

end Compact

/-! ### Translates of sides and of interiors of faces -/

section Translate

variable {G F E : Type*} [Group G] {side' : G × F → Fin 3 → E}

/-- When different copies of one side have different labels, a side of a copy is disjoint from
its translates. -/
theorem disjoint_sideSet_mul
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hs : SideLeTwo side') {g : G} (hg : g ≠ 1) (q : G × F) (m : Fin 3) :
    Disjoint (sideSet side' (g * q.1, q.2) m) (sideSet side' q m) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
  rcases (mk_eq_mk_iff hs).1 h with ⟨h1, -⟩ | ⟨κ, l, -, hlab, hκ, hl, -, -⟩
  · exact hg (mul_eq_right.1 (congrArg Prod.fst h1).symm)
  · obtain rfl : κ = m := side_unique u'.2 hκ hu'
    obtain rfl : l = κ := side_unique u.2 hl hu
    exact hg (mul_eq_right.1 (hinj (g * q.1) q.1 q.2 l hlab.symm))

variable [MulAction G (IdealRealization side')]

/-- The sum of the squares of the barycentric coordinates is invariant under the translations
of the copies. -/
theorem sumSq_smul
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (g : G) (x : IdealRealization side') : sumSq side' (g • x) = sumSq side' x := by
  obtain ⟨q, u, rfl⟩ := exists_rep x
  rw [hmk]
  rfl

/-- A translation of the copies carries a side of a copy onto the same side of the translated
copy. -/
theorem image_smul_sideSet
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (g : G) (q : G × F) (m : Fin 3) :
    (g • ·) '' sideSet side' q m = sideSet side' (g * q.1, q.2) m := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hmk g q u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mk side' q u, ⟨u, hu, rfl⟩, hmk g q u⟩

/-- A translation of the copies that carries a point of the interior of a copy into the interior
of the same copy is trivial. -/
theorem eq_one_of_smul_mem_faceNhd
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') {g : G} {q : G × F} {x : IdealRealization side'}
    (hx : x ∈ faceNhd side' q) (hgx : g • x ∈ faceNhd side' q) : g = 1 := by
  obtain ⟨u, rfl, -⟩ := hx
  rw [hmk] at hgx
  exact mul_eq_right.1 (congrArg Prod.fst (eq_of_mk_mem_faceNhd hs hgx))

/-- A map of the glued space of the copies which fixes every point none of whose translates
lies in a given compact set fixes the points at which the sum of the squares of the barycentric
coordinates is more than some `r < 1`. -/
theorem exists_forall_lt_sumSq_imp_eq
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    {K : Set (IdealRealization side')} (hK : IsCompact K)
    {Ψ : IdealRealization side' → IdealRealization side'}
    (hΨ : ∀ x, (∀ g : G, g • x ∉ K) → Ψ x = x) :
    ∃ r : ℝ, r < 1 ∧ ∀ z, r < sumSq side' z → Ψ z = z := by
  obtain ⟨r, hr, hrK⟩ := exists_lt_one_forall_sumSq_le hK
  refine ⟨r, hr, fun z hz => hΨ z fun g hg => ?_⟩
  have h := hrK _ hg
  rw [sumSq_smul hmk] at h
  linarith

end Translate

/-! ### The chart of the interior of a face in which a collar line is the real axis -/

section CollarChart

/-- The homeomorphism of the open upper half plane onto the plane which keeps the real part and
replaces the imaginary part `y` by `log (y / ε)`: the line `y = ε` goes to the real axis. -/
noncomputable def halfPlaneLog {ε : ℝ} (hε : 0 < ε) : {w : ℂ // 0 < w.im} ≃ₜ ℂ where
  toFun w := ⟨(w : ℂ).re, Real.log ((w : ℂ).im / ε)⟩
  invFun z := ⟨⟨z.re, ε * Real.exp z.im⟩, mul_pos hε (Real.exp_pos _)⟩
  left_inv w := by
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · show ε * Real.exp (Real.log ((w : ℂ).im / ε)) = (w : ℂ).im
      rw [Real.exp_log (div_pos w.2 hε)]
      field_simp
  right_inv z := by
    apply Complex.ext
    · rfl
    · show Real.log (ε * Real.exp z.im / ε) = z.im
      rw [mul_div_cancel_left₀ _ hε.ne', Real.log_exp]
  continuous_toFun := by
    have h1 : Continuous fun w : {w : ℂ // 0 < w.im} => (w : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun w : {w : ℂ // 0 < w.im} => Real.log ((w : ℂ).im / ε) :=
      ((Complex.continuous_im.comp continuous_subtype_val).div_const ε).log fun w =>
        (div_pos w.2 hε).ne'
    exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
  continuous_invFun := by
    have h2 : Continuous fun z : ℂ => ε * Real.exp z.im :=
      continuous_const.mul (Real.continuous_exp.comp Complex.continuous_im)
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk h2)).subtype_mk _

variable {F E : Type*} {side : F → Fin 3 → E} {a : F} {k : Fin 3} {b : F} {l : Fin 3}

/-- The strip chart of the square of two faces, restricted to the interior of the first face: a
homeomorphism onto the open upper half plane. -/
noncomputable def upperChart (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l) :
    faceNhd side a ≃ₜ {w : ℂ // 0 < w.im} where
  toFun x := ⟨stripChart hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩,
    (im_stripChart_pos_iff hs hne hab _).2 x.2⟩
  invFun w := ⟨((stripChart hs hne hab).symm w.1 : IdealRealization side),
    (im_stripChart_pos_iff hs hne hab _).1 (by rw [Homeomorph.apply_symm_apply]; exact w.2)⟩
  left_inv x := by
    apply Subtype.ext
    show (((stripChart hs hne hab).symm (stripChart hs hne hab ⟨x.1, _⟩)) :
      IdealRealization side) = x.1
    rw [Homeomorph.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    show stripChart hs hne hab ((stripChart hs hne hab).symm w.1) = w.1
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := ((stripChart hs hne hab).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp
    (stripChart hs hne hab).symm.continuous).comp continuous_subtype_val).subtype_mk _

/-- The chart of the interior of the first of two faces glued along a side in which the collar
line, where the strip chart has imaginary part `ε`, is the real axis: the strip chart followed
by `Surface.IdealRealization.halfPlaneLog`. -/
noncomputable def collarChart (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {ε : ℝ} (hε : 0 < ε) : faceNhd side a ≃ₜ ℂ :=
  (upperChart hs hne hab).trans (halfPlaneLog hε)

/-- The imaginary part of the collar chart. -/
theorem collarChart_im (hs : SideLeTwo side) (hne : a ≠ b) (hab : side a k = side b l)
    {ε : ℝ} (hε : 0 < ε) (x : faceNhd side a) :
    (collarChart hs hne hab hε x).im =
      Real.log ((stripChart hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩).im / ε) :=
  rfl

/-- The collar chart has nonnegative imaginary part exactly where the strip chart has imaginary
part at least `ε`. -/
theorem collarChart_im_nonneg_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {ε : ℝ} (hε : 0 < ε) (x : faceNhd side a) :
    0 ≤ (collarChart hs hne hab hε x).im ↔
      ε ≤ (stripChart hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩).im := by
  have hpos := (im_stripChart_pos_iff hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩).2 x.2
  rw [collarChart_im, Real.log_nonneg_iff (div_pos hpos hε), le_div_iff₀ hε, one_mul]

/-- The collar chart has nonpositive imaginary part exactly where the strip chart has imaginary
part at most `ε`. -/
theorem collarChart_im_nonpos_iff (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) {ε : ℝ} (hε : 0 < ε) (x : faceNhd side a) :
    (collarChart hs hne hab hε x).im ≤ 0 ↔
      (stripChart hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩).im ≤ ε := by
  have hpos := (im_stripChart_pos_iff hs hne hab ⟨x.1, faceNhd_subset_image_inner x.2⟩).2 x.2
  rw [collarChart_im, Real.log_nonpos_iff (div_pos hpos hε).le, div_le_one hε]

end CollarChart

/-! ### The image of a lifted edge under a homeomorphism which is the identity near the cusps -/

section Param

variable {F E : Type*} {side : F → Fin 3 → E} {a : F} {k : Fin 3} {b : F} {l : Fin 3}

/-- A point of the real axis of the strip chart lies on the common side of the two faces. -/
theorem symm_stripChart_ofReal_mem (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) (s : ℝ) :
    ((stripChart hs hne hab).symm (s : ℂ) : IdealRealization side) ∈ sideSet side a k := by
  rw [← image_symm_stripChart_real hs hne hab]
  exact ⟨(s : ℂ), Complex.ofReal_im s, rfl⟩

/-- **The image of the common side, as a line.**  Let `Φ` be a homeomorphism of the glued space
which fixes the points at which the sum of the squares of the barycentric coordinates is more
than `r < 1`.  The image under `Φ` of the common side of two faces is the image of an injective
continuous map of the real line which is the inverse of the strip chart outside a bounded
interval. -/
theorem exists_param_image_sideSet (hs : SideLeTwo side) (hne : a ≠ b)
    (hab : side a k = side b l) (Φ : IdealRealization side ≃ₜ IdealRealization side) {r : ℝ}
    (hr : r < 1) (hΦr : ∀ z, r < sumSq side z → Φ z = z) :
    ∃ (j : ℝ → IdealRealization side) (R₀ : ℝ), Continuous j ∧ Function.Injective j ∧
      range j = Φ '' sideSet side a k ∧
      ∀ s : ℝ, R₀ ≤ |s| →
        j s = ((stripChart hs hne hab).symm (s : ℂ) : IdealRealization side) := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_lt_sumSq hs hne hab hr
  refine ⟨fun s => Φ ((stripChart hs hne hab).symm (s : ℂ) : IdealRealization side), R₀,
    ?_, ?_, ?_, ?_⟩
  · exact Φ.continuous.comp (continuous_subtype_val.comp
      ((stripChart hs hne hab).symm.continuous.comp Complex.continuous_ofReal))
  · intro s t h
    exact Complex.ofReal_injective
      ((stripChart hs hne hab).symm.injective (Subtype.ext (Φ.injective h)))
  · rw [← image_symm_stripChart_real hs hne hab]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨(s : ℂ), Complex.ofReal_im s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z.re, ?_⟩
      have hzr : ((z.re : ℝ) : ℂ) = z :=
        Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (Eq.symm hz))
      show Φ ((stripChart hs hne hab).symm ((z.re : ℝ) : ℂ) : IdealRealization side) =
        Φ ((stripChart hs hne hab).symm z : IdealRealization side)
      rw [hzr]
  · intro s hs'
    apply hΦr
    apply hR₀
    · rw [Complex.ofReal_im, abs_zero]
      exact zero_le_one
    · rwa [Complex.norm_real, Real.norm_eq_abs]

end Param

/-! ### Compression into the collar -/

section Compress

variable {G F E S : Type*} [Group G] {side' : G × F → Fin 3 → E}
  [MulAction G (IdealRealization side')] [TopologicalSpace S]
  {p : IdealRealization side' → S} {a b : G × F} {k l : Fin 3}

/-- The translates of the image of a lifted edge under a homeomorphism which is the identity
near the cusps form a locally finite family. -/
theorem locallyFinite_smul_image_sideSet [T2Space S] (hp : IsQuotientCoveringMap p G)
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') (hne : a ≠ b) (hab : side' a k = side' b l)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side') {r : ℝ} (hr : r < 1)
    (hΦr : ∀ z, r < sumSq side' z → Φ z = z) :
    LocallyFinite fun g : G => (g • ·) '' (Φ '' sideSet side' a k) := by
  obtain ⟨j, R₀, hj, -, hjr, hjR⟩ := exists_param_image_sideSet hs hne hab Φ hr hΦr
  have h1 : LocallyFinite fun g : G => (g • ·) '' (j '' Icc (-R₀) R₀) :=
    hp.locallyFinite_smul_of_isCompact (isCompact_Icc.image hj)
  have h2 : LocallyFinite fun g : G => (g • ·) '' sideSet side' a k := by
    have hinjg : Function.Injective fun g : G => ((g * a.1, a.2) : G × F) := fun g h e =>
      mul_right_cancel (congrArg Prod.fst e)
    refine ((locallyFinite_range_mk hs).comp_injective hinjg).subset fun g => ?_
    rw [image_smul_sideSet hmk]
    exact image_subset_range _ _
  intro x
  obtain ⟨t₁, ht₁, hf₁⟩ := h1 x
  obtain ⟨t₂, ht₂, hf₂⟩ := h2 x
  refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset ?_⟩
  rintro g ⟨y, ⟨z, hz, rfl⟩, hy⟩
  rw [← hjr] at hz
  obtain ⟨s, rfl⟩ := hz
  by_cases hsR : |s| ≤ R₀
  · left
    exact ⟨g • j s, ⟨j s, ⟨s, abs_le.1 hsR, rfl⟩, rfl⟩, hy.1⟩
  · right
    refine ⟨g • j s, ⟨j s, ?_, rfl⟩, hy.2⟩
    rw [hjR s (not_le.1 hsR).le]
    exact symm_stripChart_ofReal_mem hs hne hab s

/-- **The other translates stay away from the edge.**  Let `Φ` be a homeomorphism of the glued
space of the copies which commutes with the translations, is the identity near the cusps, and
maps the common side of two copies into their open square.  Then there is `ε` with
`0 < ε ≤ 1` such that no translate, by a nontrivial translation, of a point of the image of the
side lies in the closed collar where the strip chart has imaginary part at most `ε` in absolute
value. -/
theorem exists_pos_forall_lt_abs_im [T2Space S] (hp : IsQuotientCoveringMap p G)
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') (hne : a ≠ b) (hab : side' a k = side' b l)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΦG : ∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x) {r : ℝ} (hr : r < 1)
    (hΦr : ∀ z, r < sumSq side' z → Φ z = z)
    (hΦU : Φ '' sideSet side' a k ⊆ squareChart side' a k b l '' SquareChart.inner) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ g : G, g ≠ 1 → ∀ x ∈ Φ '' sideSet side' a k,
      ∀ h : g • x ∈ squareChart side' a k b l '' SquareChart.inner,
        ε < |(stripChart hs hne hab ⟨g • x, h⟩).im| := by
  have := hp.toContinuousConstSMul
  obtain ⟨M, hM, hMU, hMc⟩ := exists_isCompact_collar hs hne hab hr
  -- the union of the other translates is closed
  have hB : IsClosed (⋃ g : {g : G // g ≠ 1}, (g.1 • ·) '' (Φ '' sideSet side' a k)) := by
    refine LocallyFinite.isClosed_iUnion ((locallyFinite_smul_image_sideSet hp hmk hs hne hab
      Φ hr hΦr).comp_injective Subtype.val_injective) fun g => ?_
    exact (Homeomorph.smul g.1).isClosed_image.2 (Φ.isClosed_image.2 (isClosed_sideSet hs a k))
  -- a point of another translate in the square is off the common side
  have hoff : ∀ g : G, g ≠ 1 → ∀ x ∈ Φ '' sideSet side' a k,
      g • x ∈ squareChart side' a k b l '' SquareChart.inner → g • x ∉ sideSet side' a k := by
    rintro g hg _ ⟨z, hz, rfl⟩ - hcon
    have h1 : Φ z ∈ sideSet side' (g⁻¹ * a.1, a.2) k := by
      rw [← image_smul_sideSet hmk]
      exact ⟨g • Φ z, hcon, inv_smul_smul g (Φ z)⟩
    have h2 : Φ z ∈ sideSet side' a k :=
      mem_sideSet_of_mem_image_inner hs hne hab (hΦU ⟨z, hz, rfl⟩) h1
    exact Set.disjoint_left.1 (disjoint_sideSet_mul hinj hs (inv_ne_one.2 hg) a k) h1 h2
  -- and the sum of squares is at most `r` there
  have hsq : ∀ g : G, g ≠ 1 → ∀ x ∈ Φ '' sideSet side' a k,
      g • x ∈ squareChart side' a k b l '' SquareChart.inner → sumSq side' (g • x) ≤ r := by
    rintro g hg _ ⟨z, hz, rfl⟩ hU
    by_contra hcon
    have h1 : Φ (g • Φ z) = g • Φ z := hΦr _ (not_le.1 hcon)
    have h2 : Φ (g • z) = g • z := by
      apply Φ.injective
      rw [hΦG g z]
      exact h1
    have h3 : g • z ∈ sideSet side' (g * a.1, a.2) k := by
      rw [← image_smul_sideSet hmk]
      exact ⟨z, hz, rfl⟩
    have h4 : g • z ∈ squareChart side' a k b l '' SquareChart.inner := by
      rw [← h2, hΦG]
      exact hU
    exact Set.disjoint_left.1 (disjoint_sideSet_mul hinj hs hg a k) h3
      (mem_sideSet_of_mem_image_inner hs hne hab h4 h3)
  -- the compact part of the other translates in the collar
  have hPc : IsCompact (M ∩ ⋃ g : {g : G // g ≠ 1}, (g.1 • ·) '' (Φ '' sideSet side' a k)) :=
    hM.inter_right hB
  have hmemP : ∀ g : G, g ≠ 1 → ∀ x ∈ Φ '' sideSet side' a k,
      ∀ h : g • x ∈ squareChart side' a k b l '' SquareChart.inner,
      |(stripChart hs hne hab ⟨g • x, h⟩).im| ≤ 1 →
      g • x ∈ M ∩ ⋃ g : {g : G // g ≠ 1}, (g.1 • ·) '' (Φ '' sideSet side' a k) :=
    fun g hg x hx h hle =>
      ⟨hMc ⟨g • x, h⟩ hle (hsq g hg x hx h), mem_iUnion.2 ⟨⟨g, hg⟩, x, hx, rfl⟩⟩
  rcases (M ∩ ⋃ g : {g : G // g ≠ 1}, (g.1 • ·) '' (Φ '' sideSet side' a k)).eq_empty_or_nonempty
    with hPe | hPne
  · refine ⟨1, one_pos, le_rfl, fun g hg x hx h => ?_⟩
    by_contra hcon
    have hmem := hmemP g hg x hx h (not_lt.1 hcon)
    rw [hPe] at hmem
    exact hmem
  · have hcs : CompactSpace (M ∩ ⋃ g : {g : G // g ≠ 1},
        (g.1 • ·) '' (Φ '' sideSet side' a k) : Set (IdealRealization side')) :=
      isCompact_iff_compactSpace.1 hPc
    have hPn : Nonempty (M ∩ ⋃ g : {g : G // g ≠ 1},
        (g.1 • ·) '' (Φ '' sideSet side' a k) : Set (IdealRealization side')) :=
      hPne.to_subtype
    have hf : Continuous fun y : (M ∩ ⋃ g : {g : G // g ≠ 1},
        (g.1 • ·) '' (Φ '' sideSet side' a k) : Set (IdealRealization side')) =>
        |(stripChart hs hne hab ⟨y.1, hMU y.2.1⟩).im| :=
      continuous_abs.comp (Complex.continuous_im.comp
        ((stripChart hs hne hab).continuous.comp (continuous_subtype_val.subtype_mk _)))
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    rw [isMinOn_iff] at hy₀
    have hpos : 0 < |(stripChart hs hne hab ⟨y₀.1, hMU y₀.2.1⟩).im| := by
      rw [abs_pos]
      intro h0
      obtain ⟨g, x, hx, hgx⟩ := mem_iUnion.1 y₀.2.2
      have hgx' : g.1 • x = y₀.1 := hgx
      have hU : g.1 • x ∈ squareChart side' a k b l '' SquareChart.inner :=
        hgx'.symm ▸ hMU y₀.2.1
      refine hoff g.1 g.2 x hx hU ?_
      rw [← im_stripChart_eq_zero_iff_mem_sideSet hs hne hab ⟨g.1 • x, hU⟩]
      have hxe : (⟨g.1 • x, hU⟩ : (squareChart side' a k b l '' SquareChart.inner :
          Set (IdealRealization side'))) = ⟨y₀.1, hMU y₀.2.1⟩ := Subtype.ext hgx'
      rw [hxe]
      exact h0
    refine ⟨min 1 (|(stripChart hs hne hab ⟨y₀.1, hMU y₀.2.1⟩).im| / 2),
      lt_min one_pos (half_pos hpos), min_le_left _ _, fun g hg x hx h => ?_⟩
    by_contra hcon
    have hle := not_lt.1 hcon
    have hmem := hmemP g hg x hx h (hle.trans (min_le_left _ _))
    have h1 : |(stripChart hs hne hab ⟨y₀.1, hMU y₀.2.1⟩).im| ≤
        |(stripChart hs hne hab ⟨g • x, h⟩).im| :=
      hy₀ ⟨g • x, hmem⟩ (mem_univ _)
    have h2 := hle.trans (min_le_right _ _)
    linarith

/-- **Compression into the collar, on one side.**  Let `Φ` be a homeomorphism of the glued space
of the copies which commutes with the translations, is the identity near the cusps, and maps
the common side of the copies `a` and `b` into their open square.  Then there are a
homeomorphism `Ψ` commuting with the translations, covering a homeomorphism of the base
isotopic to the identity, the identity near the cusps and off the translates of the interior of
`a`, and a number `ε` with `0 < ε ≤ 1`, such that `Ψ` maps every point of the image of the side
to a point of the open square where the strip chart has imaginary part less than `ε`; the points
of the image which are not in the interior of `a` are fixed, the others stay in the interior of
`a`. -/
theorem exists_homeomorph_compress [T2Space (IdealRealization side')] [T2Space S]
    (hp : IsQuotientCoveringMap p G)
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') (hne : a ≠ b) (hab : side' a k = side' b l)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΦG : ∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x) {r : ℝ} (hr : r < 1)
    (hΦr : ∀ z, r < sumSq side' z → Φ z = z)
    (hΦU : Φ '' sideSet side' a k ⊆ squareChart side' a k b l '' SquareChart.inner) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S) (ε : ℝ),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∃ r' : ℝ, r' < 1 ∧ ∀ z, r' < sumSq side' z → Ψ z = z) ∧
      (∀ x, (∀ g : G, g • x ∉ faceNhd side' a) → Ψ x = x) ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ x ∈ Φ '' sideSet side' a k,
        ∀ hx : x ∈ squareChart side' a k b l '' SquareChart.inner,
        ∃ hΨx : Ψ x ∈ squareChart side' a k b l '' SquareChart.inner,
          (stripChart hs hne hab ⟨Ψ x, hΨx⟩).im < ε ∧
          ((stripChart hs hne hab ⟨x, hx⟩).im ≤ 0 → Ψ x = x) ∧
          (0 < (stripChart hs hne hab ⟨x, hx⟩).im →
            0 < (stripChart hs hne hab ⟨Ψ x, hΨx⟩).im) := by
  obtain ⟨ε, hε0, hε1, hεG⟩ := exists_pos_forall_lt_abs_im hp hinj hmk hs hne hab Φ hΦG hr
    hΦr hΦU
  obtain ⟨j, R₀, hj, -, hjr, hjR⟩ := exists_param_image_sideSet hs hne hab Φ hr hΦr
  have hjα : ∀ s, j s ∈ Φ '' sideSet side' a k := fun s => hjr ▸ mem_range_self s
  have hjU : ∀ s, j s ∈ squareChart side' a k b l '' SquareChart.inner := fun s => hΦU (hjα s)
  -- the hypotheses of the push
  have hΔ : ∀ u : faceNhd side' a, 0 ≤ (collarChart hs hne hab hε0 u).im ↔
      (u : IdealRealization side') ∈ {x | ∃ h : x ∈ squareChart side' a k b l ''
        SquareChart.inner, ε ≤ (stripChart hs hne hab ⟨x, h⟩).im} := fun u =>
    ⟨fun h => ⟨faceNhd_subset_image_inner u.2, (collarChart_im_nonneg_iff hs hne hab hε0 u).1 h⟩,
      fun h => (collarChart_im_nonneg_iff hs hne hab hε0 u).2 h.2⟩
  have hΔ₂ : ∀ u : faceNhd side' a, (collarChart hs hne hab hε0 u).im ≤ 0 ↔
      (u : IdealRealization side') ∈ {x | ∃ h : x ∈ squareChart side' a k b l ''
        SquareChart.inner, (stripChart hs hne hab ⟨x, h⟩).im ≤ ε} := fun u =>
    ⟨fun h => ⟨faceNhd_subset_image_inner u.2, (collarChart_im_nonpos_iff hs hne hab hε0 u).1 h⟩,
      fun h => (collarChart_im_nonpos_iff hs hne hab hε0 u).2 h.2⟩
  have hαG : ∀ g : G, g ≠ 1 →
      Disjoint ((g • ·) '' (Φ '' sideSet side' a k)) (Φ '' sideSet side' a k) := by
    intro g hg
    have himg : (g • ·) '' (Φ '' sideSet side' a k) = Φ '' ((g • ·) '' sideSet side' a k) := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨g • z, ⟨z, hz, rfl⟩, hΦG g z⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨Φ z, ⟨z, hz, rfl⟩, (hΦG g z).symm⟩
    rw [himg, image_smul_sideSet hmk, Set.disjoint_image_iff Φ.injective]
    exact disjoint_sideSet_mul hinj hs hg a k
  have hαU : ∀ g : G, ¬ (g • ·) '' (Φ '' sideSet side' a k) ⊆ faceNhd side' a := by
    intro g hsub
    have h2 : j |R₀| ∈ sideSet side' a k := by
      rw [hjR _ (by rw [abs_abs]; exact le_abs_self R₀)]
      exact symm_stripChart_ofReal_mem hs hne hab _
    have h3 : g • j |R₀| ∈ sideSet side' (g * a.1, a.2) k := by
      rw [← image_smul_sideSet hmk]
      exact ⟨_, h2, rfl⟩
    exact Set.disjoint_left.1 (disjoint_sideSet_faceNhd hs _ _ _) h3 (hsub ⟨_, hjα _, rfl⟩)
  have hK : IsCompact (Φ '' sideSet side' a k ∩ {x | ∃ h : x ∈ squareChart side' a k b l ''
      SquareChart.inner, ε ≤ (stripChart hs hne hab ⟨x, h⟩).im}) := by
    have hγ : Continuous fun s : ℝ => (stripChart hs hne hab ⟨j s, hjU s⟩).im :=
      Complex.continuous_im.comp ((stripChart hs hne hab).continuous.comp (hj.subtype_mk _))
    have hcomp : IsCompact (j '' (Icc (-|R₀|) |R₀| ∩
        {s | ε ≤ (stripChart hs hne hab ⟨j s, hjU s⟩).im})) :=
      (isCompact_Icc.inter_right (isClosed_le continuous_const hγ)).image hj
    have heq : Φ '' sideSet side' a k ∩ {x | ∃ h : x ∈ squareChart side' a k b l ''
        SquareChart.inner, ε ≤ (stripChart hs hne hab ⟨x, h⟩).im} =
        j '' (Icc (-|R₀|) |R₀| ∩ {s | ε ≤ (stripChart hs hne hab ⟨j s, hjU s⟩).im}) := by
      ext x
      constructor
      · rintro ⟨hxα, hxU, hxε⟩
        rw [← hjr] at hxα
        obtain ⟨s, rfl⟩ := hxα
        refine ⟨s, ⟨?_, hxε⟩, rfl⟩
        rw [mem_Icc, ← abs_le]
        by_contra hcon
        have hs' : R₀ ≤ |s| := (le_abs_self R₀).trans (not_le.1 hcon).le
        have h0 : (stripChart hs hne hab ⟨j s, hxU⟩).im = 0 := by
          have hxe : (⟨j s, hxU⟩ : (squareChart side' a k b l '' SquareChart.inner :
              Set (IdealRealization side'))) = (stripChart hs hne hab).symm (s : ℂ) :=
            Subtype.ext (hjR s hs')
          rw [hxe, Homeomorph.apply_symm_apply, Complex.ofReal_im]
        rw [h0] at hxε
        exact absurd hxε (not_le.2 hε0)
      · rintro ⟨s, ⟨-, hsε⟩, rfl⟩
        exact ⟨hjα s, hjU s, hsε⟩
    rw [heq]
    exact hcomp
  obtain ⟨Ψ, ψ, C₀, hΨG, hψ, hiso, hC₀, hC₀U, hΨid, hΨΔ, hΨα⟩ :=
    hp.exists_homeomorph_push_out (isOpen_faceNhd hs a) (collarChart hs hne hab hε0) hΔ hΔ₂
      (fun g hg x hx _ hgx => absurd (eq_one_of_smul_mem_faceNhd hmk hs hx hgx) hg)
      (fun g hg x hx _ hgx => absurd (eq_one_of_smul_mem_faceNhd hmk hs hx hgx) hg)
      (fun g hg x hx hgx => absurd (eq_one_of_smul_mem_faceNhd hmk hs hx
        ((im_stripChart_pos_iff hs hne hab ⟨g • x, hgx.1⟩).1 (hε0.trans_le hgx.2))) hg)
      (hjr ▸ isPreconnected_range hj) (Φ.isClosed_image.2 (isClosed_sideSet hs a k)) hαG
      (locallyFinite_smul_image_sideSet hp hmk hs hne hab Φ hr hΦr)
      (fun g hg => absurd hg (hαU g)) hK
      (fun x hx => (im_stripChart_pos_iff hs hne hab ⟨x, hx.2.1⟩).1 (hε0.trans_le hx.2.2))
  refine ⟨Ψ, ψ, ε, hΨG, hψ, hiso, exists_forall_lt_sumSq_imp_eq hmk hC₀ hΨid,
    fun x hx => hΨid x fun g hg => hx g (hC₀U hg), hε0, hε1, fun x hxα hxU => ?_⟩
  -- a point of the image is fixed, or it stays in the interior of the face
  have hcase : Ψ x = x ∨ (x ∈ faceNhd side' a ∧ Ψ x ∈ faceNhd side' a) := by
    rcases hΨα x hxα with h | ⟨g, hgx, hgΨ, halt⟩
    · exact Or.inl h
    · right
      have hg1 : g = 1 := by
        by_contra hg
        rcases halt with ⟨h1, -⟩ | ⟨x', hx', -, ⟨hU', hε'⟩, ⟨hU'', hε''⟩⟩ | ⟨hnΔ, -⟩
        · exact hg h1
        · have h2 := hεG g hg x' hx' hU'
          have him : (stripChart hs hne hab ⟨g • x', hU'⟩).im = ε := le_antisymm hε'' hε'
          rw [him, abs_of_pos hε0] at h2
          exact lt_irrefl _ h2
        · have hU' : g • x ∈ squareChart side' a k b l '' SquareChart.inner :=
            faceNhd_subset_image_inner hgx
          have h1 := (im_stripChart_pos_iff hs hne hab ⟨g • x, hU'⟩).2 hgx
          have h2 := hεG g hg x hxα hU'
          rw [abs_of_pos h1] at h2
          exact hnΔ ⟨hU', h2.le⟩
      subst hg1
      rw [one_smul] at hgx hgΨ
      exact ⟨hgx, hgΨ⟩
  have hΨU : Ψ x ∈ squareChart side' a k b l '' SquareChart.inner := by
    rcases hcase with h | ⟨-, h⟩
    · rw [h]
      exact hxU
    · exact faceNhd_subset_image_inner h
  refine ⟨hΨU, ?_, ?_, ?_⟩
  · by_contra hcon
    exact hΨΔ x hxα ⟨hΨU, not_lt.1 hcon⟩
  · intro hle
    rcases hcase with h | ⟨h, -⟩
    · exact h
    · exact absurd ((im_stripChart_pos_iff hs hne hab ⟨x, hxU⟩).2 h) (not_lt.2 hle)
  · intro hpos
    rcases hcase with h | ⟨-, h⟩
    · have hxe : (⟨Ψ x, hΨU⟩ : (squareChart side' a k b l '' SquareChart.inner :
          Set (IdealRealization side'))) = ⟨x, hxU⟩ := Subtype.ext h
      rw [hxe]
      exact hpos
    · exact (im_stripChart_pos_iff hs hne hab ⟨Ψ x, hΨU⟩).2 h

/-- **Straightening the image of a lifted edge inside its square.**  Let `p` be the quotient
covering map of the action of `G` by translation of the copies on a glued space of copies
`(g, f)` of ideal triangles in which different copies of one side have different labels, and let
the side `k` of the copy `a` be glued to the side `l` of another copy `b`.  Let `Φ` be a
homeomorphism of the glued space which commutes with the translations, fixes the points at which
the sum of the squares of the barycentric coordinates is more than `r < 1`, and maps the common
side of `a` and `b` into their open square.  Then there is a homeomorphism `Ψ` of the glued
space, commuting with the translations, covering a homeomorphism of the base isotopic to the
identity, the identity near the cusps and off the translates of the open square, which carries
the image of the common side under `Φ` back onto the common side. -/
theorem exists_homeomorph_straighten_edge [T2Space (IdealRealization side')] [T2Space S]
    (hp : IsQuotientCoveringMap p G)
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (q : G × F) (x : idealTriangle),
      g • mk side' q x = mk side' (g * q.1, q.2) x)
    (hs : SideLeTwo side') (hne : a ≠ b) (hab : side' a k = side' b l)
    (Φ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΦG : ∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x) {r : ℝ} (hr : r < 1)
    (hΦr : ∀ z, r < sumSq side' z → Φ z = z)
    (hΦU : Φ '' sideSet side' a k ⊆ squareChart side' a k b l '' SquareChart.inner) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∃ r' : ℝ, r' < 1 ∧ ∀ z, r' < sumSq side' z → Ψ z = z) ∧
      (∀ x, (∀ g : G, g • x ∉ squareChart side' a k b l '' SquareChart.inner) → Ψ x = x) ∧
      Ψ '' (Φ '' sideSet side' a k) = sideSet side' a k := by
  -- compression in the first face
  obtain ⟨Ψ₁, ψ₁, ε₁, hΨ₁G, hψ₁, hiso₁, ⟨r₁, hr₁, hΨ₁r⟩, hΨ₁id, hε₁0, hε₁1, hΨ₁α⟩ :=
    exists_homeomorph_compress hp hinj hmk hs hne hab Φ hΦG hr hΦr hΦU
  -- compression in the second face: the same in the square taken in the other order
  have hΦ₁G : ∀ (g : G) (x : IdealRealization side'),
      (Φ.trans Ψ₁) (g • x) = g • (Φ.trans Ψ₁) x := fun g x => by
    show Ψ₁ (Φ (g • x)) = g • Ψ₁ (Φ x)
    rw [hΦG, hΨ₁G]
  have hΦ₁r : ∀ z, max r r₁ < sumSq side' z → (Φ.trans Ψ₁) z = z := fun z hz => by
    show Ψ₁ (Φ z) = z
    rw [hΦr z ((le_max_left _ _).trans_lt hz), hΨ₁r z ((le_max_right _ _).trans_lt hz)]
  have hΦ₁U : (Φ.trans Ψ₁) '' sideSet side' b l ⊆
      squareChart side' b l a k '' SquareChart.inner := by
    rw [(sideSet_eq_of_side_eq hs hab).symm, image_squareChart_swap hne hab]
    rintro _ ⟨z, hz, rfl⟩
    exact (hΨ₁α (Φ z) ⟨z, hz, rfl⟩ (hΦU ⟨z, hz, rfl⟩)).fst
  obtain ⟨Ψ₂, ψ₂, ε₂, hΨ₂G, hψ₂, hiso₂, ⟨r₂, hr₂, hΨ₂r⟩, hΨ₂id, -, hε₂1, hΨ₂α⟩ :=
    exists_homeomorph_compress hp hinj hmk hs hne.symm hab.symm (Φ.trans Ψ₁) hΦ₁G
      (max_lt hr hr₁) hΦ₁r hΦ₁U
  -- after the two compressions the image lies in the collar
  have hcollar : ∀ z ∈ sideSet side' a k,
      ∃ h : Ψ₂ (Ψ₁ (Φ z)) ∈ squareChart side' a k b l '' SquareChart.inner,
        |(stripChart hs hne hab ⟨Ψ₂ (Ψ₁ (Φ z)), h⟩).im| < max ε₁ ε₂ := by
    intro z hz
    have hx : Φ z ∈ Φ '' sideSet side' a k := ⟨z, hz, rfl⟩
    obtain ⟨hyU, hy1, -, -⟩ := hΨ₁α (Φ z) hx (hΦU hx)
    have hy' : Ψ₁ (Φ z) ∈ (Φ.trans Ψ₁) '' sideSet side' b l := by
      rw [(sideSet_eq_of_side_eq hs hab).symm]
      exact ⟨z, hz, rfl⟩
    have hyU' : Ψ₁ (Φ z) ∈ squareChart side' b l a k '' SquareChart.inner :=
      (image_squareChart_swap hne hab).symm ▸ hyU
    obtain ⟨hwU', hw1, hw2, hw3⟩ := hΨ₂α (Ψ₁ (Φ z)) hy' hyU'
    have hwU : Ψ₂ (Ψ₁ (Φ z)) ∈ squareChart side' a k b l '' SquareChart.inner :=
      image_squareChart_swap hne hab ▸ hwU'
    rw [stripChart_swap hs hne hab hwU hwU', Complex.neg_im] at hw1 hw3
    rw [stripChart_swap hs hne hab hyU hyU', Complex.neg_im] at hw2 hw3
    refine ⟨hwU, abs_lt.2 ⟨?_, ?_⟩⟩
    · have h1 : ε₂ ≤ max ε₁ ε₂ := le_max_right _ _
      linarith
    · rcases le_or_gt 0 (stripChart hs hne hab ⟨Ψ₁ (Φ z), hyU⟩).im with h | h
      · have hfix : Ψ₂ (Ψ₁ (Φ z)) = Ψ₁ (Φ z) := hw2 (by linarith)
        have hxe : (⟨Ψ₂ (Ψ₁ (Φ z)), hwU⟩ : (squareChart side' a k b l '' SquareChart.inner :
            Set (IdealRealization side'))) = ⟨Ψ₁ (Φ z), hyU⟩ := Subtype.ext hfix
        rw [hxe]
        exact hy1.trans_le (le_max_left _ _)
      · have h1 := hw3 (by linarith)
        have h2 : ε₁ ≤ max ε₁ ε₂ := le_max_left _ _
        linarith
  -- the image as a line in the collar, and its straightening
  have hΦ₂r : ∀ z, max (max r r₁) r₂ < sumSq side' z → ((Φ.trans Ψ₁).trans Ψ₂) z = z :=
    fun z hz => by
      show Ψ₂ ((Φ.trans Ψ₁) z) = z
      rw [hΦ₁r z ((le_max_left _ _).trans_lt hz), hΨ₂r z ((le_max_right _ _).trans_lt hz)]
  obtain ⟨j, R₀, hj, hjinj, hjr, hjR⟩ := exists_param_image_sideSet hs hne hab
    ((Φ.trans Ψ₁).trans Ψ₂) (max_lt (max_lt hr hr₁) hr₂) hΦ₂r
  have hjU : ∀ s, ∃ h : j s ∈ squareChart side' a k b l '' SquareChart.inner,
      |(stripChart hs hne hab ⟨j s, h⟩).im| < max ε₁ ε₂ := by
    intro s
    obtain ⟨z, hz, hzs⟩ : j s ∈ ((Φ.trans Ψ₁).trans Ψ₂) '' sideSet side' a k :=
      hjr ▸ mem_range_self s
    rw [← hzs]
    exact hcollar z hz
  obtain ⟨Ψ₃, ψ₃, K, hΨ₃G, hψ₃, hiso₃, hΨ₃j, hK, hKU, hΨ₃id⟩ :=
    exists_homeomorph_straighten hp hinj hmk hs hne hab hj hjinj (max_le hε₁1 hε₂1) hjU hjR
  obtain ⟨r₃, hr₃, hΨ₃r⟩ := exists_forall_lt_sumSq_imp_eq hmk hK hΨ₃id
  refine ⟨(Ψ₁.trans Ψ₂).trans Ψ₃, (ψ₁.trans ψ₂).trans ψ₃, fun g x => ?_, fun x => ?_,
    (hiso₁.trans_homeomorph hiso₂).trans_homeomorph hiso₃,
    ⟨max (max r₁ r₂) r₃, max_lt (max_lt hr₁ hr₂) hr₃, fun z hz => ?_⟩, fun x hx => ?_, ?_⟩
  · show Ψ₃ (Ψ₂ (Ψ₁ (g • x))) = g • Ψ₃ (Ψ₂ (Ψ₁ x))
    rw [hΨ₁G, hΨ₂G, hΨ₃G]
  · show ψ₃ (ψ₂ (ψ₁ (p x))) = p (Ψ₃ (Ψ₂ (Ψ₁ x)))
    rw [hψ₁, hψ₂, hψ₃]
  · show Ψ₃ (Ψ₂ (Ψ₁ z)) = z
    rw [hΨ₁r z (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hz),
      hΨ₂r z (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz),
      hΨ₃r z ((le_max_right _ _).trans_lt hz)]
  · show Ψ₃ (Ψ₂ (Ψ₁ x)) = x
    rw [hΨ₁id x fun g hg => hx g (faceNhd_subset_image_inner hg),
      hΨ₂id x fun g hg => hx g (image_squareChart_swap hne hab ▸ faceNhd_subset_image_inner hg),
      hΨ₃id x fun g hg => hx g (hKU _ hg).fst]
  · refine Eq.trans ?_ hΨ₃j
    rw [hjr]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end Compress

end IdealRealization

end Surface
