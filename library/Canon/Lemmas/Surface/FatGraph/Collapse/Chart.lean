/-
A chart about an edge of a thickened fat graph which is no loop.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Square
import Canon.Lemmas.Surface.FatGraph.Order
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Canon.Lemmas.Surface.FatGraph.SpaceMap

/-!
# The chart about an edge

Let `e` be an edge of a fat graph with two different ends.  The corners of the strips at the two
ends, those of the edge itself stretched to its middle, make a closed disc about the edge.  It is
laid out in the rectangle made of two squares, one for each end, with the edge on the segment
between their centres.

* `Surface.FatGraph.Corner`, `Surface.FatGraph.cornerPoint`: the corners.
* `Surface.FatGraph.cornerChart`: their chart in the rectangle.
-/

noncomputable section

open Set unitInterval Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

/-- The start of the strip of a dart depends on its vertex only. -/
theorem Thickening.mk_zero_congr {a b : G.Dart} (h : G.SameVertex a b) :
    Thickening.mk a 0 0 = Thickening.mk b 0 0 :=
  congrArg G.toThickening h.mk_zero_eq

/-- The number of a dart among those of the vertex of `f`, counted against the rotation from
`f`. -/
def index (f c : G.Dart) : ℕ :=
  if c = f then 0 else G.steps c f

theorem pow_index {f c : G.Dart} (h : G.SameVertex f c) : (G.σ ^ index f c) c = f := by
  rw [index]
  split
  · next e => simpa using e
  · exact pow_steps h.symm

theorem index_lt {f c : G.Dart} (h : G.SameVertex f c) : index f c < G.valence f := by
  rw [index]
  split
  · exact valence_pos f
  · next hc =>
    by_contra hle
    have hk : (G.σ ^ G.valence f) f = f := pow_steps (SameVertex.refl G f)
    rcases (Nat.le_of_not_lt hle).eq_or_lt with e | e
    · refine hc ((G.σ ^ G.valence f).injective ?_)
      rw [hk, e, pow_steps h.symm]
    · have := steps_le (a := c) (b := f) (i := G.steps c f - G.valence f) (by omega)
        ((G.σ ^ G.valence f).injective (by
          rw [hk, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' e.le, pow_steps h.symm]))
      have := valence_pos f
      omega

/-- The number is determined by its defining property. -/
theorem index_eq {f c : G.Dart} {j : ℕ} (hj : j < G.valence f) (h : (G.σ ^ j) c = f) :
    index f c = j := by
  have hv : G.SameVertex f c := (h ▸ sameVertex_σ_pow c j).symm
  have key : ∀ {i i' : ℕ}, i ≤ i' → i' < G.valence f → (G.σ ^ i) c = f → (G.σ ^ i') c = f →
      i = i' := fun {i i'} hle hlt h₁ h₂ => by
    by_contra hne
    have hs := steps_le (a := f) (b := f) (i := i' - i) (by omega) (by
      conv_lhs => arg 2; rw [← h₁]
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, h₂])
    rw [← valence] at hs
    omega
  rcases le_total (index f c) j with hle | hle
  · exact key hle hj (pow_index hv) h
  · exact (key hle (index_lt hv) h (pow_index hv)).symm

theorem index_injective {f c c' : G.Dart} (h : G.SameVertex f c) (h' : G.SameVertex f c')
    (e : index f c = index f c') : c = c' :=
  (G.σ ^ index f c).injective (by rw [pow_index h, e, pow_index h'])

theorem index_self (f : G.Dart) : index f f = 0 := if_pos rfl

/-- The dart before `f` against the rotation has the last number. -/
theorem index_σ_self (f : G.Dart) : index f (G.σ f) = G.valence f - 1 :=
  index_eq (by have := valence_pos f; omega) (by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (valence_pos f)]
    exact pow_steps (SameVertex.refl G f))

/-- The two darts of the edge. -/
def endDart (e : G.Dart) : Bool → G.Dart
  | true => e
  | false => G.τ e

/-- The dart is one of the edge. -/
def IsOnEdge (e d : G.Dart) : Prop :=
  d = e ∨ d = G.τ e

theorem isOnEdge_τ {d : G.Dart} : IsOnEdge e (G.τ d) ↔ IsOnEdge e d := by
  constructor <;> rintro (h | h)
  · exact .inr (by rw [← h, G.τ_τ])
  · exact .inl (by rw [← G.τ_τ d, h, G.τ_τ])
  · exact .inr (by rw [h])
  · exact .inl (by rw [h, G.τ_τ])

theorem IsOnEdge.exists_endDart {d : G.Dart} (h : IsOnEdge e d) : ∃ b, d = endDart e b :=
  h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩

theorem τ_endDart (b : Bool) : G.τ (endDart e b) = endDart e !b := by
  cases b <;> simp [endDart, G.τ_τ]

theorem isOnEdge_endDart (b : Bool) : IsOnEdge e (endDart e b) := by
  cases b <;> simp [endDart, IsOnEdge]

/-- The width of the corner in the strip of a dart: half the strip on the edge, a quarter
elsewhere. -/
def scale (e d : G.Dart) : ℝ :=
  if IsOnEdge e d then 1 / 2 else 1 / 4

theorem scale_τ (d : G.Dart) : scale e (G.τ d) = scale e d := by
  rw [scale, scale]
  simp [isOnEdge_τ]

theorem scale_pos (d : G.Dart) : 0 < scale e d := by
  rw [scale]; split <;> norm_num

theorem scale_le (d : G.Dart) : scale e d ≤ 1 / 2 := by
  rw [scale]; split <;> norm_num

theorem mul_scale_mem {d : G.Dart} (a : I) : (a : ℝ) * scale e d ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨mul_nonneg a.2.1 (scale_pos d).le,
    (mul_le_of_le_one_left (scale_pos d).le a.2.2).trans (scale_le d)⟩

/-- A corner at an end of the edge: the end, whether the corner starts the strip of its dart or
ends the strip before, and the dart. -/
abbrev Corner (e : G.Dart) : Type :=
  {i : Bool × Bool × G.Dart // G.SameVertex (endDart e i.1) i.2.2}

/-- The strip in which a corner lies. -/
def Corner.dart (i : Corner e) : G.Dart :=
  if i.1.2.1 then i.1.2.2 else G.τ (G.σ⁻¹ i.1.2.2)

/-- The point of the strips with given coordinates in a corner. -/
def cornerPoint (q : Corner e × I × I) : G.Dart × I × NNReal :=
  (q.1.dart,
    projIcc 0 1 zero_le_one (if q.1.1.2.1 then (q.2.1 : ℝ) * scale e q.1.dart
      else 1 - (q.2.1 : ℝ) * scale e q.1.dart),
    Real.toNNReal ((q.2.2 : ℝ) / 4))

/-- The square of the left end, turned round for the right one. -/
def placeSquare (b : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  if b then v else (2 - v.1, -v.2)

theorem placeSquare_placeSquare (b : Bool) (v : ℝ × ℝ) : placeSquare b (placeSquare b v) = v := by
  cases b <;> simp [placeSquare]

/-- The angle of the first side of a corner and its sense. -/
def Corner.start (i : Corner e) : ℝ × ℝ :=
  if i.1.2.1 then (4 * index (endDart e i.1.1) i.1.2.2, 1)
  else (4 * index (endDart e i.1.1) i.1.2.2 + 4, -1)

/-- The chart of a corner. -/
def cornerChart (q : Corner e × I × I) : ℝ × ℝ :=
  placeSquare q.1.1.1 (corner (G.valence (endDart e q.1.1.1)) q.1.start.1 q.1.start.2
    (q.2.1, q.2.2))

/-- The angles met in a corner. -/
theorem angle_mem (i : Corner e) {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    i.start.1 + i.start.2 * cornerAngle p ∈ Icc (0 : ℝ) (4 * G.valence (endDart e i.1.1)) := by
  have hj : ((index (endDart e i.1.1) i.1.2.2 : ℕ) : ℝ) + 1 ≤ G.valence (endDart e i.1.1) :=
    mod_cast index_lt i.2
  have h0 : (0 : ℝ) ≤ index (endDart e i.1.1) i.1.2.2 := Nat.cast_nonneg _
  obtain ⟨ha, hb⟩ := cornerAngle_mem h₁ h₂
  unfold Corner.start
  split <;> constructor <;> linarith

theorem norm_corner_chart (q : Corner e × I × I) :
    ‖corner (G.valence (endDart e q.1.1.1)) q.1.start.1 q.1.start.2 ((q.2.1 : ℝ), (q.2.2 : ℝ))‖ =
      max (q.2.1 : ℝ) q.2.2 :=
  norm_corner (valence_pos _) q.2.1.2.1 (angle_mem _ q.2.1.2.1 q.2.2.2.1)

/-- The chart takes its values in the rectangle. -/
theorem cornerChart_mem (q : Corner e × I × I) : cornerChart q ∈ rectangle := by
  have h := norm_corner_chart q
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 : max (q.2.1 : ℝ) q.2.2 ≤ 1 := max_le q.2.1.2.2 q.2.2.2.2
  obtain ⟨ha, hb⟩ := max_le_iff.1 (h.trans_le h1)
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  rw [cornerChart, placeSquare]
  split <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem continuous_cornerChart : Continuous (cornerChart (e := e)) := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  have hp : Continuous (placeSquare i.1.1) := by
    unfold placeSquare
    cases i.1.1
    · exact (continuous_const.sub continuous_fst).prodMk continuous_snd.neg
    · exact continuous_id
  refine hp.comp ?_
  exact (continuousOn_corner (valence_pos _) (s := Ici 0 ×ˢ Ici 0) fun p hp =>
    ⟨hp.1, hp.2, angle_mem i hp.1 hp.2⟩).comp_continuous
      (f := fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop) fun p => ⟨p.1.2.1, p.2.2.1⟩

theorem continuous_cornerPoint : Continuous (cornerPoint (e := e)) := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  show Continuous fun p : I × I => ((i.dart,
    projIcc 0 1 zero_le_one (if i.1.2.1 then (p.1 : ℝ) * scale e i.dart
      else 1 - (p.1 : ℝ) * scale e i.dart),
    Real.toNNReal ((p.2 : ℝ) / 4)) : G.Dart × I × NNReal)
  refine continuous_const.prodMk (Continuous.prodMk (continuous_projIcc.comp ?_) (by fun_prop))
  split <;> fun_prop

/-- The strip of a corner starting it is that of its dart. -/
theorem cornerPoint_left {b : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c) (a a' : I) :
    cornerPoint (⟨(b, true, c), h⟩, a, a') =
      (c, projIcc 0 1 zero_le_one ((a : ℝ) * scale e c), Real.toNNReal ((a' : ℝ) / 4)) := rfl

/-- The strip of a corner ending it is the one before its dart. -/
theorem cornerPoint_right {b : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c) (a a' : I) :
    cornerPoint (⟨(b, false, c), h⟩, a, a') = (G.τ (G.σ⁻¹ c),
      projIcc 0 1 zero_le_one (1 - (a : ℝ) * scale e (G.τ (G.σ⁻¹ c))),
      Real.toNNReal ((a' : ℝ) / 4)) := rfl

theorem cornerChart_left {b : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c) (a a' : I) :
    cornerChart (⟨(b, true, c), h⟩, a, a') = placeSquare b
      (corner (G.valence (endDart e b)) (4 * index (endDart e b) c) 1 ((a : ℝ), (a' : ℝ))) := rfl

theorem cornerChart_right {b : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c) (a a' : I) :
    cornerChart (⟨(b, false, c), h⟩, a, a') = placeSquare b
      (corner (G.valence (endDart e b)) (4 * index (endDart e b) c + 4) (-1)
        ((a : ℝ), (a' : ℝ))) := rfl

/-- The first unit of angle runs up the upper half of the right side. -/
theorem corner_first {k : ℕ} {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 1) :
    corner k 0 1 (1, t) = (1, t) := by
  have hA : cornerAngle (1, t) = t := by simp [cornerAngle, max_eq_left h₂]
  rw [corner, hA, max_eq_left h₂, one_smul, one_mul, zero_add, angleParam_of_le h₂,
    squareLoop_of_le_zero (by linarith) (by linarith), add_sub_cancel]

/-- The last unit of angle runs up the lower half of the right side. -/
theorem corner_last {k : ℕ} (hk : 0 < k) {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 1) :
    corner k (4 * k) (-1) (1, t) = (1, -t) := by
  have hA : cornerAngle (1, t) = t := by simp [cornerAngle, max_eq_left h₂]
  rw [corner, hA, max_eq_left h₂, one_smul, angleParam_of_ge hk (by linarith),
    squareLoop_of_le_seven (by linarith) (by linarith)]
  exact Prod.ext rfl (by ring)

/-- The dart before the first one has the last number. -/
theorem index_σ_τ_endDart (b : Bool) :
    (index (endDart e b) (G.σ (G.τ (endDart e !b))) : ℝ) = (G.valence (endDart e b) : ℝ) - 1 := by
  rw [τ_endDart, Bool.not_not, index_σ_self, Nat.cast_sub (valence_pos _)]
  simp

/-- The middle of a strip on the edge, from the left and from the right. -/
theorem cornerChart_middle {b : Bool} {c : G.Dart} (hc : c = endDart e b) (t : I)
    (h : G.SameVertex (endDart e b) c) (h' : G.SameVertex (endDart e !b) (G.σ (G.τ c))) :
    cornerChart (⟨(b, true, c), h⟩, 1, t) = cornerChart (⟨(!b, false, G.σ (G.τ c)), h'⟩, 1, t) := by
  subst hc
  have hj := index_σ_τ_endDart (e := e) !b
  rw [Bool.not_not] at hj
  rw [cornerChart_left, cornerChart_right, index_self, hj, Nat.cast_zero, mul_zero,
    show (4 : ℝ) * ((G.valence (endDart e !b) : ℝ) - 1) + 4 = 4 * G.valence (endDart e !b) by ring,
    Icc.coe_one, corner_first t.2.1 t.2.2, corner_last (valence_pos _) t.2.1 t.2.2]
  cases b <;> simp [placeSquare] <;> norm_num

section

variable (he : ¬ G.SameVertex e (G.τ e))
include he

/-- A dart is at one end of the edge only. -/
theorem endDart_eq {b b' : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c)
    (h' : G.SameVertex (endDart e b') c) : b = b' := by
  by_contra hne
  have hv := h.trans h'.symm
  cases b <;> cases b' <;> first | exact hne rfl | exact he hv | exact he hv.symm

omit he in
theorem projIcc_eq_projIcc {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : projIcc 0 1 zero_le_one x = projIcc 0 1 zero_le_one y) : x = y := by
  rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy] at h
  exact congrArg Subtype.val h

omit he in
theorem eq_of_toNNReal_div {t t' : I}
    (h : Real.toNNReal ((t : ℝ) / 4) = Real.toNNReal ((t' : ℝ) / 4)) : t = t' :=
  Subtype.ext (by
    have := (Real.toNNReal_eq_toNNReal_iff (by linarith [t.2.1]) (by linarith [t'.2.1])).1 h
    linarith)

/-- Corners with a common point on a strip lie there in the same place of the chart. -/
theorem cornerChart_eq_of_cornerPoint_eq {q q' : Corner e × I × I}
    (h : cornerPoint q = cornerPoint q') : cornerChart q = cornerChart q' := by
  obtain ⟨⟨⟨b, s, c⟩, hc⟩, a, t⟩ := q
  obtain ⟨⟨⟨b', s', c'⟩, hc'⟩, a', t'⟩ := q'
  wlog hs : s' = false ∨ s = true generalizing b s c hc a t b' s' c' hc' a' t'
  · exact (this _ _ _ hc' _ _ _ _ _ hc _ _ h.symm (by grind)).symm
  have key : ∀ {d : G.Dart} (x : I), (x : ℝ) * scale e d ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨(mul_scale_mem x).1, (mul_scale_mem x).2.trans (by norm_num)⟩
  have key' : ∀ {d : G.Dart} (x : I), 1 - (x : ℝ) * scale e d ∈ Icc (0 : ℝ) 1 := fun {d} x =>
    ⟨by linarith [(key (d := d) x).2], by linarith [(key (d := d) x).1]⟩
  cases s <;> cases s'
  · rw [cornerPoint_right, cornerPoint_right, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain rfl : c = c' := by simpa [G.τ_τ] using congrArg G.τ h.1
    obtain rfl := endDart_eq he hc hc'
    obtain rfl := eq_of_toNNReal_div h.2.2
    obtain rfl : a = a' := Subtype.ext (mul_right_cancel₀ (scale_pos (e := e) _).ne'
      (sub_right_injective (projIcc_eq_projIcc (key' a) (key' a') h.2.1)))
    rfl
  · simp at hs
  · rw [cornerPoint_left, cornerPoint_right, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain rfl := eq_of_toNNReal_div h₃
    have hx := projIcc_eq_projIcc (key a) (key' a') h₂
    have hsc : scale e (G.τ (G.σ⁻¹ c')) = scale e c := by rw [h₁]
    rw [hsc] at hx
    have hd : IsOnEdge e c := by
      by_contra hd
      rw [scale, if_neg hd] at hx
      linarith [a.2.2, a'.2.2]
    rw [scale, if_pos hd] at hx
    obtain rfl : a = 1 := Subtype.ext (by simp only [Icc.coe_one]; linarith [a.2.2, a'.2.2])
    obtain rfl : a' = 1 := Subtype.ext (by simp only [Icc.coe_one] at hx ⊢; linarith)
    obtain rfl : c' = G.σ (G.τ c) := by rw [h₁, G.τ_τ]; simp
    obtain ⟨b₀, rfl⟩ := hd.exists_endDart
    obtain rfl : b₀ = b := endDart_eq he (SameVertex.refl G (endDart e b₀)) hc
    obtain rfl : b' = !b₀ := endDart_eq he hc' (by
      rw [← τ_endDart (e := e) b₀]; exact sameVertex_σ _)
    exact cornerChart_middle rfl t hc hc'
  · rw [cornerPoint_left, cornerPoint_left, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain rfl := h.1
    obtain rfl := endDart_eq he hc hc'
    obtain rfl := eq_of_toNNReal_div h.2.2
    obtain rfl : a = a' := Subtype.ext (mul_right_cancel₀ (scale_pos (e := e) _).ne'
      (projIcc_eq_projIcc (key a) (key a') h.2.1))
    rfl

end

/-- The point of the thickening given by a point of the strips. -/
def stripMk (z : G.Dart × I × NNReal) : G.Thickening :=
  Thickening.mk z.1 z.2.1 z.2.2

theorem stripMk_bottom (d : G.Dart) (x : I) :
    stripMk (d, x, 0) = stripMk (G.τ d, σ x, 0) :=
  Quot.sound (StripGlue.bottom d x)

theorem stripMk_side (d : G.Dart) (y : NNReal) :
    stripMk (d, 1, y) = stripMk (G.next d, 0, y) :=
  Quot.sound (StripGlue.side d y)

theorem corner_bottom (k : ℕ) (θ ε : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    corner k θ ε (a, 0) = a • squareLoop (angleParam k θ) := by
  simp [corner, cornerAngle, max_eq_left ha]

theorem corner_side (k : ℕ) (θ ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    corner k θ ε (0, t) = t • squareLoop (angleParam k (θ + ε * 2)) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [corner]
  · simp [corner, cornerAngle, max_eq_right ht, ← two_mul, h.ne']

/-- One step of the rotation lowers the number by one. -/
theorem index_σ {f c : G.Dart} (h : G.SameVertex f c) (hc : c ≠ f) :
    index f (G.σ c) + 1 = index f c := by
  have hp : 0 < index f c := by
    rw [index, if_neg hc]; exact steps_pos h.symm
  have hi : index f (G.σ c) = index f c - 1 :=
    index_eq (by have := index_lt h; omega) (by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hp, pow_index h])
  omega

/-- The chart along the bottom is the same from the two sides of an edge. -/
theorem squareLoop_angle_bottom {f c : G.Dart} (h : G.SameVertex f c) :
    squareLoop (angleParam (G.valence f) (4 * index f c)) =
      squareLoop (angleParam (G.valence f) (4 * index f (G.σ c) + 4)) := by
  by_cases hc : c = f
  · subst hc
    have h7 : angleParam (G.valence c) (4 * G.valence c) = 7 := by
      rw [angleParam_of_ge (valence_pos c) (by linarith)]; ring
    rw [index_self, index_σ_self, Nat.cast_sub (valence_pos c), Nat.cast_zero, mul_zero,
      Nat.cast_one, show (4 : ℝ) * ((G.valence c : ℝ) - 1) + 4 = 4 * G.valence c by ring, h7,
      angleParam_zero, squareLoop_of_le_zero le_rfl (by norm_num),
      squareLoop_of_le_seven (by norm_num) le_rfl]
    norm_num
  · rw [← index_σ h hc, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- A point of the bottom of a strip in the chart is there from the reversed dart too. -/
theorem exists_corner_bottom {q : Corner e × I × I} {d : G.Dart} {x : I}
    (h : cornerPoint q = (d, x, 0)) :
    ∃ q' : Corner e × I × I, cornerPoint q' = (G.τ d, σ x, 0) ∧ cornerChart q' = cornerChart q := by
  obtain ⟨⟨⟨b, s, c⟩, hc⟩, a, t⟩ := q
  have ht : t = 0 := eq_of_toNNReal_div (t' := 0) (by
    simpa [cornerPoint] using congrArg (fun z => z.2.2) h)
  subst ht
  have hm : ∀ d' : G.Dart, (a : ℝ) * scale e d' ∈ Icc (0 : ℝ) 1 := fun d' =>
    ⟨(mul_scale_mem a).1, (mul_scale_mem a).2.trans (by norm_num)⟩
  cases s
  · rw [cornerPoint_right, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hx, -⟩ := h
    have hc' : G.SameVertex (endDart e b) (G.σ⁻¹ c) :=
      hc.trans (by simpa using (sameVertex_σ (G.σ⁻¹ c)).symm)
    refine ⟨(⟨(b, true, G.σ⁻¹ c), hc'⟩, a, 0), ?_, ?_⟩
    · rw [cornerPoint_left, G.τ_τ, Icc.coe_zero, zero_div, Real.toNNReal_zero, ← hx,
        projIcc_of_mem _ (hm _), projIcc_of_mem _ ⟨by linarith [(hm (G.τ (G.σ⁻¹ c))).2], by
          linarith [(hm (G.τ (G.σ⁻¹ c))).1]⟩]
      simp [Subtype.ext_iff, unitInterval.coe_symm_eq, scale_τ]
    · rw [cornerChart_left, cornerChart_right, Icc.coe_zero, corner_bottom _ _ _ a.2.1,
        corner_bottom _ _ _ a.2.1, squareLoop_angle_bottom hc',
        show G.σ (G.σ⁻¹ c) = c by simp]
  · rw [cornerPoint_left, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hx, -⟩ := h
    refine ⟨(⟨(b, false, G.σ c), hc.trans (sameVertex_σ c)⟩, a, 0), ?_, ?_⟩
    · rw [cornerPoint_right, Icc.coe_zero, zero_div, Real.toNNReal_zero, ← hx,
        projIcc_of_mem _ ⟨by linarith [(hm (G.τ (G.σ⁻¹ (G.σ c)))).2], by
          linarith [(hm (G.τ (G.σ⁻¹ (G.σ c)))).1]⟩, projIcc_of_mem _ (hm c)]
      simp [Subtype.ext_iff, unitInterval.coe_symm_eq, scale_τ]
    · rw [cornerChart_left, cornerChart_right, Icc.coe_zero, corner_bottom _ _ _ a.2.1,
        corner_bottom _ _ _ a.2.1, squareLoop_angle_bottom hc]

/-- The end of a strip in the chart is there from the next strip too, and conversely. -/
theorem exists_corner_side_iff {d : G.Dart} {y : NNReal} {v : ℝ × ℝ} :
    (∃ q : Corner e × I × I, cornerPoint q = (d, 1, y) ∧ cornerChart q = v) ↔
      ∃ q : Corner e × I × I, cornerPoint q = (G.next d, 0, y) ∧ cornerChart q = v := by
  have hchart : ∀ {b : Bool} {c : G.Dart} (h : G.SameVertex (endDart e b) c) (t : I),
      cornerChart (⟨(b, true, c), h⟩, 0, t) = cornerChart (⟨(b, false, c), h⟩, 0, t) :=
    fun h t => by
      rw [cornerChart_left, cornerChart_right, Icc.coe_zero, corner_side _ _ _ t.2.1,
        corner_side _ _ _ t.2.1]
      ring_nf
  constructor <;> rintro ⟨⟨⟨⟨b, s, c⟩, hc⟩, a, t⟩, h, rfl⟩ <;> cases s
  · rw [cornerPoint_right, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hx, rfl⟩ := h
    obtain rfl : a = 0 := Subtype.ext ((mul_eq_zero.1 (sub_eq_self.1
      (projIcc_eq_projIcc ⟨by linarith [(mul_scale_mem (e := e) (d := G.τ (G.σ⁻¹ c)) a).2],
          by linarith [(mul_scale_mem (e := e) (d := G.τ (G.σ⁻¹ c)) a).1]⟩ ⟨zero_le_one, le_rfl⟩
        (hx.trans (projIcc_of_mem _ _).symm)))).resolve_right (scale_pos _).ne')
    refine ⟨(⟨(b, true, c), hc⟩, 0, t), ?_, hchart hc t⟩
    rw [cornerPoint_left, next, G.τ_τ]
    simp
  · rw [cornerPoint_left, Prod.mk.injEq, Prod.mk.injEq] at h
    have := projIcc_eq_projIcc ⟨(mul_scale_mem (e := e) (d := c) a).1,
      (mul_scale_mem a).2.trans (by norm_num)⟩ ⟨zero_le_one, le_rfl⟩
      (h.2.1.trans (projIcc_of_mem _ _).symm)
    linarith [(mul_scale_mem (e := e) (d := c) a).2]
  · rw [cornerPoint_right, Prod.mk.injEq, Prod.mk.injEq] at h
    have := projIcc_eq_projIcc ⟨by linarith [(mul_scale_mem (e := e) (d := G.τ (G.σ⁻¹ c)) a).2],
        by linarith [(mul_scale_mem (e := e) (d := G.τ (G.σ⁻¹ c)) a).1]⟩ ⟨le_rfl, zero_le_one⟩
      (h.2.1.trans (projIcc_of_mem _ _).symm)
    linarith [(mul_scale_mem (e := e) (d := G.τ (G.σ⁻¹ c)) a).2]
  · rw [cornerPoint_left, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h₁, hx, rfl⟩ := h
    obtain rfl : a = 0 := Subtype.ext ((mul_eq_zero.1
      (projIcc_eq_projIcc ⟨(mul_scale_mem (e := e) (d := c) a).1,
        (mul_scale_mem a).2.trans (by norm_num)⟩ ⟨le_rfl, zero_le_one⟩
        (hx.trans (projIcc_of_mem _ _).symm))).resolve_right (scale_pos _).ne')
    refine ⟨(⟨(b, false, c), hc⟩, 0, t), ?_, (hchart hc t).symm⟩
    rw [cornerPoint_right, h₁, next]
    simp [G.τ_τ]

/-- The corner coordinates are known from the size and the angle. -/
theorem eq_of_cornerAngle_eq {p p' : ℝ × ℝ} (hm : max p.1 p.2 = max p'.1 p'.2)
    (h0 : max p.1 p.2 ≠ 0) (h : cornerAngle p = cornerAngle p') : p = p' := by
  rw [cornerAngle, cornerAngle, ← hm, div_left_inj' h0] at h
  rcases max_cases p.1 p.2 with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
    rcases max_cases p'.1 p'.2 with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;>
    rw [e₁, e₂] at hm <;> exact Prod.ext (by linarith) (by linarith)

/-- The angle is `0` on the first axis and `2` on the second only. -/
theorem eq_zero_of_cornerAngle {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2)
    (h0 : max p.1 p.2 ≠ 0) :
    (cornerAngle p = 0 → p.2 = 0) ∧ (cornerAngle p = 2 → p.1 = 0) := by
  unfold cornerAngle
  constructor <;> intro h <;> rw [div_eq_iff h0] at h <;>
    rcases max_cases p.1 p.2 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> linarith

theorem stripMk_cornerPoint_zero {b : Bool} {c : G.Dart}
    (h : G.SameVertex (endDart e b) c) (s : Bool) :
    stripMk (cornerPoint (⟨(b, s, c), h⟩, 0, 0)) = stripMk (endDart e b, 0, 0) := by
  cases s
  · rw [cornerPoint_right]
    simp only [Icc.coe_zero, zero_mul, sub_zero, zero_div, Real.toNNReal_zero, projIcc_right,
      Set.Icc.mk_one]
    rw [stripMk_side, next, G.τ_τ]
    rw [show G.σ (G.σ⁻¹ c) = c by simp]
    exact Thickening.mk_zero_congr h.symm
  · rw [cornerPoint_left]
    simp only [Icc.coe_zero, zero_mul, zero_div, Real.toNNReal_zero, projIcc_left, Set.Icc.mk_zero]
    exact Thickening.mk_zero_congr h.symm

/-- Two corners of one end with the same place in the chart have a common point. -/
theorem stripMk_eq_of_corner_eq {b : Bool} {s s' : Bool} {c c' : G.Dart}
    {h : G.SameVertex (endDart e b) c} {h' : G.SameVertex (endDart e b) c'} {a a' t t' : I}
    (hq : cornerChart (⟨(b, s, c), h⟩, a, t) = cornerChart (⟨(b, s', c'), h'⟩, a', t')) :
    stripMk (cornerPoint (⟨(b, s, c), h⟩, a, t)) =
      stripMk (cornerPoint (⟨(b, s', c'), h'⟩, a', t')) := by
  wlog hs : s = true ∨ s' = false generalizing s s' c c' a a' t t'
  · exact (this hq.symm (by grind)).symm
  have hk := valence_pos (endDart e b)
  have hq' := congrArg (placeSquare b) hq
  rw [cornerChart, cornerChart, placeSquare_placeSquare, placeSquare_placeSquare] at hq'
  have hr : max (a : ℝ) t = max (a' : ℝ) t' := by
    rw [← norm_corner_chart (⟨(b, s, c), h⟩, a, t), hq',
      norm_corner_chart (⟨(b, s', c'), h'⟩, a', t')]
  by_cases h0 : max (a : ℝ) t = 0
  · have z : ∀ x y : I, max (x : ℝ) y = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
      ⟨Subtype.ext (le_antisymm ((le_max_left _ _).trans hxy.le) x.2.1),
        Subtype.ext (le_antisymm ((le_max_right _ _).trans hxy.le) y.2.1)⟩
    obtain ⟨rfl, rfl⟩ := z a t h0
    obtain ⟨rfl, rfl⟩ := z a' t' (hr ▸ h0)
    rw [stripMk_cornerPoint_zero, stripMk_cornerPoint_zero]
  · simp only [corner] at hq'
    rw [← hr] at hq'
    have hl := smul_right_injective (ℝ × ℝ) h0 hq'
    obtain ⟨hA₁, hA₂⟩ := cornerAngle_mem (p := ((a : ℝ), (t : ℝ))) a.2.1 t.2.1
    obtain ⟨hB₁, hB₂⟩ := cornerAngle_mem (p := ((a' : ℝ), (t' : ℝ))) a'.2.1 t'.2.1
    have ht := angle_eq hk (angle_mem ⟨(b, s, c), h⟩ (p := ((a : ℝ), (t : ℝ))) a.2.1 t.2.1)
      (angle_mem ⟨(b, s', c'), h'⟩ (p := ((a' : ℝ), (t' : ℝ))) a'.2.1 t'.2.1) hl
    have hJ : ((index (endDart e b) c : ℕ) : ℝ) + 1 ≤ G.valence (endDart e b) := mod_cast index_lt h
    have hJ' : ((index (endDart e b) c' : ℕ) : ℝ) + 1 ≤ G.valence (endDart e b) :=
      mod_cast index_lt h'
    have hn : (0 : ℝ) ≤ index (endDart e b) c := Nat.cast_nonneg _
    have hn' : (0 : ℝ) ≤ index (endDart e b) c' := Nat.cast_nonneg _
    have same : ∀ {m n : ℕ}, (m : ℝ) < n + 1 → (n : ℝ) < m + 1 → m = n := fun {m n} h₁ h₂ => by
      norm_cast at h₁ h₂; omega
    cases s <;> cases s'
    · simp only [Corner.start, Bool.false_eq_true, ↓reduceIte] at ht
      rcases ht with e₁ | ⟨e₁, _⟩ | ⟨_, e₁⟩
      · obtain rfl := index_injective h h' (same (by linarith) (by linarith))
        have hA : cornerAngle ((a : ℝ), (t : ℝ)) = cornerAngle ((a' : ℝ), (t' : ℝ)) := by linarith
        obtain ⟨ha, ht'⟩ := Prod.mk.injEq _ _ _ _ ▸ eq_of_cornerAngle_eq hr h0 hA
        obtain rfl := Subtype.ext ha
        obtain rfl := Subtype.ext ht'
        rfl
      all_goals linarith
    · simp at hs
    · simp only [Corner.start, Bool.false_eq_true, ↓reduceIte] at ht
      have key : ∀ {n : ℕ}, index (endDart e b) c' = n →
          (cornerAngle ((a : ℝ), (t : ℝ)) = 0 ∧ cornerAngle ((a' : ℝ), (t' : ℝ)) = 0 ∧
            c' = G.σ c) → stripMk (cornerPoint (⟨(b, true, c), h⟩, a, t)) =
          stripMk (cornerPoint (⟨(b, false, c'), h'⟩, a', t')) := by
        rintro - - ⟨hA, hB, rfl⟩
        have e1 : t = 0 := Subtype.ext ((eq_zero_of_cornerAngle a.2.1 t.2.1 h0).1 hA)
        have e2 : t' = 0 :=
          Subtype.ext ((eq_zero_of_cornerAngle a'.2.1 t'.2.1 (hr ▸ h0)).1 hB)
        subst e1 e2
        obtain rfl : a = a' := Subtype.ext (by
          rwa [Icc.coe_zero, max_eq_left a.2.1, max_eq_left a'.2.1] at hr)
        rw [cornerPoint_left, cornerPoint_right, Icc.coe_zero, zero_div, Real.toNNReal_zero,
          stripMk_bottom c]
        have hm : (a : ℝ) * scale e c ∈ Icc (0 : ℝ) 1 :=
          ⟨(mul_scale_mem a).1, (mul_scale_mem a).2.trans (by norm_num)⟩
        congr 1
        rw [projIcc_of_mem _ hm, show G.σ⁻¹ (G.σ c) = c by simp, scale_τ,
          projIcc_of_mem _ ⟨by linarith [hm.2], by linarith [hm.1]⟩]
        simp [Subtype.ext_iff, unitInterval.coe_symm_eq]
      rcases ht with e₁ | ⟨e₁, e₂⟩ | ⟨e₁, _⟩
      · rcases lt_or_ge ((index (endDart e b) c' : ℕ) : ℝ) (index (endDart e b) c) with hlt | hge
        · have h1 : ((index (endDart e b) c' : ℕ) : ℝ) + 1 ≤ index (endDart e b) c := by
            norm_cast at hlt ⊢
          refine key rfl ⟨by linarith, by linarith,
              index_injective h' (h.trans (sameVertex_σ c)) ?_⟩
          have hc : c ≠ endDart e b := fun hc => by
            rw [hc, index_self, Nat.cast_zero] at hlt; linarith
          have h2 : ((index (endDart e b) (G.σ c) : ℕ) : ℝ) + 1 = index (endDart e b) c :=
            mod_cast index_σ h hc
          exact same (by linarith) (by linarith)
        · obtain rfl := index_injective h h' (same (by linarith) (by linarith))
          have hA : cornerAngle ((a : ℝ), (t : ℝ)) = 2 := by linarith
          have hB : cornerAngle ((a' : ℝ), (t' : ℝ)) = 2 := by linarith
          have e1 : a = 0 := Subtype.ext ((eq_zero_of_cornerAngle a.2.1 t.2.1 h0).2 hA)
          have e2 : a' = 0 :=
            Subtype.ext ((eq_zero_of_cornerAngle a'.2.1 t'.2.1 (hr ▸ h0)).2 hB)
          subst e1 e2
          obtain rfl : t = t' := Subtype.ext (by
            rwa [Icc.coe_zero, max_eq_right t.2.1, max_eq_right t'.2.1] at hr)
          rw [cornerPoint_left, cornerPoint_right]
          simp only [Icc.coe_zero, zero_mul, sub_zero, projIcc_left, projIcc_right,
            Set.Icc.mk_zero, Set.Icc.mk_one]
          rw [stripMk_side (G.τ (G.σ⁻¹ c)), next, G.τ_τ]
          simp
      · refine key rfl ⟨by linarith, by linarith, index_injective h' (h.trans (sameVertex_σ c)) ?_⟩
        have hc : index (endDart e b) c = 0 :=
          same (by linarith) (by push_cast; linarith)
        have hc₀ : c = endDart e b := index_injective h (SameVertex.refl G _) (by
          rw [hc, index_self])
        subst hc₀
        rw [index_σ_self]
        have hk1 : ((G.valence (endDart e b) - 1 : ℕ) : ℝ) + 1 = G.valence (endDart e b) := by
          rw [Nat.cast_sub hk]; simp
        exact same (by linarith) (by linarith)
      · linarith
    · simp only [Corner.start, ↓reduceIte] at ht
      rcases ht with e₁ | ⟨_, e₁⟩ | ⟨e₁, _⟩
      · obtain rfl := index_injective h h' (same (by linarith) (by linarith))
        have hA : cornerAngle ((a : ℝ), (t : ℝ)) = cornerAngle ((a' : ℝ), (t' : ℝ)) := by linarith
        obtain ⟨ha, ht'⟩ := Prod.mk.injEq _ _ _ _ ▸ eq_of_cornerAngle_eq hr h0 hA
        obtain rfl := Subtype.ext ha
        obtain rfl := Subtype.ext ht'
        rfl
      all_goals linarith

/-- On the middle line the square of one end has the corners of the edge only. -/
theorem middle_of_fst_eq_one {b : Bool} {s : Bool} {c : G.Dart}
    {h : G.SameVertex (endDart e b) c} {a t : I}
    (hx : (corner (G.valence (endDart e b)) (Corner.start ⟨(b, s, c), h⟩).1
      (Corner.start ⟨(b, s, c), h⟩).2 ((a : ℝ), (t : ℝ))).1 = 1) :
    a = 1 ∧ c = (if s then endDart e b else G.σ (endDart e b)) := by
  have hk := valence_pos (endDart e b)
  have hn := norm_corner_chart (⟨(b, s, c), h⟩, a, t)
  have hle : max (a : ℝ) t ≤ 1 := max_le a.2.2 t.2.2
  have hr : max (a : ℝ) t = 1 := le_antisymm hle (by
    rw [← hn, Prod.norm_def, Real.norm_eq_abs, hx, abs_one]; exact le_max_left _ _)
  rw [corner, hr, one_smul] at hx
  have hθ := angle_mem ⟨(b, s, c), h⟩ (p := ((a : ℝ), (t : ℝ))) a.2.1 t.2.1
  obtain ⟨hA₁, hA₂⟩ := cornerAngle_mem (p := ((a : ℝ), (t : ℝ))) a.2.1 t.2.1
  have hk' : (1 : ℝ) ≤ G.valence (endDart e b) := mod_cast hk
  set θ := (Corner.start ⟨(b, s, c), h⟩).1 +
    (Corner.start ⟨(b, s, c), h⟩).2 * cornerAngle ((a : ℝ), (t : ℝ)) with hθd
  have hends : θ ≤ 1 ∨ 4 * G.valence (endDart e b) - 1 ≤ θ := by
    by_contra hc
    push Not at hc
    obtain ⟨h₁, h₂⟩ := hc
    have hm := angleParam_of_mem (k := G.valence (endDart e b)) ⟨h₁.le, h₂.le⟩
    have hpos : 0 < angleParam (G.valence (endDart e b)) θ := by
      rw [hm]; exact mul_pos (div_pos (by norm_num) (by linarith)) (by linarith)
    have hlt : angleParam (G.valence (endDart e b)) θ < 6 := by
      have := strictMono_angleParam hk h₂
      rwa [angleParam_of_ge hk le_rfl, show (4 : ℝ) * G.valence (endDart e b) - 1 -
        4 * G.valence (endDart e b) + 7 = 6 by ring] at this
    rcases squareLoop_cases (angleParam_mem hk hθ) with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ |
        ⟨_, _, e'⟩ | ⟨_, e'⟩ <;> rw [e'] at hx <;> linarith
  have hA : cornerAngle ((a : ℝ), (t : ℝ)) ≤ 1 ∧
      index (endDart e b) c = (if s then 0 else G.valence (endDart e b) - 1) := by
    have hJ : ((index (endDart e b) c : ℕ) : ℝ) + 1 ≤ G.valence (endDart e b) := mod_cast index_lt h
    have hn0 : (0 : ℝ) ≤ index (endDart e b) c := Nat.cast_nonneg _
    cases s
    · simp only [hθd, Corner.start, Bool.false_eq_true, ↓reduceIte] at hends ⊢
      rcases hends with h' | h'
      · linarith
      refine ⟨by linarith, ?_⟩
      have : ((G.valence (endDart e b) : ℕ) : ℝ) < index (endDart e b) c + 2 := by linarith
      norm_cast at this
      have := index_lt h
      omega
    · simp only [hθd, Corner.start, ↓reduceIte] at hends ⊢
      rcases hends with h' | h'
      · refine ⟨by linarith, ?_⟩
        have : ((index (endDart e b) c : ℕ) : ℝ) < 1 := by linarith
        exact_mod_cast Nat.lt_one_iff.1 (mod_cast this)
      · linarith
  refine ⟨Subtype.ext ?_, index_injective h ?_ ?_⟩
  · have := hA.1
    rw [cornerAngle, hr, div_one] at this
    rcases max_cases (a : ℝ) t with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] at hr <;>
      simp only [Icc.coe_one] <;> linarith [a.2.2]
  · cases s
    · exact sameVertex_σ _
    · exact SameVertex.refl G _
  · rw [hA.2]
    cases s
    · simp [index_σ_self]
    · simp [index_self]

/-- The chart is injective on the thickening. -/
theorem stripMk_eq_of_cornerChart_eq {q q' : Corner e × I × I}
    (hq : cornerChart q = cornerChart q') :
    stripMk (cornerPoint q) = stripMk (cornerPoint q') := by
  obtain ⟨⟨⟨b, s, c⟩, h⟩, a, t⟩ := q
  obtain ⟨⟨⟨b', s', c'⟩, h'⟩, a', t'⟩ := q'
  by_cases hb : b = b'
  · subst hb
    exact stripMk_eq_of_corner_eq hq
  wlog hbt : b = true generalizing b s c h a t b' s' c' h' a' t'
  · exact (this b' s' c' h' a' t' b s c h a t hq.symm (Ne.symm hb)
      ((Bool.eq_not_of_ne (Ne.symm hb)).trans (by simp [hbt]))).symm
  obtain rfl := hbt
  obtain rfl : b' = false := Bool.eq_false_iff.2 (Ne.symm hb)
  have hn := norm_corner_chart (⟨(true, s, c), h⟩, a, t)
  have hn' := norm_corner_chart (⟨(false, s', c'), h'⟩, a', t')
  simp only [cornerChart, placeSquare, Bool.false_eq_true, ↓reduceIte, Prod.ext_iff] at hq
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hn hn'
  have hX := (le_max_left _ _).trans (hn.le.trans (max_le a.2.2 t.2.2))
  have hX' := (le_max_left _ _).trans (hn'.le.trans (max_le a'.2.2 t'.2.2))
  obtain ⟨ha, hc⟩ := middle_of_fst_eq_one (h := h) (a := a) (t := t) (s := s) (by
    linarith [hq.1, (abs_le.1 hX).2, (abs_le.1 hX').2])
  obtain ⟨ha', hc'⟩ := middle_of_fst_eq_one (h := h') (a := a') (t := t') (s := s') (by
    linarith [hq.1, (abs_le.1 hX).2, (abs_le.1 hX').2])
  subst ha ha'
  have val : ∀ (b : Bool) (t : I), (corner (G.valence (endDart e b))
      (4 * index (endDart e b) (endDart e b)) 1 ((1 : I), (t : ℝ))).2 = t ∧
      (corner (G.valence (endDart e b)) (4 * index (endDart e b) (G.σ (endDart e b)) + 4) (-1)
        ((1 : I), (t : ℝ))).2 = -t := fun b t => by
    rw [index_self, Nat.cast_zero, mul_zero, index_σ_self, Nat.cast_sub (valence_pos _),
      show (4 : ℝ) * ((G.valence (endDart e b) : ℝ) - (1 : ℕ)) + 4 =
        4 * G.valence (endDart e b) by push_cast; ring,
      Icc.coe_one, corner_first t.2.1 t.2.2, corner_last (valence_pos _) t.2.1 t.2.2]
    simp
  have vt := val true t
  have vt' := val false t'
  have hh : ∀ b : Bool, cornerPoint (e := e) (⟨(b, true, endDart e b), SameVertex.refl G _⟩, 1, t) =
      (endDart e b, (⟨1 / 2, by norm_num, by norm_num⟩ : I), Real.toNNReal ((t : ℝ) / 4)) :=
    fun b => by
      rw [cornerPoint_left, scale, if_pos (isOnEdge_endDart b), Icc.coe_one, one_mul,
        projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  have hh' : ∀ b : Bool, cornerPoint (e := e)
      (⟨(b, false, G.σ (endDart e b)), sameVertex_σ _⟩, 1, t) =
      (endDart e !b, (⟨1 / 2, by norm_num, by norm_num⟩ : I), Real.toNNReal ((t : ℝ) / 4)) :=
    fun b => by
      rw [cornerPoint_right, show G.τ (G.σ⁻¹ (G.σ (endDart e b))) = endDart e !b by
        simp [τ_endDart], scale, if_pos (isOnEdge_endDart _), Icc.coe_one, one_mul,
        projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
      norm_num
  have hbot : t = 0 → stripMk (endDart e true,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), Real.toNNReal ((t : ℝ) / 4)) =
      stripMk (endDart e false,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), Real.toNNReal ((t : ℝ) / 4)) := by
    rintro rfl
    rw [Icc.coe_zero, zero_div, Real.toNNReal_zero, stripMk_bottom (endDart e true), τ_endDart]
    congr 3
    simp [Subtype.ext_iff, unitInterval.coe_symm_eq]; norm_num
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc hc' <;>
    subst c c' <;> simp only [Corner.start, Bool.false_eq_true, ↓reduceIte, vt, vt'] at hq ⊢
  · obtain rfl : t' = 0 := Subtype.ext (by
      simp only [Icc.coe_zero]; linarith [hq.2, t.2.1, t'.2.1])
    obtain rfl : t = 0 := Subtype.ext (by
      simp only [Icc.coe_zero] at hq ⊢; linarith [hq.2])
    rw [hh' true, hh' false]
    exact (hbot rfl).symm
  · obtain rfl : t = t' := Subtype.ext (by linarith [hq.2])
    rw [hh' true, hh false]
    rfl
  · obtain rfl : t = t' := Subtype.ext (by linarith [hq.2])
    rw [hh true, hh' false]
    rfl
  · obtain rfl : t' = 0 := Subtype.ext (by
      simp only [Icc.coe_zero]; linarith [hq.2, t.2.1, t'.2.1])
    obtain rfl : t = 0 := Subtype.ext (by
      simp only [Icc.coe_zero] at hq ⊢; linarith [hq.2])
    rw [hh true, hh false]
    exact hbot rfl

/-- The chart is onto the rectangle. -/
theorem exists_cornerChart_eq {v : ℝ × ℝ} (hv : v ∈ rectangle) :
    ∃ q : Corner e × I × I, cornerChart q = v := by
  suffices key : ∀ (b : Bool) (u : ℝ × ℝ), ‖u‖ ≤ 1 →
      ∃ q : Corner e × I × I, cornerChart q = placeSquare b u by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hv
    rcases le_total v.1 1 with hx | hx
    · obtain ⟨q, hq⟩ := key true v (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (abs_le.2 ⟨by linarith, hx⟩) (abs_le.2 ⟨h₃, h₄⟩))
      exact ⟨q, hq⟩
    · obtain ⟨q, hq⟩ := key false (placeSquare false v) (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [placeSquare, Bool.false_eq_true, ↓reduceIte, abs_neg]
        exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨h₃, h₄⟩))
      exact ⟨q, by rw [hq, placeSquare_placeSquare]⟩
  intro b u hu
  have hk := valence_pos (endDart e b)
  by_cases h0 : u = 0
  · subst h0
    refine ⟨(⟨(b, true, endDart e b), SameVertex.refl G _⟩, 0, 0), ?_⟩
    rw [cornerChart_left]
    simp [corner]
  have hr : 0 < ‖u‖ := norm_pos_iff.2 h0
  obtain ⟨θ, hθ, hθu⟩ := exists_angle hk (v := ‖u‖⁻¹ • u) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  obtain ⟨j, hj, hj₁, hj₂⟩ : ∃ j < G.valence (endDart e b), (4 * j : ℝ) ≤ θ ∧ θ ≤ 4 * j + 4 := by
    refine ⟨min ⌊θ / 4⌋₊ (G.valence (endDart e b) - 1), by omega, ?_, ?_⟩
    · have hle : ((min ⌊θ / 4⌋₊ (G.valence (endDart e b) - 1) : ℕ) : ℝ) ≤ (⌊θ / 4⌋₊ : ℝ) :=
        mod_cast min_le_left _ _
      linarith [Nat.floor_le (show (0 : ℝ) ≤ θ / 4 by linarith [hθ.1])]
    · rcases min_choice ⌊θ / 4⌋₊ (G.valence (endDart e b) - 1) with e' | e' <;> rw [e']
      · linarith [Nat.lt_floor_add_one (θ / 4)]
      · rw [Nat.cast_sub hk]; push_cast; linarith [hθ.2]
  set c := (G.σ ^ j)⁻¹ (endDart e b) with hcd
  have hcj : (G.σ ^ j) c = endDart e b := by simp [hcd]
  have hc : G.SameVertex (endDart e b) c := (hcj ▸ sameVertex_σ_pow c j).symm
  have hi : index (endDart e b) c = j := index_eq hj hcj
  have place : ∀ A ∈ Icc (0 : ℝ) 2, ∃ a t : I, max (a : ℝ) t = ‖u‖ ∧
      cornerAngle ((a : ℝ), (t : ℝ)) = A := fun A hA => by
    refine ⟨⟨‖u‖ * min 1 (2 - A), mul_nonneg hr.le (le_min zero_le_one (by linarith [hA.2])),
      mul_le_one₀ hu (le_min zero_le_one (by linarith [hA.2])) (min_le_left _ _)⟩,
      ⟨‖u‖ * min 1 A, mul_nonneg hr.le (le_min zero_le_one hA.1),
      mul_le_one₀ hu (le_min zero_le_one hA.1) (min_le_left _ _)⟩, ?_⟩
    have hm : max (‖u‖ * min 1 (2 - A)) (‖u‖ * min 1 A) = ‖u‖ := by
      rcases le_total A 1 with h | h
      · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - A), min_eq_right h, mul_one,
          max_eq_left (mul_le_of_le_one_right hr.le h)]
      · rw [min_eq_left h, mul_one, min_eq_right (by linarith : 2 - A ≤ 1),
          max_eq_right (mul_le_of_le_one_right hr.le (by linarith))]
    refine ⟨hm, ?_⟩
    simp only [cornerAngle, hm]
    rw [div_eq_iff hr.ne']
    rcases le_total A 1 with h | h
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - A), min_eq_right h]; ring
    · rw [min_eq_left h, min_eq_right (by linarith : 2 - A ≤ 1)]; ring
  rcases le_total θ (4 * j + 2) with hm | hm
  · obtain ⟨a, t, hmax, hA⟩ := place (θ - 4 * j) ⟨by linarith, by linarith⟩
    refine ⟨(⟨(b, true, c), hc⟩, a, t), ?_⟩
    rw [cornerChart_left, corner, hmax, hA, hi, one_mul, add_sub_cancel, hθu,
      smul_inv_smul₀ hr.ne']
  · obtain ⟨a, t, hmax, hA⟩ := place (4 * j + 4 - θ) ⟨by linarith, by linarith⟩
    refine ⟨(⟨(b, false, c), hc⟩, a, t), ?_⟩
    rw [cornerChart_right, corner, hmax, hA, hi,
      show (4 * j + 4 : ℝ) + -1 * (4 * j + 4 - θ) = θ by ring, hθu, smul_inv_smul₀ hr.ne']

/-- The points of the edge lie on the segment between the centres. -/
theorem exists_corner_segment (x : I) : ∃ q : Corner e × I × I,
    cornerPoint q = (e, x, 0) ∧ cornerChart q = (2 * (x : ℝ), 0) := by
  have hs : scale e e = 1 / 2 := if_pos (.inl rfl)
  have h₁ : G.SameVertex (endDart e true) e := SameVertex.refl G e
  have h₂ : G.SameVertex (endDart e false) (G.σ (G.τ e)) := sameVertex_σ _
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · refine ⟨(⟨(true, true, e), h₁⟩, ⟨2 * x, by linarith [x.2.1], by linarith⟩, 0),
      ?_, ?_⟩
    · rw [cornerPoint_left, hs]
      simp only [Icc.coe_zero, zero_div, Real.toNNReal_zero,
        show (2 * (x : ℝ)) * (1 / 2) = x by ring, projIcc_val]
    · rw [cornerChart_left]
      simp only [Icc.coe_zero, endDart, placeSquare, ↓reduceIte]
      rw [corner_bottom _ _ _ (by linarith [x.2.1]), index_self, Nat.cast_zero, mul_zero,
        angleParam_zero, squareLoop_of_le_zero le_rfl (by norm_num)]
      simp
  · refine ⟨(⟨(false, false, G.σ (G.τ e)), h₂⟩,
      ⟨2 - 2 * x, by linarith [x.2.2], by linarith⟩, 0), ?_, ?_⟩
    · rw [cornerPoint_right, show G.τ (G.σ⁻¹ (G.σ (G.τ e))) = e by simp [G.τ_τ], hs]
      simp only [Icc.coe_zero, zero_div, Real.toNNReal_zero,
        show 1 - (2 - 2 * (x : ℝ)) * (1 / 2) = x by ring, projIcc_val]
    · rw [cornerChart_right]
      simp only [Icc.coe_zero, endDart, placeSquare, Bool.false_eq_true, ↓reduceIte]
      rw [corner_bottom _ _ _ (by linarith [x.2.2]), index_σ_self, Nat.cast_sub (valence_pos _),
        show (4 : ℝ) * ((G.valence (G.τ e) : ℝ) - (1 : ℕ)) + 4 = 4 * G.valence (G.τ e) by
          push_cast; ring, angleParam_of_ge (valence_pos _) (by linarith)]
      simp only [show (4 : ℝ) * G.valence (G.τ e) - 4 * G.valence (G.τ e) + 7 = 7 by ring,
        squareLoop_of_le_seven (show (6 : ℝ) ≤ 7 by norm_num) le_rfl]
      simp

/-- The inner points of the corners at the ends of the edge. -/
def innerCorners (e : G.Dart) : Set (G.Dart × I × NNReal) :=
  {z | 4 * (z.2.2 : ℝ) < 1 ∧ (IsOnEdge e z.1 ∨
    ((∃ b, G.SameVertex (endDart e b) z.1) ∧ 4 * (z.2.1 : ℝ) < 1) ∨
    ((∃ b, G.SameVertex (endDart e b) (G.next z.1)) ∧ 4 * (1 - (z.2.1 : ℝ)) < 1))}

theorem isOpen_innerCorners (e : G.Dart) : IsOpen (innerCorners e) := by
  have h : innerCorners e = {z | 4 * (z.2.2 : ℝ) < 1} ∩
      ((Prod.fst ⁻¹' {d | IsOnEdge e d}) ∪
      ((Prod.fst ⁻¹' {d | ∃ b, G.SameVertex (endDart e b) d}) ∩ {z | 4 * (z.2.1 : ℝ) < 1}) ∪
      ((Prod.fst ⁻¹' {d | ∃ b, G.SameVertex (endDart e b) (G.next d)}) ∩
        {z | 4 * (1 - (z.2.1 : ℝ)) < 1})) := by
    ext z; simp [innerCorners, or_assoc]
  rw [h]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((((isOpen_discrete _).preimage continuous_fst).union
      (((isOpen_discrete _).preimage continuous_fst).inter
        (isOpen_lt (by fun_prop) continuous_const))).union
      (((isOpen_discrete _).preimage continuous_fst).inter
        (isOpen_lt (by fun_prop) continuous_const)))

/-- The inner points are in the chart. -/
theorem innerCorners_subset : innerCorners e ⊆ range (cornerPoint (e := e)) := by
  rintro ⟨d, x, y⟩ ⟨hy, hd⟩
  have hy' : (⟨4 * (y : ℝ), by positivity, hy.le⟩ : I).1 / 4 = y := by simp
  have left : ∀ b, G.SameVertex (endDart e b) d → (x : ℝ) ≤ scale e d →
      (d, x, y) ∈ range (cornerPoint (e := e)) := fun b hb hx => by
    refine ⟨(⟨(b, true, d), hb⟩, ⟨x / scale e d, div_nonneg x.2.1 (scale_pos d).le,
      (div_le_one (scale_pos d)).2 hx⟩, ⟨4 * (y : ℝ), by positivity, hy.le⟩), ?_⟩
    rw [cornerPoint_left, hy', Real.toNNReal_coe]
    simp only [div_mul_cancel₀ _ (scale_pos (e := e) d).ne', projIcc_val]
  have right : ∀ b, G.SameVertex (endDart e b) (G.next d) → 1 - (x : ℝ) ≤ scale e d →
      (d, x, y) ∈ range (cornerPoint (e := e)) := fun b hb hx => by
    refine ⟨(⟨(b, false, G.next d), hb⟩, ⟨(1 - x) / scale e d,
      div_nonneg (by linarith [x.2.2]) (scale_pos d).le,
      (div_le_one (scale_pos d)).2 hx⟩, ⟨4 * (y : ℝ), by positivity, hy.le⟩), ?_⟩
    rw [cornerPoint_right, hy', Real.toNNReal_coe,
      show G.τ (G.σ⁻¹ (G.next d)) = d by simp [next, G.τ_τ]]
    simp only [div_mul_cancel₀ _ (scale_pos (e := e) d).ne', sub_sub_cancel, projIcc_val]
  rcases hd with hd | ⟨⟨b, hb⟩, hx⟩ | ⟨⟨b, hb⟩, hx⟩
  · obtain ⟨b, rfl⟩ := hd.exists_endDart
    have hs : scale e (endDart e b) = 1 / 2 := if_pos (isOnEdge_endDart b)
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · exact left b (SameVertex.refl G _) (by rw [hs]; exact h)
    · refine right (!b) ?_ (by rw [hs]; linarith)
      rw [next, τ_endDart]; exact sameVertex_σ _
  · refine left b hb ?_
    unfold scale; split <;> linarith
  · refine right b hb ?_
    unfold scale; split <;> linarith

/-- The other points of the chart lie where the collapse is fixed. -/
theorem cornerChart_boundary {q : Corner e × I × I} (hq : cornerPoint q ∉ innerCorners e) :
    |(cornerChart q).2| = 1 ∨ (cornerChart q).1 = -1 ∨ (cornerChart q).1 = 3 := by
  obtain ⟨⟨⟨b, s, c⟩, h⟩, a, t⟩ := q
  have hk := valence_pos (endDart e b)
  have hk' : (1 : ℝ) ≤ G.valence (endDart e b) := mod_cast hk
  obtain ⟨hA₁, hA₂⟩ := cornerAngle_mem (p := ((a : ℝ), (t : ℝ))) a.2.1 t.2.1
  have hn : (0 : ℝ) ≤ index (endDart e b) c := Nat.cast_nonneg _
  have hJ : ((index (endDart e b) c : ℕ) : ℝ) + 1 ≤ G.valence (endDart e b) := mod_cast index_lt h
  have ht : Real.toNNReal ((t : ℝ) / 4) = (⟨(t : ℝ) / 4, by linarith [t.2.1]⟩ : NNReal) :=
    Real.toNNReal_of_nonneg _
  suffices hθ : max (a : ℝ) t = 1 ∧ (Corner.start ⟨(b, s, c), h⟩).1 +
      (Corner.start ⟨(b, s, c), h⟩).2 * cornerAngle ((a : ℝ), (t : ℝ)) ∈
      Icc (1 : ℝ) (4 * G.valence (endDart e b) - 1) by
    obtain ⟨hr, hθ⟩ := hθ
    have hs : angleParam (G.valence (endDart e b)) ((Corner.start ⟨(b, s, c), h⟩).1 +
        (Corner.start ⟨(b, s, c), h⟩).2 * cornerAngle ((a : ℝ), (t : ℝ))) ∈ Icc (0 : ℝ) 6 := by
      constructor
      · exact le_of_eq_of_le (by rw [angleParam_of_le le_rfl, sub_self])
          ((strictMono_angleParam hk).monotone hθ.1)
      · exact le_of_le_of_eq ((strictMono_angleParam hk).monotone hθ.2)
          (by rw [angleParam_of_ge hk le_rfl]; ring)
    simp only [cornerChart, corner, hr, one_smul, placeSquare]
    rcases squareLoop_of_mem hs with h' | h'
    · cases b
      · exact .inr (.inr (by simp only [Bool.false_eq_true, ↓reduceIte, h']; norm_num))
      · exact .inr (.inl (by simp only [↓reduceIte, h']))
    · cases b
      · exact .inl (by simpa using h')
      · exact .inl (by simpa using h')
  have top : (t : ℝ) = 1 → max (a : ℝ) t = 1 ∧ 1 ≤ cornerAngle ((a : ℝ), (t : ℝ)) := fun e1 => by
    rw [e1, max_eq_right a.2.2]
    refine ⟨rfl, ?_⟩
    simp only [cornerAngle, max_eq_right a.2.2, div_one]
    linarith [a.2.2]
  by_cases ht1 : (t : ℝ) = 1
  · obtain ⟨hr, hA⟩ := top ht1
    refine ⟨hr, ?_⟩
    unfold Corner.start
    split <;> constructor <;> linarith
  have ht' : (4 : ℝ) * ((t : ℝ) / 4) < 1 := by
    linarith [lt_of_le_of_ne t.2.2 ht1]
  cases s
  · rw [cornerPoint_right, ht, innerCorners, mem_ofPred_eq, not_and] at hq
    have hq' := hq (show (4 : ℝ) * ((t : ℝ) / 4) < 1 from ht')
    push Not at hq'
    obtain ⟨he', -, hx⟩ := hq'
    simp only [scale, if_neg he'] at hx
    have hge := hx ⟨b, by simpa [next, G.τ_τ] using h⟩
    rw [projIcc_of_mem _ ⟨by linarith [a.2.2], by linarith [a.2.1]⟩] at hge
    have ha : (a : ℝ) = 1 := by linarith [a.2.2]
    refine ⟨by rw [ha, max_eq_left t.2.2], ?_⟩
    have hne : (index (endDart e b) c : ℕ) + 2 ≤ G.valence (endDart e b) := by
      by_contra hc
      refine he' ?_
      have : c = G.σ (endDart e b) := index_injective (f := endDart e b) (c := c) h
          (sameVertex_σ _) (by
        rw [index_σ_self]
        have : index (endDart e b) c < G.valence (endDart e b) := index_lt h
        omega)
      rw [this]; simpa using isOnEdge_τ.2 (isOnEdge_endDart (e := e) b)
    have hne' : ((index (endDart e b) c : ℕ) : ℝ) + 2 ≤ G.valence (endDart e b) := mod_cast hne
    simp only [Corner.start, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · rw [cornerPoint_left, ht, innerCorners, mem_ofPred_eq, not_and] at hq
    have hq' := hq (show (4 : ℝ) * ((t : ℝ) / 4) < 1 from ht')
    push Not at hq'
    obtain ⟨he', hx, -⟩ := hq'
    simp only [scale, if_neg he'] at hx
    have hge := hx ⟨b, h⟩
    rw [projIcc_of_mem _ ⟨by linarith [a.2.1], by linarith [a.2.2]⟩] at hge
    have ha : (a : ℝ) = 1 := by linarith [a.2.2]
    refine ⟨by rw [ha, max_eq_left t.2.2], ?_⟩
    have hne : 1 ≤ index (endDart e b) c := Nat.pos_of_ne_zero fun h0 => he' (by
      have : c = endDart e b :=
        index_injective (f := endDart e b) (c := c) h (SameVertex.refl G _) (by rw [h0, index_self])
      rw [this]; exact isOnEdge_endDart b)
    have hne' : (1 : ℝ) ≤ index (endDart e b) c := mod_cast hne
    simp only [Corner.start, ↓reduceIte]
    constructor <;> linarith

end FatGraph

end Surface

end
