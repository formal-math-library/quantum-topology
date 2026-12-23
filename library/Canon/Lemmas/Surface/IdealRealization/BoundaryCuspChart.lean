/-
The chart around the cusps of a glued space of ideal triangles with boundary.
-/
import Canon.Lemmas.Surface.IdealRealization.Double
import Canon.Lemmas.Surface.IdealRealization.CuspHalfModel
import Canon.Lemmas.Surface.IdealRealization.Compactification
import Canon.Lemmas.Surface.IdealRealization.MapSmooth

/-!
# The chart around the cusps of a glued space of ideal triangles with boundary

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
no label is used three times; the sides whose label is used once form the boundary of the glued
space `Surface.IdealRealization side`.  The glued space is a part of its double
(`Surface.IdealRealization.doubleSide`), which has no boundary, and the chart around the cusps
of the double opens a neighbourhood of every cusp of the double up to a disc.  A cusp of the
glued space in its interior is a cusp of the double all of whose corners are corners of the
original triangles.  A cusp on the boundary is a cusp of the double half of whose corners are
corners of the original triangles, and these are sent to half of the disc.

This file turns every such half-disc onto the right half of a disc centred on the imaginary
axis.  The result is a map `Surface.IdealRealization.bCuspMapC` from the glued space to the
complex plane which, on the neighbourhood `Surface.IdealRealization.cuspDomain side` of the
cusps, is injective, takes its values in the closed right half-plane, and sends the boundary to
the imaginary axis.

## Main definitions

* `Surface.IdealRealization.toDouble side`: the inclusion of the glued space into its double.
* `Surface.IdealRealization.doublePerm hs`: the permutation of the corners of the double.
* `Surface.IdealRealization.bCuspCentre hs c`, `Surface.IdealRealization.cuspTurn hs c`: the
  centre of the disc or half-disc of the cusp of the corner `c`, and the turn applied to it.
* `Surface.IdealRealization.bCuspMapC hs`: the chart around the cusps.

## Main statements

* `Surface.IdealRealization.bCuspMapC_mk_of_norm_lt`: the chart near a vertex of a triangle.
* `Surface.IdealRealization.re_bCuspMapC_nonneg`, `re_bCuspMapC_eq_zero`: the chart takes its
  values in the right half-plane and sends the boundary to the imaginary axis.
* `Surface.IdealRealization.injOn_bCuspMapC`: the chart is injective on its domain.
* `Surface.IdealRealization.exists_bCuspMapC_eq`: the image of the chart.
-/

open Complex Function Topology Set

noncomputable section

namespace Surface

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-! ### The inclusion into the double -/

/-- The inclusion of a glued space of ideal triangles into its double. -/
def toDouble (side : F → Fin 3 → E) :
    IdealRealization side → IdealRealization (doubleSide side) :=
  map Sum.inl Sum.inl_injective Sum.inl fun _ _ => rfl

/-- The inclusion into the double sends a point of the triangle `f` to the same point of the
first copy of `f`. -/
@[simp] theorem toDouble_mk (f : F) (x : idealTriangle) :
    toDouble side (mk side f x) = mk (doubleSide side) (Sum.inl f) x :=
  rfl

/-- The inclusion into the double is injective. -/
theorem injective_toDouble (hs : SideLeTwo side) : Injective (toDouble side) := by
  intro z z' h
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨g, y, rfl⟩ := exists_rep z'
  rw [toDouble_mk, toDouble_mk, mk_eq_mk_iff (sideLeTwo_doubleSide hs)] at h
  rcases h with ⟨hfg, rfl⟩ | ⟨k, l, hne, he, rest⟩
  · rw [Sum.inl_injective hfg]
  · refine mk_eq_mk_of_glued ⟨k, l, fun e => hne ?_, Sum.inl_injective he, rest⟩
    exact congrArg (fun c : F × Fin 3 => ((Sum.inl c.1 : F ⊕ F), c.2)) e

/-- The inclusion into the double keeps the distance to the nearest vertex. -/
theorem cuspRadius_toDouble (z : IdealRealization side) :
    cuspRadius (doubleSide side) (toDouble side z) = cuspRadius side z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rfl

/-- A point lies in the domain of the charts around the cusps exactly when its image in the
double does. -/
theorem toDouble_mem_cuspDomain_iff {z : IdealRealization side} :
    toDouble side z ∈ cuspDomain (doubleSide side) ↔ z ∈ cuspDomain side := by
  change cuspRadius (doubleSide side) (toDouble side z) < 1 / 4 ↔ cuspRadius side z < 1 / 4
  rw [cuspRadius_toDouble]

/-! ### The centres and the turns of the cusps -/

section Chart

variable [Finite F] (hs : SideLeTwo side)

/-- The permutation of the corners of the double of a family of glued ideal triangles. -/
def doublePerm : Equiv.Perm ((F ⊕ F) × Fin 3) :=
  cornerPerm (sideLeTwo_doubleSide hs) (not_isBoundarySide_doubleSide hs)

omit [Finite F] in
/-- The mirror image is a reflection of the permutation of the corners of the double. -/
theorem isReflection_doublePerm :
    CuspCycle.IsReflection (doublePerm hs) mirrorCorner (leftCorners F) :=
  isReflection_cornerPerm_doubleSide hs _ _

open Classical in
/-- The turn applied to the disc of the cusp of the corner `c` of the double: for a cusp on the
boundary, the turn that brings the half-disc of the original triangles onto the right
half-disc; for the other cusps, no turn. -/
def cuspTurn (c : (F ⊕ F) × Fin 3) : ℂ :=
  if CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c then
    -I * exp (-(((2 * Real.pi * CuspCycle.idx (doublePerm hs)
      (CuspCycle.origin (doublePerm hs) mirrorCorner (leftCorners F) c) /
        CuspCycle.per (doublePerm hs) c : ℝ) : ℂ) * I))
  else 1

open Classical in
/-- The centre of the disc or half-disc of the cusp of the corner `c` of the double: a point of
the imaginary axis for a cusp on the boundary, the centre `Surface.cuspCentre` of the cusp
otherwise. -/
def bCuspCentre (c : (F ⊕ F) × Fin 3) : ℂ :=
  if CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c then
    ⟨0, 3 * CuspCycle.label (doublePerm hs) c⟩
  else cuspCentre (CuspCycle.label (doublePerm hs) c)

variable {hs}

/-- Two corners of the double at the same cusp have the same turn. -/
theorem cuspTurn_congr {c c' : (F ⊕ F) × Fin 3}
    (h : CuspCycle.base (doublePerm hs) c = CuspCycle.base (doublePerm hs) c') :
    cuspTurn hs c = cuspTurn hs c' := by
  unfold cuspTurn
  rw [CuspCycle.isMixed_congr h, CuspCycle.origin_congr h, CuspCycle.per_eq_of_base_eq _ h]

/-- Two corners of the double at the same cusp have the same centre. -/
theorem bCuspCentre_congr {c c' : (F ⊕ F) × Fin 3}
    (h : CuspCycle.base (doublePerm hs) c = CuspCycle.base (doublePerm hs) c') :
    bCuspCentre hs c = bCuspCentre hs c' := by
  unfold bCuspCentre
  rw [CuspCycle.isMixed_congr h, (CuspCycle.label_eq_iff_base_eq _).2 h]

variable (hs)

/-- The turn of a cusp is a complex number of modulus `1`. -/
@[simp] theorem norm_cuspTurn (c : (F ⊕ F) × Fin 3) : ‖cuspTurn hs c‖ = 1 := by
  unfold cuspTurn
  split_ifs
  · rw [norm_mul, norm_neg, norm_I, one_mul, ← neg_mul, ← Complex.ofReal_neg,
      norm_exp_ofReal_mul_I]
  · exact norm_one

/-- The turn of a cusp is not zero. -/
theorem cuspTurn_ne_zero (c : (F ⊕ F) × Fin 3) : cuspTurn hs c ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cuspTurn]
  exact one_ne_zero

/-- The imaginary part of the centre of a cusp is three times the label of the cusp. -/
@[simp] theorem im_bCuspCentre (c : (F ⊕ F) × Fin 3) :
    (bCuspCentre hs c).im = 3 * CuspCycle.label (doublePerm hs) c := by
  unfold bCuspCentre
  split_ifs <;> rfl

/-- The centre of a cusp lies in the closed right half-plane. -/
theorem re_bCuspCentre_nonneg (c : (F ⊕ F) × Fin 3) : 0 ≤ (bCuspCentre hs c).re := by
  unfold bCuspCentre
  split_ifs
  · exact le_rfl
  · rw [cuspCentre_re]
    exact zero_le_one

omit [Finite F] in
/-- The corner at the first vertex of a boundary side follows its mirror image: its cusp is on
the boundary. -/
theorem doublePerm_mirrorCorner_of_isBoundarySide {f : F} {j : Fin 3}
    (h : IsBoundarySide side f j) :
    doublePerm hs (mirrorCorner (Sum.inl f, j)) = (Sum.inl f, j) := by
  have h' : IsBoundarySide side f (1 - (1 - j)) := by rwa [sub_sub_cancel]
  change cornerPerm _ _ (Sum.inr f, 1 - j) = (Sum.inl f, j)
  rw [cornerPerm_doubleSide_inr_of_boundary hs _ _ h', sub_sub_cancel]

omit [Finite F] in
/-- The cusp at the first vertex of a boundary side is a cusp on the boundary: its cycle of
corners of the double is mixed. -/
theorem isMixed_of_isBoundarySide {f : F} {j : Fin 3} (h : IsBoundarySide side f j) :
    CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl f, j) :=
  ⟨_, rfl, inl_mem_leftCorners f j, doublePerm_mirrorCorner_of_isBoundarySide hs h⟩

/-- The centres of two different cusps are at distance at least `3`. -/
theorem three_le_norm_bCuspCentre_sub {c c' : (F ⊕ F) × Fin 3}
    (h : CuspCycle.label (doublePerm hs) c ≠ CuspCycle.label (doublePerm hs) c') :
    3 ≤ ‖bCuspCentre hs c - bCuspCentre hs c'‖ := by
  have h3 := three_le_norm_cuspCentre_sub h
  have h1 : (bCuspCentre hs c - bCuspCentre hs c').im =
      (cuspCentre (CuspCycle.label (doublePerm hs) c) -
        cuspCentre (CuspCycle.label (doublePerm hs) c')).im := by
    rw [sub_im, sub_im, im_bCuspCentre, im_bCuspCentre, cuspCentre_im, cuspCentre_im]
  have h2 : (cuspCentre (CuspCycle.label (doublePerm hs) c) -
      cuspCentre (CuspCycle.label (doublePerm hs) c')).re = 0 := by
    rw [sub_re, cuspCentre_re, cuspCentre_re, sub_self]
  have h4 : ‖cuspCentre (CuspCycle.label (doublePerm hs) c) -
      cuspCentre (CuspCycle.label (doublePerm hs) c')‖ =
      |(cuspCentre (CuspCycle.label (doublePerm hs) c) -
        cuspCentre (CuspCycle.label (doublePerm hs) c')).im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h2]
    simp [Real.sqrt_sq_eq_abs]
  rw [h4, ← h1] at h3
  exact h3.trans (abs_im_le_norm _)

/-- On a cusp on the boundary, the turned model chart of the cusp of the double is the model
chart turned by a quarter, with the corners counted from the origin of the cycle. -/
theorem cuspTurn_mul_cuspModel {c : (F ⊕ F) × Fin 3}
    (hc : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c) (w : ℂ) :
    cuspTurn hs c * cuspModel (CuspCycle.per (doublePerm hs) c)
        (CuspCycle.idx (doublePerm hs) c) w =
      -I * cuspModel (CuspCycle.per (doublePerm hs) c)
        (CuspCycle.pos (doublePerm hs) mirrorCorner (leftCorners F) c) w := by
  unfold cuspTurn
  rw [if_pos hc, cuspModel_eq_of_modEq (CuspCycle.per_pos _ c) hc.idx_modEq w, cuspModel_add,
    mul_assoc, ← mul_assoc (exp _), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The corners of a cycle through a corner of the original triangles that is not at a cusp on
the boundary are corners of the original triangles. -/
theorem mem_leftCorners_of_not_isMixed {c c' : (F ⊕ F) × Fin 3} (hc : c ∈ leftCorners F)
    (hm : ¬ CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c)
    (hb : CuspCycle.base (doublePerm hs) c' = CuspCycle.base (doublePerm hs) c) :
    c' ∈ leftCorners F := by
  by_contra h'
  exact hm ((isReflection_doublePerm hs).exists_origin hc h' hb)

/-! ### The chart -/

open Classical in
/-- The map of the plane that moves the disc around the centre of every cusp of the double onto
the disc around the new centre of that cusp, with the turn of that cusp. -/
def cuspFix (w : ℂ) : ℂ :=
  if h : ∃ c : (F ⊕ F) × Fin 3,
      ‖w - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4 then
    bCuspCentre hs h.choose +
      cuspTurn hs h.choose * (w - cuspCentre (CuspCycle.label (doublePerm hs) h.choose))
  else w

/-- On the disc around the centre of the cusp of the corner `c`, the map
`Surface.IdealRealization.cuspFix` turns the disc about its centre by the turn of this cusp and
moves the centre to the new centre of the cusp. -/
theorem cuspFix_eq {w : ℂ} {c : (F ⊕ F) × Fin 3}
    (h : ‖w - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4) :
    cuspFix hs w = bCuspCentre hs c +
      cuspTurn hs c * (w - cuspCentre (CuspCycle.label (doublePerm hs) c)) := by
  have hex : ∃ c : (F ⊕ F) × Fin 3,
      ‖w - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4 := ⟨c, h⟩
  have hl : CuspCycle.label (doublePerm hs) hex.choose = CuspCycle.label (doublePerm hs) c := by
    by_contra hne
    have h3 := three_le_norm_cuspCentre_sub hne
    have h4 := norm_sub_le (w - cuspCentre (CuspCycle.label (doublePerm hs) c))
      (w - cuspCentre (CuspCycle.label (doublePerm hs) hex.choose))
    rw [sub_sub_sub_cancel_left] at h4
    linarith [hex.choose_spec]
  have hb := (CuspCycle.label_eq_iff_base_eq _).1 hl
  unfold cuspFix
  rw [dif_pos hex, hl, cuspTurn_congr hb, bCuspCentre_congr hb]

variable [Nonempty F]

/-- **The chart around the cusps** of a glued space of ideal triangles, possibly with boundary,
with values in the complex plane: the chart around the cusps of the double, with the half-disc
of every cusp on the boundary turned onto a right half-disc centred on the imaginary axis. -/
def bCuspMapC (z : IdealRealization side) : ℂ :=
  cuspFix hs (cuspMapC (sideLeTwo_doubleSide hs) (not_isBoundarySide_doubleSide hs)
    (toDouble side z))

/-- The chart around the cusps at a point near the vertex `i` of the triangle `f`. -/
theorem bCuspMapC_mk_of_norm_lt {f : F} {x : idealTriangle} {i : Fin 3}
    (h : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4) :
    bCuspMapC hs (mk side f x) = bCuspCentre hs (Sum.inl f, i) + cuspTurn hs (Sum.inl f, i) *
      cuspModel (CuspCycle.per (doublePerm hs) (Sum.inl f, i))
        (CuspCycle.idx (doublePerm hs) (Sum.inl f, i)) (cornerCoord i x) := by
  have e := cuspFun_of_norm_lt (sideLeTwo_doubleSide hs) (not_isBoundarySide_doubleSide hs)
    (f := Sum.inl f) h
  change cuspFix hs (cuspFun _ _ (Sum.inl f) x) = _
  rw [e]
  change cuspFix hs (cuspCentre (CuspCycle.label (doublePerm hs) (Sum.inl f, i)) +
    cuspModel (CuspCycle.per (doublePerm hs) (Sum.inl f, i))
      (CuspCycle.idx (doublePerm hs) (Sum.inl f, i)) (cornerCoord i x)) = _
  rw [cuspFix_eq hs (c := (Sum.inl f, i)) (by
    rw [add_sub_cancel_left, norm_cuspModel]
    exact h), add_sub_cancel_left]

omit [Nonempty F] in
/-- The centre of a cusp on the boundary lies on the imaginary axis. -/
theorem re_bCuspCentre_of_isMixed {c : (F ⊕ F) × Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) c) :
    (bCuspCentre hs c).re = 0 := by
  unfold bCuspCentre
  rw [if_pos hm]

/-- The chart around the cusps near a vertex in the interior of the glued space: the chart of
the double. -/
theorem bCuspMapC_mk_of_not_isMixed {f : F} {x : idealTriangle} {i : Fin 3}
    (h : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4)
    (hm : ¬ CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl f, i)) :
    bCuspMapC hs (mk side f x) = cuspCentre (CuspCycle.label (doublePerm hs) (Sum.inl f, i)) +
      cuspModel (CuspCycle.per (doublePerm hs) (Sum.inl f, i))
        (CuspCycle.idx (doublePerm hs) (Sum.inl f, i)) (cornerCoord i x) := by
  rw [bCuspMapC_mk_of_norm_lt hs h]
  unfold bCuspCentre cuspTurn
  rw [if_neg hm, if_neg hm, one_mul]

/-- The chart around the cusps near a vertex on the boundary of the glued space: the model
chart of a cusp on the boundary. -/
theorem bCuspMapC_mk_of_isMixed {f : F} {x : idealTriangle} {i : Fin 3}
    (h : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4)
    (hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl f, i)) :
    bCuspMapC hs (mk side f x) = bCuspCentre hs (Sum.inl f, i) +
      -I * cuspModel (CuspCycle.per (doublePerm hs) (Sum.inl f, i))
        (CuspCycle.pos (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl f, i))
        (cornerCoord i x) := by
  rw [bCuspMapC_mk_of_norm_lt hs h, cuspTurn_mul_cuspModel hs hm]

/-- **The chart around the cusps takes its values in the closed right half-plane** on its
domain. -/
theorem re_bCuspMapC_nonneg {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    0 ≤ (bCuspMapC hs z).re := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  by_cases hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F) (Sum.inl f, i)
  · rw [bCuspMapC_mk_of_isMixed hs hi hm, add_re, re_bCuspCentre_of_isMixed hs hm, zero_add]
    exact re_neg_I_mul_cuspModel_nonneg ((isReflection_doublePerm hs).even_per hm)
      (((isReflection_doublePerm hs).mem_iff_two_mul_pos_lt hm).1 (inl_mem_leftCorners f i))
      (arg_cornerCoord_nonneg x.2 i) (arg_cornerCoord_le x.2 i)
  · rw [bCuspMapC_mk_of_not_isMixed hs hi hm, add_re, cuspCentre_re]
    have h1 := abs_re_le_norm (cuspModel (CuspCycle.per (doublePerm hs) (Sum.inl f, i))
      (CuspCycle.idx (doublePerm hs) (Sum.inl f, i)) (cornerCoord i x))
    rw [norm_cuspModel] at h1
    have h2 := (abs_le.1 h1).1
    linarith

/-- A point of the domain of the chart around the cusps is at distance `cuspRadius` from the
centre of one of the cusps. -/
theorem exists_norm_bCuspMapC_sub {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    ∃ c : F × Fin 3, ‖bCuspMapC hs z - bCuspCentre hs (Sum.inl c.1, c.2)‖ =
      cuspRadius side z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  refine ⟨(f, i), ?_⟩
  rw [bCuspMapC_mk_of_norm_lt hs hi, add_sub_cancel_left, norm_mul, norm_cuspTurn, one_mul,
    norm_cuspModel, cuspRadius_mk, cuspRadiusFun_eq x.2 hi]

/-- A point of the domain of the chart around the cusps that goes to a point at distance less
than `1` from the centre of a cusp is at distance `cuspRadius` from that centre. -/
theorem norm_bCuspMapC_sub_eq {z : IdealRealization side} (hz : z ∈ cuspDomain side)
    {c : (F ⊕ F) × Fin 3} (h : ‖bCuspMapC hs z - bCuspCentre hs c‖ < 1) :
    ‖bCuspMapC hs z - bCuspCentre hs c‖ = cuspRadius side z := by
  obtain ⟨c', hc'⟩ := exists_norm_bCuspMapC_sub hs hz
  have hlt : cuspRadius side z < 1 / 4 := hz
  by_cases hl : CuspCycle.label (doublePerm hs) c =
      CuspCycle.label (doublePerm hs) (Sum.inl c'.1, c'.2)
  · rw [bCuspCentre_congr ((CuspCycle.label_eq_iff_base_eq _).1 hl), hc']
  · exfalso
    have h3 := three_le_norm_bCuspCentre_sub hs hl
    have h4 := norm_sub_le (bCuspMapC hs z - bCuspCentre hs (Sum.inl c'.1, c'.2))
      (bCuspMapC hs z - bCuspCentre hs c)
    rw [sub_sub_sub_cancel_left] at h4
    linarith

omit [Nonempty F] in
/-- The map that moves the discs of the cusps is injective on the union of these discs. -/
theorem injOn_cuspFix : InjOn (cuspFix hs) {w | ∃ c : (F ⊕ F) × Fin 3,
    ‖w - cuspCentre (CuspCycle.label (doublePerm hs) c)‖ < 1 / 4} := by
  rintro w ⟨c, hc⟩ w' ⟨c', hc'⟩ h
  rw [cuspFix_eq hs hc, cuspFix_eq hs hc'] at h
  by_cases hl : CuspCycle.label (doublePerm hs) c = CuspCycle.label (doublePerm hs) c'
  · have hb := (CuspCycle.label_eq_iff_base_eq _).1 hl
    rw [bCuspCentre_congr hb, cuspTurn_congr hb, hl] at h
    have h1 := mul_left_cancel₀ (cuspTurn_ne_zero hs c') (add_left_cancel h)
    exact sub_left_injective h1
  · exfalso
    have h3 := three_le_norm_bCuspCentre_sub hs hl
    have h4 : bCuspCentre hs c - bCuspCentre hs c' =
        cuspTurn hs c' * (w' - cuspCentre (CuspCycle.label (doublePerm hs) c')) -
          cuspTurn hs c * (w - cuspCentre (CuspCycle.label (doublePerm hs) c)) := by
      linear_combination h
    rw [h4] at h3
    have h5 := norm_sub_le
      (cuspTurn hs c' * (w' - cuspCentre (CuspCycle.label (doublePerm hs) c')))
      (cuspTurn hs c * (w - cuspCentre (CuspCycle.label (doublePerm hs) c)))
    rw [norm_mul, norm_mul, norm_cuspTurn, norm_cuspTurn, one_mul, one_mul] at h5
    linarith

/-- **The chart around the cusps is injective on its domain.** -/
theorem injOn_bCuspMapC : InjOn (bCuspMapC hs) (cuspDomain side) := by
  intro z hz z' hz' h
  have h1 := injOn_cuspFix hs
    (exists_norm_cuspMapC_sub_lt (sideLeTwo_doubleSide hs) (not_isBoundarySide_doubleSide hs)
      (toDouble side z))
    (exists_norm_cuspMapC_sub_lt (sideLeTwo_doubleSide hs) (not_isBoundarySide_doubleSide hs)
      (toDouble side z')) h
  exact injective_toDouble hs (injOn_cuspMapC _ _ (toDouble_mem_cuspDomain_iff.2 hz)
    (toDouble_mem_cuspDomain_iff.2 hz') h1)

/-- **The image of the chart around the cusps.**  Every complex number of the closed right
half-plane at distance less than `1 / 4` from the centre of a cusp of the glued space, other
than the centre, is the image of a point of the domain of the chart. -/
theorem exists_bCuspMapC_eq (c₀ : F × Fin 3) {v : ℂ}
    (hv : v ≠ bCuspCentre hs (Sum.inl c₀.1, c₀.2))
    (hlt : ‖v - bCuspCentre hs (Sum.inl c₀.1, c₀.2)‖ < 1 / 4) (hre : 0 ≤ v.re) :
    ∃ z ∈ cuspDomain side, bCuspMapC hs z = v := by
  have hc₀ : ((Sum.inl c₀.1 : F ⊕ F), c₀.2) ∈ leftCorners F := inl_mem_leftCorners _ _
  have hv' : v - bCuspCentre hs (Sum.inl c₀.1, c₀.2) ≠ 0 := sub_ne_zero.2 hv
  by_cases hm : CuspCycle.IsMixed (doublePerm hs) mirrorCorner (leftCorners F)
      (Sum.inl c₀.1, c₀.2)
  · -- a cusp on the boundary
    have hre' : 0 ≤ (v - bCuspCentre hs (Sum.inl c₀.1, c₀.2)).re := by
      rw [sub_re, re_bCuspCentre_of_isMixed hs hm, sub_zero]
      exact hre
    obtain ⟨k, hk, w, hw, hw0, hw1, hmodel⟩ := exists_neg_I_mul_cuspModel_eq
      ((isReflection_doublePerm hs).even_per hm) (CuspCycle.per_pos _ _) hv' hre'
    obtain ⟨c', hb', hpos'⟩ := hm.exists_pos_eq (k := k) (by omega)
    have hm' := (CuspCycle.isMixed_congr hb').2 hm
    have hper' := CuspCycle.per_eq_of_base_eq _ hb'
    have hc' : c' ∈ leftCorners F :=
      ((isReflection_doublePerm hs).mem_iff_two_mul_pos_lt hm').2 (by rw [hpos', hper']; exact hk)
    obtain ⟨f', i', rfl⟩ := exists_eq_inl_of_mem_leftCorners hc'
    have hwn : ‖w‖ < 1 / 4 := by rw [hw]; exact hlt
    have hw' : w ≠ 0 := by
      rw [← norm_ne_zero_iff, hw]
      exact norm_ne_zero_iff.2 hv'
    obtain ⟨x, hx⟩ := exists_cornerCoord_eq i' hw' hw0 hw1 hwn
    have hr : ‖cornerCoord i' (x : Fin 3 → ℝ)‖ < 1 / 4 := by rw [hx]; exact hwn
    refine ⟨mk side f' x, mk_mem_cuspDomain_iff.2 ⟨i', hr⟩, ?_⟩
    rw [bCuspMapC_mk_of_isMixed hs hr hm', hx, hpos', hper', bCuspCentre_congr hb', hmodel]
    ring
  · -- a cusp in the interior
    have hctr : bCuspCentre hs (Sum.inl c₀.1, c₀.2) =
        cuspCentre (CuspCycle.label (doublePerm hs) (Sum.inl c₀.1, c₀.2)) := by
      unfold bCuspCentre
      rw [if_neg hm]
    obtain ⟨n, hn, w, hw, hw0, hw1, hmodel⟩ :=
      exists_cuspModel_eq (CuspCycle.per_pos (doublePerm hs) (Sum.inl c₀.1, c₀.2)) hv'
    have hb' : CuspCycle.base (doublePerm hs)
        ((doublePerm hs)^[n] (CuspCycle.base (doublePerm hs) (Sum.inl c₀.1, c₀.2))) =
        CuspCycle.base (doublePerm hs) (Sum.inl c₀.1, c₀.2) := by
      rw [CuspCycle.base_iterate, CuspCycle.base_base]
    have hidx := CuspCycle.idx_iterate_base (doublePerm hs) (Sum.inl c₀.1, c₀.2) hn
    obtain ⟨f', i', hc'⟩ := exists_eq_inl_of_mem_leftCorners
      (mem_leftCorners_of_not_isMixed hs hc₀ hm hb')
    rw [hc'] at hb' hidx
    have hm' := mt (CuspCycle.isMixed_congr hb').1 hm
    have hper' := CuspCycle.per_eq_of_base_eq _ hb'
    have hwn : ‖w‖ < 1 / 4 := by rw [hw]; exact hlt
    have hw' : w ≠ 0 := by
      rw [← norm_ne_zero_iff, hw]
      exact norm_ne_zero_iff.2 hv'
    obtain ⟨x, hx⟩ := exists_cornerCoord_eq i' hw' hw0 hw1 hwn
    have hr : ‖cornerCoord i' (x : Fin 3 → ℝ)‖ < 1 / 4 := by rw [hx]; exact hwn
    refine ⟨mk side f' x, mk_mem_cuspDomain_iff.2 ⟨i', hr⟩, ?_⟩
    rw [bCuspMapC_mk_of_not_isMixed hs hr hm', hx, hidx, hper',
      (CuspCycle.label_eq_iff_base_eq _).2 hb', hmodel, ← hctr]
    ring

end Chart

end IdealRealization

end Surface
