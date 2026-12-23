/-
The fat map between the dual graphs of two triangulations which differ by a flip.
-/
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.Surface.FatGraph.CornerTransfer
import Canon.Lemmas.Surface.FatGraph.Flip

/-!
# The dual graphs of a diagonal exchange

At a diagonal exchange the dual graphs differ by a flip, and the fat map of the flip is homotopic
to the identity in the surface: a corner keeps the pair of its first side, and the lifted face of
an old corner of the square has as centre that of the new face whose diagonal replaces its own.

* `FareySet.IdealTriangulation.oldCorner`: the six corners of the two old faces of the square.
* `FareySet.IdealTriangulation.flipImage`: a map of corners moving those by a map of their
  indices.
* `FareySet.IdealTriangulation.IsFlip.transfers`: the dual graphs transfer.
-/

noncomputable section

open Filter

namespace FareySet

namespace IdealTriangulation

open Surface Surface.FatGraph

variable {S : Type*} [TopologicalSpace S] {Γ : Type*} {C : Type*} [Group Γ] [CircularOrder C]
  [MulAction Γ C] {E : Type*} [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The corners of the two faces into which the diagonal `b d` cuts the square `a b c d`, those
of index `0` having the diagonal as first side. -/
def oldCorner (a b c d : C) (s : Bool) (i : Fin 3) : C × C × C :=
  rotCorner^[i.val] (if s then (d, b, c) else (b, d, a))

omit [CircularOrder C] in
/-- The corner after the old corner of index `i` is that of index `i + 1`. -/
theorem rotCorner_oldCorner (a b c d : C) (s : Bool) (i : Fin 3) :
    rotCorner (oldCorner a b c d s i) = oldCorner a b c d s (i + 1) := by
  fin_cases i <;> cases s <;> rfl

/-- The new corner with the same first side as an old one, on the indices. -/
def movedIndex (q : Bool × Fin 3) : Bool × Fin 3 :=
  if q.2 = 1 then (!q.1, 2) else if q.2 = 2 then (q.1, 1) else (q.1, 0)

/-- The correspondence of the indices is a bijection. -/
theorem movedIndex_bijective : Function.Bijective movedIndex := by
  decide

open Classical in
/-- The translates of the old corners of the square go to those of the new ones by the map `f` of
the indices; the other triples stay. -/
def flipImage (Γ : Type*) [Group Γ] [MulAction Γ C] (f : Bool × Fin 3 → Bool × Fin 3)
    (a b c d : C) (w : C × C × C) : C × C × C :=
  if h : ∃ q : Γ × Bool × Fin 3, w = q.1 • oldCorner a b c d q.2.1 q.2.2 then
    h.choose.1 • newCorner a b c d (f h.choose.2).1 (f h.choose.2).2
  else w

namespace Realisation

variable {U : IdealTriangulation Γ p cusp ι} (R : Realisation U)

/-- The dart of a corner given as a triple. -/
abbrev dartAt (w : C × C × C) : R.graph.Dart :=
  R.dart w.1 w.2.1 w.2.2

/-- The centre of the lifted face of a corner given as a triple. -/
abbrev centreAt (w : C × C × C) : E :=
  R.centre w.1 w.2.1 w.2.2

end Realisation

/-- A triple is a corner of a labelling. -/
abbrev IsCornerAt (label : Sym2 C → Option ι) (w : C × C × C) : Prop :=
  IsCorner label w.1 w.2.1 w.2.2

variable [IsFareyAction Γ C] {T T' : IdealTriangulation Γ p cusp ι} {k : ι} {a b c d : C}

namespace IsFlippableSquare

variable (h : T.IsFlippableSquare k a b c d)
include h

/-- The translates of the old corners are corners. -/
theorem isCornerAt_smul_oldCorner (g : Γ) (s : Bool) (i : Fin 3) :
    IsCornerAt T.label (g • oldCorner a b c d s i) := by
  obtain ⟨f₁, f₂⟩ := h.1.sbtw_faces
  obtain ⟨⟨-, -, e1, e2, e3, e4, e5⟩, -⟩ := id h
  have e5' : T.IsEdge s(d, b) := by rw [Sym2.eq_swap]; exact e5
  have o₁ : IsCorner T.label b d a := ⟨f₂.cyclic_right, e5, e4, e1⟩
  have o₂ : IsCorner T.label d b c := ⟨f₁.cyclic_right, e5', e2, e3⟩
  refine isCorner_smul T.label_smul g ?_
  cases s <;> fin_cases i
  exacts [o₁, o₁.rotate, o₁.rotate.rotate, o₂, o₂.rotate, o₂.rotate.rotate]

omit [IsFareyAction Γ C] in
/-- The first side of an old corner is a lift of the exchanged edge only for the index `0`. -/
theorem label_fst_smul_oldCorner (g : Γ) (s : Bool) (i : Fin 3) :
    T.label s((g • oldCorner a b c d s i).1, (g • oldCorner a b c d s i).2.1) = some k ↔ i = 0 := by
  obtain ⟨-, hk, n1, n2, n3, n4⟩ := id h
  have hk' : T.label s(d, b) = some k := by rw [Sym2.eq_swap]; exact hk
  simp only [Prod.smul_fst, Prod.smul_snd, T.label_smul_mk]
  cases s <;> fin_cases i <;> simp [oldCorner, rotCorner, hk, hk', n1, n2, n3, n4]

omit h [CircularOrder C] [IsFareyAction Γ C] in
/-- Equal translates of old corners stay so after one step round the faces. -/
theorem oldCorner_shift {g g' : Γ} {s s' : Bool} {i i' : Fin 3}
    (e : g • oldCorner a b c d s i = g' • oldCorner a b c d s' i') (j : Fin 3) :
    g • oldCorner a b c d s (i + j) = g' • oldCorner a b c d s' (i' + j) := by
  have step : ∀ {i i' : Fin 3}, g • oldCorner a b c d s i = g' • oldCorner a b c d s' i' →
      g • oldCorner a b c d s (i + 1) = g' • oldCorner a b c d s' (i' + 1) := fun {i i'} e => by
    have := congrArg rotCorner e
    rwa [rotCorner_smul, rotCorner_smul, rotCorner_oldCorner, rotCorner_oldCorner] at this
  fin_cases j
  · simpa using e
  · exact step e
  · simpa [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl] using step (step e)

/-- The translates of the old corners are all different. -/
theorem oldCorner_inj {g g' : Γ} {s s' : Bool} {i i' : Fin 3}
    (e : g • oldCorner a b c d s i = g' • oldCorner a b c d s' i') : g = g' ∧ s = s' ∧ i = i' := by
  have e₀ := oldCorner_shift e (-i)
  rw [add_neg_cancel] at e₀
  have hi : i' + -i = 0 := by
    have k₁ := (h.label_fst_smul_oldCorner g s 0).2 rfl
    rw [e₀] at k₁
    exact (h.label_fst_smul_oldCorner g' s' _).1 k₁
  rw [hi] at e₀
  have hbd : b ≠ d := fun e' => by
    have := h.isCornerAt_smul_oldCorner 1 false 0
    simp only [one_smul] at this
    exact this.ne_fst_snd e'
  have hs : s = s' := by
    have h₁ := congrArg Prod.fst e₀
    have h₂ := congrArg (fun t : C × C × C => t.2.1) e₀
    cases s <;> cases s' <;> try rfl
    · change g • b = g' • d at h₁
      change g • d = g' • b at h₂
      exact absurd (eq_of_smul_eq_of_smul_eq (g := g'⁻¹ * g)
        (by rw [mul_smul, h₁, inv_smul_smul]) (by rw [mul_smul, h₂, inv_smul_smul])) hbd
    · change g • d = g' • b at h₁
      change g • b = g' • d at h₂
      exact absurd (eq_of_smul_eq_of_smul_eq (g := g'⁻¹ * g)
        (by rw [mul_smul, h₂, inv_smul_smul]) (by rw [mul_smul, h₁, inv_smul_smul])) hbd
  subst hs
  refine ⟨?_, rfl, (neg_neg i ▸ eq_neg_of_add_eq_zero_left hi).symm⟩
  have h₁ := congrArg Prod.fst e₀
  have h₂ := congrArg (fun t : C × C × C => t.2.1) e₀
  have hne : (oldCorner a b c d s 0).1 ≠ (oldCorner a b c d s 0).2.1 := by
    cases s
    exacts [hbd, hbd.symm]
  exact (inv_mul_eq_one.1 (IsFareyAction.eq_one_of_smul_eq (g'⁻¹ * g) _ _ hne
    (by rw [mul_smul]; exact inv_smul_eq_iff.2 h₁)
    (by rw [mul_smul]; exact inv_smul_eq_iff.2 h₂))).symm

/-- The translates of the old corners are no corners after the exchange. -/
theorem not_isCornerAt_flipLabel_oldCorner (g : Γ) (s : Bool) (i : Fin 3) :
    ¬ IsCornerAt (T.flipLabel k a c) (g • oldCorner a b c d s i) := by
  intro hc
  have key : (T.flipLabel k a c s(g • b, g • d)).isSome := by
    cases s <;> fin_cases i
    · exact hc.2.1
    · exact hc.2.2.2
    · exact hc.2.2.1
    · rw [Sym2.eq_swap]; exact hc.2.1
    · rw [Sym2.eq_swap]; exact hc.2.2.2
    · rw [Sym2.eq_swap]; exact hc.2.2.1
  have hk : T.label s(g • b, g • d) = some k := by rw [T.label_smul_mk]; exact h.2.1
  rcases (h.isSome_flipLabel_iff _).1 key with ⟨g', e⟩ | ⟨-, hn⟩
  · refine h.not_isEdge_smul g' ?_
    rw [← e]
    exact (T.isEdge_smul_iff g).2 h.1.2.2.2.2.2.2
  · exact hn hk

/-- A corner is a translate of an old corner, or a corner after the exchange as well. -/
theorem isCornerAt_cases {w : C × C × C} (hw : IsCornerAt T.label w) :
    (∃ (g : Γ) (s : Bool) (i : Fin 3), w = g • oldCorner a b c d s i) ∨
      IsCornerAt (T.flipLabel k a c) w := by
  have key : ∀ w, IsCornerAt T.label w → T.label s(w.1, w.2.1) = some k →
      ∃ (g : Γ) (s : Bool), w = g • oldCorner a b c d s 0 := by
    rintro ⟨v, x, y⟩ hw hl
    obtain ⟨g, ⟨hv, hx⟩ | ⟨hx, hv⟩⟩ := T.exists_smul_eq_mk h.2.1 hl
    · have hg : IsCorner T.label v x (g • a) := by
        have := h.isCornerAt_smul_oldCorner g false 0
        change IsCorner T.label (g • b) (g • d) (g • a) at this
        rwa [hv, hx] at this
      exact ⟨g, false, Prod.ext hv.symm (Prod.ext hx.symm (hw.unique T.not_crosses hg))⟩
    · have hg : IsCorner T.label v x (g • c) := by
        have := h.isCornerAt_smul_oldCorner g true 0
        change IsCorner T.label (g • d) (g • b) (g • c) at this
        rwa [hv, hx] at this
      exact ⟨g, true, Prod.ext hv.symm (Prod.ext hx.symm (hw.unique T.not_crosses hg))⟩
  by_cases h₀ : T.label s(w.1, w.2.1) = some k
  · obtain ⟨g, s, e⟩ := key w hw h₀
    exact Or.inl ⟨g, s, 0, e⟩
  by_cases h₁ : T.label s(w.2.1, w.2.2) = some k
  · obtain ⟨g, s, e⟩ := key (rotCorner w) hw.rotate h₁
    refine Or.inl ⟨g, s, 2, ?_⟩
    have := congrArg (fun t => rotCorner (rotCorner t)) e
    simpa only [rotCorner_smul, rotCorner_oldCorner, show rotCorner (rotCorner (rotCorner w)) = w
      from rfl, zero_add, show (1 : Fin 3) + 1 = 2 from rfl] using this
  by_cases h₂ : T.label s(w.2.2, w.1) = some k
  · obtain ⟨g, s, e⟩ := key (rotCorner (rotCorner w)) hw.rotate.rotate h₂
    refine Or.inl ⟨g, s, 1, ?_⟩
    have := congrArg rotCorner e
    simpa only [rotCorner_smul, rotCorner_oldCorner, show rotCorner (rotCorner (rotCorner w)) = w
      from rfl, zero_add] using this
  exact Or.inr ⟨hw.1, by rw [h.flipLabel_of_isEdge hw.2.1 h₀]; exact hw.2.1,
    by rw [h.flipLabel_of_isEdge hw.2.2.1 h₁]; exact hw.2.2.1,
    by rw [h.flipLabel_of_isEdge hw.2.2.2 h₂]; exact hw.2.2.2⟩

variable {f : Bool × Fin 3 → Bool × Fin 3}

/-- The image of a translate of an old corner. -/
theorem flipImage_oldCorner (g : Γ) (s : Bool) (i : Fin 3) :
    flipImage Γ f a b c d (g • oldCorner a b c d s i) =
      g • newCorner a b c d (f (s, i)).1 (f (s, i)).2 := by
  have hex : ∃ q : Γ × Bool × Fin 3,
      g • oldCorner a b c d s i = q.1 • oldCorner a b c d q.2.1 q.2.2 := ⟨(g, s, i), rfl⟩
  obtain ⟨e₁, e₂, e₃⟩ := h.oldCorner_inj hex.choose_spec
  have e : hex.choose = (g, s, i) := Prod.ext e₁.symm (Prod.ext e₂.symm e₃.symm)
  rw [flipImage, dif_pos hex, e]

/-- The image of a corner which stays. -/
theorem flipImage_of_isCornerAt {w : C × C × C} (hw : IsCornerAt (T.flipLabel k a c) w) :
    flipImage Γ f a b c d w = w :=
  dif_neg fun ⟨q, hq⟩ => h.not_isCornerAt_flipLabel_oldCorner q.1 q.2.1 q.2.2 (hq ▸ hw)

/-- The images of corners are corners after the exchange. -/
theorem isCornerAt_flipImage {w : C × C × C} (hw : IsCornerAt T.label w) :
    IsCornerAt (T.flipLabel k a c) (flipImage Γ f a b c d w) := by
  rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hw'
  · rw [h.flipImage_oldCorner]
    exact h.isCorner_flipLabel_newCorner _ _ g
  · rwa [h.flipImage_of_isCornerAt hw']

/-- Taking images commutes with the group. -/
theorem flipImage_smul (t : Γ) {w : C × C × C} (hw : IsCornerAt T.label w) :
    flipImage Γ f a b c d (t • w) = t • flipImage Γ f a b c d w := by
  rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hw'
  · rw [← mul_smul, h.flipImage_oldCorner, h.flipImage_oldCorner, mul_smul]
  · rw [h.flipImage_of_isCornerAt hw',
      h.flipImage_of_isCornerAt ((isCorner_smul_iff (flipLabel_smul_mk T k a c) t).2 hw')]

/-- Without moving the indices, taking images commutes with passing to the next corner. -/
theorem flipImage_rotCorner {w : C × C × C} (hw : IsCornerAt T.label w) :
    flipImage Γ id a b c d (rotCorner w) = rotCorner (flipImage Γ id a b c d w) := by
  rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hw'
  · rw [rotCorner_smul, rotCorner_oldCorner, h.flipImage_oldCorner, h.flipImage_oldCorner,
      rotCorner_smul, rotCorner_newCorner]
    rfl
  · have hr : IsCornerAt (T.flipLabel k a c) (rotCorner w) := isCorner_next hw'
    rw [h.flipImage_of_isCornerAt hw', h.flipImage_of_isCornerAt hr]

/-- Taking images is injective on corners. -/
theorem flipImage_inj (hf : Function.Injective f) {w w' : C × C × C}
    (hw : IsCornerAt T.label w) (hw' : IsCornerAt T.label w')
    (e : flipImage Γ f a b c d w = flipImage Γ f a b c d w') : w = w' := by
  have habc : a ≠ c := h.isCorner_flipLabel_snd.ne_fst_snd
  rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | u <;>
    rcases h.isCornerAt_cases hw' with ⟨g', s', i', rfl⟩ | u'
  · rw [h.flipImage_oldCorner, h.flipImage_oldCorner] at e
    obtain ⟨he, hi⟩ := h.newCorner_index_eq e
    obtain ⟨hs, hi'⟩ := Prod.mk.inj (hf (Prod.ext he hi))
    rw [hs, hi'] at e ⊢
    have key : g = g' := by
      generalize (f (s', i')).1 = A, (f (s', i')).2 = j at e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg (fun t : C × C × C => t.2.1) e
      exact (inv_mul_eq_one.1 (IsFareyAction.eq_one_of_smul_eq (g'⁻¹ * g) _ _
        (by simpa using (h.isCorner_flipLabel_newCorner A j 1).ne_fst_snd)
        (by rw [mul_smul]; exact inv_smul_eq_iff.2 h₁)
        (by rw [mul_smul]; exact inv_smul_eq_iff.2 h₂))).symm
    rw [key]
  · rw [h.flipImage_oldCorner, h.flipImage_of_isCornerAt u'] at e
    exact absurd hw' (h.not_isCorner_smul_newCorner _ _ g e.symm)
  · rw [h.flipImage_oldCorner, h.flipImage_of_isCornerAt u] at e
    exact absurd hw (h.not_isCorner_smul_newCorner _ _ g' e)
  · rwa [h.flipImage_of_isCornerAt u, h.flipImage_of_isCornerAt u'] at e

/-- Every corner after the exchange is an image. -/
theorem exists_flipImage_eq (hf : Function.Surjective f) {w : C × C × C}
    (hw : IsCornerAt (T.flipLabel k a c) w) :
    ∃ w₀, IsCornerAt T.label w₀ ∧ flipImage Γ f a b c d w₀ = w := by
  rcases h.isCorner_flipLabel_cases hw with ⟨s, i, g, e⟩ | ⟨hw₀, -⟩
  · obtain ⟨⟨s', i'⟩, hq⟩ := hf (s, i)
    exact ⟨_, h.isCornerAt_smul_oldCorner g s' i', by rw [h.flipImage_oldCorner, hq]; exact e.symm⟩
  · exact ⟨w, hw₀, h.flipImage_of_isCornerAt hw⟩

/-- A corner whose first side is kept and its image have the same first side. -/
theorem fst_snd_flipImage_moved {w : C × C × C} (hw : IsCornerAt T.label w)
    (hl : T.label s(w.1, w.2.1) ≠ some k) :
    (flipImage Γ movedIndex a b c d w).1 = w.1 ∧
      (flipImage Γ movedIndex a b c d w).2.1 = w.2.1 := by
  rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hw'
  · rw [h.flipImage_oldCorner]
    have hi : i ≠ 0 := fun e => hl ((h.label_fst_smul_oldCorner g s i).2 e)
    cases s <;> fin_cases i <;> first | exact absurd rfl hi | exact ⟨rfl, rfl⟩
  · rw [h.flipImage_of_isCornerAt hw']
    exact ⟨rfl, rfl⟩

/-- The images of corners with a common side have a common side. -/
theorem across_flipImage_moved {w w' : C × C × C} (hw : IsCornerAt T.label w)
    (hw' : IsCornerAt T.label w') (e₁ : w'.1 = w.2.1) (e₂ : w'.2.1 = w.1) :
    (flipImage Γ movedIndex a b c d w').1 = (flipImage Γ movedIndex a b c d w).2.1 ∧
      (flipImage Γ movedIndex a b c d w').2.1 = (flipImage Γ movedIndex a b c d w).1 := by
  by_cases hl : T.label s(w.1, w.2.1) = some k
  · rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hu
    · obtain rfl := (h.label_fst_smul_oldCorner g s i).1 hl
      have hw₂ : w' = g • oldCorner a b c d (!s) 0 := by
        have hc' := h.isCornerAt_smul_oldCorner g (!s) 0
        obtain ⟨v, x, y⟩ := w'
        simp only at e₁ e₂
        cases s <;> (subst e₁ e₂; exact Prod.ext rfl (Prod.ext rfl (hw'.unique T.not_crosses hc')))
      rw [hw₂, h.flipImage_oldCorner, h.flipImage_oldCorner]
      cases s <;> exact ⟨rfl, rfl⟩
    · exfalso
      rcases (h.isSome_flipLabel_iff _).1 hu.2.1 with ⟨g', e⟩ | ⟨-, hn⟩
      · exact h.not_isEdge_smul g' (e ▸ hw.2.1)
      · exact hn hl
  · obtain ⟨p₁, p₂⟩ := h.fst_snd_flipImage_moved hw hl
    obtain ⟨q₁, q₂⟩ := h.fst_snd_flipImage_moved hw'
      (by rw [e₁, e₂, Sym2.eq_swap]; exact hl)
    exact ⟨by rw [q₁, p₂, e₁], by rw [q₂, p₁, e₂]⟩

end IsFlippableSquare

namespace Realisation

variable {U : IdealTriangulation Γ p cusp ι} (R : Realisation U)

omit [IsFareyAction Γ C] in
/-- The rotation at a vertex, for triples. -/
theorem σ_dartAt {w : C × C × C} (h : IsCornerAt U.label w) :
    R.graph.σ (R.dartAt w) = R.dartAt (rotCorner (rotCorner w)) :=
  R.σ_dart h

omit [IsFareyAction Γ C] in
/-- The corners of a face have one centre, for triples. -/
theorem centreAt_rotCorner {w : C × C × C} (h : IsCornerAt U.label w) :
    R.centreAt (rotCorner w) = R.centreAt w :=
  R.centre_next h

omit [IsFareyAction Γ C] in
/-- Translates have one dart. -/
theorem dartAt_smul (g : Γ) {w : C × C × C} (h : IsCornerAt U.label w)
    (h' : IsCornerAt U.label (g • w)) : R.dartAt (g • w) = R.dartAt w :=
  ((R.dart_eq_iff h h').2 ⟨g, rfl⟩).symm

omit [IsFareyAction Γ C] in
/-- Corners whose darts start at one vertex are translates of corners of one face. -/
theorem exists_smul_of_sameVertex {w w' : C × C × C} (h : IsCornerAt U.label w)
    (h' : IsCornerAt U.label w') (hv : R.graph.SameVertex (R.dartAt w) (R.dartAt w')) :
    ∃ (n : ℕ) (g : Γ), g • rotCorner^[n] w = w' := by
  obtain ⟨i, hi⟩ := hv.exists_nat_pow_eq
  have hn : ∀ n, IsCornerAt U.label (rotCorner^[n] w) ∧
      R.dartAt (rotCorner^[2 * n] w) = (R.graph.σ ^ n) (R.dartAt w) := by
    have hc : ∀ n, IsCornerAt U.label (rotCorner^[n] w) := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rw [Function.iterate_succ_apply']; exact isCorner_next ih
    intro n
    refine ⟨hc n, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih, R.σ_dartAt (hc _), Nat.mul_succ,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  refine ⟨2 * i, ?_⟩
  exact (R.dart_eq_iff (hn (2 * i)).1 h').1 ((hn i).2.trans hi)

end Realisation

/-- **The dual graphs of a diagonal exchange transfer.** -/
theorem IsFlippableSquare.transfers (h : T.IsFlippableSquare k a b c d)
    (hl : T'.label = T.flipLabel k a c) (R : Realisation T) (R' : Realisation T') :
    R.Transfers R' := by
  set ν := flipImage Γ movedIndex a b c d with hν
  set μ := flipImage Γ (id : Bool × Fin 3 → Bool × Fin 3) a b c d with hμ
  have hνc : ∀ {w}, IsCornerAt T.label w → IsCornerAt T'.label (ν w) := fun hw =>
    hl ▸ h.isCornerAt_flipImage hw
  have hμc : ∀ {w}, IsCornerAt T.label w → IsCornerAt T'.label (μ w) := fun hw =>
    hl ▸ h.isCornerAt_flipImage hw
  obtain ⟨e, he'⟩ := R.exists_equiv_of_corners R' ν (fun w hw => hνc hw)
    (fun g w hw => h.flipImage_smul g hw)
    (fun w w' hw hw' => h.flipImage_inj movedIndex_bijective.1 hw hw')
    (fun w hw => h.exists_flipImage_eq movedIndex_bijective.2 (hl ▸ hw))
  have he : ∀ {w}, IsCornerAt T.label w → e (R.dartAt w) = R'.dartAt (ν w) := fun {w} hw =>
    he' w.1 w.2.1 w.2.2 hw
  -- the old and new corners of the square
  let o : Bool → Fin 3 → C × C × C := oldCorner a b c d
  let N : Bool → Fin 3 → C × C × C := newCorner a b c d
  have ho : ∀ s i, IsCornerAt T.label (o s i) := fun s i => by
    have := h.isCornerAt_smul_oldCorner 1 s i
    rwa [one_smul] at this
  have hN : ∀ (g : Γ) s i, IsCornerAt T'.label (g • N s i) := fun g s i =>
    hl ▸ h.isCorner_flipLabel_newCorner s i g
  have hN' : ∀ s i, IsCornerAt T'.label (N s i) := fun s i => by
    have := hN 1 s i
    rwa [one_smul] at this
  have hoσ : ∀ s i, R.graph.σ (R.dartAt (o s i)) = R.dartAt (o s (i + 2)) := fun s i => by
    rw [R.σ_dartAt (ho s i), rotCorner_oldCorner, rotCorner_oldCorner, add_assoc]; rfl
  have hNσ : ∀ s i, R'.graph.σ (R'.dartAt (N s i)) = R'.dartAt (N s (i + 2)) := fun s i => by
    rw [R'.σ_dartAt (hN' s i), rotCorner_newCorner, rotCorner_newCorner, add_assoc]; rfl
  have hoτ : ∀ s, R.graph.τ (R.dartAt (o s 0)) = R.dartAt (o (!s) 0) := fun s => by
    cases s
    exacts [R.τ_dart (ho false 0) (ho true 0), R.τ_dart (ho true 0) (ho false 0)]
  have heo : ∀ s i, e (R.dartAt (o s i)) =
      R'.dartAt (N (movedIndex (s, i)).1 (movedIndex (s, i)).2) := fun s i => by
    have h₁ := h.flipImage_oldCorner (f := movedIndex) 1 s i
    rw [one_smul, one_smul] at h₁
    rw [he (ho s i), hν, h₁]
  set m := R.dartAt (o false 0) with hm
  have hmem : ∀ n, n = m ∨ n = R.graph.τ m → ∃ s, n = R.dartAt (o s 0) := by
    rintro n (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, hoτ false⟩]
  -- corners away from the square
  have hout : ∀ {w}, IsCornerAt T.label w → (∀ (g : Γ) s i, w ≠ g • o s i) →
      ν w = w ∧ IsCornerAt T'.label w ∧ ν (rotCorner (rotCorner w)) = rotCorner (rotCorner w) := by
    intro w hw hno
    rcases h.isCornerAt_cases hw with ⟨g, s, i, hwo⟩ | hw'
    · exact absurd hwo (hno g s i)
    · refine ⟨h.flipImage_of_isCornerAt hw', hl ▸ hw', h.flipImage_of_isCornerAt ?_⟩
      exact isCorner_next (isCorner_next hw')
  have hflip : IsFlipPair R.graph R'.graph e m := by
    refine ⟨ofTriangulation_marked, ofTriangulation_marked, fun x => ?_, fun x => ?_, ?_,
      fun x => ?_, fun x h₁ h₂ => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · obtain ⟨f, j⟩ := x
      exact Prod.ext rfl ((show ∀ l : Fin 3, l + 2 + 2 + 2 = l by decide) j)
    · exact isNormal_ofTriangulation x (Set.notMem_empty x)
    · intro hv
      rw [hm, hoτ false] at hv
      obtain ⟨n, g, hg⟩ := R.exists_smul_of_sameVertex (ho false 0) (ho true 0) hv
      have hrot : ∀ n, ∃ i, rotCorner^[n] (o false 0) = o false i := fun n => by
        induction n with
        | zero => exact ⟨0, rfl⟩
        | succ n ih =>
          obtain ⟨i, hi⟩ := ih
          exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, rotCorner_oldCorner]⟩
      obtain ⟨i, hi⟩ := hrot n
      rw [hi] at hg
      have := h.oldCorner_inj (g := g) (g' := (1 : Γ)) (s := false) (i := i) (s' := true) (i' := 0)
        (by rw [one_smul]; exact hg)
      exact Bool.false_ne_true this.2.1
    · obtain ⟨v, x', y, hw, rfl⟩ := R.exists_eq_dart x
      obtain ⟨z, hz, hz'⟩ := R.exists_across hw
      rw [← hz', he (w := (v, x', y)) hw, he (w := (x', v, z)) hz]
      obtain ⟨k₁, k₂⟩ := h.across_flipImage_moved (w := (v, x', y)) (w' := (x', v, z)) hw hz rfl rfl
      have c₁ := hνc (w := (v, x', y)) hw
      have c₂ := hνc (w := (x', v, z)) hz
      simp only [IsCornerAt, hν, k₁, k₂] at c₂
      simp only [Realisation.dartAt, hν, k₁, k₂]
      exact (R'.τ_dart c₁ c₂).symm
    · obtain ⟨v, x', y, hw, rfl⟩ := R.exists_eq_dart x
      have hno : ∀ (g : Γ) s i, (v, x', y) ≠ g • o s i := by
        intro g s i heq
        have hd : R.dart v x' y = R.dartAt (o s i) :=
          ((R.dart_eq_iff (ho s i) hw).2 ⟨g, heq.symm⟩).symm
        have hv : R.graph.SameVertex (R.dartAt (o s 0)) (R.dartAt (o s i)) := by
          fin_cases i
          · exact SameVertex.refl _ _
          · exact R.sameVertex_dart (ho s 0)
          · exact (R.sameVertex_dart (ho s 0)).trans (R.sameVertex_dart (ho s 1))
        cases s
        exacts [h₁ (hd ▸ hv), h₂ (by rw [hm, hoτ false, hd]; exact hv)]
      obtain ⟨k₁, k₂, k₃⟩ := hout (w := (v, x', y)) hw hno
      rw [show R.graph.σ (R.dart v x' y) = R.dartAt (rotCorner (rotCorner (v, x', y))) from
        R.σ_dartAt (w := (v, x', y)) hw, he (w := (v, x', y)) hw,
        he (isCorner_next (isCorner_next hw)), k₁, k₃]
      exact R'.σ_dartAt k₂
    all_goals obtain ⟨s, rfl⟩ := hmem n hn
    all_goals simp only [hoσ, hoτ, heo, hNσ]
    all_goals cases s <;> rfl
  refine ⟨hflip.fatMap, fun F hF => R.homotopic_of_centres R'.graphMap hF
    (fun v x y => R'.centreAt (μ (v, x, y))) (fun v x y hw => ?_) (fun t v x y hw => ?_)
    fun v x y z hw hz => ?_⟩
  · have := h.flipImage_rotCorner (w := (v, x, y)) hw
    show R'.centreAt (μ (rotCorner (v, x, y))) = _
    rw [hμ, this]
    exact R'.centreAt_rotCorner (hμc (w := (v, x, y)) hw)
  · show R'.centreAt (μ (t • (v, x, y))) = _
    rw [hμ, h.flipImage_smul t hw]
    exact R'.centre_smul t (hμc (w := (v, x, y)) hw)
  -- the lift of the prefix
  have hsame : ∀ (g : Γ) s i, R'.centreAt (g • N s i) = R'.centreAt (g • N s 0) := by
    have step : ∀ (g : Γ) s i, R'.centreAt (g • N s (i + 1)) = R'.centreAt (g • N s i) :=
        fun g s i => by
      rw [← R'.centreAt_rotCorner (hN g s i), rotCorner_smul, rotCorner_newCorner]
    intro g s i
    fin_cases i
    exacts [rfl, step g s 0, (step g s 1).trans (step g s 0)]
  have hpre : ∀ w, IsCornerAt T.label w → IsPathLift p R'.graphMap
      (IsFlipPair.base e m (R.dartAt w)) (IsFlipPair.pre e m (R.dartAt w))
      (R'.centreAt (μ w)) (R'.centreAt (ν w)) := by
    intro w hw
    have hnil : (∀ n, n = m ∨ n = R.graph.τ m → R.dartAt w ≠ R.graph.σ (R.graph.σ n)) →
        R'.centreAt (μ w) = R'.centreAt (ν w) → IsPathLift p R'.graphMap
          (IsFlipPair.base e m (R.dartAt w)) (IsFlipPair.pre e m (R.dartAt w))
          (R'.centreAt (μ w)) (R'.centreAt (ν w)) := by
      intro hd hc
      have hp := IsFlipPair.pre_eq_nil (e := e) hd
      rw [IsFlipPair.base_of_nil hp, hp, hc, he hw]
      exact isPathLift_nil (R'.centre_over (hνc hw))
    have hne : ∀ s' n, R.dartAt w ≠ R.dartAt (o s' 1) →
        n = R.dartAt (o s' 0) → R.dartAt w ≠ R.graph.σ (R.graph.σ n) := by
      rintro s' n hn rfl
      rwa [hoσ, hoσ]
    have hne' : (∀ (g : Γ) s', w ≠ g • o s' 1) →
        ∀ n, n = m ∨ n = R.graph.τ m → R.dartAt w ≠ R.graph.σ (R.graph.σ n) := by
      intro hw₁ n hn
      obtain ⟨s', hs'⟩ := hmem n hn
      refine hne s' n (fun hd => ?_) hs'
      obtain ⟨g, hg⟩ := (R.dart_eq_iff (ho s' 1) hw).1 hd.symm
      exact hw₁ g s' hg.symm
    rcases h.isCornerAt_cases hw with ⟨g, s, i, rfl⟩ | hw'
    · have hμw : μ (g • o s i) = g • N s i := h.flipImage_oldCorner g s i
      have hνw : ν (g • o s i) = g • N (movedIndex (s, i)).1 (movedIndex (s, i)).2 :=
        h.flipImage_oldCorner g s i
      by_cases hi : i = 1
      · subst hi
        have hd : R.dartAt (g • o s 1) = R.graph.σ (R.graph.σ (R.dartAt (o s 0))) := by
          rw [R.dartAt_smul g (ho s 1) hw, hoσ, hoσ]
          rfl
        have hn : R.dartAt (o s 0) = m ∨ R.dartAt (o s 0) = R.graph.τ m := by
          cases s
          exacts [Or.inl rfl, Or.inr (hoτ false).symm]
        rw [hμw, hνw, hsame g s 1, hd, hflip.pre_moved hn, heo]
        show IsPathLift p R'.graphMap _ [R'.dartAt (N s 0)] _ (R'.centreAt (g • N (!s) 2))
        rw [hsame g (!s) 2, ← R'.dartAt_smul g (hN' s 0) (hN g s 0)]
        cases s
        exacts [R'.isPathLift_dart (hN g false 0) (hN g true 0) _,
          R'.isPathLift_dart (hN g true 0) (hN g false 0) _]
      · refine hnil (hne' fun g' s' heq => hi (h.oldCorner_inj heq).2.2) ?_
        rw [hμw, hνw, hsame g s i, hsame g _ (movedIndex (s, i)).2]
        fin_cases i
        · rfl
        · exact absurd rfl hi
        · rfl
    · refine hnil (hne' fun g' s' heq =>
        h.not_isCornerAt_flipLabel_oldCorner g' s' 1 (heq ▸ hw')) ?_
      rw [hμ, hν, h.flipImage_of_isCornerAt hw', h.flipImage_of_isCornerAt hw']
  show IsPathLift p R'.graphMap _ (hflip.fatMap.word (R.dartAt (v, x, y))) _ _
  rw [hflip.fatMap_word]
  have hd : R.graph.τ (R.dartAt (v, x, y)) = R.dartAt (x, v, z) := R.τ_dart hw hz
  obtain ⟨k₁, k₂⟩ := h.across_flipImage_moved (w := (v, x, y)) (w' := (x, v, z)) hw hz rfl rfl
  have hmid : IsPathLift p R'.graphMap (e (R.dartAt (v, x, y))) [e (R.dartAt (v, x, y))]
      (R'.centreAt (ν (v, x, y))) (R'.centreAt (ν (x, v, z))) := by
    have c₂ := hνc (w := (x, v, z)) hz
    simp only [IsCornerAt, hν, k₁, k₂] at c₂
    rw [he (w := (v, x, y)) hw]
    show IsPathLift p R'.graphMap _ _ _
      (R'.centre (ν (x, v, z)).1 (ν (x, v, z)).2.1 (ν (x, v, z)).2.2)
    simp only [hν, k₁, k₂]
    exact R'.isPathLift_dart (hνc (w := (v, x, y)) hw) c₂ _
  have w₁ := hflip.isWalk_pre (R.dartAt (v, x, y))
  have w₂ := (hflip.isWalk_pre (R.dartAt (x, v, z))).revWalk
  have l₂ := (hpre (x, v, z) hz).revWalk (hflip.isWalk_pre _)
  have wm : R'.graph.IsWalk (e (R.dartAt (v, x, y))) [e (R.dartAt (v, x, y))]
      (e (R.dartAt (x, v, z))) := by
    rw [← hd, hflip.map_τ]
    exact isWalk_singleton _
  rw [hd, show ∀ l : List R'.graph.Dart, e (R.dartAt (v, x, y)) :: l =
    [e (R.dartAt (v, x, y))] ++ l from fun _ => rfl]
  exact (hpre (v, x, y) hw).append (hmid.append l₂ wm w₂) w₁
    (isWalk_append.2 ⟨_, wm, w₂⟩)

omit [IsFareyAction Γ C] in
/-- **The dual graphs of two triangulations which differ by a flip transfer.** -/
theorem IsFlip.transfers {k : ι} (hf : T.IsFlip T' k) (R : Realisation T) (R' : Realisation T') :
    R.Transfers R' := by
  have := T.isFareyAction
  obtain ⟨a, b, c, d, h, hl⟩ := hf.exists_isFlippableSquare
  exact h.transfers hl R R'

end IdealTriangulation

end FareySet

end
