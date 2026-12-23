/-
G2 webs with double ends, made from webs of single strands.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Faces
import Canon.Lemmas.Skein.Spider.FollowStrand
import Canon.Lemmas.Skein.Spider.G2.Classification

/-!
# G2 webs with double ends

A non-elliptic G2 web without lower ends has no double edge between two vertices. If all its ends
are single, then it has no double strand at all. Otherwise a double end belongs to a double arc, or
to a vertex on two single strands that can be drawn at the end.

## Main definitions

* `Skein.G2.NonElliptic`: non-elliptic webs, by their slices.
* `Skein.G2.mergeSlices`: two strands are joined to legs of a vertex from below.

## Main results

* `Skein.G2.NonElliptic.double_notMem_dom`: a non-elliptic web with single ends has no double
  strands.
* `Skein.G2.NonElliptic.induction`: induction on the double ends.
* `Skein.G2.NonElliptic.exists_sliceIso`: a non-elliptic web is isotopic to one without double caps.
-/

namespace Skein.G2

open PlanarWebSignature PresentedBicategory FurtherTheory.G2Spider BoundaryWebs Strand

/-- A local picture in a non-elliptic web is non-elliptic. -/
theorem IsNonElliptic.of_contains {s t s' t' : List signature.Colour} {d : signature.Web s t}
    {d' : signature.Web s' t'} (h : IsNonElliptic (Quot.mk _ d)) (hd : Contains d d') :
    IsNonElliptic (Quot.mk _ d') := by
  intro x hx
  have hx' : Contains d x := contains_trans hd (contains_of_isotopic (Quot.eqvGen_exact hx.symm))
  obtain ⟨h₁, h₂, h₃⟩ := h d rfl
  exact ⟨fun e => h₁ (contains_trans hx' e), fun e => h₂ (contains_trans hx' e),
    fun w hw e => h₃ w hw (contains_trans hx' e)⟩

/-- The slices `a` are those of a non-elliptic web without lower ends, with the upper ends `t`. -/
def NonElliptic (a : List signature.Slice) (t : List Strand) : Prop :=
  ∃ d : signature.Web [] t, slicesOf d.1 = a ∧ IsNonElliptic (Quot.mk _ d)

namespace NonElliptic

variable {a b pre post : List signature.Slice} {l r s t u : List Strand}

/-- The slices of a non-elliptic web fit. -/
theorem word_run (h : NonElliptic a t) : run (S := signature) [] a = some t := by
  obtain ⟨d, rfl, -⟩ := h
  exact runs_slicesOf (S := signature) d.2

/-- A picture without lower ends in a non-elliptic web is non-elliptic. -/
theorem of_sliceIso (h : NonElliptic a t)
    (hi : SliceIso (S := signature) [] a (pre ++ shift l.length b ++ post))
    (hpre : run (S := signature) [] pre = some (l ++ r))
    (hb : run (S := signature) [] b = some s) : NonElliptic b s := by
  obtain ⟨d, rfl, h⟩ := h
  obtain ⟨d', rfl⟩ := exists_slicesOf_eq hb
  exact ⟨d', rfl, h.of_contains (contains_of_sliceIso (by simpa using hpre) hi)⟩

/-- A non-elliptic web contains no picture that is not non-elliptic. -/
theorem isNonElliptic (h : NonElliptic a t) {d : signature.Web s u}
    (hi : SliceIso (S := signature) [] a (pre ++ shift l.length (slicesOf d.1) ++ post))
    (hpre : run (S := signature) [] pre = some (l ++ s ++ r)) : IsNonElliptic (Quot.mk _ d) := by
  obtain ⟨d, rfl, h⟩ := h
  exact h.of_contains (contains_of_sliceIso hpre hi)

/-- A non-elliptic web stays so without its last slices. -/
theorem of_append (h : NonElliptic a t) (hi : SliceIso (S := signature) [] a (b ++ post))
    (hb : run (S := signature) [] b = some s) : NonElliptic b s :=
  h.of_sliceIso (pre := []) (l := []) (by simpa using hi) rfl hb

/-- Webs isotopic to a non-elliptic web are non-elliptic. -/
theorem congr (h : NonElliptic a t) (hi : SliceIso (S := signature) [] a b) : NonElliptic b t :=
  h.of_append (post := []) (by simpa using hi) (hi.runs_eq.symm.trans h.word_run)

/-- The word above an arc. -/
theorem arc_run (hb : run (S := signature) [] b = some (l ++ r)) (c : Strand) :
    run (S := signature) [] (b ++ [(l.length, .cup c)]) = some (l ++ [c] ++ c :: r) :=
  (runs_append_iff (S := signature)).2 ⟨_, hb, (runs_cons_iff (S := signature)).2
    ⟨l, r, rfl, by simp [Piece.dom], by simp [Piece.cod]⟩⟩

/-- Below an arc that is drawn at the end, and under it, a non-elliptic web is non-elliptic. -/
theorem of_arc (h : NonElliptic a t) {c : Strand} (hi : SliceIso (S := signature) [] a
      (pre ++ shift l.length ((0, .cup c) :: shift 1 b)))
    (hpre : run (S := signature) [] pre = some (l ++ r))
    (hb : run (S := signature) [] b = some s) : NonElliptic pre (l ++ r) ∧ NonElliptic b s := by
  refine ⟨h.of_append hi hpre, h.of_sliceIso (pre := pre ++ [(l.length, .cup c)])
    (l := l ++ [c]) (post := []) ?_ (arc_run hpre c) hb⟩
  simpa [shift, Function.comp_def, Nat.add_assoc] using hi

end NonElliptic

/-! ### Webs without double ends -/

/-- A word of single strands. -/
theorem word_embed_forget {w : List Strand} (hw : double ∉ w) :
    embedMap.word (forgetMap.word w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp_all

/-- A web whose upper ends are single, and whose pieces have no double lower ends, consists of
single strands. -/
theorem layers_embed_forget {s t : List signature.Colour} {d : List signature.Layer}
    (hd : signature.IsWeb s t d) (ht : double ∉ t) (h : ∀ x ∈ d, double ∉ x.2.1.dom) :
    double ∉ s ∧ embedMap.layers (forgetMap.layers d) = d := by
  induction d generalizing s with
  | nil => exact ⟨isDiag_nil_iff.1 hd ▸ ht, rfl⟩
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, rfl, h'⟩ := isDiag_cons_iff.1 hd
    obtain ⟨h₁, h₂⟩ := ih h' fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h₃ : double ∉ p.dom := h _ (List.mem_cons_self ..)
    simp only [List.mem_append, not_or] at h₁ ⊢
    refine ⟨⟨⟨h₁.1.1, h₃⟩, h₁.2⟩, congrArg₂ List.cons (Prod.ext (word_embed_forget h₁.1.1)
      (Prod.ext ?_ (word_embed_forget h₁.2))) h₂⟩
    have h₄ : double ∉ p.cod := h₁.1.2
    rcases p with c | c | v
    · cases c
      exacts [rfl, absurd (List.mem_cons_self ..) h₄]
    · cases c
      exacts [rfl, absurd (List.mem_cons_self ..) h₃]
    · obtain rfl := (by decide : ∀ v, double ∉ signature.legs v → v = none) v h₄
      rfl

/-- A non-elliptic web of single strands, among all webs. -/
theorem NonElliptic.exists_single {a : List signature.Slice} {t : List Strand}
    (h : NonElliptic a t) (ht : double ∉ t) (ha : ∀ x ∈ a, double ∉ x.2.dom) :
    ∃ k, ∃ d : singleSignature.Web [] (strands k), t = embedMap.word (strands k) ∧
      slicesOf (embedMap.web d).1 = a ∧ IsNonElliptic (Quot.mk _ d) := by
  obtain ⟨d, rfl, h⟩ := h
  obtain ⟨-, e⟩ := layers_embed_forget d.2 ht fun x hx => ha _ (List.mem_map_of_mem hx)
  have hk := G2Layers.eq_strands (forgetMap.word t)
  obtain ⟨k, rfl⟩ : ∃ k, t = embedMap.word (strands k) :=
    ⟨_, (word_embed_forget ht).symm.trans (congrArg embedMap.word hk)⟩
  let d₀ : singleSignature.Web [] (strands k) :=
    ⟨forgetMap.layers d.1, by simpa using forgetMap.isWeb d.2⟩
  have hd : embedMap.web d₀ = d := Subtype.ext e
  exact ⟨k, d₀, rfl, congrArg (fun x => slicesOf x.1) hd, (isNonElliptic_single_iff _).2 <| by
    change IsNonElliptic (Quot.mk _ (embedMap.web d₀))
    rwa [hd]⟩

/-- A closed non-elliptic web of single strands is empty. -/
theorem NonElliptic.iso_nil {a : List signature.Slice} (h : NonElliptic a [])
    (ha : ∀ x ∈ a, double ∉ x.2.dom) : SliceIso (S := signature) [] a [] := by
  obtain ⟨k, d, hk, rfl, hd⟩ := h.exists_single List.not_mem_nil ha
  obtain rfl : 0 = k := by simpa using congrArg List.length hk
  obtain ⟨π, g, hg, hπ, hi⟩ := G2Layers.exists_grow_iso_of_isNonElliptic hd
  obtain rfl := List.length_eq_zero_iff.1 hπ
  obtain rfl := hg.eq_nil
  obtain ⟨d', hd', hi'⟩ := exists_isotopic_of_sliceIso hi
  have h₁ := sliceIso_of_isotopic (embedMap.isotopic hi')
  have h₂ : (embedMap.web d').1 = [] := congrArg embedMap.layers (List.map_eq_nil_iff.1 hd')
  rwa [h₂] at h₁

/-! ### Double edges -/

/-- Two strands are joined to the second and the third leg of a vertex from below. -/
def mergeSlices (v : signature.Vertex) : List signature.Slice :=
  (0, .vertex v) :: shift 1 (nestedCaps (signature.legs v).tail)

/-- Two vertices on single strands whose double legs are joined. -/
theorem mergeSlices_cap_sliceIso : SliceIso (S := signature) [single, single, single, single]
    (shift 2 (mergeSlices (some 2)) ++ mergeSlices (some 2) ++ [(0, .cap double)])
      (slicesOf doubleEdgeLayers ++ [(1, .cap single), (0, .cap single)]) :=
  .of_execScript (os := [(2, .fromRight), (1, .fromRight), (0, .fromRight), (3, .fromRight),
    (2, .fromRight), (1, .fromRight), (4, .fromRight), (3, .fromRight), (2, .fromRight),
    (5, .fromRight), (4, .fromRight), (3, .bendLeft 0), (4, .fromRight), (5, .fromRight),
    (3, .untwist)]) rfl

/-- A closed double strand is no non-elliptic web. -/
theorem not_isNonElliptic_doubleLoop : ¬ IsNonElliptic
    (Quot.mk _ (⟨_, doubleLoopLayers_isWeb⟩ : signature.Web [] [])) :=
  fun h => (h _ rfl).2.1 (contains_of_slices (.refl _ _))

/-- A double edge between two vertices is no non-elliptic web. -/
theorem not_isNonElliptic_doubleEdge : ¬ IsNonElliptic
    (Quot.mk _ (⟨_, doubleEdgeLayers_isWeb⟩ : signature.Web _ _)) :=
  fun h => (h _ rfl).1 (contains_of_slices (.refl _ _))

/-- There is one vertex whose first leg is double, and its other legs are single. -/
theorem eq_of_legs_eq_double {v : signature.Vertex} {w : List Strand}
    (h : signature.legs v = double :: w) : v = some 2 ∧ w = [single, single] := by
  obtain rfl := (by decide : ∀ v, (signature.legs v).head? = some double → v = some 2) v
    (by rw [h]; rfl)
  exact ⟨rfl, (List.cons.inj h).2.symm⟩

/-- **A non-elliptic web with single ends has no double strands.** -/
theorem NonElliptic.double_notMem_dom {a : List signature.Slice} {t : List Strand}
    (h : NonElliptic a t) (ht : double ∉ t) : ∀ x ∈ a, double ∉ x.2.dom := by
  induction hN : a.length using Nat.strong_induction_on generalizing a t with
  | _ N ih =>
  obtain rfl | ⟨a, ⟨i, p⟩, rfl⟩ := a.eq_nil_or_concat'
  · simp
  obtain ⟨m, h₁, h₂⟩ := (runs_append_iff (S := signature)).1 h.word_run
  obtain ⟨l, r, rfl, rfl, h₃⟩ := (runs_cons_iff (S := signature)).1 h₂
  obtain rfl : l ++ p.cod ++ r = t := Option.some.inj h₃
  have ha : NonElliptic a (l ++ p.dom ++ r) :=
    h.of_sliceIso (pre := []) (l := []) (post := [(l.length, p)])
      (by simpa using SliceIso.refl (S := signature) _ _) rfl h₁
  simp only [List.mem_append, not_or] at ht
  by_cases hp : double ∈ p.dom
  · exfalso
    obtain rfl : p = .cap double := by
      rcases p with c | c | v
      · simp [Piece.dom] at hp
      · cases c
        exacts [absurd hp (by decide), rfl]
      · simp [Piece.dom] at hp
    obtain ⟨w, r', x, y, e, hx, hy, hlen, hi⟩ | ⟨l', w, x, y, rfl, -⟩ | ⟨v, w, z, hv, hz, hi⟩ :=
      exists_arc_or_vertex (S := signature) (l := l) (c := double) (r := double :: r)
        (by simpa [Piece.dom] using h₁)
    · obtain - | ⟨c, w⟩ := w
      · obtain rfl : r = r' := by simpa using e
        have hy' := (ha.of_arc hi hx hy).2
        have hy₀ := hy'.iso_nil (ih _ (by simp [← hN]; omega) hy' List.not_mem_nil rfl)
        refine not_isNonElliptic_doubleLoop (h.isNonElliptic (pre := x) (l := l) (r := r)
          (post := []) ?_ (by simpa using hx))
        have h₄ := (((hy₀.shift (l ++ [double]) (double :: r)).append_left
          (by simpa using NonElliptic.arc_run hx double)).append_right [(l.length, .cap double)])
        refine (hi.append_right _).trans ?_
        simpa [shift, Function.comp_def, Nat.add_assoc, slicesOf, doubleLoopLayers] using h₄
      · obtain rfl : r = w ++ double :: r' := by simpa using (List.cons.inj e).2
        simp at ht
    · simp at ht
    · obtain ⟨rfl, rfl⟩ := eq_of_legs_eq_double hv
      obtain ⟨w, r', x, y, e, -⟩ | ⟨l', w, x, y, e, -⟩ | ⟨v, w, z', hv', hz', hi'⟩ :=
        exists_arc_or_vertex (S := signature) (l := l ++ [single, single]) (c := double) (r := r) hz
      · exact ht.2 (by simp [e])
      · have h₄ : double ∈ l ++ [single, single] := e ▸ by simp
        exact ht.1.1 (by simpa using h₄)
      obtain ⟨rfl, rfl⟩ := eq_of_legs_eq_double hv'
      refine not_isNonElliptic_doubleEdge (h.isNonElliptic (pre := z') (l := l)
        (r := [single, single] ++ r) (post := shift l.length [(1, .cap single), (0, .cap single)])
        ?_ (by simpa using hz'))
      have h₄ := (mergeSlices_cap_sliceIso.shift l r).append_left (w := []) (p := z')
        (by simpa using hz')
      refine (hi.append_right _).trans (((hi'.append_right _).append_right _).trans ?_)
      simpa [shift, Function.comp_def, Nat.add_assoc, mergeSlices] using h₄
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih _ (by simp [← hN]) ha (by simp [ht, hp]) rfl x hx
    · obtain rfl := List.mem_singleton.1 hx
      exact hp

/-- **Induction on the double ends** of non-elliptic webs. Up to isotopy these are webs of single
strands, or end with a double arc, with a web under it, or with a vertex that joins two single
strands to a double one. -/
theorem NonElliptic.induction {motive : List signature.Slice → List Strand → Prop}
    (congr : ∀ a b t, SliceIso (S := signature) [] a b → motive b t → motive a t)
    (single : ∀ a t, NonElliptic a t → double ∉ t → (∀ x ∈ a, double ∉ x.2.dom) → motive a t)
    (arc : ∀ x y l w r, NonElliptic x (l ++ r) → NonElliptic y w → motive x (l ++ r) →
      motive y w → motive (x ++ shift l.length ((0, .cup double) :: shift 1 y))
        (l ++ double :: (w ++ double :: r)))
    (join : ∀ z l r, NonElliptic (z ++ shift l.length (mergeSlices (some 2))) (l ++ double :: r) →
      NonElliptic z (l ++ [Strand.single, Strand.single] ++ r) →
      motive z (l ++ [Strand.single, Strand.single] ++ r) →
        motive (z ++ shift l.length (mergeSlices (some 2))) (l ++ double :: r))
    {a : List signature.Slice} {t : List Strand} (h : NonElliptic a t) : motive a t := by
  induction hN : t.count double using Nat.strong_induction_on generalizing a t with
  | _ N ih =>
  by_cases ht : double ∈ t
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem ht
    have h' := exists_arc_or_vertex (S := signature) h.word_run
    have key {x y : List signature.Slice} {l w r : List Strand}
        (hN : (l ++ double :: (w ++ double :: r)).count double = N)
        (h : NonElliptic a (l ++ double :: (w ++ double :: r)))
        (hx : run (S := signature) [] x = some (l ++ r)) (hy : run (S := signature) [] y = some w)
        (hi : SliceIso (S := signature) [] a
          (x ++ shift l.length ((0, .cup double) :: shift 1 y))) :
        motive a (l ++ double :: (w ++ double :: r)) := by
      obtain ⟨hx', hy'⟩ := h.of_arc hi hx hy
      simp only [List.count_append, List.count_cons_self] at hN
      exact congr _ _ _ hi (arc x y l w r hx' hy' (ih _ (by simp; omega) hx' rfl)
        (ih _ (by omega) hy' rfl))
    obtain ⟨w, r', x, y, rfl, hx, hy, -, hi⟩ | ⟨l', w, x, y, rfl, hx, hy, -, hi⟩ |
      ⟨v, w, z, hv, hz, hi⟩ := h'
    · exact key hN h hx hy hi
    · simpa using key (by simpa using hN) (by simpa using h) hx hy hi
    · obtain ⟨rfl, rfl⟩ := eq_of_legs_eq_double hv
      have hz' := h.of_append hi hz
      refine congr _ _ _ hi (join z l r (h.congr hi) hz' (ih _ ?_ hz' rfl))
      simp [← hN]
  · exact single a t h ht (h.double_notMem_dom ht)

/-- A non-elliptic web is isotopic to one without double caps. -/
theorem NonElliptic.exists_sliceIso {a : List signature.Slice} {t : List Strand}
    (h : NonElliptic a t) :
    ∃ b, SliceIso (S := signature) [] a b ∧ ∀ x ∈ b, double ∉ x.2.dom := by
  refine NonElliptic.induction (motive := fun a _ => ∃ b, SliceIso (S := signature) [] a b ∧
    ∀ x ∈ b, double ∉ x.2.dom) ?_ (fun a t _ _ ha => ⟨a, .refl _ _, ha⟩) ?_ ?_ h
  · exact fun a b t hi => Exists.imp fun c hc => ⟨hi.trans hc.1, hc.2⟩
  · rintro x y l w r hx hy ⟨x', hx', h₁⟩ ⟨y', hy', h₂⟩
    refine ⟨x' ++ shift l.length ((0, .cup double) :: shift 1 y'), (hx'.append_right _).trans ?_,
      ?_⟩
    · have h := (hy'.shift (l ++ [double]) (double :: r)).append_left
        (by simpa using arc_run (hx.congr hx').word_run double)
      simpa [shift, Function.comp_def, Nat.add_assoc] using h
    · simp only [List.mem_append, shift, List.map_cons, List.mem_cons, List.mem_map]
      rintro _ (hx | rfl | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
      exacts [h₁ _ hx, List.not_mem_nil, h₂ z hz]
  · rintro z l r _ _ ⟨z', hz', h₁⟩
    refine ⟨_, hz'.append_right _, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h₁ x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (by decide : ∀ y ∈ mergeSlices (some 2), double ∉ y.2.dom) y hy

end Skein.G2
