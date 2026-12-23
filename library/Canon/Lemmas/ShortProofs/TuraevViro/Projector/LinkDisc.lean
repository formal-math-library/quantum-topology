/-
The link of a boundary vertex of a triangulated cobordism is a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink
import Canon.Lemmas.TuraevViro.Extended.Composition.CommonCells

/-!
# The link of a boundary vertex of a triangulated cobordism

At a vertex `p` of either surface of a triangulated cobordism `W : RelativeComplex S S' L Q` the
triangles of the link, read as the `(u, v, w)` with `![p, u, v, w]` in `Q`, form a disc: its free
darts are the sides opposite `p` of the triangles of the two surfaces at `p`, taken forwards for
the first surface and backwards for the second, each once.

## Main results

* `ShortProofs.TuraevViroExtended.free_linkSide_iff`: the free darts.
* `ShortProofs.TuraevViroExtended.not_source_eq_target_side`: no free dart comes from both.
-/

open CategoryTheory PreAbstractSimplicialComplex TuraevViro
open Geometry.SimplicialComplex (onFinsupp)

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}

/-- The next dart of the walk around a 2-cell starts where the dart ends. -/
theorem next_dart_fst (S : DiscClosure K P v) (d : K.Dart) :
    ((S.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 := by
  refine ((S.vert_eq_iff ((S.rot⁻¹ * Dart.flip K) d) d.swap).2 ⟨1, ?_⟩).trans rfl
  simp [Equiv.Perm.mul_apply, Dart.flip_apply]

open Classical in
/-- A dart that has a triangle to its left is one of the three sides of the triangle. -/
theorem exists_side_eq_of_face (S : DiscClosure K P v) {d : K.Dart} {t : K.OrdTriangle}
    (h : S.face d = Sum.inl t) :
    ∃ i, d = t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i := by
  obtain ⟨k, hk⟩ := ((S.face_eq_iff _ d).1 ((S.face_side t).trans h.symm)).exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hi, S.next_side]⟩

open Classical in
/-- The three vertices read off a dart with a triangle to its left are the vertices of it. -/
theorem fanVertices (S : DiscClosure K P v) {d : K.Dart} {t : K.OrdTriangle}
    (h : S.face d = Sum.inl t) :
    ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)) =
      {t.1.1, t.1.2.1, t.1.2.2} := by
  obtain ⟨i, rfl⟩ := exists_side_eq_of_face S h
  rw [S.next_side]
  ext x
  rcases Bool.eq_false_or_eq_true (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) with hb | hb <;>
    rw [hb] <;> fin_cases i <;>
    simp [OrdTriangle.side, Dart.swap] <;> tauto

/-- A dart with a triangle to its left spans with the next one a triangle of the surface. -/
theorem fanVertices_mem (S : DiscClosure K P v) {d : K.Dart} {t : K.OrdTriangle}
    (h : S.face d = Sum.inl t) :
    ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)) ∈ K.faces ∧
      ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n)).card = 3 := by
  rw [fanVertices S h]
  exact ⟨t.2.2.2, Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne,
    t.2.2.1.ne, rfl⟩⟩

open Classical in
/-- Every vertex of a triangle starts a side of it. -/
theorem exists_fanDart (S : DiscClosure K P v) (t : K.OrdTriangle) {x : Fin n}
    (hx : x ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n))) :
    ∃ d : K.Dart, d.1.1 = x ∧ S.face d = Sum.inl t := by
  have hside : ∀ i, S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t := by
    have hs : ∀ i, S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)) =
        S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) := fun i =>
      ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact S.next_side t i⟩).symm
    intro i
    fin_cases i
    exacts [S.face_side t, (hs 0).trans (S.face_side t),
      ((hs 1).trans (hs 0)).trans (S.face_side t)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases Bool.eq_false_or_eq_true (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) with hb | hb <;>
    rw [hb] at hside <;> rcases hx with rfl | rfl | rfl
  exacts [⟨_, rfl, hside 0⟩, ⟨_, rfl, hside 1⟩, ⟨_, rfl, hside 2⟩,
    ⟨_, rfl, hside 2⟩, ⟨_, rfl, hside 1⟩, ⟨_, rfl, hside 0⟩]

/-- A set of three vertices that is a face is an ordered triangle. -/
theorem exists_ordTriangle {a : Finset (Fin n)} (ha : a ∈ K.faces) (hac : a.card = 3) :
    ∃ r : K.OrdTriangle, ({r.1.1, r.1.2.1, r.1.2.2} : Finset (Fin n)) = a := by
  have he : ({a.orderEmbOfFin hac 0, a.orderEmbOfFin hac 1, a.orderEmbOfFin hac 2} :
      Finset (Fin n)) = a := by
    ext z
    have hz : z ∈ Finset.univ.image (a.orderEmbOfFin hac) ↔ z ∈ a := by
      rw [a.image_orderEmbOfFin_univ hac]
    rw [← hz]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  exact ⟨⟨(_, _, _), (a.orderEmbOfFin hac).strictMono (by decide),
    (a.orderEmbOfFin hac).strictMono (by decide), he.symm ▸ ha⟩, he⟩

variable {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

open Classical in
/-- The sense of a fan: when the increasing triangles positive in the surface begin the positive
tetrahedra on them, so do the triangles read along the sides. -/
theorem mem_orientation_of_fan (S : DiscClosure K P v) {f : Fin n → Fin m}
    (hQ : L.IsOrientation Q)
    (hor : ∀ (t : Fin 3 → Fin n) (w : Fin m), StrictMono t →
      Finset.univ.image t ∈ K.faces → w ∉ Set.range (f ∘ t) →
      Finset.univ.image ![f (t 0), f (t 1), f (t 2), w] ∈ L.faces →
        (![f (t 0), f (t 1), f (t 2), w] ∈ Q ↔ t ∈ P))
    {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) {w : Fin m}
    (hc : ({f d.1.1, f d.1.2, f ((S.rot⁻¹ * Dart.flip K) d).1.2, w} : Finset (Fin m)).card = 4)
    (hw : ({f d.1.1, f d.1.2, f ((S.rot⁻¹ * Dart.flip K) d).1.2, w} : Finset (Fin m)) ∈
      L.faces) :
    ![f d.1.1, f d.1.2, f ((S.rot⁻¹ * Dart.flip K) d).1.2, w] ∈ Q := by
  have hset : ({f t.1.1, f t.1.2.1, f t.1.2.2, w} : Finset (Fin m)) =
      {f d.1.1, f d.1.2, f ((S.rot⁻¹ * Dart.flip K) d).1.2, w} := by
    have e : insert w (({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} :
        Finset (Fin n)).image f) =
        insert w (({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).image f) := by
      rw [fanVertices S h]
    simp only [Finset.image_insert, Finset.image_singleton] at e
    ext x
    have ex := Finset.ext_iff.1 e x
    simp only [Finset.mem_insert, Finset.mem_singleton] at ex ⊢
    tauto
  rw [← hset] at hc hw
  have hmono : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] :=
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [t.2.1, t.2.2.1]
  have himg : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] =
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have key := hor _ w hmono (himg ▸ t.2.2.2) (by
    rintro ⟨i, rfl⟩
    have h3 := Finset.card_le_three (a := f t.1.1) (b := f t.1.2.1) (c := f t.1.2.2)
    have hsub : ({f t.1.1, f t.1.2.1, f t.1.2.2, (f ∘ ![t.1.1, t.1.2.1, t.1.2.2]) i} :
        Finset (Fin m)) ⊆ {f t.1.1, f t.1.2.1, f t.1.2.2} := by
      intro z hz
      fin_cases i <;> simp at hz ⊢ <;> tauto
    have := Finset.card_le_card hsub
    omega)
    (by convert hw using 1; ext x; simp [Fin.exists_fin_succ, eq_comm])
  obtain ⟨i, rfl⟩ := exists_side_eq_of_face S h
  rw [S.next_side]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  set a := f t.1.1
  set b := f t.1.2.1
  set c := f t.1.2.2
  by_cases hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · have h0 : ![a, b, c, w] ∈ Q := key.2 hP
    obtain ⟨hab, hac, haw, hbc, hbw, hcw⟩ := ne_of_mem_orientation hQ h0
    have h1 : ![b, c, a, w] ∈ Q := by
      have := (hQ.comp_perm_mem_iff (hQ.1 _ h0).1 (hQ.1 _ h0).2
        (Equiv.swap 0 2 * Equiv.swap 0 1)).2 (iff_of_true h0 (by decide))
      convert this using 1
      funext j
      fin_cases j <;> rfl
    have h2 : ![c, a, b, w] ∈ Q := by
      have := (hQ.comp_perm_mem_iff (hQ.1 _ h0).1 (hQ.1 _ h0).2
        (Equiv.swap 0 1 * Equiv.swap 0 2)).2 (iff_of_true h0 (by decide))
      convert this using 1
      funext j
      fin_cases j <;> rfl
    rw [decide_eq_true hP]
    fin_cases i
    exacts [h0, h1, h2]
  · have h0 : ![a, b, c, w] ∉ Q := fun hQ0 => hP (key.1 hQ0)
    have himg' : Finset.univ.image ![a, b, c, w] = {a, b, c, w} := by
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    have hinj : Function.Injective ![a, b, c, w] := fun x y hxy => by
      refine (Finset.card_image_iff.1 ?_) (Finset.mem_coe.2 (Finset.mem_univ x))
        (Finset.mem_coe.2 (Finset.mem_univ y)) hxy
      rw [himg', hc]
      rfl
    have hsw : ∀ i j : Fin 4, i ≠ j → ![a, b, c, w] ∘ Equiv.swap i j ∈ Q := fun i j hij =>
      (hQ.comp_swap_mem_iff hinj (himg'.symm ▸ hw) hij).2 h0
    rw [decide_eq_false hP]
    fin_cases i
    · convert hsw 0 2 (by decide) using 1
      funext j
      fin_cases j <;> rfl
    · convert hsw 0 1 (by decide) using 1
      funext j
      fin_cases j <;> rfl
    · convert hsw 1 2 (by decide) using 1
      funext j
      fin_cases j <;> rfl

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q)

include W in
/-- A side opposite `p` in a fan of the first surface is a side of a triangle of the link,
forwards. -/
theorem exists_mem_orientation_source {d : K.Dart} {t : K.OrdTriangle}
    (h : S.face d = Sum.inl t) :
    ∃ w, ![W.source d.1.1, W.source d.1.2, W.source ((S.rot⁻¹ * Dart.flip K) d).1.2, w] ∈ Q := by
  classical
  obtain ⟨hmem, hcard⟩ := fanVertices_mem S h
  obtain ⟨c, hc, hsub, hcc⟩ := exists_tetrahedron W.isManifold (W.image_source_mem _ hmem)
  simp only [Finset.image_insert, Finset.image_singleton] at hsub
  obtain ⟨w, rfl⟩ := exists_insert_eq_of_card_four hcc (by
    have := Finset.card_image_of_injective
      ({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} : Finset (Fin n))
      W.source_strictMono.injective
    simp only [Finset.image_insert, Finset.image_singleton] at this
    rw [this, hcard]) hsub
  exact ⟨w, mem_orientation_of_fan S W.isOrientation W.source_orientation h
    hcc hc⟩

include W in
/-- A side opposite `p` in a fan of the second surface is a side of a triangle of the link,
backwards. -/
theorem exists_mem_orientation_target {d : K'.Dart} {t : K'.OrdTriangle}
    (h : S'.face d = Sum.inl t) :
    ∃ w, ![W.target d.1.1, W.target ((S'.rot⁻¹ * Dart.flip K') d).1.2, W.target d.1.2, w] ∈ Q := by
  classical
  obtain ⟨hmem, hcard⟩ := fanVertices_mem S' h
  obtain ⟨c, hc, hsub, hcc⟩ := exists_tetrahedron W.isManifold (W.image_target_mem _ hmem)
  simp only [Finset.image_insert, Finset.image_singleton] at hsub
  obtain ⟨w, rfl⟩ := exists_insert_eq_of_card_four hcc (by
    have := Finset.card_image_of_injective
      ({d.1.1, d.1.2, ((S'.rot⁻¹ * Dart.flip K') d).1.2} : Finset (Fin n'))
      W.target_strictMono.injective
    simp only [Finset.image_insert, Finset.image_singleton] at this
    rw [this, hcard]) hsub
  have hopp := mem_orientation_of_fan S' W.isOrientation.opposite
    (fun s x hs hsK hx hxL => by
      have key := W.target_orientation s x hs hsK hx hxL
      have hinj : Function.Injective ![W.target (s 0), W.target (s 1), W.target (s 2), x] := by
        have h01 := W.target_strictMono (hs (show (0 : Fin 3) < 1 by decide))
        have h12 := W.target_strictMono (hs (show (1 : Fin 3) < 2 by decide))
        have h02 := h01.trans h12
        have hx0 : ∀ i, x ≠ W.target (s i) := fun i e => hx ⟨i, e.symm⟩
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp_all [h01.ne, h12.ne, h02.ne, h01.ne', h12.ne', h02.ne', Ne.symm (hx0 0),
            Ne.symm (hx0 1), Ne.symm (hx0 2)]
      exact ⟨fun hmem => not_not.1 fun hP => hmem.2.2 (key.2 hP),
        fun hP => ⟨hinj, hxL, fun hQ => key.1 hQ hP⟩⟩) h hcc hc
  refine ⟨w, ?_⟩
  have key := (W.isOrientation.comp_swap_mem_iff hopp.1 hopp.2.1
    (show (1 : Fin 4) ≠ 2 by decide)).2 hopp.2.2
  convert key using 1
  funext j
  fin_cases j <;> rfl

include W in
/-- **The free darts of the link.**  A dart is a side of a triangle of the link at `p` while its
reverse is not exactly when it is the side opposite `p` of a fan triangle of the first surface,
read forwards, or of the second, read backwards. -/
theorem free_linkSide_iff (p x y : Fin m) :
    ((∃ w, ![p, x, y, w] ∈ Q) ∧ ∀ w, ![p, y, x, w] ∉ Q) ↔
      (∃ d : K.Dart, (∃ t, S.face d = Sum.inl t) ∧ W.source d.1.1 = p ∧ W.source d.1.2 = x ∧
          W.source ((S.rot⁻¹ * Dart.flip K) d).1.2 = y) ∨
        ∃ d : K'.Dart, (∃ t, S'.face d = Sum.inl t) ∧ W.target d.1.1 = p ∧
          W.target ((S'.rot⁻¹ * Dart.flip K') d).1.2 = x ∧ W.target d.1.2 = y := by
  classical
  have hbdry := W.boundary_faces
  constructor
  · rintro ⟨⟨w, hw⟩, hfree⟩
    obtain ⟨hpx, hpy, -, hxy, -, -⟩ := ne_of_mem_orientation W.isOrientation hw
    have hb := (free_side_iff W.isOrientation hw).1 hfree
    have h3 : ({p, x, y} : Finset (Fin m)).card = 3 := by simp [hpx, hpy, hxy]
    rcases (hbdry _).1 (by convert hb) with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
    · have hac : a.card = 3 := by
        rw [← Finset.card_image_of_injective a W.source_strictMono.injective, he, h3]
      obtain ⟨r, hr⟩ := exists_ordTriangle ha hac
      obtain ⟨p₀, hp₀, hfp⟩ : ∃ p₀ ∈ a, W.source p₀ = p :=
        Finset.mem_image.1 (by rw [he]; simp)
      obtain ⟨d, hd, hdt⟩ := exists_fanDart S r (hr ▸ hp₀)
      obtain ⟨w', hw'⟩ := exists_mem_orientation_source W hdt
      rw [hd, hfp] at hw'
      have himg : ({p, W.source d.1.2, W.source ((S.rot⁻¹ * Dart.flip K) d).1.2} :
          Finset (Fin m)) = {p, x, y} := by
        rw [← he, ← hr, ← fanVertices S hdt]
        simp [hd, hfp]
      obtain ⟨ha', hb', -, hab', -, -⟩ := ne_of_mem_orientation W.isOrientation hw'
      have m1 := (Finset.ext_iff.1 himg (W.source d.1.2)).1 (by simp)
      have m2 := (Finset.ext_iff.1 himg (W.source ((S.rot⁻¹ * Dart.flip K) d).1.2)).1 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      replace m1 := m1.resolve_left (Ne.symm ha')
      replace m2 := m2.resolve_left (Ne.symm hb')
      refine Or.inl ⟨d, ⟨r, hdt⟩, by rw [hd, hfp], ?_⟩
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hab'
      · exact ⟨e1, e2⟩
      · exact absurd (e1 ▸ e2 ▸ hw' :) (hfree w')
      · exact absurd (e1.trans e2.symm) hab'
    · have hac : a.card = 3 := by
        rw [← Finset.card_image_of_injective a W.target_strictMono.injective, he, h3]
      obtain ⟨r, hr⟩ := exists_ordTriangle ha hac
      obtain ⟨p₀, hp₀, hfp⟩ : ∃ p₀ ∈ a, W.target p₀ = p :=
        Finset.mem_image.1 (by rw [he]; simp)
      obtain ⟨d, hd, hdt⟩ := exists_fanDart S' r (hr ▸ hp₀)
      obtain ⟨w', hw'⟩ := exists_mem_orientation_target W hdt
      rw [hd, hfp] at hw'
      have himg : ({p, W.target d.1.2, W.target ((S'.rot⁻¹ * Dart.flip K') d).1.2} :
          Finset (Fin m)) = {p, x, y} := by
        rw [← he, ← hr, ← fanVertices S' hdt]
        simp [hd, hfp]
      obtain ⟨hb', ha', -, hab', -, -⟩ := ne_of_mem_orientation W.isOrientation hw'
      have m1 := (Finset.ext_iff.1 himg (W.target d.1.2)).1 (by simp)
      have m2 := (Finset.ext_iff.1 himg (W.target ((S'.rot⁻¹ * Dart.flip K') d).1.2)).1 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      replace m1 := m1.resolve_left (Ne.symm ha')
      replace m2 := m2.resolve_left (Ne.symm hb')
      refine Or.inr ⟨d, ⟨r, hdt⟩, by rw [hd, hfp], ?_⟩
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
      · exact absurd (e2.trans e1.symm) hab'
      · exact absurd (e1 ▸ e2 ▸ hw' :) (hfree w')
      · exact ⟨e2, e1⟩
      · exact absurd (e2.trans e1.symm) hab'
  · rintro (⟨d, ⟨t, ht⟩, rfl, rfl, rfl⟩ | ⟨d, ⟨t, ht⟩, rfl, rfl, rfl⟩)
    · obtain ⟨w, hw⟩ := exists_mem_orientation_source W ht
      refine ⟨⟨w, hw⟩, (free_side_iff W.isOrientation hw).2 ?_⟩
      have := (hbdry (({d.1.1, d.1.2, ((S.rot⁻¹ * Dart.flip K) d).1.2} :
        Finset (Fin n)).image W.source)).2 (Or.inl ⟨_, (fanVertices_mem S ht).1, rfl⟩)
      simp only [Finset.image_insert, Finset.image_singleton] at this ⊢
      convert this
    · obtain ⟨w, hw⟩ := exists_mem_orientation_target W ht
      refine ⟨⟨w, hw⟩, (free_side_iff W.isOrientation hw).2 ?_⟩
      have := (hbdry (({d.1.1, ((S'.rot⁻¹ * Dart.flip K') d).1.2, d.1.2} :
        Finset (Fin n')).image W.target)).2 (Or.inr ⟨_, by
          rw [show ({d.1.1, ((S'.rot⁻¹ * Dart.flip K') d).1.2, d.1.2} : Finset (Fin n')) =
            {d.1.1, d.1.2, ((S'.rot⁻¹ * Dart.flip K') d).1.2} by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
          exact (fanVertices_mem S' ht).1, rfl⟩)
      simp only [Finset.image_insert, Finset.image_singleton] at this ⊢
      convert this

include W in
/-- No free dart comes from both surfaces. -/
theorem not_source_eq_target_side {d : K.Dart} {t : K.OrdTriangle} (ht : S.face d = Sum.inl t)
    {d' : K'.Dart} {t' : K'.OrdTriangle} (ht' : S'.face d' = Sum.inl t') :
    ¬ (W.source d.1.1 = W.target d'.1.1 ∧
      W.source d.1.2 = W.target ((S'.rot⁻¹ * Dart.flip K') d').1.2 ∧
      W.source ((S.rot⁻¹ * Dart.flip K) d).1.2 = W.target d'.1.2) := by
  classical
  rintro ⟨h1, h2, h3⟩
  obtain ⟨hK, hc⟩ := fanVertices_mem S ht
  obtain ⟨hK', -⟩ := fanVertices_mem S' ht'
  obtain ⟨j, e, -, hsub⟩ := W.common_faces _ hK _ hK' (by
    simp only [Finset.image_insert, Finset.image_singleton, h1, h2, h3]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

end ShortProofs.TuraevViroExtended

end
