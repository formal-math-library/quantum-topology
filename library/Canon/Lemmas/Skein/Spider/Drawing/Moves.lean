/-
The moves of planar isotopy carry the drawings of webs with their vertices.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Collar
import Canon.Lemmas.Skein.Spider.Drawing.Exchange
import Canon.Lemmas.Skein.Spider.Drawing.Turn

/-!
# The moves of planar isotopy and the vertices of drawn webs

Each of the moves that generate the isotopy of layered webs carries the drawing of a web onto that
of the moved web, and the vertices of the moved layers with their legs to vertices with the same
label, read from the leg that has become the first.

## Main definitions

* `Skein.PlanarWebSignature.CarriesMove`: a homeomorphism carries a moved part of a web and its
  vertices.

## Main results

* `Skein.PlanarWebSignature.exists_carriesMove`: there is one for each move.
-/

open Set Complex Topology

namespace Skein.PlanarWebSignature

open WebDrawing PresentedBicategory

variable {S : PlanarWebSignature}

/-- The homeomorphism `ψ` of the plane carries the drawing of the web `below ++ x` onto that of
`below ++ y`. It fixes the upper half plane and moves the part `below` as a whole, except near its
upper ends. A vertex of `x` is carried with its legs to a vertex of `y`, which is one of its turns.
-/
structure CarriesMove (ψ : ℂ ≃ₜ ℂ) (below x y : List S.Layer) : Prop where
  /-- It fixes the upper half plane. -/
  fix : ∀ z, 0 ≤ z.im → ψ z = z
  /-- It moves the lower part as a whole. -/
  eq_add : ∀ z : ℂ, z.im ≤ -2 * x.length - 1 / 2 → ψ z = z + 2 * (x.length - y.length) * I
  /-- It carries the drawings onto each other. -/
  image_drawing : ψ '' drawing (below ++ x) = drawing (below ++ y)
  /-- A vertex is carried to one of its turns, and its legs to the corresponding legs. -/
  vertex : ∀ T ∈ labels x, ∃ k, (ψ T.1, S.turn^[k] T.2) ∈ labels y ∧
    CarriesLegs ψ (S.legs T.2).length k T.1 (ψ T.1)
  /-- All vertices are reached. -/
  exists_vertex : ∀ T' ∈ labels y, ∃ T ∈ labels x, ψ T.1 = T'.1

/-- The labelled vertices of a new layer. -/
theorem mem_labels_concat {d : List S.Layer} {x : S.Layer} {T : ℂ × S.Vertex} :
    T ∈ labels (d ++ [x]) ↔ (T.1 + 2 * I, T.2) ∈ labels d ∨ x.2.1 = .vertex T.2 ∧
      T.1 = piecePoint x := by
  rw [labels, List.foldl_append]
  refine or_congr_left ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨T, hT, rfl⟩
  simpa [labels] using hT

/-- The place of a drawn vertex. -/
theorem piecePoint_vertex (a : List S.Colour) (v : S.Vertex) (c : List S.Colour) :
    piecePoint (a, .vertex v, c) = ⟨a.length + ((S.legs v).length - 1) / 2, -1⟩ := by
  apply Complex.ext <;> simp [piecePoint, Piece.dom, Piece.cod]

/-- The legs of a vertex are carried as before by a map that moves points further off only. -/
theorem _root_.Skein.WebDrawing.CarriesLegs.comp {f g : ℂ → ℂ} {n k : ℕ} {p p' : ℂ}
    (h : CarriesLegs f n k p p') (hf : ContinuousAt f p) (hg : ∀ᶠ w in 𝓝 p', g w = w) :
    CarriesLegs (g ∘ f) n k p p' := by
  rw [← h.1] at hg
  refine ⟨hg.self_of_nhds.trans h.1, fun i hi => ?_⟩
  filter_upwards [h.2 i hi, hf.eventually hg] with w h₁ h₂
  rw [h₁, Function.comp, h₂]

variable {l r t : List S.Colour} {below : List S.Layer}

/-- Straight pieces of the strands above a drawing can be taken away. -/
theorem exists_homeomorph_vertical (hb : S.IsWeb [] t below) : ∃ g : ℂ ≃ₜ ℂ,
    (∀ z, 0 ≤ z.im → g z = z) ∧ (∀ z, z.im ≤ -9 / 2 → g z = z + 4 * I) ∧
      g '' ((fun z => z - 4 * I) '' drawing below ∪ vertical 4 t.length) = drawing below := by
  let d : S.Web [] t := ⟨below, hb⟩
  have h := (numbers d).exists_homeomorph_collar
  rwa [← drawing_eq, show (numbers d).width (numbers d).length = t.length from
    congrArg List.length (levelWord_length hb)] at h

/-- A homeomorphism that moves only the points of some layers, below other sets. -/
theorem image_union_of_forall_eq {G A A' : Set ℂ} {h : ℝ} (hG : ∀ z ∈ G, z.im ≤ -h) {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ z, z.im ∉ Ioo (-h) 0 → φ z = z) (hA : φ '' A = A') : φ '' (G ∪ A) = G ∪ A' := by
  rw [image_union, hA]
  congr 1
  exact (image_congr fun z hz => hφ z fun hz' => hz'.1.not_ge (hG z hz)).trans (image_id' _)

/-- The drawing of two further layers. -/
theorem drawing_two (d : List S.Layer) (x y : S.Layer) : drawing (d ++ [x, y]) =
    (fun z => z - 4 * I) '' drawing d ∪ ((fun z => z - 2 * I) '' drawLayer x ∪ drawLayer y) := by
  rw [show d ++ [x, y] = d ++ [x] ++ [y] by simp, drawing_concat, drawing_concat, image_union,
    ← image_comp, union_assoc]
  congr 2
  ext z
  simp
  ring

/-- A web that moves down by four. -/
theorem im_le_of_mem_image_drawing {d : List S.Layer} {z : ℂ}
    (hz : z ∈ (fun z => z - 4 * I) '' drawing d) : z.im ≤ -4 := by
  obtain ⟨z, hz, rfl⟩ := hz
  have := im_nonpos_of_mem_drawing hz
  simp
  linarith

/-- The exchange of distant layers. -/
theorem exists_carriesMove_exchange (below : List S.Layer) (a : List S.Colour) (p : S.Piece)
    (b : List S.Colour) (p' : S.Piece) (c : List S.Colour) : ∃ ψ, CarriesMove ψ below
      [(a, p, b ++ p'.dom ++ c), (a ++ p.cod ++ b, p', c)]
      [(a ++ p.dom ++ b, p', c), (a, p, b ++ p'.cod ++ c)] := by
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := exists_homeomorph_exchange a.length b.length c.length p.dom.length
    p.cod.length p'.dom.length p'.cod.length
  have key : ∀ {x y : S.Layer} {T : ℂ × S.Vertex}, T ∈ labels [x, y] ↔
      (x.2.1 = .vertex T.2 ∧ T.1 + 2 * I = piecePoint x) ∨ y.2.1 = .vertex T.2 ∧
        T.1 = piecePoint y := fun {x y T} => by
    rw [show [x, y] = [] ++ [x] ++ [y] from rfl, mem_labels_concat, mem_labels_concat]
    simp [labels]
  refine ⟨φ, fun z hz => h₁ z fun h => h.2.not_ge hz, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [h₁ z fun h => ?_]
    · simp
    · have := h.1
      simp at hz
      linarith
  · rw [drawing_two, drawing_two]
    refine image_union_of_forall_eq (h := 4) (fun z => im_le_of_mem_image_drawing) h₁ ?_
    simpa only [drawLayer_eq, List.length_append] using h₂
  · rintro ⟨q, v⟩ hT
    rw [key, ← eq_sub_iff_add_eq] at hT
    simp only at hT
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have hφ := h₃ rfl
      have hq : q = ⟨a.length + ((S.legs v).length - 1) / 2, -3⟩ := by
        rw [h, piecePoint_vertex]
        apply Complex.ext <;> norm_num
      refine ⟨0, key.2 (.inr ⟨rfl, ?_⟩), ?_⟩
      · rw [hq, piecePoint_vertex]
        exact hφ.1
      · rw [hq]
        exact hφ.1 ▸ hφ
    · have hφ := h₄ rfl
      have hq : q = ⟨a.length + p.cod.length + b.length + ((S.legs v).length - 1) / 2, -1⟩ := by
        rw [h, piecePoint_vertex, List.length_append, List.length_append]
        push_cast
        rfl
      refine ⟨0, key.2 (.inl ⟨rfl, ?_⟩), ?_⟩
      · rw [← eq_sub_iff_add_eq, hq, piecePoint_vertex, List.length_append, List.length_append]
        refine hφ.1.trans (Complex.ext ?_ ?_)
        · simp [Piece.cod]
        · norm_num
      · rw [hq]
        exact hφ.1 ▸ hφ
  · rintro ⟨q, v⟩ hT
    rw [key, ← eq_sub_iff_add_eq] at hT
    simp only at hT
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(piecePoint (a ++ p.cod ++ b, .vertex v, c), v), key.2 (.inr ⟨rfl, rfl⟩), ?_⟩
      rw [piecePoint_vertex, piecePoint_vertex, List.length_append, List.length_append,
        List.length_append, List.length_append]
      push_cast
      refine (h₄ rfl).1.trans (Complex.ext ?_ ?_)
      · simp [Piece.cod]
      · norm_num
    · refine ⟨(piecePoint (a, .vertex v, b ++ p'.dom ++ c) - 2 * I, v), key.2 (.inl ⟨rfl, ?_⟩), ?_⟩
      · simp
      · rw [piecePoint_vertex, piecePoint_vertex]
        refine Eq.trans (congrArg φ (Complex.ext ?_ ?_)) (h₃ rfl).1
        · simp [Piece.cod]
        · norm_num

/-- A zigzag is made straight and taken away. -/
theorem exists_carriesMove_zigzag (hb : S.IsWeb [] t below) {x y : S.Layer} {φ : ℂ ≃ₜ ℂ}
    (h₁ : ∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → φ z = z)
    (h₂ : φ '' ((fun z => z - 2 * I) '' drawLayer x ∪ drawLayer y) = vertical 4 t.length)
    (hl : labels [x, y] = ∅) : ∃ ψ, CarriesMove ψ below [x, y] [] := by
  obtain ⟨g, h₃, h₄, h₅⟩ := exists_homeomorph_vertical hb
  refine ⟨φ.trans g, fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, h₁ z fun h => h.2.not_ge hz, h₃ z hz]
  · rw [List.length_cons, List.length_cons, List.length_nil] at hz ⊢
    norm_num at hz ⊢
    rw [h₁ z fun h => by linarith [h.1], h₄ z (by linarith)]
  · rw [drawing_two, List.append_nil, show ⇑(φ.trans g) = g ∘ φ from rfl, image_comp,
      image_union_of_forall_eq (fun z => im_le_of_mem_image_drawing) h₁ h₂, h₅]
  · rw [hl]
    exact fun _ h => h.elim
  · exact fun _ h => h.elim

/-- The turn of a vertex. -/
theorem exists_carriesMove_turn (hb : S.IsWeb [] (l ++ r) below) (v : S.Vertex) (c : S.Colour)
    (t : List S.Colour) (h : S.legs v = c :: t) : ∃ ψ, CarriesMove ψ below
      [(l, .cup (S.dual c), r), (l ++ [S.dual c], .vertex v, c :: r),
        (l, .cap (S.dual c), t ++ c :: r)] [(l, .vertex (S.turn v), r)] := by
  have hv : (S.legs v).length = t.length + 1 := by rw [h, List.length_cons]
  have hv' : (S.legs (S.turn v)).length = t.length + 1 := by
    rw [S.legs_turn, List.length_rotate, hv]
  obtain ⟨φ, h₁, h₂, h₆⟩ := exists_homeomorph_turn l.length r.length t.length
  obtain ⟨g, h₃, h₄, h₅⟩ := exists_homeomorph_vertical hb
  -- the strands are made straight below the vertex
  let g' : ℂ ≃ₜ ℂ := ((Homeomorph.addRight (2 * I)).trans g).trans (Homeomorph.subRight (2 * I))
  have k₁ : ∀ z : ℂ, -2 ≤ z.im → g' z = z := fun z hz => by
    change g (z + 2 * I) - 2 * I = z
    rw [h₃ _ (by simp; linarith), add_sub_cancel_right]
  have k₂ : ∀ z : ℂ, z.im ≤ -13 / 2 → g' z = z + 4 * I := fun z hz => by
    change g (z + 2 * I) - 2 * I = _
    rw [h₄ _ (by simp; linarith)]
    ring
  have k₃ : ∀ A : Set ℂ, g' '' ((fun z => z - 2 * I) '' A) = (fun z => z - 2 * I) '' (g '' A) :=
    fun A => by
      rw [← image_comp, ← image_comp]
      refine image_congr fun z _ => ?_
      change g (z - 2 * I + 2 * I) - 2 * I = _
      rw [sub_add_cancel]
      rfl
  have hx : ∀ T, T ∈ labels [(l, .cup (S.dual c), r), (l ++ [S.dual c], .vertex v, c :: r),
      (l, .cap (S.dual c), t ++ c :: r)] ↔ T = (⟨l.length + 1 + t.length / 2, -3⟩, v) := fun T => by
    rw [show ∀ x y z : S.Layer, [x, y, z] = [] ++ [x] ++ [y] ++ [z] from fun _ _ _ => rfl,
      mem_labels_concat, mem_labels_concat, mem_labels_concat, piecePoint_vertex, hv]
    simp only [labels, List.foldl_nil, mem_empty_iff_false, false_or, reduceCtorEq, false_and,
      or_false, Piece.vertex.injEq, Prod.ext_iff, eq_comm (a := v)]
    rw [and_comm, ← eq_sub_iff_add_eq]
    refine and_congr_left' (Eq.congr_right ?_)
    apply Complex.ext
    · simp
    · norm_num
  have hy : ∀ T, T ∈ labels [(l, .vertex (S.turn v), r)] ↔
      T = (⟨l.length + t.length / 2, -1⟩, S.turn v) := fun T => by
    rw [show ∀ x : S.Layer, [x] = [] ++ [x] from fun _ => rfl, mem_labels_concat,
      piecePoint_vertex, hv']
    simp [labels, Prod.ext_iff, and_comm, eq_comm (a := S.turn v)]
  have h₇ : CarriesLegs (φ.trans g') (t.length + 1) 1 ⟨l.length + 1 + t.length / 2, -3⟩
      ⟨l.length + t.length / 2, -1⟩ := by
    refine h₆.comp (g := g') φ.continuous.continuousAt ?_
    filter_upwards [continuous_im.continuousAt.eventually_const_lt
      (show (-2 : ℝ) < (⟨l.length + t.length / 2, -1⟩ : ℂ).im by norm_num)] with w hw
    exact k₁ w hw.le
  refine ⟨φ.trans g', fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, h₁ z fun h => h.2.not_ge hz, k₁ z (by linarith)]
  · simp only [List.length_cons, List.length_nil] at hz ⊢
    norm_num at hz ⊢
    rw [h₁ z fun h => by linarith [h.1], k₂ z (by linarith)]
  · have hG : ∀ z ∈ (fun z => z - 2 * I) '' ((fun z => z - 4 * I) '' drawing below), z.im ≤ -6 := by
      rintro - ⟨z, hz, rfl⟩
      have := im_le_of_mem_image_drawing hz
      simp
      linarith
    have e : ∀ x y z : S.Layer, drawing (below ++ [x, y, z]) =
        (fun z => z - 2 * I) '' ((fun z => z - 4 * I) '' drawing below) ∪
          ((fun z => z - 2 * I) '' ((fun z => z - 2 * I) '' drawLayer x ∪ drawLayer y) ∪
            drawLayer z) := fun x y z => by
      rw [show below ++ [x, y, z] = below ++ [x, y] ++ [z] by simp, drawing_concat, drawing_two,
        image_union, union_assoc]
    rw [e, show ⇑(φ.trans g') = g' ∘ φ from rfl, image_comp, drawing_concat]
    simp only [drawLayer_eq, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Piece.dom, Piece.cod, hv, hv']
    rw [Nat.add_comm r.length 1, ← Nat.add_assoc t.length, one_add_one_eq_two,
      image_union_of_forall_eq hG h₁ h₂, ← union_assoc, ← image_union, image_union, k₃,
      ← List.length_append, h₅]
    exact congrArg _ ((image_congr fun z hz => k₁ z hz.1.1).trans (image_id' _))
  · intro T hT
    obtain rfl := (hx T).1 hT
    exact ⟨1, (hy _).2 (Prod.ext h₇.1 rfl), by rw [hv, h₇.1]; exact h₇⟩
  · intro T hT
    obtain rfl := (hy T).1 hT
    exact ⟨_, (hx _).2 rfl, h₇.1⟩

/-- **Each move of planar isotopy carries the vertices of a web with their legs.** -/
theorem exists_carriesMove {s t : List S.Colour} {x y : List S.Layer} (h : S.IsotopyMove s t x y)
    (hb : S.IsWeb [] (l ++ s ++ r) below) :
    ∃ ψ, CarriesMove ψ below (whiskLayers l r x) (whiskLayers l r y) := by
  cases h with
  | exchange a p b p' c =>
    simpa [whiskLayers] using exists_carriesMove_exchange below (l ++ a) p b p' (c ++ r)
  | zigzagLeft c =>
    obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph_zigzag_left l.length r.length
    refine exists_carriesMove_zigzag hb hφ ?_ ?_
    · simpa [drawLayer_eq, Piece.dom, Piece.cod, Nat.add_comm 1, Nat.add_assoc] using hφ'
    · simp [labels]
  | zigzagRight c =>
    obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph_zigzag_right l.length r.length
    refine exists_carriesMove_zigzag hb hφ ?_ ?_
    · simpa [drawLayer_eq, Piece.dom, Piece.cod, Nat.add_comm 1, Nat.add_assoc] using hφ'
    · simp [labels]
  | turn v c t h =>
    simpa [whiskLayers] using exists_carriesMove_turn (by simpa using hb) v c t h

end Skein.PlanarWebSignature
