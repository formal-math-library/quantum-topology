/-
Drawings of coloured graphs read as planar webs.
-/
import Canon.Lemmas.PlaneMaps.Webs.Layer
import Canon.Lemmas.PlaneMaps.Webs.Moves
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy

/-!
# Drawings read as planar webs

Every part of a drawing that begins with nothing is a web, deformed.

## Main definitions

* `CategoryTheory.PivotalCategoryB.WebNames.arrows`: the strands of a drawn web.
* `CategoryTheory.PivotalCategoryB.WebNames.starOf`: a vertex of a drawn web.

## Main results

* `CategoryTheory.PivotalCategoryB.WebNames.exists_shows`
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets Skein
  Skein.PlanarWebSignature Set Complex

universe t v u

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The strands of a web with a further layer. -/
theorem strands_concat (d : List S.Layer) (x : S.Layer) : strands (d ++ [x]) =
    (fun T => (T.1 - 2 * I, T.2.1 - 2 * I, T.2.2)) '' strands d ∪ layerStrands x := by
  simp [strands]

/-- The labels of a web with a further layer. -/
theorem labels_concat (d : List S.Layer) (x : S.Layer) : labels (d ++ [x]) =
    (fun T => (T.1 - 2 * I, T.2)) '' labels d ∪
      {T | x.2.1 = .vertex T.2 ∧ T.1 = piecePoint x} := by
  simp [labels]

/-- The strands of a drawn web lie in the half plane. -/
theorem im_nonpos_of_mem_strands : ∀ (d : List S.Layer), ∀ T ∈ strands d,
    T.1.im ≤ 0 ∧ T.2.1.im ≤ 0 := by
  intro d
  induction d using List.reverseRecOn with
  | nil => simp [strands]
  | append_singleton d x ih =>
    rw [strands_concat]
    rintro _ (⟨T, hT, rfl⟩ | ⟨i, c, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩)
    · have h := ih T hT
      simp only [sub_im, mul_im, re_ofNat, I_im, im_ofNat, I_re]
      constructor <;> linarith
    all_goals simp [piecePoint]

end Skein.PlanarWebSignature

namespace CategoryTheory.PivotalCategoryB

open GraphParts GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C}

/-- A germ moved by a translation. -/
theorem map_add_segmentGerm (z u q : ℂ) :
    Filter.map (OnePoint.map (· + z)) (segmentGerm u q) = segmentGerm (u + z) (q + z) := by
  have h := (Homeomorph.addRight z).isInducing.map_nhdsWithin_eq (openSegment ℝ u q) u
  have h' : (Homeomorph.addRight z) '' openSegment ℝ u q = openSegment ℝ (u + z) (q + z) := by
    simpa [add_comm] using openSegment_translate_image ℝ z u q
  rw [h'] at h
  exact (Filter.map_map.trans Filter.map_map.symm).trans
    (congrArg (Filter.map ((↑) : ℂ → OnePoint ℂ)) h)

omit [PivotalCategoryB C] in
/-- Straight strands moved by a translation. -/
theorem shift_arrowMarks (z : ℂ) (A : Set (L × ℂ × ℂ)) : shift z (arrowMarks (obj := obj) A) =
    arrowMarks ((fun a => (a.1, a.2.1 + z, a.2.2 + z)) '' A) := by
  have h : ∀ a b u : ℂ, u + z ∈ segment ℝ (a + z) (b + z) ↔ u ∈ segment ℝ a b := fun a b u => by
    rw [add_comm u, add_comm a, add_comm b, mem_segment_translate]
  ext m
  constructor
  · rintro ⟨_, ⟨a, ha, u, hu, hne, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, u + z, (h _ _ _).2 hu, fun e => hne (add_right_cancel e),
      congrArg (fun F => Sum.inl (a.1, F)) (map_add_segmentGerm z u a.2.2)⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, u, hu, hne, rfl⟩
    refine ⟨_, ⟨a, ha, u - z, (h _ _ _).1 (by simpa using hu), fun e => hne (sub_eq_iff_eq_add.1 e),
      rfl⟩, congrArg (fun F => Sum.inl (a.1, F)) ((map_add_segmentGerm z _ a.2.2).trans ?_)⟩
    rw [sub_add_cancel]

/-- A germ in a convex set. -/
theorem coe_image_mem_segmentGerm {S : Set ℂ} (hS : Convex ℝ S) {u q : ℂ} (hu : u ∈ S)
    (hq : q ∈ S) : (↑) '' S ∈ segmentGerm u q :=
  Filter.mem_map.2 (Filter.mem_of_superset self_mem_nhdsWithin fun _ hw =>
    mem_image_of_mem _ (hS.openSegment_subset hu hq hw))

omit [PivotalCategoryB C] in
/-- Straight strands in a convex set. -/
theorem in_of_mem_arrowMarks {A : Set (L × ℂ × ℂ)} {S : Set ℂ} (hS : Convex ℝ S)
    (h : ∀ a ∈ A, a.2.1 ∈ S ∧ a.2.2 ∈ S) {m : Mark obj} (hm : m ∈ arrowMarks A) :
    m.In ((↑) '' S) := by
  obtain ⟨a, ha, u, hu, -, rfl⟩ := hm
  exact coe_image_mem_segmentGerm hS (hS.segment_subset (h a ha).1 (h a ha).2 hu) (h a ha).2

namespace WebNames

variable {K : Empty → SignedCoupon obj} (N : WebNames K)

/-- A strand of a drawn web as a coloured arrow. -/
def arrow (T : ℂ × ℂ × N.sig.Colour) : L × ℂ × ℂ :=
  ((N.letter T.2.2).1, bif (N.letter T.2.2).2 then (T.1, T.2.1) else (T.2.1, T.1))

/-- The strands of a row. -/
theorem rowArrows_map (w : List N.sig.Colour) (f g : ℕ → ℂ) : rowArrows (w.map N.letter) f g =
    N.arrow '' {T | ∃ (i : ℕ) (c : N.sig.Colour), w[i]? = some c ∧ T = (f i, g i, c)} := by
  ext a
  constructor
  · rintro ⟨i, e, h, rfl⟩
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨_, ⟨i, c, hc, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, c, hc, rfl⟩, rfl⟩
    exact ⟨i, N.letter c, by rw [List.getElem?_map, hc, Option.map_some], rfl⟩

/-- The strands of a layer. -/
theorem image_layerStrands (x : N.sig.Layer) : N.arrow '' layerStrands x =
    rowArrows (x.1.map N.letter) (fun i => ⟨i, -2⟩) (fun i => ⟨i, 0⟩) ∪
      rowArrows (x.2.2.map N.letter) (fun i => ⟨x.1.length + x.2.1.dom.length + i, -2⟩)
        (fun i => ⟨x.1.length + x.2.1.cod.length + i, 0⟩) ∪
      rowArrows (x.2.1.dom.map N.letter) (fun i => ⟨x.1.length + i, -2⟩) (fun _ => piecePoint x) ∪
      rowArrows (x.2.1.cod.map N.letter) (fun _ => piecePoint x) fun i => ⟨x.1.length + i, 0⟩ := by
  have h₀ : ∀ i : ℕ, ((i : ℂ) - 2 * I : ℂ) = ⟨i, -2⟩ := fun i => Complex.ext (by simp) (by simp)
  have h₁ : ∀ i : ℕ, (i : ℂ) = ⟨i, 0⟩ := fun i => Complex.ext (by simp) (by simp)
  have h₂ : ∀ m n i : ℕ, ((m : ℂ) + n + i : ℂ) = ⟨m + n + i, 0⟩ := fun m n i =>
    Complex.ext (by simp) (by simp)
  have h₃ : ∀ m n i : ℕ, ((m : ℂ) + n + i - 2 * I : ℂ) = ⟨m + n + i, -2⟩ := fun m n i =>
    Complex.ext (by simp) (by simp)
  have h₄ : ∀ m i : ℕ, ((m : ℂ) + i : ℂ) = ⟨m + i, 0⟩ := fun m i =>
    Complex.ext (by simp) (by simp)
  have h₅ : ∀ m i : ℕ, ((m : ℂ) + i - 2 * I : ℂ) = ⟨m + i, -2⟩ := fun m i =>
    Complex.ext (by simp) (by simp)
  simp only [rowArrows_map, ← image_union]
  refine congrArg _ (Set.ext fun T => ?_)
  simp only [layerStrands, mem_ofPred_eq, mem_union, exists_or, or_assoc, ← h₀, ← h₁, ← h₂, ← h₃,
    ← h₄, ← h₅]

/-- The strands of a drawn web as coloured arrows. -/
def arrows (d : List N.sig.Layer) : Set (L × ℂ × ℂ) :=
  N.arrow '' strands d

/-- A vertex of a drawn web on the sphere, with the germs of its legs. -/
noncomputable def starOf (T : ℂ × N.sig.Vertex) :
    OnePoint ℂ × N.sig.Vertex × List (Filter (OnePoint ℂ)) :=
  (T.1, T.2, (List.range (N.sig.legs T.2).length).map fun i =>
    segmentGerm T.1 (T.1 + legDirection (N.sig.legs T.2).length i))

/-- The strands of a web with a further layer as coloured arrows. -/
theorem arrows_concat (d : List N.sig.Layer) (x : N.sig.Layer) : N.arrows (d ++ [x]) =
    (fun a => (a.1, a.2.1 + ⟨0, -2⟩, a.2.2 + ⟨0, -2⟩)) '' N.arrows d ∪
      N.arrow '' layerStrands x := by
  have h : ∀ z : ℂ, z - 2 * I = z + ⟨0, -2⟩ := fun z => Complex.ext (by simp) (by simp; ring)
  rw [arrows, strands_concat, image_union, image_image, arrows, image_image]
  refine congrArg (· ∪ _) (image_congr fun T _ => ?_)
  simp only [arrow, h]
  cases (N.letter T.2.2).2 <;> rfl

/-- A layer with given ends below it is a layer of a web, when its colours have names; the name of a
vertex can be chosen. -/
theorem exists_layer {s : List N.sig.Colour} {P Q : List (L × Bool)} {x : DrawingPiece obj Empty}
    (hs : s.map N.letter = P ++ (pieceDom K x ++ Q)) {w : N.sig.Vertex}
    (hw : ∀ v, x = .inl v → N.star w = v)
    (hx : ∀ c i, x = .inr (.inl (c, i, false)) → (c, i) ∈ range N.letter) :
    ∃ X : N.sig.Layer, s = X.1 ++ X.2.1.dom ++ X.2.2 ∧ X.1.map N.letter = P ∧
      X.2.2.map N.letter = Q ∧ N.piece X.2.1 = x ∧ ∀ v, x = .inl v → X.2.1 = .vertex w := by
  obtain ⟨s₁, s', rfl, rfl, hs'⟩ := List.map_eq_append_iff.1 hs
  obtain ⟨s₂, s₃, rfl, h₂, rfl⟩ := List.map_eq_append_iff.1 hs'
  obtain ⟨y, rfl, hy, hy'⟩ : ∃ y : N.sig.Piece, s₂ = y.dom ∧ N.piece y = x ∧
      ∀ v, x = .inl v → y = .vertex w := by
    obtain v | ⟨c, i, _ | _⟩ | e := x
    · exact ⟨.vertex w, List.map_eq_nil_iff.1 h₂, congrArg Sum.inl (hw v rfl), fun _ _ => rfl⟩
    · obtain ⟨a, ha⟩ := hx c i rfl
      exact ⟨.cup a, List.map_eq_nil_iff.1 h₂, by simp [piece, ha], by simp⟩
    · obtain ⟨a, _, rfl, ha, h₃⟩ := List.map_eq_cons_iff.1 h₂
      obtain ⟨a', _, rfl, ha', h₄⟩ := List.map_eq_cons_iff.1 h₃
      obtain rfl := List.map_eq_nil_iff.1 h₄
      refine ⟨.cap a, ?_, by simp [piece, ha], by simp⟩
      rw [Piece.dom, N.letter_injective (ha'.trans (by rw [N.letter_dual, ha]) : N.letter a' =
        N.letter (N.sig.dual a))]
    · exact e.elim
  exact ⟨(s₁, y, s₃), by simp, rfl, rfl, hy, hy'⟩

/-- The web `d` with the upper ends `s` is the part `D` of a drawing, with the names `nm` for the
vertices: the map `Θ` of the sphere carries the strands and the vertices. -/
structure Shows (nm : OnePoint ℂ → N.sig.Vertex) {b : Drawings K} (D : drawingRow K [] ⟶ b)
    (s : List N.sig.Colour) (d : List N.sig.Layer) (Θ : OnePoint ℂ → OnePoint ℂ) : Prop where
  /-- It is a web. -/
  isWeb : N.sig.IsWeb [] s d
  /-- The upper ends. -/
  ends_eq : s.map N.letter = ends K b
  /-- The part of the drawing. -/
  value_eq : N.value d [] s isWeb ≫ (castIso _ ends_eq).hom = layersValue (pieceValue K) D
  /-- The strands. -/
  strands : Mark.map Θ '' arrowMarks (obj := obj) (drawnArrows K D) = arrowMarks (N.arrows d)
  /-- The vertices. -/
  stars : (fun t => (Θ t.1, nm t.1, t.2.2.map (Filter.map Θ))) '' {t | t ∈ drawnStars K D} =
    N.starOf '' labels d

variable {N}

/-- A part of a drawing with a further layer. -/
theorem Shows.cons {nm : OnePoint ℂ → N.sig.Vertex} {b c : Drawings K} {D : drawingRow K [] ⟶ b}
    {s : List N.sig.Colour} {d : List N.sig.Layer} {Θ : OnePoint ℂ → OnePoint ℂ}
    (h : N.Shows nm D s d Θ) (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ b c)
    (hnm : ∀ t ∈ drawnStars K (Quiver.Path.cons D l), N.star (nm t.1) = t.2.1)
    (hl : ∀ a ∈ drawnArrows K (Quiver.Path.cons D l), ∀ i, (a.1, i) ∈ range N.letter)
    (hΘ : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, Θ (⟨x, D.length + y⟩ : ℂ) = (⟨x, 2 * y⟩ : ℂ)) :
    ∃ Φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB Φ ∧
      Φ OnePoint.infty = OnePoint.infty ∧
      (∀ x y : ℝ, 2 ≤ y → Φ (⟨x, y⟩ : ℂ) = (⟨x, y - 2⟩ : ℂ)) ∧
      ∃ s' X, N.Shows nm (Quiver.Path.cons D l) s' (d ++ [X]) (Φ ∘ Θ) := by
  obtain ⟨⟨P, x, Q⟩, rfl, rfl⟩ := l
  obtain ⟨X, rfl, rfl, rfl, rfl, hX⟩ := N.exists_layer h.ends_eq
    (w := nm (⟨P.length, D.length + 1 / 2⟩ : ℂ))
    (fun v hv => by
      obtain rfl : x = .inl v := hv
      exact hnm _ (List.mem_append_right _ (List.mem_singleton_self _)))
    fun c i hc => by
      obtain rfl : x = .inr (.inl (c, i, false)) := hc
      exact hl _ (.inr ⟨P.length, (c, i), by simp [pieceCod], rfl⟩) i
  obtain ⟨B, hB, hB₀, hB₁, hB₂⟩ := exists_isLayerMap (X.1.map N.letter).length
    (pieceDom K (N.piece X.2.1)).length (pieceCod K (N.piece X.2.1)).length
  obtain ⟨T, hT, hT₁⟩ := Homeomorph.exists_vertical (f := fun _ y => y - 2) (by fun_prop)
    (fun _ _ _ h => sub_lt_sub_right h 2) (C := 2) fun _ y => by simp [sub_sub_cancel_left]
  have hΦ : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, (T.trans B ∘ Θ) (⟨x, D.length + y⟩ : ℂ) =
      B (⟨x, 2 * y - 2⟩ : ℂ) := fun x y hy => by
    rw [Function.comp_apply, hΘ x y hy, Homeomorph.trans_apply, hT₁]
  have hlow : EqOn (T.trans B) (OnePoint.map (· + ⟨0, -2⟩))
      (((↑) : ℂ → OnePoint ℂ) '' {z | z.im ≤ 0}) := by
    rintro _ ⟨⟨x, y⟩, hy, rfl⟩
    rw [Homeomorph.trans_apply, hT₁, hB₂ _ _ (.inl (by linarith [show y ≤ 0 from hy]))]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp) (by simp [sub_eq_add_neg]))
  have hw : N.sig.IsWeb (X.1 ++ X.2.1.dom ++ X.2.2) (X.1 ++ X.2.1.cod ++ X.2.2) [X] :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hT₀ : T OnePoint.infty = OnePoint.infty :=
    apply_infty_of_forall fun x y => hT₁ x y ▸ OnePoint.coe_ne_infty _
  refine ⟨T.trans B, hT.trans_homeomorph hB, (congrArg B hT₀).trans hB₀, fun x y hy => ?_,
    X.1 ++ X.2.1.cod ++ X.2.2, X, h.isWeb.append hw, ?_, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hT₁, hB₂ _ _ (.inr (by linarith))]
  · simp [ends, N.pieceCod_piece]
  · rw [value_append h.isWeb hw]
    change _ = layersValue (pieceValue K) D ≫ inWord (X.1.map N.letter) (X.2.2.map N.letter) _ _ _
    rw [← h.value_eq, Category.assoc]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (castIso_comp_inWord _ _ h.ends_eq _ _ _).symm
    simp only [value]
    rw [inWord_comp_castIso, inWord_comp_castIso]
  · have h₁ : drawnArrows K (Quiver.Path.cons D (⟨(X.1.map N.letter, N.piece X.2.1,
        X.2.2.map N.letter), rfl, rfl⟩ : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ _ _)) =
          drawnArrows K D ∪ _ ∪ _ := rfl
    have h₂ : ∀ a ∈ N.arrows d, a.2.1 ∈ {z : ℂ | z.im ≤ 0} ∧ a.2.2 ∈ {z : ℂ | z.im ≤ 0} := by
      rintro _ ⟨t, ht, rfl⟩
      have h := im_nonpos_of_mem_strands d t ht
      rw [arrow]
      cases (N.letter t.2.2).2
      · exact h.symm
      · exact h
    have h₃ : Mark.map (T.trans B ∘ Θ) '' arrowMarks (obj := obj) (drawnArrows K D) =
        shift ⟨0, -2⟩ (arrowMarks (N.arrows d)) := by
      rw [← image_eq_shift (fun m hm => in_of_mem_arrowMarks (convex_halfSpace_im_le 0) h₂ hm) hlow,
        ← h.strands, image_image]
      exact image_congr fun m _ => (Mark.map_map _ _ m).symm
    rw [h₁, union_assoc, arrowMarks_union, image_union, hB₁.image_layerArrows hΦ rfl, h₃,
      shift_arrowMarks, arrows_concat, arrowMarks_union, N.image_layerStrands]
    have h₄ : piecePoint X = ⟨X.1.length + (X.2.1.dom.length + X.2.1.cod.length - 1) / 2, -1⟩ :=
      Complex.ext (by simp [piecePoint]) (by simp [piecePoint])
    simp only [N.pieceDom_piece, N.pieceCod_piece, List.length_map, h₄, arrowMarks_union]
  · have h₁ : ∀ t ∈ labels d,
        ((T.trans B) t.1, t.2, (N.starOf t).2.2.map (Filter.map (T.trans B))) =
          N.starOf (t.1 - 2 * I, t.2) := by
      intro t ht
      have h₂ := im_le_of_mem_labels ht
      have h₃ : t.1 - 2 * I = t.1 + ⟨0, -2⟩ := Complex.ext (by simp) (by simp; ring)
      rw [starOf, h₃, hlow ⟨t.1, by simp only [mem_ofPred_eq]; linarith, rfl⟩]
      refine _root_.Prod.ext rfl (_root_.Prod.ext rfl ?_)
      dsimp only [starOf]
      rw [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp_apply, add_right_comm, ← map_add_segmentGerm]
      refine Filter.map_congr (Filter.mem_of_superset (coe_image_mem_segmentGerm
        (convex_halfSpace_im_le 0) ?_ ?_) hlow)
      · simp only [mem_ofPred_eq]
        linarith
      · simp only [mem_ofPred_eq, legDirection]
        simp
        linarith
    have h₂ : (fun t => ((T.trans B ∘ Θ) t.1, nm t.1, t.2.2.map (Filter.map (T.trans B ∘ Θ)))) ''
        {t | t ∈ drawnStars K D} = N.starOf '' ((fun t => (t.1 - 2 * I, t.2)) '' labels d) := by
      have h₃ := congrArg (image fun t => ((T.trans B) t.1, t.2.1, t.2.2.map
        (Filter.map (T.trans B)))) h.stars
      rw [image_image, image_image] at h₃
      rw [image_image, ← image_congr h₁]
      refine Eq.trans (image_congr fun t _ => ?_) h₃
      rw [List.map_map]
      rfl
    rw [labels_concat, image_union, ← h₂]
    obtain ⟨X₁, y, X₃⟩ := X
    have h₃ : ∀ y : N.sig.Piece, (∀ v, y ≠ .vertex v) →
        {t : ℂ × N.sig.Vertex | y = .vertex t.2 ∧ t.1 = piecePoint (X₁, y, X₃)} = ∅ := fun y h =>
      eq_empty_of_forall_notMem fun t ht => h _ ht.1
    cases y with
    | cup c =>
      rw [h₃ _ (by simp), image_empty, union_empty]
      rfl
    | cap c =>
      rw [h₃ _ (by simp), image_empty, union_empty]
      rfl
    | vertex v =>
      have h₄ : {t : ℂ × N.sig.Vertex | (.vertex v : N.sig.Piece) = .vertex t.2 ∧
          t.1 = piecePoint (X₁, .vertex v, X₃)} = {(piecePoint (X₁, .vertex v, X₃), v)} := by
        ext ⟨z, w⟩
        simp [eq_comm, and_comm]
      have h₅ : ∀ (A : List (OnePoint ℂ × (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) ×
          List (Filter (OnePoint ℂ)))) b, {t | t ∈ A ++ [b]} = {t | t ∈ A} ∪ {b} := fun A b =>
        Set.ext fun t => by simp [or_comm]
      have hlen : (pieceCod K (N.piece (.vertex v))).length = (N.sig.legs v).length := by
        rw [N.pieceCod_piece, List.length_map]
        rfl
      rw [h₄, image_singleton]
      refine (congrArg (image _) (h₅ (drawnStars K D) _)).trans ?_
      rw [image_union, image_singleton]
      refine congrArg (_ ∪ ·) (congrArg singleton (_root_.Prod.ext ?_ (_root_.Prod.ext ?_ ?_)))
      · refine (hΦ _ (1 / 2) (by norm_num)).trans ?_
        rw [show 2 * (1 / 2 : ℝ) - 2 = -1 by norm_num, hB₁.piece]
        refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
        rw [piecePoint_vertex, hlen]
        simp [pieceDom, piece]
      · have h₆ := hX (N.star v) rfl
        injection h₆ with h₆
        exact h₆.symm
      · refine List.ext_getElem (by simp [starOf, N.fst_star]) fun i hi _ => ?_
        have h₆ : IsLayerMap (X₁.map N.letter).length 0 (N.sig.legs v).length B := hlen ▸ hB₁
        have h₇ : i < (N.sig.legs v).length := by simpa [N.fst_star] using hi
        have h₈ := h₆.map_segmentGerm hΦ h₇
        simp only [starOf, List.getElem_map, List.getElem_mapIdx, List.getElem_range]
        refine h₈.trans ?_
        rw [piecePoint_vertex, List.length_map]
        refine congrArg (segmentGerm _) (Complex.ext ?_ ?_)
        · simp [legDirection]
        · simp [legDirection]

/-- **Every part of a drawing that begins with nothing is a web**, deformed, with arbitrary names
for the vertices. -/
theorem exists_shows (nm : OnePoint ℂ → N.sig.Vertex) {M : ℝ} :
    ∀ {b : Drawings K} (D : drawingRow K [] ⟶ b), D.length ≤ M →
      (∀ t ∈ drawnStars K D, N.star (nm t.1) = t.2.1) →
      (∀ a ∈ drawnArrows K D, ∀ i, (a.1, i) ∈ range N.letter) →
      ∃ (Θ : OnePoint ℂ ≃ₜ OnePoint ℂ) (s : List N.sig.Colour) (d : List N.sig.Layer),
        (Homeomorph.refl _).IsotopicB Θ ∧ Θ OnePoint.infty = OnePoint.infty ∧
        (∀ x, ∀ y ∈ Icc (0 : ℝ) (M - D.length),
          Θ (⟨x, D.length + y⟩ : ℂ) = (⟨x, 2 * y⟩ : ℂ)) ∧ N.Shows nm D s d Θ
  | _, .nil, hM, _, _ => by
    have hM : 0 ≤ M := (Nat.cast_zero (R := ℝ)).symm.trans_le hM
    have hm : Monotone fun y => max 0 (min y M) := fun a b h =>
      max_le_max le_rfl (min_le_min h le_rfl)
    obtain ⟨Θ, hΘ, hΘ₁⟩ := Homeomorph.exists_vertical (f := fun _ y => y + max 0 (min y M))
      (by fun_prop) (fun _ => strictMono_id.add_monotone hm) (C := M) fun _ y => by
        rw [add_sub_cancel_left, abs_of_nonneg (le_max_left _ _)]
        exact max_le hM (min_le_right _ _)
    refine ⟨Θ, [], [], hΘ, apply_infty_of_forall fun x y => hΘ₁ x y ▸ OnePoint.coe_ne_infty _,
      fun x y hy => ?_, rfl, rfl, ?_, ?_, ?_⟩
    · change y ∈ Icc 0 (M - (0 : ℕ)) at hy
      change Θ (⟨x, (0 : ℕ) + y⟩ : ℂ) = _
      rw [Nat.cast_zero, sub_zero] at hy
      rw [Nat.cast_zero, zero_add, hΘ₁, min_eq_left hy.2, max_eq_right hy.1, two_mul]
    · exact Category.id_comp (𝟙 _)
    · simp [drawnArrows, arrows, PlanarWebSignature.strands, arrowMarks]
    · simp [drawnStars, labels]
  | _, .cons D l, hM, hnm, hl => by
    have hM' : (D.length : ℝ) + 1 ≤ M := by exact_mod_cast hM
    obtain ⟨Θ, s, d, hΘ, hΘ₀, hΘ₁, h⟩ := exists_shows nm D (by linarith)
      (fun t ht => hnm t (by
        obtain ⟨⟨P, v | x, Q⟩, h⟩ := l
        · exact List.mem_append_left _ ht
        · exact ht))
      fun a ha => hl a (.inl (.inl ha))
    obtain ⟨Φ, hΦ, hΦ₀, hΦ₁, s', X, h'⟩ := h.cons l hnm hl fun x y hy =>
      hΘ₁ x y ⟨hy.1, by linarith [hy.2]⟩
    refine ⟨Θ.trans Φ, s', _, hΘ.trans_homeomorph hΦ, (congrArg Φ hΘ₀).trans hΦ₀,
      fun x y hy => ?_, h'⟩
    have e : ((Quiver.Path.cons D l).length : ℝ) = D.length + 1 := Nat.cast_succ _
    rw [e] at hy ⊢
    rw [add_assoc, Homeomorph.trans_apply, hΘ₁ x _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      hΦ₁ _ _ (by linarith [hy.1])]
    exact congrArg _ (Complex.ext rfl (by ring))

end WebNames

end CategoryTheory.PivotalCategoryB
