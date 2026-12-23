/-
The faces of A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Shading
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# The faces of A2 webs

An A2 web without lower ends is drawn in the lower half plane. It is non-elliptic exactly when each
face of the drawing that does not touch the real line has at least six sides.

The sides are counted by the vertices on the boundary of a face. A face meets each of them in one
corner: the signs of the strands, added from the left modulo three, are the same along a face and
different at the three corners of a vertex.

## Main results

* `Skein.A2.isNonElliptic_iff_sides`: non-elliptic webs and their internal faces.
-/

namespace Skein.A2Layers

open PlanarWebSignature WebDrawing

/-- The first level and the others. -/
theorem exists_le_succ_iff {q : ℕ → Prop} {n : ℕ} :
    (∃ L ≤ n + 1, q L) ↔ q 0 ∨ ∃ L ≤ n, q (L + 1) := by
  constructor
  · rintro ⟨- | L, hL, h⟩
    exacts [.inl h, .inr ⟨L, by omega, h⟩]
  · rintro (h | ⟨L, hL, h⟩)
    exacts [⟨0, by omega, h⟩, ⟨L + 1, by omega, h⟩]

/-- A shading is given by colours of the gaps at all levels. -/
theorem shading_iff_exists {l : List Layer} {g₀ g₁ : ℕ → Bool} {n : ℕ} {p : Prop} :
    Shading l g₀ g₁ n p ↔ ∃ g : ℕ → ℕ → Bool, g 0 = g₀ ∧ g l.length = g₁ ∧
      (∀ j : Fin l.length,
        Continues l[j].1 l[j].2.dom.length l[j].2.cod.length (g j) (g (j + 1))) ∧
      n = ∑ j : Fin l.length, l[j].2.corners l[j].1 (g (j + 1)) ∧
      (p ↔ ∃ L ≤ l.length, ∃ i, g L i = true) := by
  induction l generalizing g₀ n p with
  | nil =>
    rw [shading_nil_iff]
    constructor
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨fun _ => g₁, rfl, rfl, fun j => j.elim0, by simp, by simp [h]⟩
    · rintro ⟨g, rfl, rfl, -, rfl, h⟩
      exact ⟨rfl, by simp, by simpa using h⟩
  | cons s l ih =>
    obtain ⟨i, k⟩ := s
    rw [shading_cons_iff]
    simp only [ih]
    constructor
    · rintro ⟨_, _, q, hc, ⟨g, rfl, rfl, hg, rfl, hq⟩, rfl, hp⟩
      refine ⟨fun L => L.casesOn g₀ g, rfl, rfl, Fin.cases hc hg, ?_, ?_⟩
      · exact (Fin.sum_univ_succ (n := l.length) fun j : Fin ((i, k) :: l).length =>
          ((i, k) :: l)[j].2.corners ((i, k) :: l)[j].1 (g j)).symm
      · rw [List.length_cons, exists_le_succ_iff, hp, hq]
        exact Iff.rfl
    · rintro ⟨g, rfl, rfl, hg, rfl, hp⟩
      refine ⟨g 1, _, _, hg 0, ⟨fun L => g (L + 1), rfl, rfl, fun j => hg j.succ, rfl, Iff.rfl⟩,
        ?_, ?_⟩
      · exact Fin.sum_univ_succ (n := l.length) _
      · rw [hp, List.length_cons, exists_le_succ_iff]

variable {s : List A2.signature.Colour} (d : A2.signature.Web [] s)

/-- The sum of the signs of the strands on the left of a gap, modulo three. -/
def depth (L i : ℕ) : ZMod 3 :=
  (((levelWord [] d.1 L).take i).map fun e : ℤˣ => ((e : ℤ) : ZMod 3)).sum

/-- The signs at a piece add up to zero modulo three. -/
theorem sum_signs (p : A2.signature.Piece) :
    (p.dom.map fun e : ℤˣ => ((e : ℤ) : ZMod 3)).sum = 0 ∧
      (p.cod.map fun e : ℤˣ => ((e : ℤ) : ZMod 3)).sum = 0 := by
  rcases p with c | c | c <;> rcases Int.units_eq_one_or c with rfl | rfl <;> decide

/-- The depths go on beside the pieces. -/
theorem continues_depth {j : ℕ} {x : A2.signature.Layer} (hx : d.1[j]? = some x) :
    Continues x.1.length x.2.1.dom.length x.2.1.cod.length (depth d j) (depth d (j + 1)) := by
  have hw : levelWord [] d.1 j = x.1 ++ x.2.1.dom ++ x.2.2 := levelWord_eq d.2 hx
  have hw' : levelWord [] d.1 (j + 1) = x.1 ++ x.2.1.cod ++ x.2.2 := by simp [levelWord, hx]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [depth, hw, hw', List.append_assoc, List.take_append_of_le_length hi]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e (w : List A2.signature.Colour) : (x.1 ++ w ++ x.2.2).take (x.1.length + r + w.length) =
        x.1 ++ w ++ x.2.2.take r := by
      rw [show x.1.length + r + w.length = (x.1 ++ w).length + r by simp; omega,
        List.take_length_add_append]
    simp only [depth, hw, hw', e, List.map_append, List.sum_append, sum_signs]

/-- The positioned pieces of a web. -/
theorem getElem_strip {d : List A2.signature.Layer} (j : Fin (strip d).length) :
    ∃ x, d[(j : ℕ)]? = some x ∧ (strip d)[j] = (x.1.length, stripPiece x.2.1) := by
  have hj : (j : ℕ) < d.length := lt_of_lt_of_eq j.2 (List.length_map ..)
  exact ⟨d[(j : ℕ)], List.getElem?_eq_getElem hj, List.getElem_map ..⟩

/-- Colours of the gaps of a web that go on. -/
theorem isColouring_iff {g : ℕ → ℕ → Bool} : (numbers d).IsColouring g ↔
    ∀ j : Fin (strip d.1).length, Continues (strip d.1)[j].1 (strip d.1)[j].2.dom.length
      (strip d.1)[j].2.cod.length (g j) (g (j + 1)) := by
  have key (j : Fin (strip d.1).length) : Continues (strip d.1)[j].1 (strip d.1)[j].2.dom.length
      (strip d.1)[j].2.cod.length (g j) (g (j + 1)) ↔ Continues ((numbers d).left j)
        ((numbers d).lower j) ((numbers d).upper j) (g j) (g (j + 1)) := by
    obtain ⟨x, hx, e⟩ := getElem_strip j
    simp [e, numbers, hx, dom_stripPiece, cod_stripPiece]
  simp only [key]
  have e : (strip d.1).length = (numbers d).length := List.length_map ..
  exact ⟨fun h j => h j (e ▸ j.2), fun h j hj => h ⟨j, e.symm ▸ hj⟩⟩

/-- The depths at the three corners of a vertex are different. -/
theorem depth_vertex {j : ℕ} {x : A2.signature.Layer} (hx : d.1[j]? = some x) {v : ℤˣ}
    (hv : x.2.1 = .vertex v) :
    depth d (j + 1) (x.1.length + 1) = depth d (j + 1) x.1.length + ((v : ℤ) : ZMod 3) ∧
      depth d (j + 1) (x.1.length + 2) = depth d (j + 1) x.1.length + 2 * ((v : ℤ) : ZMod 3) := by
  have hw' : levelWord [] d.1 (j + 1) = x.1 ++ v :: v :: v :: x.2.2 := by
    simp [levelWord, hx, hv, Piece.cod]
  simp [depth, hw', List.take_length_add_append, two_mul]

/-- Of the corners of a vertex at most one has a given depth. -/
theorem corners_depth_le {j : ℕ} {x : A2.signature.Layer} (hx : d.1[j]? = some x) (g : ℕ → Bool)
    (c : ZMod 3) : (stripPiece x.2.1).corners x.1.length
      (fun i => g i && decide (depth d (j + 1) i = c)) ≤ 1 := by
  rcases h : x.2.1 with e | e | v
  · simp [stripPiece, Kind.corners]
  · simp [stripPiece, Kind.corners]
  · obtain ⟨h₁, h₂⟩ := depth_vertex d hx h
    simp only [stripPiece, Kind.corners, h₁, h₂]
    generalize depth d (j + 1) x.1.length = m
    generalize g x.1.length = b₀
    generalize g (x.1.length + 1) = b₁
    generalize g (x.1.length + 2) = b₂
    rcases Int.units_eq_one_or v with rfl | rfl <;> revert m c b₀ b₁ b₂ <;> decide

/-- The vertices in the closure of a set, by their layers. -/
theorem exists_nodes_eq (F : Set ℂ) : ∃ J : Finset (Fin (strip d.1).length),
    (∀ j, j ∈ J ↔ (∃ v, (strip d.1)[j].2 = .vert v) ∧ (numbers d).point j ∈ closure F) ∧
      (nodes d.1 ∩ closure F).encard = J.card := by
  classical
  refine ⟨Finset.univ.filter fun j => (∃ v, (strip d.1)[j].2 = .vert v) ∧
    (numbers d).point j ∈ closure F, fun j => by simp, ?_⟩
  have hi : Function.Injective fun j : Fin (strip d.1).length => (numbers d).point j := by
    intro i j h
    have h := congrArg Complex.im h
    simp only [WebDrawing.Numbers.point, add_left_inj] at h
    exact Fin.ext (le_antisymm (WebDrawing.Numbers.height_le_height.1 h.le)
      (WebDrawing.Numbers.height_le_height.1 h.ge))
  rw [← Set.encard_coe_eq_coe_finsetCard, ← hi.encard_image]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, mem_nodes_iff, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, x, v, hx, hv, rfl⟩, hz⟩
    have hj : j < (strip d.1).length :=
      lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hx).1 (List.length_map ..).symm
    obtain ⟨y, hy, e⟩ := getElem_strip ⟨j, hj⟩
    obtain rfl : x = y := Option.some_injective _ (hx.symm.trans hy)
    exact ⟨⟨j, hj⟩, ⟨⟨upOf v, by rw [e, hv]; rfl⟩, hz⟩, rfl⟩
  · rintro ⟨j, ⟨⟨v, hv⟩, hz⟩, rfl⟩
    obtain ⟨x, hx, e⟩ := getElem_strip j
    rw [e] at hv
    refine ⟨⟨j, x, signOf v, hx, ?_, rfl⟩, hz⟩
    rw [← dressPiece_stripPiece x.2.1, show stripPiece x.2.1 = _ from hv]
    rfl

/-- A piece with a shaded corner is a vertex. -/
theorem Kind.exists_of_corners_ne_zero {k : Kind} {i : ℕ} {g : ℕ → Bool} (h : k.corners i g ≠ 0) :
    (∃ v, k = .vert v) ∧ ∃ r, i ≤ r ∧ r ≤ i + k.cod.length ∧ g r = true := by
  cases k with
  | vert v =>
    refine ⟨⟨v, rfl⟩, ?_⟩
    by_contra! hg
    have h₀ := hg i le_rfl (by omega)
    have h₁ := hg (i + 1) (by omega) (by simp [Kind.cod])
    have h₂ := hg (i + 2) (by omega) (by simp [Kind.cod])
    simp only [ne_eq, Bool.not_eq_true] at h₀ h₁ h₂
    simp [Kind.corners, h₀, h₁, h₂] at h
  | cup => exact absurd rfl h
  | cap => exact absurd rfl h

/-- **Non-elliptic webs and their faces.** A web is non-elliptic exactly when each internal face of
its drawing, which is a component of the half plane without the drawing that does not touch the real
line, has at least six sides, that is, vertices on its boundary. -/
theorem _root_.Skein.A2.isNonElliptic_iff_sides : A2.IsNonElliptic (Quot.mk _ d) ↔
    ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
      Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
        6 ≤ (nodes d.1 ∩
          closure (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p)).encard := by
  have hlen : (strip d.1).length = (numbers d).length := List.length_map ..
  rw [isNonElliptic_iff_hasSixCorners, drawing_eq]
  constructor
  · intro h p hp hF
    obtain ⟨h₀, h₁, ⟨L, hL, i, hi⟩, hcl⟩ := WebDrawing.Numbers.colour_face hp hF
    have hg := (isColouring_iff d).1 (WebDrawing.Numbers.isColouring_face (W := numbers d) (p := p))
    obtain ⟨J, hJ, e⟩ := exists_nodes_eq d ((numbers d).face p)
    refine le_of_le_of_eq ?_ e.symm
    have h₂ := h _ _ (shading_iff_exists.2
      ⟨fun L' i' => (numbers d).colour ((numbers d).face p) L' i' &&
        decide (depth d L' i' = depth d L i), ?_, ?_, fun j => ?_, rfl, Iff.rfl⟩)
      ⟨L, hlen ▸ hL, i, ?_⟩
    · refine Nat.cast_le.2 (h₂.trans ?_)
      rw [← Finset.sum_subset J.subset_univ fun j _ hj => ?_]
      · refine (Finset.sum_le_card_nsmul J _ 1 fun j _ => ?_).trans_eq (by simp)
        obtain ⟨x, hx, e⟩ := getElem_strip j
        rw [e]
        exact corners_depth_le d hx _ _
      · by_contra hne
        obtain ⟨hv, r, hr, hr', hg⟩ := Kind.exists_of_corners_ne_zero hne
        obtain ⟨x, hx, e⟩ := getElem_strip j
        simp only [e, cod_stripPiece, List.length_map] at hr hr'
        exact hj ((hJ j).2 ⟨hv, hcl j (hlen ▸ j.2) r (by simpa [numbers, hx] using hr)
          (by simpa [numbers, hx] using hr') (Bool.and_eq_true_iff.1 hg).1⟩)
    · simp [h₀]
    · simp [hlen, h₁]
    · obtain ⟨x, hx, e⟩ := getElem_strip j
      have hc := continues_depth d hx
      have hg := hg j
      rw [e, dom_stripPiece, cod_stripPiece, List.length_map, List.length_map] at hg ⊢
      exact ⟨fun r hr => by simp only [hg.1 r hr, hc.1 r hr],
        fun r hr => by simp only [hg.2 r hr, hc.2 r hr]⟩
    · simp [hi]
  · intro h n p hs hp
    obtain ⟨g, h₀, h₁, hg, rfl, hp'⟩ := shading_iff_exists.1 hs
    obtain ⟨L, hL, i, hi⟩ := hp'.1 hp
    obtain ⟨hout, hF, hcl⟩ := ((isColouring_iff d).2 hg).face (fun i => congrFun h₀ i)
      (fun i => congrFun (hlen ▸ h₁) i) (hlen ▸ hL) hi
    obtain ⟨J, hJ, e⟩ := exists_nodes_eq d ((numbers d).face ((numbers d).gap L i))
    have h₂ := Nat.cast_le.1 ((h _ hout hF).trans_eq e)
    refine h₂.trans (le_trans ?_ (Finset.sum_le_sum_of_subset J.subset_univ))
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.2 fun hz => ?_
    obtain ⟨⟨v, hv⟩, hj⟩ := (hJ j).1 hj
    have hc := hg j
    obtain ⟨x, hx, e⟩ := getElem_strip j
    have ha : (numbers d).left j = (strip d.1)[j].1 := by simp [e, numbers, hx]
    have hm : (numbers d).lower j = (strip d.1)[j].2.dom.length := by
      simp [e, numbers, hx, dom_stripPiece]
    have hm' : (numbers d).upper j = (strip d.1)[j].2.cod.length := by
      simp [e, numbers, hx, cod_stripPiece]
    have hcl := hcl j (hlen ▸ j.2) hj
    rw [ha, hm, hm'] at hcl
    rw [hv] at hc hcl hz
    generalize (strip d.1)[j].1 = a at hc hcl hz
    simp only [Kind.corners, Nat.add_eq_zero_iff, Bool.toNat_eq_zero] at hz
    obtain ⟨⟨z₀, z₁⟩, z₂⟩ := hz
    have e₀ : g j a = false := (hc.1 a le_rfl).symm.trans z₀
    have e₃ : g (j + 1) (a + 3) = false := (hc.2 a le_rfl).trans e₀
    obtain ⟨r, hr, hr', hg⟩ | ⟨r, hr, hr', hg⟩ := hcl
    · obtain rfl : r = a := by simp [Kind.dom] at hr'; omega
      exact absurd (hg.symm.trans e₀) (by simp)
    · simp only [Kind.cod, List.length_cons, List.length_nil] at hr'
      obtain rfl | rfl | rfl | rfl : r = a ∨ r = a + 1 ∨ r = a + 2 ∨ r = a + 3 := by omega
      exacts [absurd (hg.symm.trans z₀) (by simp), absurd (hg.symm.trans z₁) (by simp),
        absurd (hg.symm.trans z₂) (by simp), absurd (hg.symm.trans e₃) (by simp)]

end Skein.A2Layers
