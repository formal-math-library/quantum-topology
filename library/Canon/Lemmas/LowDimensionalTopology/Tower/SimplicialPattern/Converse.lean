/-
A pattern in which no curve crosses an edge twice is that of numbers of flat discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers

/-!
# Patterns crossing every edge once come from numbers

In the complex of cells of ordered tetrahedra let no curve of a pattern cross an edge twice. Then
its arcs run round the corners, round every corner the least of the three numbers of arcs occurs
twice, and so the numbers are those of triangles and of one type of square in each tetrahedron.

## Main results

* `Simplicial.exists_numbers`: the numbers of discs with given arcs in one tetrahedron.
* `IsStageData.exists_eq_numbersPattern`: the pattern is that of numbers of flat discs.
* `IsStageData.exists_labelledNumbers`: so its points lie on the discs of numbers, equally spaced.
-/

open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing StateCircles

namespace NormalSurfaces.Knottedness

namespace Simplicial

/-- A corner and a face at it name one dart with this tail. -/
theorem exists_dart_of_corner : ∀ a e : Fin 4, a ≠ e → ∃ x : EdgeDart, x.1 = a ∧ apex x = e := by
  decide +kernel

/-- A dart is named by its tail and its face. -/
theorem eq_of_fst_eq_apex_eq : ∀ x y : EdgeDart, x.1 = y.1 → apex x = apex y → x = y := by
  decide +kernel

/-- The two faces at an edge name its two darts. -/
theorem exists_dart_of_faces : ∀ a b c c' : Fin 4, a ≠ b → c ≠ a → c ≠ b → c' ≠ a → c' ≠ b →
    c ≠ c' → ∃ x : EdgeDart, apex x = c ∧ apex (flip x) = c' ∧
      (x.1 = a ∧ far x = b ∨ x.1 = b ∧ far x = a) := by
  decide +kernel

/-- An edge in a face has a dart in it. -/
theorem exists_dart_of_edge : ∀ a b e : Fin 4, a ≠ b → e ≠ a → e ≠ b →
    ∃ x : EdgeDart, apex x = e ∧ (x.1 = a ∧ far x = b ∨ x.1 = b ∧ far x = a) :=
  fun a b e h₁ h₂ h₃ =>
  let ⟨c, hca, hcb, hce⟩ := (by decide : ∀ a b e : Fin 4, ∃ c, c ≠ a ∧ c ≠ b ∧ e ≠ c) a b e
  let ⟨x, hx, _, hx'⟩ := exists_dart_of_faces a b e c h₁ h₂ h₃ hca hcb hce
  ⟨x, hx, hx'⟩

/-- The faces round a corner, by its turns. -/
theorem apex_rot : ∀ x : EdgeDart, apex x ≠ apex (rot x) ∧ apex x ≠ apex (rot (rot x)) ∧
    apex (rot x) ≠ apex (rot (rot x)) ∧ (rot x).1 = x.1 ∧ (rot (rot x)).1 = x.1 := by
  decide +kernel

/-- **The numbers of discs with given arcs in one tetrahedron**: the numbers of arcs of a face
round the corners agree on every edge and the least at the first corner occurs twice. -/
theorem exists_numbers (R : Fin 4 → Fin 4 → ℕ)
    (hedge : ∀ a b c c' : Fin 4, a ≠ b → c ≠ a → c ≠ b → c' ≠ a → c' ≠ b →
      R c a + R c b = R c' a + R c' b)
    (hmin : ∀ e e' e'' : Fin 4, e ≠ 0 → e' ≠ 0 → e'' ≠ 0 → e ≠ e' → e ≠ e'' → e' ≠ e'' →
      ¬ (R e 0 < R e' 0 ∧ R e 0 < R e'' 0)) :
    ∃ (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ), (∀ k l, k ≠ l → Q k = 0 ∨ Q l = 0) ∧
      ∀ e a, a ≠ e → R e a = T a + ∑ k, if squareMate k e = a then Q k else 0 := by
  have e₀₁ := hedge 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e₀₂ := hedge 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e₀₃ := hedge 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e₁₂ := hedge 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e₁₃ := hedge 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e₂₃ := hedge 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have m₁ := hmin 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m₂ := hmin 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m₃ := hmin 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  set T₀ := min (R 1 0) (min (R 2 0) (R 3 0)) with hT₀
  refine ⟨![T₀, R 0 1 - (R 1 0 - T₀), R 0 2 - (R 2 0 - T₀), R 0 3 - (R 3 0 - T₀)],
    ![R 1 0 - T₀, R 2 0 - T₀, R 3 0 - T₀], fun k l hkl => ?_, fun e a hae => ?_⟩
  · fin_cases k <;> fin_cases l <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ne_eq, not_true_eq_false] at hkl ⊢ <;>
      omega
  · have hmate : ∀ k : Fin 3, ∀ e a : Fin 4, squareMate k e = a ↔
        (![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k e : Fin 4) = a := by decide
    simp only [hmate, Fin.sum_univ_three]
    fin_cases e <;> fin_cases a <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, if_true, if_false, ne_eq,
        not_true_eq_false] at hae ⊢ <;>
      omega

end Simplicial

namespace PatternedComplex.Pattern

variable {C : PatternedComplex}

/-- Patterns with the same numbers and the same arcs are one. -/
theorem eq_of_count_eq {P Q : C.Pattern} (hc : P.count = Q.count)
    (ha : ∀ (p : Point P.count) (q : Point Q.count), p.1 = q.1 → p.2.1 = q.2.1 →
      (P.arc p).1 = (Q.arc q).1 ∧ (P.arc p).2.1 = (Q.arc q).2.1) : P = Q := by
  obtain ⟨c, _, _, _, a, _, _, _, _, _⟩ := P
  obtain ⟨c', _, _, _, a', _, _, _, _, _⟩ := Q
  dsimp only at hc
  subst hc
  obtain rfl : a = a' := Equiv.ext fun p => Point.ext_val (ha p p rfl rfl).1 (ha p p rfl rfl).2
  rfl

/-- Round every corner the least of the numbers of arcs occurs twice, if no curve crosses an edge
twice. -/
theorem not_strict_least (h3 : ∀ d, C.next (C.next (C.next d)) = d) (P : C.Pattern)
    (honce : ∀ d (i j : Fin (P.count d)), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {s : Fin C.size → ℕ} (hs : ∀ d, P.count d = s d + s (C.next d))
    (harc : P.arc = triangleArc h3 hs) (d : Fin C.size) :
    ¬ (s d < s (C.rot d) ∧ s d < s (C.rot (C.rot d))) := by
  rintro ⟨h₂, h₃⟩
  set j := s d with hjdef
  have hnf : ∀ y, C.next (C.flip y) = C.rot y := C.next_flip
  have hn2 : ∀ y, C.next (C.next (C.rot y)) = C.flip y := fun y => by rw [← hnf y, h3]
  have hcf : ∀ y, P.count (C.flip y) = s (C.flip y) + s (C.rot y) := fun y => by rw [hs, hnf]
  have hflip : ∀ y, P.count (C.flip y) = P.count y := P.count_flip
  have hr₃ : C.rot (C.rot (C.rot d)) = d := C.rot_rot_rot d
  have c₁ : j < P.count d := by rw [← hflip, hcf]; omega
  have c₂ : j < P.count (C.rot d) := by rw [hs]; omega
  have c₃ : j < P.count (C.rot (C.rot d)) := by rw [hs]; omega
  -- arcs round the tail
  have tail : ∀ (y : Fin C.size) (hy : j < P.count y) (hy' : j < P.count (C.rot y)),
      j < s (C.rot y) → P.SameCurve ⟨C.rot y, ⟨j, hy'⟩⟩ ⟨y, ⟨j, hy⟩⟩ := by
    intro y hy hy' hlt
    refine (P.sameCurve_arc _).trans ?_
    have e : P.flipPoint (P.arc ⟨C.rot y, ⟨j, hy'⟩⟩) = ⟨y, ⟨j, hy⟩⟩ := by
      obtain ⟨e₁, e₂⟩ := triangleArc_of_lt h3 hs (p := (⟨C.rot y, ⟨j, hy'⟩⟩ : Point P.count)) hlt
      rw [← harc] at e₁ e₂
      refine Point.ext_val ?_ ?_
      · rw [Pattern.fst_flipPoint, e₁, hn2, C.flip_flip]
      · rw [Pattern.val_flipPoint, e₂, e₁]
        simp only [hn2, hflip]
        omega
    exact e ▸ P.sameCurve_flipPoint _
  have t₁ := tail d c₁ c₂ h₂
  have t₂ := tail (C.rot d) c₂ c₃ h₃
  -- the arcs away from the tail end on one dart
  obtain ⟨a₁, a₂⟩ := triangleArc_of_le h3 hs (p := (⟨d, ⟨j, c₁⟩⟩ : Point P.count)) le_rfl
  rw [← harc] at a₁ a₂
  simp only at a₁ a₂
  set A := P.arc ⟨d, ⟨j, c₁⟩⟩
  set g := P.flipPoint ⟨C.rot (C.rot d), ⟨j, c₃⟩⟩
  have g₁ : g.1 = C.next (C.next d) := by
    rw [show g.1 = C.flip (C.rot (C.rot d)) from Pattern.fst_flipPoint _ _, ← hn2, hr₃]
  have hg : P.count (C.next (C.next d)) = P.count (C.rot (C.rot d)) := by
    rw [← hflip (C.rot (C.rot d)), ← hn2, hr₃]
  have g₂ : g.2.1 = P.count (C.rot (C.rot d)) - 1 - j := Pattern.val_flipPoint _ _
  have hsd := hs (C.next (C.next d))
  rw [h3, ← hjdef] at hsd
  have hlt : g.2.1 < s g.1 := by have := congrArg s g₁; omega
  obtain ⟨b₁, b₂⟩ := triangleArc_of_lt h3 hs hlt
  rw [← harc] at b₁ b₂
  have gnext : C.next (C.next g.1) = C.next d := by rw [g₁, h3]
  have B₁ : (P.arc g).1 = A.1 := by rw [b₁, gnext, a₁]
  have B₂ : (P.arc g).2.1 = P.count (C.next d) - 1 - g.2.1 := by rw [b₂, gnext]
  have same : P.SameCurve A (P.arc g) :=
    (P.sameCurve_arc _).symm.trans ((t₂.trans t₁).symm.trans
      ((P.sameCurve_flipPoint _).trans (P.sameCurve_arc g)))
  have eB : P.arc g = ⟨A.1, ⟨(P.arc g).2.1, B₁ ▸ (P.arc g).2.2⟩⟩ := Point.ext_val B₁ rfl
  rw [eB] at same
  have := congrArg Fin.val (honce A.1 A.2 _ same)
  simp only at this
  have := hs d
  have := hs (C.next d)
  omega

end PatternedComplex.Pattern

namespace IsStageData

open Simplicial PatternedComplex

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} (h : IsStageData v)
  (P : h.simplicialComplex.Pattern)

/-- A face with its corners in another tetrahedron is matched with a face of it. -/
theorem exists_matched_of_subset (h : IsStageData v) {w w' : Fin n} {a : Fin 4} (hne : w ≠ w')
    (hsub : ∀ d, d ≠ a → v w d ∈ Set.range (v w')) :
    ∃ a', Stage.Matched v (w, a) (w', a') := by
  have hF : Stage.faceSet v (w, a) ⊆ Finset.univ.image (v w') := fun z hz => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨d', e⟩ := hsub d (Finset.mem_erase.1 hd).1
    exact Finset.mem_image.2 ⟨d', Finset.mem_univ _, e⟩
  have hcard : ∀ (i : Fin n) (b : Fin 4), (Stage.faceSet v (i, b)).card = 3 := fun i b => by
    rw [Stage.faceSet, Finset.card_image_of_injective _ (h.injective i)]
    simp
  obtain ⟨z, hz, hzF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Stage.faceSet v (w, a)) (t := Finset.univ.image (v w'))
    (by rw [hcard, Finset.card_image_of_injective _ (h.injective w')]; simp)
  obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨a', hne.symm, (Finset.eq_of_subset_of_card_le (fun y hy => ?_)
    (by rw [hcard, hcard])).symm⟩
  obtain ⟨d', -, rfl⟩ := Finset.mem_image.1 (hF hy)
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.2
    ⟨fun e => hzF (by simp only at e; rw [← e]; exact hy), Finset.mem_univ _⟩)

/-- **A pattern in which no curve crosses an edge twice is that of numbers of flat discs**, when
different tetrahedra have different labels and the tetrahedra at an edge are joined through the
faces at it. -/
theorem exists_eq_numbersPattern
    (heq : ∀ t u, Set.range (v t) = Set.range (v u) → t = u)
    (hlink : ∀ t u b c b' c', b ≠ c → v t b = v u b' → v t c = v u c' →
      Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ v w i = v t b ∧
        v w j = v t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → v w d ∈ Set.range (v w')) t u)
    (honce : ∀ d (i j : Fin (P.count d)), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    ∃ (x : Fin n × Fin 10 → ℕ) (hx : IsLabelledNumbers v x), P = h.numbersPattern hx := by
  classical
  have hsys : IsArcSystem P.arc := by
    refine ⟨P.arc_arc, P.sameRegion_arc, P.between_arc, fun p e => P.arc_ne p ?_⟩
    obtain ⟨d, i⟩ := p
    have hp : P.arc ⟨d, i⟩ =
        ⟨d, ⟨(P.arc ⟨d, i⟩).2.1, (congrArg P.count e) ▸ (P.arc ⟨d, i⟩).2.2⟩⟩ :=
      Point.ext_val e rfl
    have hs := P.sameCurve_arc ⟨d, i⟩
    rw [hp] at hs
    exact hp.trans (congrArg (Sigma.mk d) (honce d i _ hs)).symm
  obtain ⟨s, hs, harc⟩ := exists_eq_triangleArc h.next_next_next_simplicialComplex
    h.next_simplicialComplex_ne hsys
  -- the numbers of arcs of a face round a corner
  choose dartAt hdartAt using exists_dart_of_corner
  let dart : Fin n → EdgeDart → Fin h.simplicialComplex.size := fun t y =>
    (edgeDartEquiv n).symm (t, y)
  have hdart : ∀ t y, h.dartCoord (dart t y) = (t, y) :=
    fun t y => (edgeDartEquiv n).apply_symm_apply _
  have hdart' : ∀ d, dart (h.dartCoord d).1 (h.dartCoord d).2 = d := fun d =>
    (edgeDartEquiv n).symm_apply_apply d
  let R : Fin n → Fin 4 → Fin 4 → ℕ := fun t e a =>
    if hae : a ≠ e then s (dart t (dartAt a e hae)) else 0
  have hR : ∀ d, R (h.dartCoord d).1 (apex (h.dartCoord d).2) (h.dartCoord d).2.1 = s d := by
    intro d
    have hne := (ends_ne (h.dartCoord d).2).2.1
    simp only [R, dif_pos hne]
    rw [eq_of_fst_eq_apex_eq _ _ (hdartAt _ _ hne).1 (hdartAt _ _ hne).2, hdart']
  have hcount : ∀ d, P.count d = R (h.dartCoord d).1 (apex (h.dartCoord d).2) (h.dartCoord d).2.1 +
      R (h.dartCoord d).1 (apex (h.dartCoord d).2) (far (h.dartCoord d).2) := fun d => by
    have := hR (h.simplicialComplex.next d)
    rw [h.dartCoord_next, (apex_rot_flip _).1, (ends_next _).1] at this
    rw [hs, hR, this]
  have hedge : ∀ t a b c c', a ≠ b → c ≠ a → c ≠ b → c' ≠ a → c' ≠ b →
      R t c a + R t c b = R t c' a + R t c' b := by
    intro t a b c c' hab hca hcb hca' hcb'
    rcases eq_or_ne c c' with rfl | hcc
    · rfl
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := exists_dart_of_faces a b c c' hab hca hcb hca' hcb' hcc
    have e₁ := hcount (dart t y)
    have e₂ := hcount (h.simplicialComplex.flip (dart t y))
    rw [P.count_flip, h.dartCoord_flip] at e₂
    simp only [hdart, (ends_flip_rot _).1, (ends_flip_rot _).2.1, hy₁, hy₂] at e₁ e₂
    rcases hy₃ with ⟨ya, yb⟩ | ⟨ya, yb⟩ <;> rw [ya, yb] at e₁ e₂ <;> omega
  have hnums := fun t => exists_numbers (R t) (hedge t) fun e e' e'' he he' he'' h₁ h₂ h₃ => by
    obtain ⟨y, hy, hye⟩ := exists_dart_of_corner 0 e he.symm
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := apex_rot y
    have hrot : ∀ d, h.dartCoord (h.simplicialComplex.rot d) =
        ((h.dartCoord d).1, Simplicial.rot (h.dartCoord d).2) := fun d =>
      edgeDartEquiv_lift (n := n) _ d
    have hnot := Pattern.not_strict_least h.next_next_next_simplicialComplex P honce hs harc
      (dart t y)
    have w₀ := hR (dart t y)
    have w₁ := hR (h.simplicialComplex.rot (dart t y))
    have w₂ := hR (h.simplicialComplex.rot (h.simplicialComplex.rot (dart t y)))
    have k₁ : h.dartCoord (h.simplicialComplex.rot (dart t y)) = (t, Simplicial.rot y) := by
      rw [hrot, hdart]
    have k₂ : h.dartCoord (h.simplicialComplex.rot (h.simplicialComplex.rot (dart t y))) =
        (t, Simplicial.rot (Simplicial.rot y)) := by
      rw [hrot, k₁]
    rw [hdart] at w₀
    rw [k₁] at w₁
    rw [k₂] at w₂
    rw [← w₀, ← w₁, ← w₂] at hnot
    simp only [hy, r₄, r₅, hye] at hnot r₁ r₂ r₃
    have hne₁ := (ends_ne (Simplicial.rot y)).2.1
    have hne₂ := (ends_ne (Simplicial.rot (Simplicial.rot y))).2.1
    rw [r₄, hy] at hne₁
    rw [r₅, hy] at hne₂
    obtain ⟨p, q⟩ | ⟨p, q⟩ := (by decide : ∀ e e' e'' p q : Fin 4, e ≠ 0 → e' ≠ 0 → e'' ≠ 0 →
      p ≠ 0 → q ≠ 0 → e ≠ e' → e ≠ e'' → e' ≠ e'' → e ≠ p → e ≠ q → p ≠ q →
        p = e' ∧ q = e'' ∨ p = e'' ∧ q = e') e e' e'' _ _ he he' he'' hne₁.symm hne₂.symm
          h₁ h₂ h₃ r₁ r₂ r₃
    · rwa [p, q] at hnot
    · rw [p, q] at hnot
      exact fun hh => hnot ⟨hh.2, hh.1⟩
  choose T Q hQ hRT using hnums
  let x : Fin n × Fin 10 → ℕ := fun q =>
    if hk : q.2.1 < 4 then T q.1 ⟨q.2.1, hk⟩
    else if hk' : q.2.1 < 7 then Q q.1 ⟨q.2.1 - 4, by omega⟩ else 0
  have hd : IsDiscNumbers x := by
    refine ⟨fun t k l hk hl hkl => ?_, fun t k hk => ?_⟩
    · have hk4 : 4 ≤ k.1 := hk
      have hl4 : 4 ≤ l.1 := hl
      simp only [x, dif_neg (not_lt.2 hk4), dif_neg (not_lt.2 hl4)]
      split_ifs with h₁ h₂
      · refine hQ t _ _ fun e => hkl (Fin.ext ?_)
        have := congrArg Fin.val e
        simp only at this
        omega
      all_goals simp
    · simp only [x, dif_neg (show ¬ k.1 < 4 by omega), dif_neg (not_lt.2 hk)]
  have hsum : ∀ t e a, a ≠ e → arcSum x (t, e) a = R t e a := by
    intro t e a hae
    refine (hd.isFlatCoordinates.arcSum_eq (t := (t, false)) hae.symm).trans ?_
    rw [hRT t e a hae]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
    · simp [triangles, x]
    · refine if_congr Iff.rfl ?_ rfl
      have : ¬ k.val + 4 < 4 := by omega
      simp [squares, x, this, show k.val + 4 < 7 by omega]
  have hgaps : ∀ d, edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2) =
      P.count d + 1 := fun d => by
    obtain ⟨n₁, n₂, n₃⟩ := ends_ne (h.dartCoord d).2
    rw [edgeGaps_eq_arcSum x n₁ n₂.symm n₃.symm, hsum _ _ _ n₂, hsum _ _ _ n₃, hcount]
  have hx : IsLabelledNumbers v x := by
    refine ⟨hd, h.injective, heq, fun t u b c b' c' hb hc => ?_⟩
    rcases eq_or_ne b c with rfl | hbc
    · obtain rfl := h.injective u (hb.symm.trans hc)
      simp [edgeGaps_self]
    have hchain := hlink t u b c b' c' hbc hb hc
    revert b' c'
    induction hchain with
    | refl =>
      intro b' c' hb hc
      rw [h.injective t hb, h.injective t hc]
    | @tail i j _ hstep ih =>
      intro b' c' hb hc
      obtain ⟨a, i', j', -, hia, hja, ei, ej, hne, hsub⟩ := hstep
      obtain ⟨a', e⟩ := h.exists_matched_of_subset hne hsub
      have mb : v t b ∈ Stage.faceSet v (i, a) := Finset.mem_image.2
        ⟨i', Finset.mem_erase.2 ⟨hia, Finset.mem_univ _⟩, ei⟩
      have mc : v t c ∈ Stage.faceSet v (i, a) := Finset.mem_image.2
        ⟨j', Finset.mem_erase.2 ⟨hja, Finset.mem_univ _⟩, ej⟩
      obtain ⟨b₁, hb₁, eb⟩ := Finset.mem_image.1 mb
      obtain ⟨c₁, hc₁, ec⟩ := Finset.mem_image.1 mc
      rw [ih b₁ c₁ eb.symm ec.symm]
      have nb := (Finset.mem_erase.1 hb₁).1
      have nc := (Finset.mem_erase.1 hc₁).1
      have hbc₁ : b₁ ≠ c₁ := fun e' => hbc (h.injective t (by
        rw [← eb, ← ec]; exact congrArg (v i) e'))
      simp only at nb nc eb ec
      obtain rfl : b' = Stage.matchPerm h e b₁ := h.injective j
        (hb.symm.trans (eb.symm.trans (Stage.matchFun_spec h e nb).2.symm))
      obtain rfl : c' = Stage.matchPerm h e c₁ := h.injective j
        (hc.symm.trans (ec.symm.trans (Stage.matchFun_spec h e nc).2.symm))
      obtain ⟨y, hy, hy'⟩ := exists_dart_of_edge b₁ c₁ a hbc₁ nb.symm nc.symm
      subst hy
      have ek : h.dartCoord (h.simplicialComplex.glue (dart i y)) =
          (j, mapEdge (Stage.matchPerm h e) (Simplicial.flip y)) := by
        rw [show h.dartCoord (h.simplicialComplex.glue (dart i y)) =
          glueFun v (h.dartCoord (dart i y)) from edgeDartEquiv_gluePerm h _, hdart]
        exact (glueFun_of_matched h (d := (i, y)) e).2.1
      have g₁ := hgaps (dart i y)
      have g₂ := hgaps (h.simplicialComplex.glue (dart i y))
      rw [P.count_glue, ek] at g₂
      simp only [hdart, (ends_mapEdge _ _).1, (ends_mapEdge _ _).2, (ends_flip_rot _).1,
        (ends_flip_rot _).2.1] at g₁ g₂
      have hπ := (Stage.matchPerm h e).injective.ne hbc₁
      rcases hy' with ⟨ya, yb⟩ | ⟨ya, yb⟩ <;> rw [ya, yb] at g₁ g₂
      · rw [LowDimensionalTopology.Tower.edgeGaps_comm j (Stage.matchPerm h e b₁), g₁, g₂]
      · rw [LowDimensionalTopology.Tower.edgeGaps_comm i b₁, g₁, g₂]
  refine ⟨x, hx, ?_⟩
  have hc : P.count = h.edgePoints x := funext fun d => by
    have := h.edgeGaps_dart x d
    have := hgaps d
    omega
  have hsc : s = h.cornerArcs x := funext fun d => by
    rw [cornerArcs, hsum _ _ _ (ends_ne _).2.1, hR]
  refine Pattern.eq_of_count_eq hc fun p q e₁ e₂ => ?_
  obtain ⟨d, i⟩ := p
  obtain ⟨d', i'⟩ := q
  dsimp only at e₁ e₂
  subst e₁
  rw [harc]
  subst hsc
  rcases lt_or_ge i.1 (h.cornerArcs x d) with k | k
  · obtain ⟨a₁, a₂⟩ := triangleArc_of_lt h.next_next_next_simplicialComplex hs
      (p := (⟨d, i⟩ : Point P.count)) k
    obtain ⟨b₁, b₂⟩ := triangleArc_of_lt h.next_next_next_simplicialComplex (h.edgePoints_eq x)
      (p := (⟨d, i'⟩ : Point (h.edgePoints x))) (show i'.1 < _ by rw [← e₂]; exact k)
    refine ⟨a₁.trans b₁.symm, ?_⟩
    rw [a₂, b₂]
    simp only [hc, e₂]
  · obtain ⟨a₁, a₂⟩ := triangleArc_of_le h.next_next_next_simplicialComplex hs
      (p := (⟨d, i⟩ : Point P.count)) k
    obtain ⟨b₁, b₂⟩ := triangleArc_of_le h.next_next_next_simplicialComplex (h.edgePoints_eq x)
      (p := (⟨d, i'⟩ : Point (h.edgePoints x))) (show _ ≤ i'.1 by rw [← e₂]; exact k)
    refine ⟨a₁.trans b₁.symm, ?_⟩
    rw [a₂, b₂]
    simp only [hc, e₂]

/-- **A pattern in which no curve crosses an edge twice lies on the flat discs of numbers**: on
every edge its points are equally spaced, and the ends of an arc are on one disc. -/
theorem exists_labelledNumbers
    (heq : ∀ t u, Set.range (v t) = Set.range (v u) → t = u)
    (hlink : ∀ t u b c b' c', b ≠ c → v t b = v u b' → v t c = v u c' →
      Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ v w i = v t b ∧
        v w j = v t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → v w d ∈ Set.range (v w')) t u)
    (honce : ∀ d (i j : Fin (P.count d)), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    ∃ (x : Fin n × Fin 10 → ℕ) (_ : IsLabelledNumbers v x),
      (∀ d, P.count d + 1 =
        edgeGaps x (h.dartCoord d).1 (h.dartCoord d).2.1 (far (h.dartCoord d).2)) ∧
      ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
        j < x ((h.dartCoord p.1).1, k.castLE (by norm_num)) ∧
        ∀ q ∈ [p, P.arc p], discLevel x (h.dartCoord p.1).1 k
          (LowDimensionalTopology.Tower.edgePoint (h.dartCoord q.1).2.1 (far (h.dartCoord q.1).2)
            ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1 := by
  obtain ⟨x, hx, rfl⟩ := h.exists_eq_numbersPattern P heq hlink honce
  refine ⟨x, hx, fun d => (h.edgeGaps_dart x d).symm, fun p => ?_⟩
  obtain ⟨k, j, hj, h₁, h₂⟩ := h.exists_disc_arc hx p
  have key : ∀ q : Point (h.edgePoints x), h.pointSpot q =
      LowDimensionalTopology.Tower.edgePoint (h.dartCoord q.1).2.1 (far (h.dartCoord q.1).2)
        ((q.2.1 + 1 : ℕ) / (h.edgePoints x q.1 + 1 : ℕ)) := fun q => by
    rw [pointSpot, edgeGaps_dart]
    push_cast
    rfl
  refine ⟨k, j, hj, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rw [← key q]
  rcases hq with rfl | rfl
  exacts [h₁, h₂]

end IsStageData

end NormalSurfaces.Knottedness
