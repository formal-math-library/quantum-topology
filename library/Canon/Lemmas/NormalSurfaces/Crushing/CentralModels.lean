/-
The central cells as polytopes with known corners.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CornerShapes
import Canon.Lemmas.NormalSurfaces.Crushing.FlagModel
import Canon.Lemmas.NormalSurfaces.Crushing.RimPoint

/-!
# The corners of the central cells

The central region of a tetrahedron without squares has its corners at the rim points of the four
faces, and a prism at those of its two faces.  So both are polytopes whose incidences do not
depend on the coordinates.

## Main results

* `NormalSurfaces.isCornerModel_centralCore`, `NormalSurfaces.isCornerModel_centralPrism`.
* `NormalSurfaces.prismForm_mate`: a prism read from its other face.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing Equiv

namespace NormalSurfaces

/-- The points with coordinate sum one. -/
def sumOne : Set (Fin 4 → ℝ) := {y | ∑ i, y i = 1}

/-- The points with coordinate sum one form an affine subspace. -/
theorem sumOne_line_mem : ∀ y ∈ sumOne, ∀ z ∈ sumOne, ∀ r : ℝ,
    (1 - r) • y + r • z ∈ sumOne := by
  intro y hy z hz r
  simp only [sumOne, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy, hz]
  ring

/-- An affine form is continuous. -/
theorem IsAffineForm.continuous {f : (Fin 4 → ℝ) → ℝ} (hf : IsAffineForm f) : Continuous f := by
  have h : f = fun y => hf.linearPart y + f 0 := funext fun y => by
    simp [IsAffineForm.linearPart]
  rw [h]
  exact (LinearMap.continuous_of_finiteDimensional _).add continuous_const

/-- Affine forms that force the coordinates to be nonnegative cut a compact set out of the
simplex. -/
theorem isCompact_cut {I : Type*} {H : I → (Fin 4 → ℝ) → ℝ} (hH : ∀ i, IsAffineForm (H i))
    (h : ∀ y ∈ sumOne, (∀ i, 0 ≤ H i y) → ∀ a, 0 ≤ y a) :
    IsCompact {y | y ∈ sumOne ∧ ∀ i, 0 ≤ H i y} := by
  refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
    fun y hy => ⟨h y hy.1 hy.2, hy.1⟩
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (hH i).continuous)

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {η ε : ℝ} {t : τ}

/-- The forms of a central region are affine. -/
theorem isAffineForm_coreForm (i : CoreSide) : IsAffineForm (coreForm x η ε t i) := by
  intro y z r
  rcases i with a | a | P <;>
    simp only [coreForm, cornerLevel, Fin.sum_univ_four, Finset.sum_add_distrib,
      ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The forms of a central prism are affine. -/
theorem isAffineForm_prismForm (k : Fin 3) (c : Fin 4) (i : PrismSide) :
    IsAffineForm (prismForm x η ε t k c i) := by
  intro y z r
  rcases i with a | a | a <;>
    simp only [prismForm, cornerLevel, squareLevel, Fin.sum_univ_four, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] <;> split_ifs <;> ring

variable (hx : IsFlatCoordinates g x) (hm : IsMargin x η ε)
include hx hm

/-- Where one coordinate is small the level of its corner is large. -/
theorem lt_cornerLevel_of_le_eps {y : Fin 4 → ℝ} (hy : ∀ a, 0 ≤ y a) (hsum : y ∈ sumOne) {b : Fin 4}
    (hb : y b ≤ ε) : triangles x t b + η < cornerLevel x t b y := by
  have hterm : ∀ i, y i * (triangles x t b + 1 : ℝ) -
      (if i = b then y b * (triangles x t b + 1 : ℝ) else 0) ≤ y i * edgeGaps x t b i := by
    intro i
    split_ifs with h
    · subst h; simp [edgeGaps_self]
    · rw [sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ (hy i)
      have := hx.edgeGaps_eq (t := t) (Ne.symm h)
      have h' : triangles x t b + 1 ≤ edgeGaps x t b i := by omega
      exact_mod_cast h'
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, show ∑ i, y i = 1 from hsum,
    Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ b)] at h1
  obtain ⟨c, hc⟩ := exists_ne b
  have h2 : (triangles x t b + 1 : ℝ) ≤ edgeGaps x t b c := by
    have := hx.edgeGaps_eq (t := t) hc.symm
    have h' : triangles x t b + 1 ≤ edgeGaps x t b c := by omega
    exact_mod_cast h'
  have h3 := hm.eps_mul_lt (t := t) b c
  have h4 : y b * (triangles x t b + 1 : ℝ) ≤ ε * edgeGaps x t b c :=
    mul_le_mul hb h2 (by positivity) hm.eps_pos.le
  have := hm.eta_lt
  show _ < cornerLevel x t b y
  rw [cornerLevel]
  linarith

omit hx in
/-- Where three coordinates are small the level of the fourth corner is small. -/
theorem cornerLevel_lt_of_le_eps {y : Fin 4 → ℝ} {f : Fin 4}
    (hb : ∀ i, i ≠ f → y i ≤ ε) : cornerLevel x t f y < η := by
  have hterm : ∀ i, y i * edgeGaps x t f i ≤ if i = f then 0 else η / 4 := by
    intro i
    split_ifs with h
    · subst h; simp [edgeGaps_self]
    · exact (mul_le_mul_of_nonneg_right (hb i h) (Nat.cast_nonneg _)).trans
        (hm.eps_mul_lt (t := t) f i).le
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  have h2 : ∀ f : Fin 4, (Finset.univ.filter fun i => ¬i = f).card = 3 := by decide
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, h2, nsmul_eq_mul] at h1
  rw [cornerLevel]
  push_cast at h1
  linarith [hm.eta_pos]

/-- Sides of a central region without squares meet only as those of a core. -/
theorem coreMeets_of_eq_zero {y : Fin 4 → ℝ} (hsum : y ∈ sumOne)
    (hy : ∀ i, 0 ≤ coreForm x η ε t i y) {i i' : CoreSide} (hi : coreForm x η ε t i y = 0)
    (hi' : coreForm x η ε t i' y = 0) (hne : i ≠ i') : CoreMeets i i' := by
  have hnn : ∀ a, 0 ≤ y a := fun a => hy (.inl a)
  have hsmall : ∀ P : {P : Finset (Fin 4) // P.card = 2}, coreForm x η ε t (.inr (.inr P)) y = 0 →
      ∀ a ∈ P.1, y a ≤ ε := fun P hP a ha => by
    simp only [coreForm] at hP
    linarith [Finset.single_le_sum (fun i _ => hnn i) ha]
  have hfour : ∀ f, (∀ a, a ≠ f → y a ≤ ε) → False := fun f hf => by
    have h := hy (.inr (.inl f))
    simp only [coreForm] at h
    linarith [cornerLevel_lt_of_le_eps (t := t) hm hf, (triangles x t f).cast_nonneg (α := ℝ)]
  have hcorner : ∀ b, coreForm x η ε t (.inr (.inl b)) y = 0 → ¬y b ≤ ε := fun b hb hle => by
    simp only [coreForm] at hb
    linarith [lt_cornerLevel_of_le_eps (t := t) hx hm hnn hsum hle]
  rcases i with a | a | P <;> rcases i' with b | b | P'
  · have hab : a ≠ b := fun h => hne (congrArg _ h)
    have h := hy (.inr (.inr ⟨{a, b}, Finset.card_pair hab⟩))
    simp only [coreForm, Finset.sum_pair hab] at h hi hi'
    linarith [hm.eps_pos]
  · exact fun h => hcorner b hi' (by subst h; simp only [coreForm] at hi; linarith [hm.eps_pos])
  · refine by_contra fun h => ?_
    obtain ⟨f, hf⟩ := (by decide : ∀ (P : Finset (Fin 4)) (a : Fin 4), P.card = 2 → a ∉ P →
      ∃ f, ∀ i, i ≠ f → i = a ∨ i ∈ P) P'.1 a P'.2 h
    refine hfour f fun c hc => ?_
    rcases hf c hc with rfl | hc'
    · simp only [coreForm] at hi; linarith [hm.eps_pos]
    · exact hsmall P' hi' c hc'
  · exact fun h => hcorner a hi (by subst h; simp only [coreForm] at hi'; linarith [hm.eps_pos])
  · have hab : a ≠ b := fun h => hne (by rw [h])
    simp only [coreForm] at hi hi'
    have h : (triangles x t a + triangles x t b + 1 : ℝ) ≤
        cornerLevel x t a y + cornerLevel x t b y :=
      hx.cornerLevel_add_cornerLevel_ge hab ⟨y, hnn, hsum⟩
    linarith [hm.eta_lt]
  · exact fun h => hcorner a hi (hsmall P' hi' a h)
  · refine by_contra fun h => ?_
    obtain ⟨f, hf⟩ := (by decide : ∀ (P : Finset (Fin 4)) (a : Fin 4), P.card = 2 → a ∉ P →
      ∃ f, ∀ i, i ≠ f → i = a ∨ i ∈ P) P.1 b P.2 h
    refine hfour f fun c hc => ?_
    rcases hf c hc with rfl | hc'
    · simp only [coreForm] at hi'; linarith [hm.eps_pos]
    · exact hsmall P hi c hc'
  · exact fun h => hcorner b hi' (hsmall P hi b h)
  · obtain ⟨f, hf⟩ := (by decide : ∀ P P' : Finset (Fin 4), P.card = 2 → P'.card = 2 → P ≠ P' →
      ∃ f, ∀ i, i ≠ f → i ∈ P ∨ i ∈ P') P.1 P'.1 P.2 P'.2
      fun h => hne (by rw [Subtype.ext h])
    exact (hfour f fun c hc => (hf c hc).elim (hsmall P hi c) (hsmall P' hi' c)).elim

omit hm in
/-- Without squares the arcs of a face are the triangles. -/
theorem arcSum_of_no_square (hq : ∀ l, squares x t l = 0) {a b : Fin 4} (hab : a ≠ b) :
    arcSum x (t, a) b = triangles x t b := by simp [hx.arcSum_eq hab, hq]

/-- **The corners of a central region without squares are the rim points.** -/
theorem isCornerModel_centralCore (hq : ∀ l, squares x t l = 0) :
    IsCornerModel coreCorner (coreForm x η ε t) sumOne (rimVertex x η ε t) where
  affine := isAffineForm_coreForm
  line_mem := sumOne_line_mem
  compact := isCompact_cut isAffineForm_coreForm fun _ _ h a => h (.inl a)
  corner_mem _ := sum_rimVertex
  corner_zero e i hi := by
    simp only [coreCorner, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact rimVertex_zero
    · simp only [coreForm]
      rw [← arcSum_of_no_square hx hq (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))]
      exact (rimVertex_level_eq_zero_iff hm (e.injective.ne (by decide))).2 rfl
    · simp only [coreForm, stripPair,
        Finset.sum_pair (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))]
      simp [rimVertex_zero, rimVertex_two]
  corner_pos e i hi := by
    obtain ⟨h1, h3⟩ := eps_lt_rimVertex (t := t) (e := e) hm
    simp only [coreCorner, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases i with a | a | P
    · obtain ⟨j, rfl⟩ := e.surjective a
      rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
      exacts [absurd rfl hi.1, hm.eps_pos.trans h1, hm.eps_pos.trans_eq rimVertex_two.symm,
        hm.eps_pos.trans h3]
    · simp only [coreForm]
      rcases eq_or_ne a (e 0) with rfl | ha
      · linarith [lt_cornerLevel_of_le_eps (t := t) hx hm (rimVertex_nonneg (t := t) (e := e) hm)
          sum_rimVertex (b := e 0) (rimVertex_zero.trans_le hm.eps_pos.le)]
      · rw [← arcSum_of_no_square hx hq ha.symm]
        linarith [rimVertex_level_pos (t := t) (e := e) hm ha fun h => hi.2.1 (by rw [h])]
    · simp only [coreForm]
      obtain ⟨b, hb, hbP⟩ : ∃ b, (b = 1 ∨ b = 3) ∧ e b ∈ P.1 := by
        by_contra h
        push Not at h
        refine hi.2.2 (congrArg (fun Q => Sum.inr (Sum.inr Q)) (Subtype.ext ?_))
        refine Finset.eq_of_subset_of_card_le (fun a ha => ?_)
          (by rw [P.2, (stripPair e).2])
        obtain ⟨j, rfl⟩ := e.surjective a
        rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
        exacts [by simp [stripPair], absurd ha (h 1 (.inl rfl)), by simp [stripPair],
          absurd ha (h 3 (.inr rfl))]
      have := Finset.single_le_sum (fun i _ => rimVertex_nonneg (t := t) (e := e) hm i) hbP
      rcases hb with rfl | rfl <;> linarith
  exists_corner y hsum hy := by
    classical
    obtain ⟨e, he⟩ := exists_coreCorner (S := Finset.univ.filter fun i => coreForm x η ε t i y = 0)
      fun i hi i' hi' hne => coreMeets_of_eq_zero hx hm hsum hy (Finset.mem_filter.1 hi).2
        (Finset.mem_filter.1 hi').2 hne
    exact ⟨e, fun i hi => he (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  pattern := coreCorner_pattern

omit hx hm

/-- Renaming the sides of a prism twice changes nothing. -/
theorem swapSide_swapSide (c m : Fin 4) (i : PrismSide) : swapSide c m (swapSide c m i) = i := by
  rcases i with a | a | a <;> simp [swapSide]

/-- A prism read from its other face. -/
theorem prismForm_mate (k : Fin 3) (c : Fin 4) (i : PrismSide) :
    prismForm x η ε t k (squareMate k c) (swapSide c (squareMate k c) i) =
      prismForm x η ε t k c i := by
  funext y
  have hne := squareMate_ne k c
  have hnear := isNearSide_squareMate k c
  rcases i with b | b | b
  · cases b <;> simp [prismForm, swapSide, squareMate_squareMate]
  all_goals
    rcases eq_or_ne b c with rfl | hbc
    · simp [prismForm, swapSide]
    rcases eq_or_ne b (squareMate k c) with rfl | hbm
    · simp [prismForm, swapSide, squareMate_squareMate, hne, hne.symm, hnear, add_comm]
    · simp [prismForm, swapSide, squareMate_squareMate, hbc, hbm, swap_apply_of_ne_of_ne]

/-- The two readings have the same points. -/
theorem centralPrism_mate (k : Fin 3) (c : Fin 4) :
    centralPrism x η ε t k (squareMate k c) = centralPrism x η ε t k c := by
  ext y
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [← prismForm_mate k c i]; exact h _
  · rw [← swapSide_swapSide c (squareMate k c) i, prismForm_mate k c]; exact h _

variable {k : Fin 3} {c b d : Fin 4}

/-- The four coordinates, sorted by the sides of a square. -/
theorem sum_prism_coords (hb : b ≠ c) (hbm : b ≠ squareMate k c) (hd : d ≠ c)
    (hdm : d ≠ squareMate k c) (hbd : b ≠ d) (f : Fin 4 → ℝ) :
    ∑ i, f i = f c + f (squareMate k c) + f b + f d := by
  have h := (by decide : ∀ (k : Fin 3) (c b d : Fin 4), b ≠ c → b ≠ squareMate k c → d ≠ c →
    d ≠ squareMate k c → b ≠ d → (Finset.univ : Finset (Fin 4)) = {c, squareMate k c, b, d} ∧
      c ∉ ({squareMate k c, b, d} : Finset (Fin 4)) ∧
      squareMate k c ∉ ({b, d} : Finset (Fin 4))) k c b d hb hbm hd hdm hbd
  rw [h.1, Finset.sum_insert h.2.1, Finset.sum_insert h.2.2, Finset.sum_pair hbd]
  ring

/-- The forms at the corners off the two faces. -/
theorem prismForm_other {a : Fin 4} (ha : a ≠ c) (ham : a ≠ squareMate k c) (y : Fin 4 → ℝ) :
    prismForm x η ε t k c (.inr (.inl a)) y = cornerLevel x t a y - triangles x t a - η ∧
      prismForm x η ε t k c (.inr (.inr a)) y = y a - ε := by
  simp [prismForm, ha, ham]

/-- The strip at the mate of the entry. -/
theorem prismForm_mate_strip (y : Fin 4 → ℝ) :
    prismForm x η ε t k c (.inr (.inr (squareMate k c))) y = y c + y (squareMate k c) - ε := by
  simp [prismForm, squareMate_ne]

/-- The side at the mate of the entry, in the coordinates. -/
theorem prismForm_mate_corner (hb : b ≠ c) (hbm : b ≠ squareMate k c) (hd : d ≠ c)
    (hdm : d ≠ squareMate k c) (hbd : b ≠ d) {y : Fin 4 → ℝ} (hsum : y ∈ sumOne) :
    prismForm x η ε t k c (.inr (.inl (squareMate k c))) y =
      y b * (triangles x t b + 1 - η) + y d * (triangles x t d + 1 - η) -
        y c * (triangles x t c + squares x t k + η) -
        y (squareMate k c) * (triangles x t (squareMate k c) + squares x t k + η) := by
  have hiff : IsNearSide k b = ¬IsNearSide k c ∧ IsNearSide k d = ¬IsNearSide k c := by
    have h := (by decide : ∀ (k : Fin 3) (c b : Fin 4), b ≠ c → b ≠ squareMate k c →
      (IsNearSide k b ↔ ¬IsNearSide k c))
    exact ⟨propext (h k c b hb hbm), propext (h k c d hd hdm)⟩
  have hs : y c + y (squareMate k c) + y b + y d = 1 :=
    (sum_prism_coords hb hbm hd hdm hbd y).symm.trans hsum
  simp only [prismForm, if_neg (squareMate_ne k c), if_true, squareLevel,
    sum_prism_coords hb hbm hd hdm hbd]
  by_cases h : IsNearSide k c <;>
    simp only [isNearSide_squareMate, hiff.1, hiff.2, h, not_true, not_false_iff, if_true,
      if_false]
  · linear_combination ((squares x t k : ℝ) + η) * hs
  · linear_combination (η - 1) * hs

section Exclusion

variable (hx : IsFlatCoordinates g x) (hm : IsMargin x η ε)
  (hk : ∀ l, l ≠ k → squares x t l = 0) {y : Fin 4 → ℝ} (hsum : y ∈ sumOne)
  (hy : ∀ i, 0 ≤ prismForm x η ε t k c i y)

include hm hy in
/-- The coordinates in a prism. -/
theorem prism_coords_nonneg (a : Fin 4) : 0 ≤ y a := by
  rcases eq_or_ne a c with rfl | hac
  · exact hy (.inl false)
  rcases eq_or_ne a (squareMate k c) with rfl | ham
  · simpa [prismForm] using hy (.inl true)
  · have h := hy (.inr (.inr a))
    rw [(prismForm_other hac ham y).2] at h
    linarith [hm.eps_pos]

include hx hk in
/-- The intervals on an edge across the squares. -/
theorem edgeGaps_across {a a' : Fin 4} (ha : a ≠ c) (ham : a ≠ squareMate k c)
    (ha' : a' = c ∨ a' = squareMate k c) :
    (edgeGaps x t a a' : ℝ) = triangles x t a + triangles x t a' + 1 + squares x t k := by
  have hne : a ≠ a' := by rcases ha' with rfl | rfl <;> assumption
  have hsep : ¬(IsNearSide k a ↔ IsNearSide k a') :=
    (by decide : ∀ (k : Fin 3) (c a a' : Fin 4), a ≠ c → a ≠ squareMate k c →
      (a' = c ∨ a' = squareMate k c) → ¬(IsNearSide k a ↔ IsNearSide k a')) k c a a' ha ham ha'
  rw [hx.edgeGaps_eq hne, Finset.sum_eq_single k (fun l _ hl => by simp [hk l hl])
    (fun h => absurd (Finset.mem_univ k) h), if_neg hsep]
  push_cast
  rfl

include hx hm hk hsum hy in
/-- A corner side misses the strip opposite it. -/
theorem not_corner_strip {a : Fin 4} (ha : a ≠ c)
    (h1 : prismForm x η ε t k c (.inr (.inl a)) y = 0)
    (h2 : prismForm x η ε t k c (.inr (.inr a)) y = 0) : False := by
  have hnn := prism_coords_nonneg hm hy
  rcases eq_or_ne a (squareMate k c) with rfl | ham
  · obtain ⟨b, d, hb, hbm, hd, hdm, hbd⟩ := (by decide : ∀ (k : Fin 3) (c : Fin 4),
      ∃ b d, b ≠ c ∧ b ≠ squareMate k c ∧ d ≠ c ∧ d ≠ squareMate k c ∧ b ≠ d) k c
    rw [prismForm_mate_corner hb hbm hd hdm hbd hsum] at h1
    rw [prismForm_mate_strip] at h2
    have g1 := hm.eps_mul_lt (t := t) b c
    have g2 := hm.eps_mul_lt (t := t) b (squareMate k c)
    rw [edgeGaps_across hx hk hb hbm (.inl rfl)] at g1
    rw [edgeGaps_across hx hk hb hbm (.inr rfl)] at g2
    have hQ : (0 : ℝ) ≤ squares x t k := Nat.cast_nonneg _
    have hT : ∀ a, (0 : ℝ) ≤ triangles x t a := fun a => Nat.cast_nonneg _
    have hη := hm.eta_pos
    have hη' := hm.eta_lt
    have p1 : y c * (triangles x t c + squares x t k + η) ≤
        ε * (triangles x t b + triangles x t c + 1 + squares x t k) :=
      mul_le_mul (by linarith [hnn (squareMate k c)]) (by linarith [hT b]) (by linarith [hT c])
        hm.eps_pos.le
    have p2 : y (squareMate k c) * (triangles x t (squareMate k c) + squares x t k + η) ≤
        ε * (triangles x t b + triangles x t (squareMate k c) + 1 + squares x t k) :=
      mul_le_mul (by linarith [hnn c]) (by linarith [hT b])
        (by linarith [hT (squareMate k c)]) hm.eps_pos.le
    have p3 : y b * (1 / 2) ≤ y b * (triangles x t b + 1 - η) :=
      mul_le_mul_of_nonneg_left (by linarith [hT b]) (hnn b)
    have p4 : y d * (1 / 2) ≤ y d * (triangles x t d + 1 - η) :=
      mul_le_mul_of_nonneg_left (by linarith [hT d]) (hnn d)
    have hs := (sum_prism_coords hb hbm hd hdm hbd y).symm.trans hsum
    linarith [(hm.eps_lt_eta t).2]
  · rw [(prismForm_other ha ham y).1] at h1
    rw [(prismForm_other ha ham y).2] at h2
    linarith [lt_cornerLevel_of_le_eps (t := t) hx hm hnn hsum (b := a) (by linarith)]

include hx hm hk hsum hy in
/-- Two corner sides are apart. -/
theorem not_two_corners {a a' : Fin 4} (ha : a ≠ c) (ha' : a' ≠ c) (hne : a ≠ a')
    (h1 : prismForm x η ε t k c (.inr (.inl a)) y = 0)
    (h2 : prismForm x η ε t k c (.inr (.inl a')) y = 0) : False := by
  have hnn := prism_coords_nonneg hm hy
  have hη := hm.eta_pos
  have hη' := hm.eta_lt
  have main : ∀ a, a ≠ c → a ≠ squareMate k c →
      prismForm x η ε t k c (.inr (.inl a)) y = 0 →
        prismForm x η ε t k c (.inr (.inl (squareMate k c))) y = 0 → False := by
    intro a ha ham h1 h2
    obtain ⟨o, ho, hom, hao⟩ := (by decide : ∀ (k : Fin 3) (c a : Fin 4), a ≠ c →
      a ≠ squareMate k c → ∃ o, o ≠ c ∧ o ≠ squareMate k c ∧ a ≠ o) k c a ha ham
    rw [prismForm_mate_corner ha ham ho hom hao hsum] at h2
    rw [(prismForm_other ha ham y).1, cornerLevel, sum_prism_coords ha ham ho hom hao,
      edgeGaps_self, edgeGaps_across hx hk ha ham (.inl rfl),
      edgeGaps_across hx hk ha ham (.inr rfl)] at h1
    have g : (triangles x t a + triangles x t o + 1 : ℝ) ≤ edgeGaps x t a o := by
      rw [hx.edgeGaps_eq hao]
      push_cast
      have : (0 : ℝ) ≤ ∑ l : Fin 3, ((if IsNearSide l a ↔ IsNearSide l o then 0
        else squares x t l : ℕ) : ℝ) := Finset.sum_nonneg fun l _ => Nat.cast_nonneg _
      push_cast at this
      linarith
    have hs := (sum_prism_coords ha ham ho hom hao y).symm.trans hsum
    have p := mul_le_mul_of_nonneg_left g (hnn o)
    have q : 0 ≤ y o * (2 * triangles x t o + 1) :=
      mul_nonneg (hnn o) (by linarith [(triangles x t o).cast_nonneg (α := ℝ)])
    have hsum0 : (0 : ℝ) < 1 - 2 * η := by linarith
    push_cast at h1
    have e1 : (y c + y (squareMate k c) + y a + y o) * (triangles x t a + η) =
        triangles x t a + η := by rw [hs, one_mul]
    have e2 : (y c + y (squareMate k c) + y a + y o) * (1 - 2 * η) = 1 - 2 * η := by
      rw [hs, one_mul]
    linarith
  rcases eq_or_ne a (squareMate k c) with rfl | ham
  · exact main a' ha' hne.symm h2 h1
  rcases eq_or_ne a' (squareMate k c) with rfl | ham'
  · exact main a ha ham h1 h2
  rw [(prismForm_other ha ham y).1] at h1
  rw [(prismForm_other ha' ham' y).1] at h2
  have h : (triangles x t a + triangles x t a' + 1 : ℝ) ≤
      cornerLevel x t a y + cornerLevel x t a' y :=
    hx.cornerLevel_add_cornerLevel_ge hne ⟨y, hnn, hsum⟩
  linarith

include hx hm hk hsum hy in
/-- Two strips are apart. -/
theorem not_two_strips {a a' : Fin 4} (ha : a ≠ c) (ha' : a' ≠ c) (hne : a ≠ a')
    (h1 : prismForm x η ε t k c (.inr (.inr a)) y = 0)
    (h2 : prismForm x η ε t k c (.inr (.inr a')) y = 0) : False := by
  have hnn := prism_coords_nonneg hm hy
  have hη := hm.eta_pos
  have hε := hm.eps_pos
  have hT : ∀ a, (0 : ℝ) ≤ triangles x t a := fun a => Nat.cast_nonneg _
  have main : ∀ a, a ≠ c → a ≠ squareMate k c → y a ≤ ε → y c + y (squareMate k c) ≤ ε →
      False := by
    intro a ha ham h1 h2
    obtain ⟨o, ho, hom, hf⟩ := (by decide : ∀ (k : Fin 3) (c a : Fin 4), a ≠ c →
      a ≠ squareMate k c → ∃ o, o ≠ c ∧ o ≠ squareMate k c ∧
        ∀ i, i ≠ o → i = c ∨ i = squareMate k c ∨ i = a) k c a ha ham
    have h := hy (.inr (.inl o))
    rw [(prismForm_other ho hom y).1] at h
    have := cornerLevel_lt_of_le_eps (t := t) (x := x) hm (y := y) (f := o) fun i hi => by
      rcases hf i hi with e | e | e <;> rw [e]
      exacts [by linarith [hnn (squareMate k c)], by linarith [hnn c], h1]
    linarith [hT o]
  rcases eq_or_ne a (squareMate k c) with rfl | ham
  · rw [prismForm_mate_strip] at h1
    rw [(prismForm_other ha' hne.symm y).2] at h2
    exact main a' ha' hne.symm (by linarith) (by linarith)
  rcases eq_or_ne a' (squareMate k c) with rfl | ham'
  · rw [prismForm_mate_strip] at h2
    rw [(prismForm_other ha ham y).2] at h1
    exact main a ha ham (by linarith) (by linarith)
  rw [(prismForm_other ha ham y).2] at h1
  rw [(prismForm_other ha' ham' y).2] at h2
  have h := hy (.inr (.inl (squareMate k c)))
  rw [prismForm_mate_corner ha ham ha' ham' hne hsum] at h
  have g1 := hm.eps_mul_lt (t := t) a c
  have g2 := hm.eps_mul_lt (t := t) a' c
  rw [edgeGaps_across hx hk ha ham (.inl rfl)] at g1
  rw [edgeGaps_across hx hk ha' ham' (.inl rfl)] at g2
  rw [show y a = ε by linarith, show y a' = ε by linarith] at h
  have hQ : (0 : ℝ) ≤ squares x t k := Nat.cast_nonneg _
  have p1 : 0 ≤ y c * (triangles x t c + squares x t k) :=
    mul_nonneg (hnn c) (by linarith [hT c])
  have p2 : 0 ≤ y (squareMate k c) * (triangles x t (squareMate k c) + squares x t k) :=
    mul_nonneg (hnn _) (by linarith [hT (squareMate k c)])
  have p3 : 0 ≤ ε * (triangles x t c + squares x t k + η) :=
    mul_nonneg hε.le (by linarith [hT c])
  have hs := (sum_prism_coords ha ham ha' ham' hne y).symm.trans hsum
  have p4 : 3 / 4 * η ≤ (y c + y (squareMate k c)) * η :=
    mul_le_mul_of_nonneg_right (by linarith [(hm.eps_lt_eta t).2]) hη.le
  linarith

end Exclusion

variable (hx : IsFlatCoordinates g x) (hm : IsMargin x η ε)
include hx hm

/-- Sides of a central prism meet only as those of a prism. -/
theorem prismMeets_of_eq_zero (hk : ∀ l, l ≠ k → squares x t l = 0) {y : Fin 4 → ℝ}
    (hsum : y ∈ sumOne) (hy : ∀ i, 0 ≤ prismForm x η ε t k c i y) {i i' : PrismSide}
    (hi : prismForm x η ε t k c i y = 0) (hi' : prismForm x η ε t k c i' y = 0) (hne : i ≠ i') :
    PrismMeets c i i' := by
  have hpos : ∀ a, prismForm x η ε t k c (.inr (.inl a)) y = 0 ∨
      prismForm x η ε t k c (.inr (.inr a)) y = 0 → a ≠ c := fun a h e => by
    subst e; simp [prismForm] at h
  rcases i with a | a | a <;> rcases i' with a' | a' | a'
  · exfalso
    have h := hy (.inr (.inr (squareMate k c)))
    rw [prismForm_mate_strip] at h
    cases a <;> cases a' <;> simp [prismForm] at hi hi' <;>
      first | exact hne rfl | linarith [hm.eps_pos]
  · exact hpos a' (.inl hi')
  · exact hpos a' (.inr hi')
  · exact hpos a (.inl hi)
  · exact (not_two_corners hx hm hk hsum hy (hpos a (.inl hi)) (hpos a' (.inl hi'))
      (fun h => hne (by rw [h])) hi hi').elim
  · exact ⟨fun h => not_corner_strip hx hm hk hsum hy (hpos a (.inl hi)) hi (h ▸ hi'),
      hpos a (.inl hi), hpos a' (.inr hi')⟩
  · exact hpos a (.inr hi)
  · exact ⟨fun h => not_corner_strip hx hm hk hsum hy (hpos a' (.inl hi')) hi' (h ▸ hi),
      hpos a' (.inl hi'), hpos a (.inr hi)⟩
  · exact (not_two_strips hx hm hk hsum hy (hpos a (.inr hi)) (hpos a' (.inr hi'))
      (fun h => hne (by rw [h])) hi hi').elim

omit hm in
/-- On its face a prism is cut by the arcs of that face and by the strips. -/
theorem prismForm_face (hk : ∀ l, l ≠ k → squares x t l = 0) {y : Fin 4 → ℝ} (hsum : y ∈ sumOne)
    (hyc : y c = 0) {b : Fin 4} (hb : b ≠ c) :
    prismForm x η ε t k c (.inr (.inl b)) y = cornerLevel x t b y - arcSum x (t, c) b - η ∧
      prismForm x η ε t k c (.inr (.inr b)) y = y b - ε := by
  have harc : arcSum x (t, c) b =
      triangles x t b + if squareMate k c = b then squares x t k else 0 := by
    rw [hx.arcSum_eq hb.symm, Finset.sum_eq_single k (fun l _ hl => by simp [hk l hl])
      (fun h => absurd (Finset.mem_univ k) h)]
  rcases eq_or_ne b (squareMate k c) with rfl | hbm
  · refine ⟨?_, by simp [prismForm, hb, hyc]⟩
    simp only [prismForm, if_neg hb, if_true, hx.squareLevel_face hk hyc hsum, harc]
    by_cases h : IsNearSide k c <;> simp only [h, if_true, if_false] <;> push_cast <;> ring
  · simp [prismForm, hb, hbm, harc, Ne.symm hbm]

/-- **The corners of a prism are the rim points of its two faces.** -/
theorem isCornerModel_centralPrism (hk : ∀ l, l ≠ k → squares x t l = 0) :
    IsCornerModel (prismCorner c) (prismForm x η ε t k c) sumOne fun j : PrismLabel c =>
      if j.1 then rimVertex x η ε t (swap c (squareMate k c) * j.2.1)
      else rimVertex x η ε t j.2.1 := by
  have base : ∀ c : Fin 4, ∀ e : {e : Perm (Fin 4) // e 0 = c},
      (∀ i ∈ prismCorner c (false, e), prismForm x η ε t k c i (rimVertex x η ε t e.1) = 0) ∧
      ∀ i, i ∉ prismCorner c (false, e) → 0 < prismForm x η ε t k c i (rimVertex x η ε t e.1) := by
    rintro c ⟨e, rfl⟩
    have hne : ∀ i, i ≠ 0 → e i ≠ e 0 := fun i => e.injective.ne
    have hf : ∀ b, b ≠ e 0 → _ := fun b hb => prismForm_face (η := η) (ε := ε) hx hk
      (sum_rimVertex (x := x) (η := η) (ε := ε) (t := t) (e := e)) rimVertex_zero hb
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact rimVertex_zero
      · rw [(hf _ (hne 1 (by decide))).1, rimVertex_level_eq_zero_iff hm (hne 1 (by decide))]
      · rw [(hf _ (hne 2 (by decide))).2, rimVertex_two, sub_self]
    · simp only [prismCorner, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases i with a | a | a
      · cases a
        · exact absurd rfl hi.1
        · show 0 < rimVertex x η ε t e (squareMate k (e 0))
          refine hm.eps_pos.trans_le ?_
          exact (eps_le_rimVertex hm (squareMate_ne k (e 0))).1
      · rcases eq_or_ne a (e 0) with rfl | ha
        · simp [prismForm]
        · rw [(hf a ha).1]
          linarith [rimVertex_level_pos (t := t) (e := e) hm ha fun h => hi.2.1 (by rw [h])]
      · rcases eq_or_ne a (e 0) with rfl | ha
        · simp [prismForm]
        · rw [(hf a ha).2]
          have h := eps_le_rimVertex (x := x) (η := η) (t := t) (e := e) hm ha
          exact sub_pos.2 (h.1.lt_of_ne fun h' => hi.2.2 (by rw [h.2.1 h'.symm]))
  have hmem : ∀ (e : {e : Perm (Fin 4) // e 0 = c}) (i : PrismSide),
      i ∈ prismCorner c (true, e) ↔ swapSide c (squareMate k c) i ∈
        prismCorner (squareMate k c)
          (false, ⟨swap c (squareMate k c) * e.1, by simp [e.2]⟩) := fun e i => by
    rcases i with a | a | a <;>
      simp [prismCorner, swapSide, (swap c (squareMate k c)).injective.eq_iff]
  exact {
    affine := isAffineForm_prismForm k c
    line_mem := sumOne_line_mem
    compact := isCompact_cut (isAffineForm_prismForm k c) fun y _ hy a => by
      rcases eq_or_ne a c with rfl | hac
      · exact hy (.inl false)
      rcases eq_or_ne a (squareMate k c) with rfl | ham
      · simpa [prismForm] using hy (.inl true)
      · have h := hy (.inr (.inr a))
        simp only [prismForm, if_neg hac, if_neg ham] at h
        linarith [hm.eps_pos]
    corner_mem := fun ⟨b, e⟩ => by cases b <;> exact sum_rimVertex
    corner_zero := by
      rintro ⟨b, e⟩ i hi
      cases b
      · exact (base c e).1 i hi
      · rw [← prismForm_mate k c i]
        exact (base _ ⟨swap c (squareMate k c) * e.1, by simp [e.2]⟩).1 _ ((hmem e i).1 hi)
    corner_pos := by
      rintro ⟨b, e⟩ i hi
      cases b
      · exact (base c e).2 i hi
      · rw [← prismForm_mate k c i]
        exact (base _ ⟨swap c (squareMate k c) * e.1, by simp [e.2]⟩).2 _
          fun h => hi ((hmem e i).2 h)
    exists_corner := fun y hsum hy => by
      classical
      obtain ⟨j, hj⟩ := exists_prismCorner c
        (S := Finset.univ.filter fun i => prismForm x η ε t k c i y = 0)
        (fun i hi => by
          rcases i with a | a | a
          · trivial
          all_goals intro h; subst h; have h' := (Finset.mem_filter.1 hi).2; simp [prismForm] at h')
        fun i hi i' hi' hne => prismMeets_of_eq_zero hx hm hk hsum hy (Finset.mem_filter.1 hi).2
          (Finset.mem_filter.1 hi').2 hne
      exact ⟨j, fun i hi => hj (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
    pattern := prismCorner_pattern c }

end NormalSurfaces
