/-
The flat discs, their slabs and the surface that they make.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels
import Canon.Lemmas.NormalSurface.Skeleton.Descent

/-!
# The flat surface

Around the discs of flat coordinates the points whose level differs from that of a disc by a
number in a symmetric set `R` of numbers below one half in absolute value form sets that agree on
glued faces.  For `R = {0}` they are the surface; for intervals they are its slabs.

## Main results

* `NormalSurfaces.flatBand`: the points near the discs.
* `NormalSurfaces.IsFlatCoordinates.mem_flatBand_glued`: they agree on glued faces.
* `NormalSurfaces.IsFlatCoordinates.disjoint_flatPiece`: different discs are disjoint.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The level of a type of disc. -/
noncomputable def discLevel (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (y : Fin 4 → ℝ) : ℝ :=
  if h : k.val < 4 then cornerLevel x t ⟨k.val, h⟩ y
  else squareLevel x t ⟨k.val - 4, by omega⟩ y

/-- The points whose level at some disc differs from its own by a number in `R`. -/
def flatBand (x : τ × Fin 10 → ℕ) (t : τ) (R : Set ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∃ (k : Fin 7) (j : ℕ), j < x (t, k.castLE (by norm_num)) ∧
    discLevel x t k y - (j + 1) ∈ R}

/-- A flat disc is where the level is its own. -/
theorem mem_flatPiece_iff {k : Fin 7} {j : ℕ} {y : stdSimplex ℝ (Fin 4)} :
    y ∈ flatPiece x t k j ↔ discLevel x t k y = j + 1 := by
  simp only [flatPiece, discLevel, mem_ofPred_eq]
  split_ifs <;> rfl

/-- The discs are the points near them for the set `{0}`. -/
theorem flatBand_singleton :
    flatBand x t {0} = ⋃ (k : Fin 7) (j : ℕ) (_ : j < x (t, k.castLE (by norm_num))),
      flatPiece x t k j := by
  ext y
  simp [flatBand, mem_flatPiece_iff, sub_eq_zero]

/-- On a face the corner across has a large level. -/
theorem IsFlatCoordinates.lt_cornerLevel_of_face (hx : IsFlatCoordinates g x) {a : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    (triangles x t a : ℝ) + 1 ≤ cornerLevel x t a y := by
  rw [cornerLevel]
  calc (triangles x t a : ℝ) + 1 = ∑ c, (y : Fin 4 → ℝ) c * ((triangles x t a : ℝ) + 1) := by
        rw [← Finset.sum_mul, coord_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun c _ => by
        rcases eq_or_ne a c with rfl | hac
        · simp [hy]
        · refine mul_le_mul_of_nonneg_left ?_ (coord_nonneg y c)
          have : triangles x t a + 1 ≤ edgeGaps x t a c := by rw [hx.edgeGaps_eq hac]; omega
          exact_mod_cast this

/-- **On a face nearness to the discs is read from the arcs.** -/
theorem IsFlatCoordinates.mem_flatBand_iff_face (hx : IsFlatCoordinates g x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {a : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    y ∈ flatBand x t R ↔
      ∃ b, b ≠ a ∧ ∃ i, i < arcSum x (t, a) b ∧ cornerLevel x t b y - (i + 1) ∈ R := by
  constructor
  · rintro ⟨⟨k, hk7⟩, j, hj, hR⟩
    by_cases hk : k < 4
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 4, b.val = k := ⟨⟨k, hk⟩, rfl⟩
      simp only [discLevel, dif_pos hk] at hR
      have hba : b ≠ a := by
        rintro rfl
        have h1 := hx.lt_cornerLevel_of_face (t := t) hy
        have h2 := abs_lt.1 (hsmall _ hR)
        have h3 : (j : ℝ) + 1 ≤ triangles x t b := by exact_mod_cast Nat.succ_le_of_lt hj
        linarith [h2.2]
      refine ⟨b, hba, j, hj.trans_le ?_, hR⟩
      rw [hx.arcSum_eq hba.symm]
      exact Nat.le_add_right _ _
    · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
      simp only [discLevel, dif_neg hk, Nat.add_sub_cancel] at hR
      have hne : squares x t l ≠ 0 := Nat.ne_zero_of_lt hj
      rw [hx.squareLevel_face (fun m hm => hx.squares_eq_zero hne hm) hy (coord_sum y)] at hR
      set b := squareMate l a
      have hba : b ≠ a := squareMate_ne l a
      have harc : arcSum x (t, a) b = triangles x t b + squares x t l := by
        rw [hx.arcSum_eq hba.symm]
        congr 1
        refine (Finset.sum_eq_single l (fun m _ hm => ?_) (by simp)).trans (by simp [b])
        simp [hx.squares_eq_zero hne hm]
      have hj' : j < squares x t l := hj
      by_cases hn : IsNearSide l a
      · rw [if_pos hn] at hR
        refine ⟨b, hba, triangles x t b + j, by omega, ?_⟩
        convert hR using 1
        push_cast
        ring
      · rw [if_neg hn] at hR
        refine ⟨b, hba, triangles x t b + (squares x t l - 1 - j), by omega, ?_⟩
        convert hneg _ hR using 1
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
  · rintro ⟨b, hba, i, hi, hR⟩
    by_cases hit : i < triangles x t b
    · refine ⟨⟨b.val, by omega⟩, i, hit, ?_⟩
      simpa [discLevel, b.isLt] using hR
    · rw [hx.arcSum_eq hba.symm] at hi
      obtain ⟨l, hl⟩ : ∃ l, squareMate l a = b :=
        (by decide : ∀ a b : Fin 4, b ≠ a → ∃ l, squareMate l a = b) a b hba
      have hsum : (∑ m : Fin 3, if squareMate m a = b then squares x t m else 0) =
          squares x t l := by
        refine (Finset.sum_eq_single l (fun m _ hm => if_neg fun h => hm ?_) (by simp)).trans
          (by simp [hl])
        exact (by decide : ∀ (a : Fin 4) (m l : Fin 3), squareMate m a = squareMate l a → m = l)
          a m l (h.trans hl.symm)
      rw [hsum] at hi
      have hne : squares x t l ≠ 0 := by omega
      set j := if IsNearSide l a then i - triangles x t b
        else squares x t l - 1 - (i - triangles x t b) with hj
      refine ⟨⟨l.val + 4, by omega⟩, j, show j < squares x t l by rw [hj]; split_ifs <;> omega, ?_⟩
      simp only [discLevel, show ¬ l.val + 4 < 4 by omega, dif_neg, not_false_iff,
        Nat.add_sub_cancel]
      rw [hx.squareLevel_face (fun m hm => hx.squares_eq_zero hne hm) hy (coord_sum y), hl]
      by_cases hn : IsNearSide l a
      · rw [if_pos hn, hj, if_pos hn, Nat.cast_sub (by omega)]
        convert hR using 1
        ring
      · rw [if_neg hn, hj, if_neg hn, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        convert hneg _ hR using 1
        push_cast
        ring

/-- **The points near the discs agree on glued faces.** -/
theorem IsFlatCoordinates.mem_flatBand_glued (hx : IsFlatCoordinates g x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {a : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    permPoint (g.vertexMap (t, a)) y ∈ flatBand x (g.partner (t, a)).1 R ↔
      y ∈ flatBand x t R := by
  set σ := g.vertexMap (t, a)
  have hσ : σ a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  have hy' : (permPoint σ y : Fin 4 → ℝ) (g.partner (t, a)).2 = 0 := by
    rw [← hσ, permPoint_apply, hy]
  have hlev : ∀ b, b ≠ a →
      cornerLevel x (g.partner (t, a)).1 (σ b) (permPoint σ y) = cornerLevel x t b y := fun b hb =>
    hx.cornerLevel_glued hb hy fun c => permPoint_apply σ y c
  rw [hx.mem_flatBand_iff_face hneg hsmall hy', hx.mem_flatBand_iff_face hneg hsmall hy]
  constructor
  · rintro ⟨b', hb', i, hi, hR⟩
    obtain ⟨b, rfl⟩ := σ.surjective b'
    have hb : b ≠ a := fun h => hb' (by rw [h, hσ])
    exact ⟨b, hb, i, by rwa [hx.matching (t, a) b], by rwa [hlev b hb] at hR⟩
  · rintro ⟨b, hb, i, hi, hR⟩
    exact ⟨σ b, hσ ▸ σ.injective.ne hb, i, by rwa [← hx.matching (t, a) b],
      by rwa [hlev b hb]⟩

/-- The bands are the parts of one subset of the glued space. -/
theorem IsFlatCoordinates.exists_flatBand (hx : IsFlatCoordinates g x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) :
    ∃ S, ∀ t, g.tetrahedronPart t S = flatBand x t R :=
  g.exists_tetrahedronPart_eq _ fun _ _ _ hy => hx.mem_flatBand_glued hneg hsmall hy

/-- **Near different discs are different points**: the levels of two discs are never both within
one half of their own. -/
theorem IsFlatCoordinates.eq_of_near (hx : IsFlatCoordinates g x) {k k' : Fin 7} {j j' : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hj' : j' < x (t, k'.castLE (by norm_num)))
    {y : stdSimplex ℝ (Fin 4)} (h : |discLevel x t k y - (j + 1)| < 1 / 2)
    (h' : |discLevel x t k' y - (j' + 1)| < 1 / 2) : k = k' ∧ j = j' := by
  have hjj : k = k' → j = j' := by
    rintro rfl
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
      linarith [(abs_lt.1 h).2, (abs_lt.1 h').1]
    · exact heq
    · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      linarith [(abs_lt.1 h).1, (abs_lt.1 h').2]
  suffices hkk : k = k' from ⟨hkk, hjj hkk⟩
  wlog hle : k.val < 4 ∨ ¬ k'.val < 4 generalizing k k' j j'
  · push Not at hle
    exact (this hj' hj h' h (fun e => (hjj e.symm).symm) (Or.inl hle.2)).symm
  have hsq : ∀ {m : Fin 7}, ¬ m.val < 4 → ∃ l : Fin 3,
      m = ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ := fun {m} hm =>
    ⟨⟨m.val - 4, by omega⟩, Fin.ext (show m.val = m.val - 4 + 4 by omega)⟩
  by_cases hk : k.val < 4
  · simp only [discLevel, dif_pos hk] at h
    have hjt : (j : ℝ) + 1 ≤ triangles x t ⟨k.val, hk⟩ := by exact_mod_cast Nat.succ_le_of_lt hj
    by_cases hk' : k'.val < 4
    · simp only [discLevel, dif_pos hk'] at h'
      by_contra hne
      have hab : (⟨k.val, hk⟩ : Fin 4) ≠ ⟨k'.val, hk'⟩ := fun e =>
        hne (Fin.ext (Fin.mk.inj_iff.1 e))
      have := hx.cornerLevel_add_cornerLevel_ge (t := t) hab y
      have hjt' : (j' : ℝ) + 1 ≤ triangles x t ⟨k'.val, hk'⟩ := by
        exact_mod_cast Nat.succ_le_of_lt hj'
      linarith [(abs_lt.1 h).2, (abs_lt.1 h').2]
    · obtain ⟨l, hl⟩ := hsq hk'
      subst k'
      simp only [discLevel, dif_neg hk', Nat.add_sub_cancel] at h'
      have hjl : (j' : ℝ) + 1 ≤ squares x t l := by exact_mod_cast Nat.succ_le_of_lt hj'
      have h0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
      by_cases hn : IsNearSide l ⟨k.val, hk⟩
      · have := hx.squareLevel_le (t := t) hn y
        linarith [(abs_lt.1 h).2, (abs_lt.1 h').1]
      · have := hx.le_squareLevel (t := t) hn y
        linarith [(abs_lt.1 h).2, (abs_lt.1 h').2]
  · obtain ⟨l, hl⟩ := hsq hk
    obtain ⟨l', hl'⟩ := hsq (hle.resolve_left hk)
    subst k k'
    by_contra hne
    exact (Nat.ne_zero_of_lt hj') (hx.squares_eq_zero (t := t) (Nat.ne_zero_of_lt hj)
      fun e : l' = l => hne (by rw [e]))

/-- Different flat discs are disjoint. -/
theorem IsFlatCoordinates.disjoint_flatPiece (hx : IsFlatCoordinates g x) {k k' : Fin 7} {j j' : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hj' : j' < x (t, k'.castLE (by norm_num)))
    (hne : ¬(k = k' ∧ j = j')) : Disjoint (flatPiece x t k j) (flatPiece x t k' j') :=
  Set.disjoint_left.2 fun y h h' => by
    rw [mem_flatPiece_iff] at h h'
    exact hne (hx.eq_of_near hj hj' (by rw [h]; norm_num) (by rw [h']; norm_num))

/-- A level between those of the neighbouring discs is a normal disc of its type. -/
theorem IsFlatCoordinates.isPieceOfType_level (hx : IsFlatCoordinates g x) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {r : ℝ} (hr : |r| < 1 / 2) :
    IsPieceOfType (k.castLE (by norm_num)) {y | discLevel x t k y = j + 1 + r} := by
  rw [isPieceOfType_disc]
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hr1 := (abs_lt.1 hr).1
  have hr2 := (abs_lt.1 hr).2
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hsep : separatedCorners ⟨a.val, hk7⟩ = {a} := by
      exact (by decide : ∀ (a : Fin 4) (h : a.val < 7), separatedCorners ⟨a.val, h⟩ = {a}) a hk7
    rw [hsep]
    refine ⟨Homeomorph.refl _, fun b => (edgeGaps x t a b : ℝ) - (j + 1 + r),
      fun _ _ => Iff.rfl, fun b hb => ?_, fun b hb => ?_, ?_⟩
    · beta_reduce
      rw [Finset.mem_singleton.1 hb, edgeGaps_self]
      push_cast
      linarith
    · have hab : a ≠ b := fun e => hb (e ▸ Finset.mem_singleton_self a)
      have hjt : (j : ℝ) + 1 ≤ triangles x t a := by exact_mod_cast Nat.succ_le_of_lt hj
      have : ((triangles x t a + 1 : ℕ) : ℝ) ≤ edgeGaps x t a b :=
        Nat.cast_le.2 (by rw [hx.edgeGaps_eq hab]; omega)
      push_cast at this
      linarith
    · simp only [Homeomorph.refl_apply, image_id', id_eq, discLevel, hk, dif_pos]
      ext y
      simp only [mem_ofPred_eq, affineValue, cornerLevel, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, coord_sum, mul_one, sub_eq_zero]
      simp [mul_comm]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    have hsep : ∀ c, c ∈ separatedCorners ⟨l.val + 4, hk7⟩ ↔ IsNearSide l c := by
      exact fun c => (by decide : ∀ (l : Fin 3) (c : Fin 4),
        c ∈ separatedCorners ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ ↔ IsNearSide l c) l c
    have hjl : (j : ℝ) + 1 ≤ squares x t l := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨Homeomorph.refl _, fun b => (if IsNearSide l b then -(triangles x t b : ℝ)
        else triangles x t b + squares x t l + 1) - (j + 1 + r),
      fun _ _ => Iff.rfl, fun b hb => ?_, fun b hb => ?_, ?_⟩
    · beta_reduce
      rw [if_pos ((hsep b).1 hb)]
      have : (0 : ℝ) ≤ triangles x t b := Nat.cast_nonneg _
      linarith
    · beta_reduce
      rw [if_neg fun h => hb ((hsep b).2 h)]
      have : (0 : ℝ) ≤ triangles x t b := Nat.cast_nonneg _
      linarith
    · simp only [Homeomorph.refl_apply, image_id', id_eq, discLevel, dif_neg hk,
        Nat.add_sub_cancel]
      ext y
      simp only [mem_ofPred_eq, affineValue, squareLevel, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, coord_sum, mul_one, sub_eq_zero]
      simp [mul_comm]

/-- The flat surface meets a tetrahedron in its flat discs. -/
theorem IsFlatCoordinates.tetrahedronPart_flatSurface (hx : IsFlatCoordinates g x) (t : τ) :
    g.tetrahedronPart t (flatSurface x g) = flatBand x t {0} := by
  obtain ⟨S, hS⟩ := hx.exists_flatBand (R := {0}) (by simp) (by simp)
  suffices flatSurface x g = S from this ▸ hS t
  refine Subset.antisymm ?_ fun z => ?_
  · simp only [flatSurface, iUnion_subset_iff, image_subset_iff]
    intro u k j hj y hy
    have : y ∈ g.tetrahedronPart u S := by
      rw [hS, flatBand_singleton]
      simp only [mem_iUnion]
      exact ⟨k, j, hj, hy⟩
    exact this
  · refine Quot.inductionOn z fun p hp => ?_
    have : p.2 ∈ g.tetrahedronPart p.1 S := hp
    rw [hS, flatBand_singleton] at this
    simp only [mem_iUnion] at this
    obtain ⟨k, j, hj, hy⟩ := this
    simp only [flatSurface, mem_iUnion]
    exact ⟨p.1, k, j, hj, p.2, hy, rfl⟩

end NormalSurfaces
