/-
A tetrahedron cut by planes that do not meet inside, as a polytope with known corners.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CentralModels

/-!
# Truncated tetrahedra

Affine functions on a tetrahedron, given by their values at the corners, cut out the body where
all are non-negative.  If none vanishes at a corner and no two vanish together in the body, its
corners are the corners of the tetrahedron at which all are positive and the zeros of one on an
edge at which the others are positive.  So the body is a polytope with these corners.

## Main definitions and results

* `NormalSurfaces.Retriangulate.CutCorner`: the corners of the body, with their forms.
* `NormalSurfaces.Retriangulate.IsSeparatedCuts.isCornerModel`: the body is the polytope of them.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

namespace NormalSurfaces.Retriangulate

variable {ι : Type*}

/-- The forms of a body: the four coordinates and the cutting functions. -/
def cutForm (L : ι → Fin 4 → ℝ) : Fin 4 ⊕ ι → (Fin 4 → ℝ) → ℝ
  | .inl a => fun y => y a
  | .inr i => fun y => ∑ b, y b * L i b

/-- The body cut out by the functions. -/
def cutBody (L : ι → Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {y | y ∈ sumOne ∧ ∀ i, 0 ≤ cutForm L i y}

/-- The forms are affine. -/
theorem isAffineForm_cutForm (L : ι → Fin 4 → ℝ) (i : Fin 4 ⊕ ι) :
    IsAffineForm (cutForm L i) := by
  intro y z r
  rcases i with a | i <;>
    simp only [cutForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib, mul_assoc]

/-- The body is compact. -/
theorem isCompact_cutBody (L : ι → Fin 4 → ℝ) : IsCompact (cutBody L) :=
  isCompact_cut (isAffineForm_cutForm L) fun _ _ h a => h (.inl a)

/-- No cutting function vanishes at a corner and no two vanish together in the body. -/
structure IsSeparatedCuts (L : ι → Fin 4 → ℝ) : Prop where
  /-- No function vanishes at a corner. -/
  ne_zero : ∀ i a, L i a ≠ 0
  /-- No two functions vanish at one point of the body. -/
  eq_of_zero : ∀ y ∈ cutBody L, ∀ i i', cutForm L (.inr i) y = 0 → cutForm L (.inr i') y = 0 →
    i = i'

/-- The zero on the edge from `a` to `b` of a function that changes its sign there. -/
noncomputable def edgeZero (L : Fin 4 → ℝ) (a b : Fin 4) : Fin 4 → ℝ :=
  Pi.single a (L b / (L b - L a)) + Pi.single b (-L a / (L b - L a))

/-- The corners of a body: corners of the tetrahedron and zeros on edges. -/
abbrev CutCorner (L : ι → Fin 4 → ℝ) : Type _ :=
  {a : Fin 4 // ∀ i, 0 < L i a} ⊕
    {q : ι × Fin 4 × Fin 4 // L q.1 q.2.1 < 0 ∧ 0 < L q.1 q.2.2 ∧
      ∀ i, i ≠ q.1 → 0 < cutForm L (.inr i) (edgeZero (L q.1) q.2.1 q.2.2)}

/-- The place of a corner. -/
noncomputable def cutPoint (L : ι → Fin 4 → ℝ) : CutCorner L → Fin 4 → ℝ
  | .inl a => Pi.single a.1 1
  | .inr q => edgeZero (L q.1.1) q.1.2.1 q.1.2.2

variable [Fintype ι] [DecidableEq ι]

/-- The forms that vanish at a corner. -/
def cutSides (L : ι → Fin 4 → ℝ) : CutCorner L → Finset (Fin 4 ⊕ ι)
  | .inl a => (Finset.univ.erase a.1).image .inl
  | .inr q => insert (.inr q.1.1) (((Finset.univ.erase q.1.2.1).erase q.1.2.2).image .inl)

variable {L : ι → Fin 4 → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of a zero on an edge. -/
theorem edgeZero_apply {l : Fin 4 → ℝ} {a b : Fin 4} (hab : a ≠ b) :
    edgeZero l a b a = l b / (l b - l a) ∧ edgeZero l a b b = -l a / (l b - l a) ∧
      ∀ c, c ≠ a → c ≠ b → edgeZero l a b c = 0 := by
  refine ⟨?_, ?_, fun c hca hcb => ?_⟩ <;>
    simp [edgeZero, hab.symm, *]

omit [Fintype ι] [DecidableEq ι] in
/-- A function at the zero on an edge of a function. -/
theorem form_edgeZero (l : Fin 4 → ℝ) (m : Fin 4 → ℝ) (a b : Fin 4) :
    ∑ c, edgeZero l a b c * m c = (l b * m a - l a * m b) / (l b - l a) := by
  simp only [edgeZero, Pi.add_apply, Pi.single_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A corner is a point with coordinate sum one. -/
theorem cutPoint_mem (j : CutCorner L) : cutPoint L j ∈ sumOne := by
  rcases j with a | ⟨⟨i, a, b⟩, ha, hb, -⟩
  · simp [cutPoint, sumOne]
  · have hd : L i b - L i a ≠ 0 := by linarith
    have := form_edgeZero (L i) (fun _ => 1) a b
    simp only [mul_one] at this
    show ∑ c, edgeZero (L i) a b c = 1
    rw [this, div_eq_one_iff_eq hd]

omit [Fintype ι] in
/-- At a corner its own forms vanish and the others are positive. -/
theorem cutForm_cutPoint (j : CutCorner L) (i : Fin 4 ⊕ ι) :
    (i ∈ cutSides L j → cutForm L i (cutPoint L j) = 0) ∧
      (i ∉ cutSides L j → 0 < cutForm L i (cutPoint L j)) := by
  rcases j with ⟨a, ha⟩ | ⟨⟨k, a, b⟩, ha, hb, hk⟩
  · rcases i with c | k
    · by_cases hc : c = a
      · subst hc; simp [cutSides, cutForm, cutPoint]
      · simp [cutSides, cutForm, cutPoint, hc]
    · simpa [cutSides, cutForm, cutPoint, Pi.single_apply] using ha k
  · have hab : a ≠ b := by rintro rfl; linarith
    have hd : 0 < L k b - L k a := by linarith
    obtain ⟨h1, h2, h3⟩ := edgeZero_apply (l := L k) hab
    rcases i with c | k'
    · simp only [cutSides, cutForm, cutPoint, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sum.inl.injEq,
        exists_eq_right]
      refine ⟨fun h => h3 c h.2 h.1, fun h => ?_⟩
      rcases eq_or_ne c a with rfl | hca
      · rw [h1]; exact div_pos hb hd
      · rcases eq_or_ne c b with rfl | hcb
        · rw [h2]; exact div_pos (by linarith) hd
        · exact absurd ⟨hcb, hca⟩ h
    · rcases eq_or_ne k' k with rfl | hne
      · refine ⟨fun _ => ?_, fun h => absurd (by simp [cutSides]) h⟩
        show ∑ c, edgeZero (L k') a b c * L k' c = 0
        rw [form_edgeZero]
        ring
      · refine ⟨fun h => absurd h (by simp [cutSides, hne]), fun _ => ?_⟩
        exact hk k' hne

omit [Fintype ι] in
/-- A corner lies in the body. -/
theorem cutPoint_mem_cutBody (j : CutCorner L) : cutPoint L j ∈ cutBody L := by
  refine ⟨cutPoint_mem j, fun i => ?_⟩
  by_cases hi : i ∈ cutSides L j
  · exact ((cutForm_cutPoint j i).1 hi).ge
  · exact ((cutForm_cutPoint j i).2 hi).le

omit [DecidableEq ι] in
/-- Near a point of the body a direction that keeps some forms at zero stays in the body. -/
theorem exists_step {y d : Fin 4 → ℝ} (hy : y ∈ cutBody L) (hd : ∑ b, d b = 0)
    (hz : ∀ i, cutForm L i y = 0 → 0 ≤ cutForm L i d) :
    ∃ r : ℝ, 0 < r ∧ y + r • d ∈ cutBody L := by
  have hlin : ∀ i, ∀ r : ℝ, cutForm L i (y + r • d) = cutForm L i y + r * cutForm L i d := by
    intro i r
    rcases i with a | i <;>
      simp [cutForm, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hev : ∀ i, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), 0 ≤ cutForm L i (y + r • d) := by
    intro i
    rcases (hy.2 i).eq_or_lt with h | h
    · refine eventually_nhdsWithin_of_forall fun r hr => ?_
      rw [hlin, ← h, zero_add]
      exact mul_nonneg (le_of_lt hr) (hz i h.symm)
    · have hc : Continuous fun r : ℝ => cutForm L i y + r * cutForm L i d := by fun_prop
      refine ((hc.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds h)).filter_mono
        nhdsWithin_le_nhds |>.mono fun r hr => ?_
      rw [hlin]
      exact hr.le
  obtain ⟨r, hr, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
    (Filter.eventually_all.2 hev)).exists
  refine ⟨r, hr, ?_, h⟩
  show ∑ b, (y b + r * d b) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, add_zero]
  exact hy.1

/-- Some point that releases one form of a corner is in the body. -/
theorem exists_release (j : CutCorner L) {i : Fin 4 ⊕ ι} (hi : i ∈ cutSides L j) :
    ∃ y ∈ cutBody L, (∀ i' ∈ cutSides L j, i' ≠ i → cutForm L i' y = 0) ∧
      0 < cutForm L i y := by
  suffices ∃ d : Fin 4 → ℝ, ∑ b, d b = 0 ∧ 0 < cutForm L i d ∧
      ∀ i' ∈ cutSides L j, i' ≠ i → cutForm L i' d = 0 by
    obtain ⟨d, hd, hpos, hzero⟩ := this
    obtain ⟨r, hr, hmem⟩ := exists_step (cutPoint_mem_cutBody j) hd fun i' h0 => by
      have hi' : i' ∈ cutSides L j := by_contra fun h => ((cutForm_cutPoint j i').2 h).ne' h0
      rcases eq_or_ne i' i with rfl | hne
      · exact hpos.le
      · exact (hzero i' hi' hne).ge
    have hlin : ∀ k, cutForm L k (cutPoint L j + r • d) =
        cutForm L k (cutPoint L j) + r * cutForm L k d := by
      rintro (a | k) <;>
        simp [cutForm, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨_, hmem, fun i' hi' hne => ?_, ?_⟩
    · rw [hlin, (cutForm_cutPoint j i').1 hi', hzero i' hi' hne]; ring
    · rw [hlin, (cutForm_cutPoint j i).1 hi, zero_add]; exact mul_pos hr hpos
  rcases j with ⟨a, ha⟩ | ⟨⟨k, a, b⟩, ha, hb, hk⟩
  · simp only [cutSides, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    obtain ⟨b, hba, rfl⟩ := hi
    refine ⟨Pi.single b 1 - Pi.single a 1, by simp, by simp [cutForm, hba], fun i' hi' hne => ?_⟩
    simp only [cutSides, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hi'
    obtain ⟨c, hca, rfl⟩ := hi'
    have hcb : c ≠ b := fun e => hne (congrArg Sum.inl e)
    simp [cutForm, hca, hcb]
  · have hab : a ≠ b := by rintro rfl; linarith
    have hd : 0 < L k b - L k a := by linarith
    simp only [cutSides, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true] at hi
    rcases hi with rfl | ⟨c, ⟨hcb, hca⟩, rfl⟩
    · refine ⟨Pi.single b 1 - Pi.single a 1, by simp, ?_, fun i' hi' hne => ?_⟩
      · simpa [cutForm, sub_mul, Finset.sum_sub_distrib, Pi.single_apply] using hd
      simp only [cutSides, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at hi'
      rcases hi' with rfl | ⟨c, ⟨hcb, hca⟩, rfl⟩
      · exact absurd rfl hne
      · simp [cutForm, hca, hcb]
    · refine ⟨Pi.single c 1 + Pi.single b ((L k a - L k c) / (L k b - L k a)) +
        Pi.single a (-1 - (L k a - L k c) / (L k b - L k a)), ?_, ?_, fun i' hi' hne => ?_⟩
      · simp [Finset.sum_add_distrib]
      · simp [cutForm, hca, hcb]
      simp only [cutSides, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at hi'
      rcases hi' with rfl | ⟨c', ⟨hcb', hca'⟩, rfl⟩
      · simp [cutForm, add_mul, Finset.sum_add_distrib, Pi.single_apply]
        field_simp
        ring
      · have hcc : c' ≠ c := fun e => hne (congrArg Sum.inl e)
        simp [cutForm, hcc, hca', hcb']

namespace IsSeparatedCuts

variable (hL : IsSeparatedCuts L)
include hL

omit [DecidableEq ι] in
/-- A point of the body that no direction keeps with its vanishing forms is a corner. -/
theorem exists_eq_cutPoint {y : Fin 4 → ℝ} (hy : y ∈ cutBody L)
    (hrigid : ∀ d : Fin 4 → ℝ, ∑ b, d b = 0 →
      (∀ i, cutForm L i y = 0 → cutForm L i d = 0) → d = 0) :
    ∃ j : CutCorner L, cutPoint L j = y := by
  have h0 : ∀ a, 0 ≤ y a := fun a => hy.2 (.inl a)
  have hsum : ∑ b, y b = 1 := hy.1
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra h
    push Not at h
    have : ∑ b, y b ≤ 0 := Finset.sum_nonpos fun b _ => h b
    linarith
  by_cases hzero : ∃ i, cutForm L (.inr i) y = 0
  · obtain ⟨k, hk⟩ := hzero
    have hone : ∀ i, cutForm L (.inr i) y = 0 → i = k := fun i h => hL.eq_of_zero y hy i k h hk
    obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ 0 < y b := by
      by_contra h
      push Not at h
      have hone' : ∀ c, c ≠ a → y c = 0 := fun c hc => le_antisymm (h c hc) (h0 c)
      have e : ∑ c, y c * L k c = y a * L k a :=
        Finset.sum_eq_single a (fun c _ hc => by simp [hone' c hc]) (by simp)
      exact mul_ne_zero ha.ne' (hL.ne_zero k a) (e ▸ hk)
    have hothers : ∀ c, c ≠ a → c ≠ b → y c = 0 := by
      intro c hca hcb
      by_contra hne
      have hc : 0 < y c := (h0 c).lt_of_ne' hne
      have hz : ∀ d : Fin 4 → ℝ, ∑ e, d e = 0 → ∑ e, d e * L k e = 0 →
          (∀ e, e ≠ a → e ≠ b → e ≠ c → d e = 0) → d = 0 := fun d hd hl hs =>
        hrigid d hd fun i hi => by
          rcases i with e | i
          · refine hs e ?_ ?_ ?_ <;> rintro rfl <;> simp [cutForm] at hi <;> linarith
          · rw [hone i hi]; exact hl
      by_cases hab : L k a = L k b
      · have := congrFun (hz (Pi.single b 1 - Pi.single a 1) (by simp)
          (by simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hab])
          fun e h1 h2 _ => by simp [h1, h2]) b
        simp [hba] at this
      · have := congrFun (hz (Pi.single a (L k b - L k c) + Pi.single b (L k c - L k a) +
          Pi.single c (L k a - L k b)) (by simp [Finset.sum_add_distrib])
          (by simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]; ring)
          fun e h1 h2 h3 => by simp [h1, h2, h3]) c
        simp [hca, hcb] at this
        exact hab (by linarith)
    have hsum2 : y a + y b = 1 := by
      rw [← hsum, ← Finset.sum_pair (Ne.symm hba)]
      exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hothers c hc.1 hc.2
    have hform : y a * L k a + y b * L k b = 0 := by
      rw [← Finset.sum_pair (f := fun c => y c * L k c) (Ne.symm hba)]
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_) hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hothers c hc.1 hc.2]
    -- the sign changes between the two ends
    obtain ⟨a, b, hab, ha, hb, hothers, hsum2, hform, hneg⟩ : ∃ a b, a ≠ b ∧ 0 < y a ∧ 0 < y b ∧
        (∀ c, c ≠ a → c ≠ b → y c = 0) ∧ y a + y b = 1 ∧ y a * L k a + y b * L k b = 0 ∧
        L k a < 0 := by
      rcases lt_or_gt_of_ne (hL.ne_zero k a) with h | h
      · exact ⟨a, b, hba.symm, ha, hb, hothers, hsum2, hform, h⟩
      · exact ⟨b, a, hba, hb, ha, fun c h1 h2 => hothers c h2 h1, by linarith, by linarith,
          by nlinarith⟩
    have hpos : 0 < L k b := by nlinarith
    have hd : L k b - L k a ≠ 0 := by linarith
    obtain ⟨h1, h2, h3⟩ := edgeZero_apply (l := L k) hab
    have hyz : edgeZero (L k) a b = y := funext fun c => by
      rcases eq_or_ne c a with rfl | hca
      · rw [h1, div_eq_iff hd]; nlinarith
      rcases eq_or_ne c b with rfl | hcb
      · rw [h2, div_eq_iff hd]; nlinarith
      · rw [h3 c hca hcb, hothers c hca hcb]
    refine ⟨.inr ⟨(k, a, b), hneg, hpos, fun i hi => ?_⟩, hyz⟩
    rw [hyz]
    exact (hy.2 (.inr i)).lt_of_ne' fun h => hi (hone i h)
  · push Not at hzero
    have hsingle : y = Pi.single a 1 := by
      have hoff : ∀ c, c ≠ a → y c = 0 := fun c hc => by
        by_contra hne
        have := congrFun (hrigid (Pi.single c 1 - Pi.single a 1) (by simp) fun i hi => by
          rcases i with e | i
          · simp only [cutForm] at hi
            have h1 : e ≠ a := by rintro rfl; linarith
            have h2 : e ≠ c := by rintro rfl; exact hne hi
            simp [cutForm, h1, h2]
          · exact absurd hi (hzero i)) c
        simp [hc] at this
      funext c
      rcases eq_or_ne c a with rfl | hc
      · rw [Pi.single_eq_same, ← hsum, Finset.sum_eq_single c (fun d _ hd => hoff d hd) (by simp)]
      · rw [Pi.single_eq_of_ne hc, hoff c hc]
    refine ⟨.inl ⟨a, fun i => ?_⟩, hsingle.symm⟩
    have := (hy.2 (.inr i)).lt_of_ne' (hzero i)
    simpa [cutForm, hsingle, Pi.single_apply] using this

/-- Where an affine function is largest on a face of the body, there is a corner of the face. -/
theorem exists_corner_isMaxOn {f : (Fin 4 → ℝ) → ℝ} (hf : IsAffineForm f)
    {S : Set (Fin 4 ⊕ ι)} {y₀ : Fin 4 → ℝ} (hy₀ : y₀ ∈ cutBody L)
    (hS : ∀ i ∈ S, cutForm L i y₀ = 0) :
    ∃ j : CutCorner L, (∀ i ∈ S, i ∈ cutSides L j) ∧ f y₀ ≤ f (cutPoint L j) := by
  classical
  set P := cutBody L ∩ ⋂ i ∈ S, {y | cutForm L i y = 0} with hP
  have hPc : IsCompact P := (isCompact_cutBody L).inter_right (isClosed_biInter fun i _ =>
    isClosed_eq (IsAffineForm.continuous (isAffineForm_cutForm L i)) continuous_const)
  obtain ⟨y₁, hy₁, hmax⟩ := hPc.exists_isMaxOn ⟨y₀, hy₀, mem_iInter₂.2 hS⟩
    hf.continuous.continuousOn
  have hex : ∃ m, ∃ y ∈ P, f y = f y₁ ∧
      (Finset.univ.filter fun i => cutForm L i y = 0).card = m := ⟨_, y₁, hy₁, rfl, rfl⟩
  set M := {m | ∃ y ∈ P, f y = f y₁ ∧
    (Finset.univ.filter fun i => cutForm L i y = 0).card = m}
  have hMb : BddAbove M := ⟨Fintype.card (Fin 4 ⊕ ι), by
    rintro m ⟨y, -, -, rfl⟩
    exact Finset.card_le_univ _⟩
  obtain ⟨y, hyP, hfy, hm⟩ := Nat.sSup_mem (s := M) hex hMb
  obtain ⟨j, hj⟩ := hL.exists_eq_cutPoint hyP.1 fun d hd hz => by
    by_contra hne
    obtain ⟨e, he⟩ := Function.ne_iff.1 hne
    have hlin : ∀ i, ∀ r : ℝ, cutForm L i (y + r • d) = cutForm L i y + r * cutForm L i d := by
      rintro (a | i) r <;>
        simp [cutForm, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hflin : ∀ r : ℝ, f (y + r • d) = f y + r * (f (y + d) - f y) := fun r => by
      have := hf y (y + d) r
      rw [show (1 - r) • y + r • (y + d) = y + r • d by module] at this
      rw [this]; ring
    have hkeep : ∀ i ∈ S, ∀ r : ℝ, cutForm L i (y + r • d) = 0 := fun i hi r => by
      have h0 : cutForm L i y = 0 := mem_iInter₂.1 hyP.2 i hi
      rw [hlin, h0, hz i h0, mul_zero, add_zero]
    have hneg : ∀ i, cutForm L i (-d) = -cutForm L i d := by
      rintro (a | i) <;> simp [cutForm, Finset.sum_neg_distrib]
    -- both ways stay in the face, so the function is constant on the line
    obtain ⟨r, hr, hr'⟩ := exists_step hyP.1 hd fun i h => (hz i h).ge
    obtain ⟨s, hs, hs'⟩ := exists_step (d := -d) hyP.1 (by simp [hd]) fun i h => by
      rw [hneg, hz i h, neg_zero]
    rw [smul_neg, ← neg_smul] at hs'
    have hconst : f (y + d) = f y := by
      have h1 : f (y + r • d) ≤ f y₁ := hmax ⟨hr', mem_iInter₂.2 fun i hi => hkeep i hi r⟩
      have h2 : f (y + (-s) • d) ≤ f y₁ := hmax ⟨hs', mem_iInter₂.2 fun i hi => hkeep i hi _⟩
      rw [hflin, hfy] at h1 h2
      nlinarith
    -- go as far as the body allows
    set R := {r : ℝ | 0 ≤ r ∧ y + r • d ∈ cutBody L} with hR
    have hRb : BddAbove R := by
      refine ⟨2 / |d e|, fun r hr => ?_⟩
      have hb := fun z (hz : z ∈ cutBody L) => (show 0 ≤ z e ∧ z e ≤ 1 from
        ⟨hz.2 (.inl e), (Finset.single_le_sum (f := z) (fun b _ => hz.2 (.inl b))
          (Finset.mem_univ e)).trans hz.1.le⟩)
      have h1 := hb _ hr.2
      have h2 := hb y hyP.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [le_div_iff₀ (abs_pos.2 he), ← abs_of_nonneg hr.1, ← abs_mul, abs_le]
      constructor <;> linarith
    have hRc : IsClosed R :=
      isClosed_Ici.inter ((isCompact_cutBody L).isClosed.preimage (by fun_prop))
    obtain ⟨hR0, hR1⟩ := hRc.csSup_mem ⟨0, le_rfl, by simpa using hyP.1⟩ hRb
    set r₁ := sSup R
    have hnew : ∃ i, cutForm L i (y + r₁ • d) = 0 ∧ cutForm L i y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, ht'⟩ := exists_step (d := d) hR1 hd fun i h => (hz i (hcon i h)).ge
      rw [add_assoc, ← add_smul] at ht'
      have := le_csSup hRb (show r₁ + t ∈ R from ⟨by linarith, ht'⟩)
      linarith
    obtain ⟨i₁, hi₁, hi₁'⟩ := hnew
    have := le_csSup hMb ⟨y + r₁ • d, ⟨hR1, mem_iInter₂.2 fun i hi => hkeep i hi _⟩,
      by rw [hflin, hconst, sub_self, mul_zero, add_zero, hfy], rfl⟩
    rw [← hm] at this
    refine absurd this (not_le.2 (Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => hi₁' ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hlin, hi, hz i hi, mul_zero, add_zero]
    · simpa using hsub (show i₁ ∈ _ by simpa using hi₁)
  refine ⟨j, fun i hi => by_contra fun h => ?_, ?_⟩
  · have := mem_iInter₂.1 hyP.2 i hi
    rw [← hj] at this
    exact ((cutForm_cutPoint j i).2 h).ne' this
  · rw [hj, hfy]
    exact hmax ⟨hy₀, mem_iInter₂.2 hS⟩

/-- **The body is a polytope with these corners.** -/
theorem isCornerModel : IsCornerModel (cutSides L) (cutForm L) sumOne (cutPoint L) where
  affine := isAffineForm_cutForm L
  line_mem := sumOne_line_mem
  compact := isCompact_cutBody L
  corner_mem := cutPoint_mem
  corner_zero j i hi := (cutForm_cutPoint j i).1 hi
  corner_pos j i hi := (cutForm_cutPoint j i).2 hi
  exists_corner y hy hy' := by
    obtain ⟨j, hj, -⟩ := hL.exists_corner_isMaxOn (f := fun _ => 0)
      (fun _ _ r => by ring) (S := {i | cutForm L i y = 0}) ⟨hy, hy'⟩ fun _ h => h
    exact ⟨j, hj⟩
  pattern j S hS i hi := by
    by_cases hij : i ∈ cutSides L j
    · obtain ⟨y, hy, hzero, hpos⟩ := exists_release j hij
      obtain ⟨j', hj', hmax⟩ := hL.exists_corner_isMaxOn (f := cutForm L i)
        (isAffineForm_cutForm L i) (S := ↑S) hy
        fun i' hi' => hzero i' (hS hi') fun e => hi (e ▸ hi')
      refine ⟨j', fun i' hi' => hj' i' hi', fun h => ?_⟩
      rw [(cutForm_cutPoint j' i).1 h] at hmax
      linarith
    · exact ⟨j, hS, hij⟩

end IsSeparatedCuts

end NormalSurfaces.Retriangulate
