import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.InsertSlab
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MergeSlabs

/-!
# Thin slabs

Slabs which cut a body into balls may be made thin, keeping their middles: one half of a slab is
shortened by cutting it into a shorter half, a gap, which is a ball of its own, and a further
slab, which is then left out.

## Main results

* `SlabsInBody.exists_thin_on`, `SlabsInBody.exists_thin`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

theorem faceLevel_mul_cancel (b : Bool) (u : ℝ) : (faceLevel b : ℝ) * (faceLevel b * u) = u := by
  rw [← mul_assoc, faceLevel_mul_self, one_mul]

theorem abs_faceLevel_mul (b : Bool) (u : ℝ) : |(faceLevel b : ℝ) * u| = |u| := by
  rw [abs_mul, abs_faceLevel, one_mul]

/-- The point of the interval whose height on a side is given. -/
def sidePoint (b : Bool) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨faceLevel b * u, abs_le.1 ((abs_faceLevel_mul b u).trans_le (abs_le.2 hu))⟩

theorem faceLevel_mul_mem_Icc (b : Bool) (t : Icc (-1 : ℝ) 1) :
    (faceLevel b : ℝ) * t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_faceLevel_mul b t).trans_le (abs_le.2 t.2))

theorem eq_of_faceLevel_mul_eq (b : Bool) {t t' : Icc (-1 : ℝ) 1}
    (h : (faceLevel b : ℝ) * t = (faceLevel b : ℝ) * t') : t = t' :=
  Subtype.ext (by simpa [faceLevel_mul_cancel] using congrArg ((faceLevel b : ℝ) * ·) h)

theorem pressValue_mem {r u : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Icc (-1 : ℝ) 1) :
    u - (1 - r) * max 0 u ∈ Icc (-1 : ℝ) 1 := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, mul_zero, sub_zero]
    exact hu
  · rw [max_eq_right h]
    constructor <;> nlinarith [hr.1, hr.2, hu.1, hu.2]

theorem levelValue_mem {p q u : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) : (p + q) / 2 + (q - p) / 2 * u ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [hu.1, hu.2, hp.1, hp.2, hq.1, hq.2]

/-- The height of a pressed point. -/
theorem pressed_height {r u : ℝ} :
    u - (1 - r) * max 0 u = if u ≤ 0 then u else r * u := by
  split_ifs with h
  · rw [max_eq_left h, mul_zero, sub_zero]
  · rw [max_eq_right (le_of_not_ge h)]
    ring

/-- The interval pressed towards its middle on one side by a factor. -/
def pressHalf (b : Bool) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (t : Icc (-1 : ℝ) 1) :
    Icc (-1 : ℝ) 1 :=
  sidePoint b (pressValue_mem hr (faceLevel_mul_mem_Icc b t))

/-- A side of the interval between two levels, as an interval. -/
def subLevels (b : Bool) {p q : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Icc (-1 : ℝ) 1)
    (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  sidePoint b (levelValue_mem hp hq t.2)

section

variable (b : Bool) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {p q : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
  (hq : q ∈ Icc (-1 : ℝ) 1)

theorem continuous_pressHalf : Continuous (pressHalf b hr) :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuous_subLevels : Continuous (subLevels b hp hq) :=
  Continuous.subtype_mk (by fun_prop) _

theorem faceLevel_mul_pressHalf (t : Icc (-1 : ℝ) 1) :
    (faceLevel b : ℝ) * pressHalf b hr t =
      (faceLevel b : ℝ) * t - (1 - r) * max 0 ((faceLevel b : ℝ) * t) :=
  faceLevel_mul_cancel b _

theorem faceLevel_mul_subLevels (t : Icc (-1 : ℝ) 1) :
    (faceLevel b : ℝ) * subLevels b hp hq t = (p + q) / 2 + (q - p) / 2 * t :=
  faceLevel_mul_cancel b _

theorem injective_pressHalf : Injective (pressHalf b hr) := fun t t' h => by
  have h' : (faceLevel b : ℝ) * pressHalf b hr t = (faceLevel b : ℝ) * pressHalf b hr t' := by
    rw [h]
  rw [faceLevel_mul_pressHalf, faceLevel_mul_pressHalf, pressed_height,
    pressed_height] at h'
  refine eq_of_faceLevel_mul_eq b ?_
  split_ifs at h' with h1 h2 h2
  · exact h'
  · nlinarith [hr.1]
  · nlinarith [hr.1]
  · exact mul_left_cancel₀ hr.1.ne' h'

theorem injective_subLevels (hpq : p < q) : Injective (subLevels b hp hq) := fun t t' h => by
  have h' : (faceLevel b : ℝ) * subLevels b hp hq t = (faceLevel b : ℝ) * subLevels b hp hq t' := by
    rw [h]
  rw [faceLevel_mul_subLevels, faceLevel_mul_subLevels] at h'
  exact Subtype.ext (mul_left_cancel₀ (show (q - p) / 2 ≠ 0 by linarith) (by linarith))

/-- The open interval is pressed onto the levels below the factor. -/
theorem exists_pressHalf_eq_iff {t : Icc (-1 : ℝ) 1} :
    (∃ u : Icc (-1 : ℝ) 1, |(u : ℝ)| < 1 ∧ pressHalf b hr u = t) ↔
      (faceLevel b : ℝ) * t ∈ Ioo (-1 : ℝ) r := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← abs_faceLevel_mul b, abs_lt] at hu
    rw [faceLevel_mul_pressHalf, pressed_height]
    split_ifs with h <;> constructor <;> nlinarith [hr.1, hr.2, hu.1, hu.2]
  · rintro ⟨h1, h2⟩
    set v := if (faceLevel b : ℝ) * t ≤ 0 then (faceLevel b : ℝ) * t else (faceLevel b : ℝ) * t / r
      with hv
    have hv' : v ∈ Ioo (-1 : ℝ) 1 := by
      rw [hv]
      split_ifs with h
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith [div_nonneg (le_of_not_ge h) hr.1.le], (div_lt_one hr.1).2 h2⟩
    refine ⟨sidePoint b (Ioo_subset_Icc_self hv'), ?_, eq_of_faceLevel_mul_eq b ?_⟩
    · simp only [sidePoint]
      rw [abs_faceLevel_mul]
      exact abs_lt.2 hv'
    · rw [faceLevel_mul_pressHalf, pressed_height]
      simp only [sidePoint, faceLevel_mul_cancel]
      by_cases h : (faceLevel b : ℝ) * t ≤ 0
      · rw [hv, if_pos h, if_pos h]
      · rw [hv, if_neg h, if_neg (not_le.2 (div_pos (not_le.1 h) hr.1)),
          mul_div_cancel₀ _ hr.1.ne']

/-- The open interval goes onto the open levels. -/
theorem exists_subLevels_eq_iff (hpq : p < q) {t : Icc (-1 : ℝ) 1} :
    (∃ u : Icc (-1 : ℝ) 1, |(u : ℝ)| < 1 ∧ subLevels b hp hq u = t) ↔
      (faceLevel b : ℝ) * t ∈ Ioo p q := by
  have hd : 0 < (q - p) / 2 := by linarith
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [abs_lt] at hu
    rw [faceLevel_mul_subLevels]
    constructor <;> nlinarith [hu.1, hu.2]
  · rintro ⟨h1, h2⟩
    have hv : ((faceLevel b : ℝ) * t - (p + q) / 2) / ((q - p) / 2) ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ hd]
        linarith
      · rw [div_lt_iff₀ hd]
        linarith
    refine ⟨⟨_, Ioo_subset_Icc_self hv⟩, abs_lt.2 hv, eq_of_faceLevel_mul_eq b ?_⟩
    rw [faceLevel_mul_subLevels]
    simp only [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- The interval goes onto the levels. -/
theorem mem_range_subLevels_iff (hpq : p < q) {t : Icc (-1 : ℝ) 1} :
    t ∈ range (subLevels b hp hq) ↔ (faceLevel b : ℝ) * t ∈ Icc p q := by
  have hd : 0 < (q - p) / 2 := by linarith
  constructor
  · rintro ⟨u, rfl⟩
    rw [faceLevel_mul_subLevels]
    constructor <;> nlinarith [u.2.1, u.2.2]
  · rintro ⟨h1, h2⟩
    have hv : ((faceLevel b : ℝ) * t - (p + q) / 2) / ((q - p) / 2) ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hd]
        linarith
      · rw [div_le_iff₀ hd]
        linarith
    refine ⟨⟨_, hv⟩, eq_of_faceLevel_mul_eq b ?_⟩
    rw [faceLevel_mul_subLevels]
    simp only [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

end

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → Slab → X}
  {U F : Set X} {c : Fin m → Set X}

omit [T2Space X] in
/-- A slab with the interval reparametrised. -/
theorem isEmbedding_comp_prodMap {f : Slab → X} (hf : Topology.IsEmbedding f)
    {φ : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1} (hφ : Continuous φ) (hφi : Injective φ) :
    Topology.IsEmbedding (f ∘ Prod.map id φ) :=
  hf.comp (Topology.IsEmbedding.id.prodMap (hφ.isClosedEmbedding hφi).isEmbedding)

namespace SlabsInBody

variable (h : SlabsInBody e U F)
include h

omit [T2Space X] in
/-- One slab reparametrised along its interval, and one further part of it. -/
theorem cons_comp_update {i : Fin m} {φ χ : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1} (hφ : Continuous φ)
    (hφi : Injective φ) (hχ : Continuous χ) (hχi : Injective χ) (hne : ∀ t t', χ t ≠ φ t') :
    SlabsInBody (Fin.cons (e i ∘ Prod.map id χ) (update e i (e i ∘ Prod.map id φ)) :
      Fin (m + 1) → Slab → X) U F := by
  have hsub : ∀ k, range (update e i (e i ∘ Prod.map id φ) k) ⊆ range (e k) := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · simpa using range_comp_subset_range _ _
    · simp [hk]
  have h' : SlabsInBody (update e i (e i ∘ Prod.map id φ)) U F := by
    refine ⟨h.isManifold, h.isCompact, h.boundary_eq, fun l => ?_,
      fun l => (hsub l).trans (h.range_subset l), fun l w => ?_,
      fun l l' hll => (h.disjoint hll).mono (hsub l) (hsub l')⟩
    · rcases eq_or_ne l i with rfl | hl
      · simpa using isEmbedding_comp_prodMap (h.isEmbedding l) hφ hφi
      · simpa [hl] using h.isEmbedding l
    · rcases eq_or_ne l i with rfl | hl
      · simpa using h.mem_iff l (Prod.map id φ w)
      · simpa [hl] using h.mem_iff l w
  refine h'.cons (isEmbedding_comp_prodMap (h.isEmbedding i) hχ hχi)
    ((range_comp_subset_range _ _).trans (h.range_subset i))
    (fun w => h.mem_iff i (Prod.map id χ w)) fun l => disjoint_left.2 ?_
  rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
  rcases eq_or_ne l i with rfl | hl
  · rw [update_self] at hw'
    exact hne w.2 w'.2 (congrArg Prod.snd ((h.isEmbedding l).injective hw')).symm
  · rw [update_of_ne hl] at hw'
    exact hl (slab_apply_eq h.isEmbedding h.disjoint hw').1

omit [T2Space X] in
/-- The complement of a slab shortened on one side and of a further part of it: one gap more. -/
theorem slabComplement_pressHalf (i : Fin m) (b : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : (1 + r) / 2 ∈ Icc (-1 : ℝ) 1) (h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
    (hrI : r ∈ Icc (-1 : ℝ) 1) :
    slabComplement (Fin.cons (e i ∘ Prod.map id (subLevels b hr' h1))
        (update e i (e i ∘ Prod.map id (pressHalf b (Ioo_subset_Ioc_self hr)))) :
          Fin (m + 1) → Slab → X) U =
      slabComplement e U ∪ range (e i ∘ Prod.map id (subLevels b hrI hr')) := by
  have hlt : (1 + r) / 2 < 1 := by linarith [hr.2]
  have hlt' : r < (1 + r) / 2 := by linarith [hr.2]
  have key : ∀ x, x ∈ slabComplement (Fin.cons (e i ∘ Prod.map id (subLevels b hr' h1))
      (update e i (e i ∘ Prod.map id (pressHalf b (Ioo_subset_Ioc_self hr)))) :
        Fin (m + 1) → Slab → X) U ↔
      x ∈ U ∧ (∀ w : Slab, |(w.2 : ℝ)| < 1 → ∀ l, l ≠ i → e l w ≠ x) ∧
        ∀ w : Slab, e i w = x → (faceLevel b : ℝ) * w.2 ∉ Ioo ((1 + r) / 2) 1 ∧
          (faceLevel b : ℝ) * w.2 ∉ Ioo (-1 : ℝ) r := by
    intro x
    simp only [slabComplement, Set.mem_sdiff, mem_iUnion, slabInterior, mem_image, mem_ofPred_eq,
      not_exists, not_and, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, comp_apply]
    refine and_congr_right fun _ => ⟨fun ⟨hχ, hu⟩ => ⟨fun w hw l hl => ?_, fun w hw => ⟨?_, ?_⟩⟩,
      fun ⟨hoth, hi⟩ => ⟨fun w hw hx => ?_, fun l w hw hx => ?_⟩⟩
    · simpa [hl] using hu l w hw
    · intro hm
      obtain ⟨u, hu', rfl'⟩ := (exists_subLevels_eq_iff b hr' h1 hlt).2 hm
      exact hχ (w.1, u) hu' (by rw [Prod.map, id, rfl']; exact hw)
    · intro hm
      obtain ⟨u, hu', rfl'⟩ := (exists_pressHalf_eq_iff b (Ioo_subset_Ioc_self hr)).2 hm
      refine hu i (w.1, u) hu' ?_
      simp only [update_self, comp_apply, Prod.map, id, rfl']
      exact hw
    · exact (hi _ hx).1 ((exists_subLevels_eq_iff b hr' h1 hlt).1 ⟨w.2, hw, rfl⟩)
    · rcases eq_or_ne l i with rfl | hl
      · rw [update_self, comp_apply] at hx
        exact (hi _ hx).2 ((exists_pressHalf_eq_iff b (Ioo_subset_Ioc_self hr)).1 ⟨w.2, hw, rfl⟩)
      · rw [update_of_ne hl] at hx
        exact hoth w hw l hl hx
  ext x
  rw [key, Set.mem_union]
  constructor
  · rintro ⟨hxU, hoth, hi⟩
    by_cases hx : x ∈ slabComplement e U
    · exact Or.inl hx
    obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hx ⟨hxU, hn⟩)
    rcases eq_or_ne l i with rfl | hl
    · obtain ⟨h2, h3⟩ := hi w rfl
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h2 h3
      have habs := abs_lt.1 ((abs_faceLevel_mul b w.2).trans_lt hw)
      obtain ⟨t, ht⟩ := (mem_range_subLevels_iff b hrI hr' hlt' (t := w.2)).2
        ⟨h3.resolve_left (not_le.2 habs.1), h2.resolve_right (not_le.2 habs.2)⟩
      exact Or.inr ⟨(w.1, t), congrArg (e l) (Prod.ext rfl ht)⟩
    · exact absurd rfl (hoth w hw l hl)
  · rintro (hx | ⟨⟨z, t⟩, rfl⟩)
    · refine ⟨hx.1, fun w hw l _ he => hx.2 (mem_iUnion.2 ⟨l, w, hw, he⟩), fun w he => ?_⟩
      subst he
      obtain ⟨b', hb'⟩ :=
        (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hx
      rw [hb']
      rcases abs_eq zero_le_one |>.1 ((abs_faceLevel_mul b _).trans (abs_faceLevel b')) with
        hv | hv <;> rw [hv] <;> constructor <;> intro hm <;> linarith [hm.1, hm.2, hr.1, hr.2]
    · refine ⟨h.range_subset i (mem_range_self _), fun w _ l hl he =>
        hl (slab_apply_eq h.isEmbedding h.disjoint he).1, fun w he => ?_⟩
      have hv := (mem_range_subLevels_iff b hrI hr' hlt').1 ⟨t, rfl⟩
      rw [(h.isEmbedding i).injective he]
      exact ⟨fun hm => absurd hv.2 (not_le.2 hm.1), fun hm => absurd hv.1 (not_le.2 hm.2)⟩

/-- One half of one slab shortened. -/
theorem forall_nonempty_homeomorph_pressHalf
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (i : Fin m) (b : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    SlabsInBody (update e i (e i ∘ Prod.map id (pressHalf b (Ioo_subset_Ioc_self hr)))) U F ∧
      ∀ z ∈ slabComplement
        (update e i (e i ∘ Prod.map id (pressHalf b (Ioo_subset_Ioc_self hr)))) U,
        Nonempty (connectedComponentIn
          (slabComplement
            (update e i (e i ∘ Prod.map id (pressHalf b (Ioo_subset_Ioc_self hr)))) U) z ≃ₜ
            closedBall (0 : E3) 1) := by
  have hrI : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.le⟩
  have hr2 : (1 + r) / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hlt : (1 + r) / 2 < 1 := by linarith [hr.2]
  have hlt' : r < (1 + r) / 2 := by linarith [hr.2]
  set φ := pressHalf b (r := r) (Ioo_subset_Ioc_self hr) with hφ
  set χ := subLevels b hr2 h1I with hχ
  set f : Slab → X := e i ∘ Prod.map id (subLevels b hrI hr2) with hfdef
  set e₁ : Fin (m + 1) → Slab → X :=
    Fin.cons (e i ∘ Prod.map id χ) (update e i (e i ∘ Prod.map id φ)) with he₁
  have hne : ∀ t t', χ t ≠ φ t' := fun t t' ht => by
    have h2 := (mem_range_subLevels_iff b hr2 h1I hlt).1 ⟨t, ht⟩
    rw [hφ, faceLevel_mul_pressHalf, pressed_height] at h2
    have h3 := faceLevel_mul_mem_Icc b t'
    split_ifs at h2 <;> nlinarith [h2.1, h3.1, h3.2, hr.1, hr.2]
  have h₁ : SlabsInBody e₁ U F := h.cons_comp_update (continuous_pressHalf _ _)
    (injective_pressHalf _ _) (continuous_subLevels _ _ _) (injective_subLevels _ _ _ hlt) hne
  have hC : slabComplement e₁ U = slabComplement e U ∪ range f :=
    h.slabComplement_pressHalf i b hr hr2 h1I hrI
  have hf : Topology.IsEmbedding f := isEmbedding_comp_prodMap (h.isEmbedding i)
    (continuous_subLevels _ _ _) (injective_subLevels _ _ _ hlt')
  have hfC : Disjoint (slabComplement e U) (range f) := disjoint_left.2 <| by
    rintro _ hx ⟨w, rfl⟩
    obtain ⟨b', hb'⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1 hx
    have h1 := (mem_range_subLevels_iff b hrI hr2 hlt').1 ⟨w.2, hb'⟩
    rcases abs_eq zero_le_one |>.1 ((abs_faceLevel_mul b _).trans (abs_faceLevel b')) with
      hv | hv <;> rw [hv] at h1 <;> linarith [h1.1, h1.2, hr.1, hr.2]
  have hfcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hCcl : IsClosed (slabComplement e U) := h.isCompact_slabComplement.isClosed
  have hsplit : ∀ z ∈ slabComplement e₁ U,
      connectedComponentIn (slabComplement e₁ U) z ⊆ slabComplement e U ∨
        connectedComponentIn (slabComplement e₁ U) z ⊆ range f := fun z _ =>
    isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _ hCcl
      hfcl ((connectedComponentIn_subset _ _).trans hC.le)
      (by rw [hfC.inter_eq, inter_empty])
  have hball₁ : ∀ z ∈ slabComplement e₁ U,
      Nonempty (connectedComponentIn (slabComplement e₁ U) z ≃ₜ closedBall (0 : E3) 1) := by
    intro z hz
    have hzK := mem_connectedComponentIn hz
    rcases hsplit z hz with hK | hK
    · have : connectedComponentIn (slabComplement e₁ U) z =
          connectedComponentIn (slabComplement e U) z :=
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hzK hK).antisymm
          (connectedComponentIn_mono z (hC ▸ subset_union_left))
      rw [this]
      exact hball z (hK hzK)
    · obtain ⟨g, hg, hgr, -⟩ := exists_slab_ball hf
      have hpre : IsPreconnected (range f) := hgr ▸ by
        have : PreconnectedSpace (closedBall (0 : E3) 1) :=
          Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
        exact isPreconnected_range hg.continuous
      have : connectedComponentIn (slabComplement e₁ U) z = range g :=
        hgr.symm ▸ hK.antisymm
          (hpre.subset_connectedComponentIn (hK hzK) (hC ▸ subset_union_right))
      rw [this]
      exact ⟨hg.toHomeomorph.symm⟩
  have hcomp : e₁ ∘ (0 : Fin (m + 1)).succAbove = update e i (e i ∘ Prod.map id φ) := by
    funext k
    rw [comp_apply, Fin.succAbove_zero, he₁, Fin.cons_succ]
  refine ⟨hcomp ▸ h₁.comp Fin.succAbove_right_injective, ?_⟩
  -- the further slab is left out
  obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  set z : closedBall (0 : E2) 1 := ⟨θ, sphere_subset_closedBall hθ⟩
  have htop : slabFace e₁ (0, true) z = slabFace e (i, b) z := by
    simp only [slabFace, he₁, Fin.cons_zero, comp_apply, Prod.map, id]
    refine congrArg (e i) (Prod.ext rfl (eq_of_faceLevel_mul_eq b ?_))
    rw [hχ, faceLevel_mul_subLevels, faceLevel_mul_self]
    simp only [faceLevel, if_true]
    ring
  have hbot : slabFace e₁ (0, false) z ∈ range f := by
    obtain ⟨t, ht⟩ := (mem_range_subLevels_iff b hrI hr2 hlt'
      (t := χ (faceLevel false))).2 (by
        rw [hχ, faceLevel_mul_subLevels]
        simp only [faceLevel, Bool.false_eq_true, if_false]
        constructor <;> linarith [hr.2])
    exact ⟨(z, t), congrArg (e i) (Prod.ext rfl ht)⟩
  have hCz : slabFace e (i, b) z ∈ slabComplement e U :=
    slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint _ _
  rw [← hcomp]
  refine h₁.forall_nonempty_homeomorph_of_merge hball₁ (z := z) (w := z) fun hm => ?_
  have hmz : slabFace e₁ (0, true) z ∈ slabComplement e₁ U :=
    slabFace_mem_slabComplement h₁.isEmbedding h₁.range_subset h₁.disjoint _ _
  rcases hsplit _ hmz with hK | hK
  · exact disjoint_left.1 hfC (hK hm) hbot
  · exact disjoint_left.1 hfC (htop ▸ hCz) (hK (mem_connectedComponentIn hmz))

/-- Some of the slabs which cut the body into balls may be made so thin that their rims miss a
given compact set off their middle rims, the others staying as they are. -/
theorem exists_thin_on
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) (J : Set (Fin m))
    {K : Set X} (hK : IsCompact K) (hKc : ∀ i ∈ J, Disjoint K (c i)) :
    ∃ e' : Fin m → Slab → X, SlabsInBody e' U F ∧
      (∀ z ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) z ≃ₜ closedBall (0 : E3) 1)) ∧
      (∀ i, e' i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) ∧
      (∀ i ∈ J, ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → e' i w ∉ K) ∧ ∀ i, i ∉ J → e' i = e i := by
  classical
  suffices H : ∀ s : Finset (Fin m × Bool), (∀ p ∈ s, p.1 ∈ J) →
      ∃ e' : Fin m → Slab → X, SlabsInBody e' U F ∧
      (∀ z ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) z ≃ₜ closedBall (0 : E3) 1)) ∧
      (∀ i, e' i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) ∧
      (∀ p ∈ s, ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → 0 ≤ (faceLevel p.2 : ℝ) * w.2 → e' p.1 w ∉ K) ∧
      ∀ i, i ∉ J → e' i = e i by
    obtain ⟨e', h1, h2, h3, h4, h5⟩ := H (Finset.univ.filter fun p => p.1 ∈ J) (by simp)
    refine ⟨e', h1, h2, h3, fun i hi w hw => ?_, h5⟩
    rcases le_total 0 (w.2 : ℝ) with h0 | h0
    · exact h4 (i, true) (by simpa using hi) w hw (by simpa [faceLevel] using h0)
    · exact h4 (i, false) (by simpa using hi) w hw (by simpa [faceLevel] using h0)
  intro s hsJ
  induction s using Finset.induction_on with
  | empty => exact ⟨e, h, hball, hc, by simp, fun _ _ => rfl⟩
  | insert p s hp ih =>
    obtain ⟨e', h', hball', hc', hs, hoff⟩ := ih fun q hq => hsJ q (Finset.mem_insert_of_mem hq)
    obtain ⟨i, b⟩ := p
    have hiJ : i ∈ J := hsJ (i, b) (Finset.mem_insert_self _ _)
    have hA : IsCompact {w : Slab | ‖(w.1 : E2)‖ = 1 ∧ 0 ≤ (faceLevel b : ℝ) * w.2 ∧
        e' i w ∈ K} := by
      refine IsClosed.isCompact ?_
      exact (isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖) (by fun_prop) continuous_const).inter
        ((isClosed_le (g := fun w : Slab => (faceLevel b : ℝ) * w.2) continuous_const
          (by fun_prop)).inter (hK.isClosed.preimage (h'.isEmbedding i).continuous))
    obtain ⟨r₀, hr₀, hle⟩ := hA.exists_forall_le' (f := fun w => (faceLevel b : ℝ) * w.2)
      (by fun_prop) (a := 0) fun w hw => hw.2.1.lt_of_ne fun h0 => by
        refine disjoint_left.1 (hKc i hiJ) hw.2.2 (hc' i ▸ ⟨w, ⟨hw.1, ?_⟩, rfl⟩)
        cases b <;> simp [faceLevel] at h0 <;> linarith
    set r := min r₀ 1 / 2
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨half_pos (lt_min hr₀ one_pos), by
      have := min_le_right r₀ 1
      simp only [r]
      linarith⟩
    obtain ⟨h₂, hball₂⟩ := h'.forall_nonempty_homeomorph_pressHalf hball' i b hr
    set φ := pressHalf b (r := r) (Ioo_subset_Ioc_self hr)
    have hkeep : ∀ b' (t : Icc (-1 : ℝ) 1), 0 ≤ (faceLevel b' : ℝ) * t →
        0 ≤ (faceLevel b' : ℝ) * φ t := fun b' t ht => by
      have hv := faceLevel_mul_pressHalf b (Ioo_subset_Ioc_self hr) t
      rw [pressed_height] at hv
      change (faceLevel b : ℝ) * φ t = _ at hv
      cases b <;> cases b' <;> simp [faceLevel] at hv ht ⊢ <;> split_ifs at hv <;>
        nlinarith [hr.1]
    refine ⟨_, h₂, hball₂, fun l => ?_, fun p' hp' w hw hside => ?_, fun l hl =>
      (update_of_ne (fun he => hl (by rwa [he])) _ _).trans (hoff l hl)⟩
    · rcases eq_or_ne l i with rfl | hl
      · rw [update_self, ← hc' l]
        have h00 : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) = 0 → φ t = t := fun t ht =>
          Subtype.ext (by simp [φ, pressHalf, sidePoint, ht])
        refine image_congr fun w hw => ?_
        simp only [comp_apply, Prod.map, id, h00 _ hw.2]
      · rw [update_of_ne hl]
        exact hc' l
    · obtain ⟨l, b'⟩ := p'
      rcases eq_or_ne l i with rfl | hl
      · rw [update_self]
        rcases eq_or_ne b' b with rfl | hb
        · intro hmem
          have h1 := hle (w.1, φ w.2) ⟨hw, hkeep _ _ hside, hmem⟩
          have h5 := faceLevel_mul_pressHalf b' (r := r) (Ioo_subset_Ioc_self hr) w.2
          rw [max_eq_right (show 0 ≤ (faceLevel b' : ℝ) * w.2 from hside)] at h5
          change r₀ ≤ (faceLevel b' : ℝ) * φ w.2 at h1
          change (faceLevel b' : ℝ) * φ w.2 = _ at h5
          rw [h5] at h1
          have h2 := (faceLevel_mul_mem_Icc b' w.2).2
          have h3 := min_le_left r₀ 1
          have h4 : r * ((faceLevel b' : ℝ) * w.2) ≤ r := mul_le_of_le_one_right hr.1.le h2
          have h6 : r = min r₀ 1 / 2 := rfl
          nlinarith [lt_min hr₀ one_pos]
        · refine hs (l, b') ?_ (w.1, φ w.2) hw (hkeep _ _ hside)
          rcases Finset.mem_insert.1 hp' with h1 | h1
          · exact absurd (congrArg Prod.snd h1) hb
          · exact h1
      · rw [update_of_ne hl]
        refine hs (l, b') ?_ w hw hside
        rcases Finset.mem_insert.1 hp' with h1 | h1
        · exact absurd (congrArg Prod.fst h1) hl
        · exact h1

/-- Slabs which cut the body into balls may be made so thin that their rims miss a given compact
set off their middle rims. -/
theorem exists_thin
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
    {K : Set X} (hK : IsCompact K) (hKc : ∀ i, Disjoint K (c i)) :
    ∃ e' : Fin m → Slab → X, SlabsInBody e' U F ∧
      (∀ z ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) z ≃ₜ closedBall (0 : E3) 1)) ∧
      (∀ i, e' i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) ∧
      ∀ i (w : Slab), ‖(w.1 : E2)‖ = 1 → e' i w ∉ K := by
  obtain ⟨e', h1, h2, h3, h4, -⟩ := h.exists_thin_on hball hc univ hK fun i _ => hKc i
  exact ⟨e', h1, h2, h3, fun i => h4 i (mem_univ i)⟩

end SlabsInBody

end Canon
