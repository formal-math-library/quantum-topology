/-
Cells of finitely many affine functions by their signs.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Cells by the signs of affine functions

Finitely many affine functions cut a space into cells on which all their signs are constant.  The
chosen points of a chain of cells, each a face of the next, are affinely independent and the hulls
of two chains meet in that of their common part.

## Main definitions

* `LowDimensionalTopology.Tower.IsSignFace`: the order of the cells.
* `LowDimensionalTopology.Tower.IsSignClosed`: a union of closed cells.

## Main results

* `LowDimensionalTopology.Tower.affineIndependent_chain`, `LowDimensionalTopology.Tower.hull_inter_subset`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- Each sign is the given one or zero. -/
def IsSignFace (σ τ : ι → SignType) : Prop := ∀ i, τ i = σ i ∨ τ i = 0

/-- The signs of the functions at a point. -/
def signsAt (φ : ι → V →ᵃ[ℝ] ℝ) (x : V) (i : ι) : SignType := SignType.sign (φ i x)

/-- A set that holds, with each point, the faces of its cell. -/
def IsSignClosed (φ : ι → V →ᵃ[ℝ] ℝ) (Y : Set V) : Prop :=
  ∀ x ∈ Y, ∀ y, IsSignFace (signsAt φ x) (signsAt φ y) → y ∈ Y

namespace IsSignFace

variable {σ τ ρ : ι → SignType}

/-- A cell is its own face. -/
protected theorem refl (σ : ι → SignType) : IsSignFace σ σ := fun _ => .inl rfl

/-- A face of a face is a face. -/
theorem trans (h : IsSignFace σ τ) (h' : IsSignFace τ ρ) : IsSignFace σ ρ := fun i => by
  rcases h' i with e | e
  · rcases h i with e' | e' <;> simp [e, e']
  · exact .inr e

/-- Faces of each other are equal. -/
theorem antisymm (h : IsSignFace σ τ) (h' : IsSignFace τ σ) : σ = τ := funext fun i => by
  rcases h i with e | e
  · exact e.symm
  · rcases h' i with e' | e'
    · exact e'
    · rw [e, e']

/-- A proper face has a zero where the cell has none. -/
theorem exists_zero (h : IsSignFace σ τ) (hne : τ ≠ σ) : ∃ i, τ i = 0 ∧ σ i ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hne (funext fun i => ?_)
  rcases h i with e | e
  · exact e
  · rw [e, hall i e]

end IsSignFace

variable {φ : ι → V →ᵃ[ℝ] ℝ}

/-- A function along a line. -/
theorem apply_lineMap_eq (i : ι) (p y : V) (u : ℝ) :
    φ i (AffineMap.lineMap p y u) = φ i p + u * (φ i y - φ i p) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul, add_comm]

/-- The signs between a point of a cell and a point of a face are those of the cell. -/
theorem signsAt_lineMap {p y : V} (h : IsSignFace (signsAt φ p) (signsAt φ y)) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u < 1) : signsAt φ (AffineMap.lineMap p y u) = signsAt φ p := by
  funext i
  have hy := h i
  simp only [signsAt, apply_lineMap_eq] at hy ⊢
  rcases lt_trichotomy (φ i p) 0 with hp | hp | hp
  · have : φ i y ≤ 0 := by
      rw [sign_neg hp] at hy
      rcases hy with e | e
      · exact (sign_eq_neg_one_iff.1 e).le
      · exact (sign_eq_zero_iff.1 e).le
    rw [sign_neg hp, sign_neg]
    nlinarith
  · have : φ i y = 0 := by
      rw [hp, sign_zero, or_self] at hy
      exact sign_eq_zero_iff.1 hy
    simp [hp, this]
  · have : 0 ≤ φ i y := by
      rw [sign_pos hp] at hy
      rcases hy with e | e
      · exact (sign_eq_one_iff.1 e).le
      · exact (sign_eq_zero_iff.1 e).ge
    rw [sign_pos hp, sign_pos]
    nlinarith

/-- The signs on the hull of points of faces are those of a face. -/
theorem isSignFace_of_mem_convexHull {σ : ι → SignType} {S : Set V}
    (hS : ∀ x ∈ S, IsSignFace σ (signsAt φ x)) {x : V} (hx : x ∈ convexHull ℝ S) :
    IsSignFace σ (signsAt φ x) := by
  intro i
  have key : ∀ C : Set ℝ, Convex ℝ C → (∀ z ∈ S, φ i z ∈ C) → φ i x ∈ C := fun C hC h =>
    convexHull_min (fun z hz => h z hz) (hC.affine_preimage (φ i)) hx
  simp only [signsAt]
  rcases SignType.trichotomy (σ i) with e | e | e <;> rw [e]
  · have := key (Iic 0) (convex_Iic 0) fun z hz => by
      rcases hS z hz i with h | h <;> simp only [signsAt, e] at h
      · exact (sign_eq_neg_one_iff.1 h).le
      · exact (sign_eq_zero_iff.1 h).le
    rcases (mem_Iic.1 this).lt_or_eq with h | h
    · exact .inl (sign_neg h)
    · exact .inr (by rw [h, sign_zero])
  · have := key {0} (convex_singleton 0) fun z hz => by
      rcases hS z hz i with h | h <;> simp only [signsAt, e] at h <;>
        exact sign_eq_zero_iff.1 h
    exact .inr (by rw [mem_singleton_iff.1 this, sign_zero])
  · have := key (Ici 0) (convex_Ici 0) fun z hz => by
      rcases hS z hz i with h | h <;> simp only [signsAt, e] at h
      · exact (sign_eq_one_iff.1 h).le
      · exact (sign_eq_zero_iff.1 h).ge
    rcases (mem_Ici.1 this).lt_or_eq with h | h
    · exact .inl (sign_pos h)
    · exact .inr (by rw [← h, sign_zero])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {φ : ι → E →ᵃ[ℝ] ℝ} {X : Set E}

/-- **The exit from a cell.**  Beyond a second point of a cell of a bounded closed union the line
from the first leaves the cell at a point of a proper face. -/
theorem exists_exit (hX : IsSignClosed φ X) (hb : Bornology.IsBounded X) {p x : E} (hp : p ∈ X)
    (hx : signsAt φ x = signsAt φ p) (hne : x ≠ p) :
    ∃ t : ℝ, 1 < t ∧ IsSignFace (signsAt φ p) (signsAt φ (AffineMap.lineMap p x t)) ∧
      signsAt φ (AffineMap.lineMap p x t) ≠ signsAt φ p := by
  classical
  -- the times at which a function that is not zero vanishes
  set J := Finset.univ.filter fun i => φ i p ≠ 0 ∧ φ i p / (φ i p - φ i x) > 1 with hJ
  have hval := fun i => apply_lineMap_eq (φ := φ) i p x
  have hsign : ∀ i, (φ i p < 0 → φ i x < 0) ∧ (φ i p = 0 → φ i x = 0) ∧ (0 < φ i p → 0 < φ i x) :=
    fun i => by
      have h := congrFun hx i
      simp only [signsAt] at h
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [sign_neg e] at h; exact sign_eq_neg_one_iff.1 h
      · rw [e, sign_zero] at h; exact sign_eq_zero_iff.1 h
      · rw [sign_pos e] at h; exact sign_eq_one_iff.1 h
  -- before them nothing changes
  have hkeep : ∀ i ∉ J, ∀ t : ℝ, 1 ≤ t →
      SignType.sign (φ i (AffineMap.lineMap p x t)) = SignType.sign (φ i p) := by
    intro i hi t ht
    rw [hval]
    obtain ⟨h₁, h₂, h₃⟩ := hsign i
    rcases lt_trichotomy (φ i p) 0 with e | e | e
    · rw [sign_neg e, sign_neg]
      by_contra hneg
      refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, e.ne, ?_⟩)
      have hd : φ i p - φ i x < 0 := by nlinarith [h₁ e]
      rw [gt_iff_lt, lt_div_iff_of_neg hd]
      linarith [h₁ e]
    · simp [e, h₂ e]
    · rw [sign_pos e, sign_pos]
      by_contra hneg
      refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, e.ne', ?_⟩)
      have hd : 0 < φ i p - φ i x := by nlinarith [h₃ e]
      rw [gt_iff_lt, lt_div_iff₀ hd]
      linarith [h₃ e]
  rcases J.eq_empty_or_nonempty with hJ0 | hJ0
  · exfalso
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have hd : 0 < ‖x - p‖ := by simpa [sub_eq_zero] using hne
    set t := 1 + (C + ‖p‖ + 1) / ‖x - p‖
    have hC0 : 0 ≤ C := (norm_nonneg p).trans (hC p hp)
    have ht : (1 : ℝ) ≤ t := le_add_of_nonneg_right (by positivity)
    have hmem : AffineMap.lineMap p x t ∈ X := hX p hp _ fun i =>
      .inl (hkeep i (by simp [hJ0]) t ht)
    have h := hC _ hmem
    rw [AffineMap.lineMap_apply_module'] at h
    have h' : t * ‖x - p‖ ≤ C + ‖p‖ := by
      rw [← abs_of_nonneg (zero_le_one.trans ht), ← Real.norm_eq_abs, ← norm_smul]
      calc ‖t • (x - p)‖ = ‖(t • (x - p) + p) - p‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖t • (x - p) + p‖ + ‖p‖ := norm_sub_le _ _
        _ ≤ C + ‖p‖ := by linarith
    have : (C + ‖p‖ + 1) / ‖x - p‖ * ‖x - p‖ = C + ‖p‖ + 1 := div_mul_cancel₀ _ hd.ne'
    nlinarith
  · obtain ⟨i₀, hi₀, hmin⟩ := J.exists_min_image (fun i => φ i p / (φ i p - φ i x)) hJ0
    obtain ⟨-, hp₀, ht⟩ := Finset.mem_filter.1 hi₀
    set t := φ i₀ p / (φ i₀ p - φ i₀ x)
    have hzero : φ i₀ (AffineMap.lineMap p x t) = 0 := by
      have hd : φ i₀ p - φ i₀ x ≠ 0 := fun e => by simp [t, e] at ht; linarith
      rw [hval]
      have : t * (φ i₀ p - φ i₀ x) = φ i₀ p := div_mul_cancel₀ _ hd
      linarith
    refine ⟨t, ht, fun i => ?_, fun e => ?_⟩
    · by_cases hi : i ∈ J
      · obtain ⟨-, hpi, hti⟩ := Finset.mem_filter.1 hi
        have hle := hmin i hi
        simp only [signsAt, hval]
        obtain ⟨h₁, -, h₃⟩ := hsign i
        rcases lt_or_gt_of_ne hpi with e | e
        · have hd : φ i p - φ i x < 0 := by
            by_contra hd
            linarith [div_nonpos_of_nonpos_of_nonneg e.le (not_lt.1 hd)]
          rw [le_div_iff_of_neg hd] at hle
          rcases (show φ i p + t * (φ i x - φ i p) ≤ 0 by linarith).lt_or_eq with l | l
          · exact .inl (by rw [sign_neg l, sign_neg e])
          · exact .inr (by rw [l, sign_zero])
        · have hd : 0 < φ i p - φ i x := by
            by_contra hd
            linarith [div_nonpos_of_nonneg_of_nonpos e.le (not_lt.1 hd)]
          rw [le_div_iff₀ hd] at hle
          rcases (show 0 ≤ φ i p + t * (φ i x - φ i p) by linarith).lt_or_eq with l | l
          · exact .inl (by rw [sign_pos l, sign_pos e])
          · exact .inr (by rw [← l, sign_zero])
      · exact .inl (hkeep i hi t ht.le)
    · have := congrFun e i₀
      simp only [signsAt, hzero, sign_zero] at this
      exact hp₀ (sign_eq_zero_iff.1 this.symm)

/-- Cells of `X`. -/
abbrev IsCellOf (φ : ι → E →ᵃ[ℝ] ℝ) (X : Set E) (σ : ι → SignType) : Prop :=
  ∃ x ∈ X, signsAt φ x = σ

open scoped Classical in
/-- The chosen points of the chains of cells. -/
def chainSimplices (φ : ι → E →ᵃ[ℝ] ℝ) (X : Set E) (p : (ι → SignType) → E) : Finset (Finset E) :=
  ((Finset.univ.filter (IsCellOf φ X)).powerset.filter fun c =>
    c.Nonempty ∧ ∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ).image fun c => c.image p

omit [Fintype ι] in
/-- A chain of cells has a greatest one. -/
theorem exists_top {c : Finset (ι → SignType)} (hne : c.Nonempty)
    (h : ∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) :
    ∃ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun τ hτ => by simp_all [IsSignFace.refl]⟩
  | cons a s ha hs ih =>
    obtain ⟨σ, hσ, htop⟩ := ih fun σ hσ τ hτ => h σ (by simp [hσ]) τ (by simp [hτ])
    rcases h a (by simp) σ (by simp [hσ]) with e | e
    · refine ⟨a, by simp, fun τ hτ => ?_⟩
      rcases Finset.mem_cons.1 hτ with rfl | hτ
      exacts [IsSignFace.refl _, e.trans (htop τ hτ)]
    · refine ⟨σ, by simp [hσ], fun τ hτ => ?_⟩
      rcases Finset.mem_cons.1 hτ with rfl | hτ
      exacts [e, htop τ hτ]

omit [Fintype ι] in
/-- A point of the hull of a chain has the signs of the top or lies in the hull of the rest. -/
theorem mem_hull_erase [DecidableEq (ι → SignType)] {p : (ι → SignType) → E}
    {c : Finset (ι → SignType)} (hp : ∀ σ ∈ c, signsAt φ (p σ) = σ) {σ : ι → SignType}
    (hσ : σ ∈ c) (htop : ∀ τ ∈ c, IsSignFace σ τ) {x : E}
    (hx : x ∈ convexHull ℝ (p '' c)) :
    x = p σ ∨ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∃ y ∈ convexHull ℝ (p '' (c.erase σ : Finset _)),
      IsSignFace σ (signsAt φ y) ∧ x = AffineMap.lineMap (p σ) y u := by
  rw [← Finset.insert_erase hσ, Finset.coe_insert, image_insert_eq] at hx
  rcases (p '' ↑(c.erase σ)).eq_empty_or_nonempty with h0 | h0
  · rw [h0] at hx
    simp at hx
    exact .inl hx
  · rw [convexHull_insert h0, convexJoin_singleton_left] at hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hxy
    refine .inr ⟨u, hu0, hu1, y, hy, isSignFace_of_mem_convexHull ?_ hy, rfl⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [hp τ (Finset.mem_of_mem_erase hτ)]
    exact htop τ (Finset.mem_of_mem_erase hτ)

omit [Fintype ι] in
/-- The hulls of two chains meet in the hull of their common cells. -/
theorem hull_inter_subset [DecidableEq (ι → SignType)] {p : (ι → SignType) → E}
    (N : ℕ) : ∀ {a b : Finset (ι → SignType)}, a.card + b.card ≤ N →
    (∀ σ ∈ a ∪ b, signsAt φ (p σ) = σ) → (∀ σ ∈ a, ∀ τ ∈ a, IsSignFace σ τ ∨ IsSignFace τ σ) →
    (∀ σ ∈ b, ∀ τ ∈ b, IsSignFace σ τ ∨ IsSignFace τ σ) →
    ∀ x ∈ convexHull ℝ (p '' a), x ∈ convexHull ℝ (p '' b) →
      x ∈ convexHull ℝ (p '' (a ∩ b : Finset _)) := by
  induction N with
  | zero =>
    intro a b h _ _ _ x hx _
    simp [show a = ∅ from Finset.card_eq_zero.1 (by omega)] at hx
  | succ N ih =>
    intro a b hN hp hca hcb x hxa hxb
    have hane : a.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hxa
    have hbne : b.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hxb
    obtain ⟨σ, hσ, hσt⟩ := exists_top hane hca
    obtain ⟨τ, hτ, hτt⟩ := exists_top hbne hcb
    have hpa : ∀ ρ ∈ a, signsAt φ (p ρ) = ρ := fun ρ h => hp ρ (Finset.mem_union_left _ h)
    have hpb : ∀ ρ ∈ b, signsAt φ (p ρ) = ρ := fun ρ h => hp ρ (Finset.mem_union_right _ h)
    -- either a top is not needed, or it has the signs of the point
    have down : ∀ {c d : Finset (ι → SignType)} {ρ}, c.card + d.card ≤ N + 1 →
        (∀ s ∈ c ∪ d, signsAt φ (p s) = s) →
        (∀ s ∈ c, ∀ t ∈ c, IsSignFace s t ∨ IsSignFace t s) →
        (∀ s ∈ d, ∀ t ∈ d, IsSignFace s t ∨ IsSignFace t s) → ρ ∈ c →
        x ∈ convexHull ℝ (p '' (c.erase ρ : Finset _)) → x ∈ convexHull ℝ (p '' d) →
        x ∈ convexHull ℝ (p '' (c ∩ d : Finset _)) := by
      intro c d ρ hcard hp hc hd hρ h₁ h₂
      have := ih (a := c.erase ρ) (b := d) (by
          have := Finset.card_erase_lt_of_mem hρ; omega)
        (fun s hs => hp s (Finset.union_subset_union_left (Finset.erase_subset _ _) hs))
        (fun s hs t ht => hc s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht))
        hd x h₁ h₂
      exact convexHull_mono (image_mono (Finset.coe_subset.2
        (Finset.inter_subset_inter_right (Finset.erase_subset _ _)))) this
    have swap : x ∈ convexHull ℝ (p '' (b ∩ a : Finset _)) →
        x ∈ convexHull ℝ (p '' (a ∩ b : Finset _)) := by rw [Finset.inter_comm]; exact id
    have hp' : ∀ s ∈ b ∪ a, signsAt φ (p s) = s := by rwa [Finset.union_comm]
    have top : ∀ {c : Finset (ι → SignType)} {ρ}, (∀ s ∈ c, signsAt φ (p s) = s) → ρ ∈ c →
        (∀ s ∈ c, IsSignFace ρ s) → x ∈ convexHull ℝ (p '' c) →
        x ∈ convexHull ℝ (p '' (c.erase ρ : Finset _)) ∨ signsAt φ x = ρ := by
      intro c ρ hp hρ ht hx
      rcases mem_hull_erase hp hρ ht hx with rfl | ⟨u, hu0, hu1, y, hy, hf, rfl⟩
      · exact .inr (hp ρ hρ)
      rcases hu1.lt_or_eq with hu | rfl
      · exact .inr ((signsAt_lineMap (by rwa [hp ρ hρ]) hu0 hu).trans (hp ρ hρ))
      · exact .inl (by rwa [AffineMap.lineMap_apply_one])
    rcases top hpa hσ hσt hxa with hxa' | ex
    · exact down hN hp hca hcb hσ hxa' hxb
    rcases top hpb hτ hτt hxb with hxb' | ex'
    · exact swap (down (by omega) hp' hcb hca hτ hxb' hxa)
    obtain rfl : σ = τ := ex.symm.trans ex'
    have hmem : σ ∈ a ∩ b := Finset.mem_inter.2 ⟨hσ, hτ⟩
    rcases mem_hull_erase hpa hσ hσt hxa with rfl | ⟨u, hu0, hu1, y, hy, hyf, hxy⟩
    · exact subset_convexHull ℝ _ ⟨σ, hmem, rfl⟩
    rcases mem_hull_erase hpb hτ hτt hxb with rfl | ⟨w, hw0, -, z, hz, hzf, hxz⟩
    · exact subset_convexHull ℝ _ ⟨σ, hmem, rfl⟩
    by_cases hx0 : x = p σ
    · exact hx0 ▸ subset_convexHull ℝ _ ⟨σ, hmem, rfl⟩
    -- the two exits agree
    have hlow : ∀ {c : Finset (ι → SignType)} {r : E}, (∀ s ∈ c, signsAt φ (p s) = s) →
        (∀ s ∈ c, ∀ t ∈ c, IsSignFace s t ∨ IsSignFace t s) → (∀ s ∈ c, IsSignFace σ s) →
        r ∈ convexHull ℝ (p '' (c.erase σ : Finset _)) → signsAt φ r ≠ σ := by
      intro c r hp hc ht hr e
      have hne : (c.erase σ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0; simp [h0] at hr
      obtain ⟨ρ, hρ, hρt⟩ := exists_top hne fun s hs t ht' =>
        hc s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht')
      have := isSignFace_of_mem_convexHull (φ := φ) (σ := ρ) (by
        rintro _ ⟨s, hs, rfl⟩
        rw [hp s (Finset.mem_of_mem_erase hs)]
        exact hρt s hs) hr
      rw [e] at this
      exact (Finset.mem_erase.1 hρ).1 (this.antisymm (ht ρ (Finset.mem_of_mem_erase hρ)))
    have hu : 0 < u := hu0.lt_of_ne fun e => hx0 (by rw [hxy, ← e, AffineMap.lineMap_apply_zero])
    have hw : 0 < w := hw0.lt_of_ne fun e => hx0 (by rw [hxz, ← e, AffineMap.lineMap_apply_zero])
    have agree : ∀ {r s : E} {c d : ℝ}, 0 < c → c < d → IsSignFace σ (signsAt φ r) →
        AffineMap.lineMap (p σ) r c = AffineMap.lineMap (p σ) s d → signsAt φ s = σ := by
      intro r s c d hc hcd hr e
      have hd : (0 : ℝ) < d := hc.trans hcd
      have : s = AffineMap.lineMap (p σ) r (c / d) := by
        simp only [AffineMap.lineMap_apply_module'] at e ⊢
        have e' : c • (r - p σ) = d • (s - p σ) := add_right_cancel e
        rw [div_eq_inv_mul, mul_smul, e', inv_smul_smul₀ hd.ne', sub_add_cancel]
      rw [this, signsAt_lineMap (by rwa [hpa σ hσ]) (by positivity) ((div_lt_one hd).2 hcd),
        hpa σ hσ]
    obtain rfl : u = w := by
      rcases lt_trichotomy u w with h | h | h
      · exact absurd (agree hu h hyf (hxy.symm.trans hxz)) (hlow hpb hcb hτt hz)
      · exact h
      · exact absurd (agree hw h hzf (hxz.symm.trans hxy)) (hlow hpa hca hσt hy)
    obtain rfl : y = z := by
      have := hxy.symm.trans hxz
      simp only [AffineMap.lineMap_apply_module'] at this
      exact sub_left_injective (smul_right_injective E hu.ne' (add_right_cancel this))
    have := ih (a := a.erase σ) (b := b.erase σ) (by
        have := Finset.card_erase_lt_of_mem hσ
        have := Finset.card_erase_le (s := b) (a := σ)
        omega)
      (fun s hs => hp s (Finset.union_subset_union (Finset.erase_subset _ _)
        (Finset.erase_subset _ _) hs))
      (fun s hs t ht => hca s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht))
      (fun s hs t ht => hcb s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht)) y hy hz
    refine (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ (p '' (a ∩ b : Finset _)) ⟨σ, hmem, rfl⟩)
      (convexHull_mono (image_mono (Finset.coe_subset.2 (Finset.inter_subset_inter
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)))) this) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨u, ⟨hu.le, hu1⟩, hxy.symm⟩

omit [Fintype ι] in
/-- The chosen points of a chain are affinely independent. -/
theorem affineIndependent_chain {p : (ι → SignType) → E} {c : Finset (ι → SignType)}
    (hp : ∀ σ ∈ c, signsAt φ (p σ) = σ)
    (hc : ∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) :
    AffineIndependent ℝ fun σ : c => p σ := by
  classical
  induction c using Finset.strongInduction with
  | _ c ih =>
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨σ, hσ, hσt⟩ := exists_top hne hc
  have hrest := ih (c.erase σ) (Finset.erase_ssubset hσ)
    (fun s hs => hp s (Finset.mem_of_mem_erase hs))
    fun s hs t ht => hc s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht)
  refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨σ, hσ⟩) ?_ fun hin => ?_
  · let e : {y : c // y ≠ ⟨σ, hσ⟩} ↪ (c.erase σ : Finset _) :=
      ⟨fun y => ⟨y.1.1, Finset.mem_erase.2 ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩,
        fun y y' h => Subtype.ext (Subtype.ext
        (congrArg (fun z : (c.erase σ : Finset _) => z.1) h))⟩
    exact hrest.comp_embedding e
  · rcases (c.erase σ).eq_empty_or_nonempty with h0 | hne'
    · rw [show (fun s : c => p s) '' {x | x ≠ ⟨σ, hσ⟩} = ∅ by
        refine eq_empty_iff_forall_notMem.2 ?_
        rintro _ ⟨s, hs, rfl⟩
        have : s.1 ∈ c.erase σ := Finset.mem_erase.2 ⟨fun h => hs (Subtype.ext h), s.2⟩
        simp [h0] at this] at hin
      rw [AffineSubspace.span_empty] at hin
      exact AffineSubspace.notMem_bot _ _ _ hin
    obtain ⟨τ, hτ, hτt⟩ := exists_top hne' fun s hs t ht =>
      hc s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht)
    obtain ⟨i, hi0, hi⟩ :=
      (hσt τ (Finset.mem_of_mem_erase hτ)).exists_zero (Finset.mem_erase.1 hτ).1
    have : φ i (p σ) = 0 := affineSpan_induction (p := fun z => φ i z = 0) hin
      (by
        rintro _ ⟨s, hs, rfl⟩
        have hs' : s.1 ∈ c.erase σ := Finset.mem_erase.2 ⟨fun h => hs (Subtype.ext h), s.2⟩
        have := hτt s.1 hs' i
        rw [hi0, or_self, ← hp s.1 s.2] at this
        exact sign_eq_zero_iff.1 this)
      (fun r u v w hu hv hw => by
        simp only [vsub_eq_sub, vadd_eq_add] at *
        rw [← vadd_eq_add (r • (u - v)) w, AffineMap.map_vadd, map_smul, ← vsub_eq_sub u v,
          AffineMap.linearMap_vsub, hu, hv, hw]
        simp)
    refine hi ?_
    rw [← hp σ hσ]
    simp [signsAt, this]

/-- **The number of cells.**  In dimension `d` at most `(2 N + 1) ^ d` vectors are the signs of `N`
affine functions at a point. -/
theorem card_signsAt_le {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (N : ℕ)
    (ψ : Fin N → F →ᵃ[ℝ] ℝ) (T : Finset (Fin N → SignType))
    (hT : ∀ σ ∈ T, ∃ x, signsAt ψ x = σ) : T.card ≤ (2 * N + 1) ^ Module.finrank ℝ F := by
  classical
  induction N generalizing F with
  | zero =>
    refine (Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b).trans ?_
    simp
  | succ N ih =>
    let tail : (Fin (N + 1) → SignType) → Fin N → SignType := fun σ i => σ i.succ
    have hpair : ∀ {σ σ'}, tail σ = tail σ' → σ 0 = σ' 0 → σ = σ' := fun {σ σ'} h h0 =>
      funext fun i => Fin.cases h0 (fun j => congrFun h j) i
    set T' := T.image tail
    have hT' : T'.card ≤ (2 * N + 1) ^ Module.finrank ℝ F := by
      refine ih (fun i => ψ i.succ) T' fun τ hτ => ?_
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨x, rfl⟩ := hT σ hσ
      exact ⟨x, rfl⟩
    have hle : (2 * N + 1) ^ Module.finrank ℝ F ≤ (2 * (N + 1) + 1) ^ Module.finrank ℝ F :=
      Nat.pow_le_pow_left (by omega) _
    by_cases hl : (ψ 0).linear = 0
    · -- a constant function splits nothing
      refine le_trans ?_ (hT'.trans hle)
      refine Finset.card_le_card_of_injOn tail (fun σ hσ => Finset.mem_image_of_mem _ hσ) ?_
      intro σ hσ σ' hσ' e
      obtain ⟨x, rfl⟩ := hT σ hσ
      obtain ⟨y, rfl⟩ := hT σ' hσ'
      refine hpair e ?_
      have : ψ 0 x = ψ 0 y := by
        rw [(ψ 0).decomp, Pi.add_apply, Pi.add_apply, hl]
        simp
      simp [signsAt, this]
    · obtain ⟨v, hv⟩ : ∃ v, (ψ 0).linear v ≠ 0 := by
        by_contra h
        push Not at h
        exact hl (LinearMap.ext fun v => by simpa using h v)
      set x₀ : F := (-(ψ 0 0) / (ψ 0).linear v) • v
      have hzero : ∀ x, ψ 0 x = 0 → x - x₀ ∈ LinearMap.ker (ψ 0).linear := fun x hx => by
        have h := congrFun (ψ 0).decomp x
        simp only [Pi.add_apply] at h
        simp only [LinearMap.mem_ker, x₀, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
        linarith
      set H := T'.filter fun τ => ∃ x, ψ 0 x = 0 ∧ signsAt (fun i => ψ i.succ) x = τ
      have hker : Module.finrank ℝ (LinearMap.ker (ψ 0).linear) + 1 = Module.finrank ℝ F := by
        have hr := (ψ 0).linear.finrank_range_add_finrank_ker
        have hone : Module.finrank ℝ (LinearMap.range (ψ 0).linear) = 1 := by
          rw [LinearMap.range_eq_top.2 (LinearMap.surjective hl), finrank_top, Module.finrank_self]
        omega
      have hH : H.card ≤ (2 * N + 1) ^ Module.finrank ℝ (LinearMap.ker (ψ 0).linear) := by
        refine ih (fun i => (ψ i.succ).comp (AffineMap.const ℝ _ x₀ +
          (LinearMap.ker (ψ 0).linear).subtype.toAffineMap)) H fun τ hτ => ?_
        obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.1 hτ).2
        refine ⟨⟨x - x₀, hzero x hx⟩, ?_⟩
        funext i
        simp [signsAt]
      have hsplit : ∀ σ ∈ T, ∀ σ' ∈ T, tail σ = tail σ' → σ 0 ≠ σ' 0 → tail σ ∈ H := by
        intro σ hσ σ' hσ' e hne
        obtain ⟨x, rfl⟩ := hT σ hσ
        obtain ⟨y, rfl⟩ := hT σ' hσ'
        refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hσ, ?_⟩
        by_cases hx : ψ 0 x = 0
        · exact ⟨x, hx, rfl⟩
        by_cases hy : ψ 0 y = 0
        · exact ⟨y, hy, e.symm⟩
        -- between opposite signs the function vanishes
        have hxy : ψ 0 x * ψ 0 y < 0 := by
          simp only [signsAt] at hne
          rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
          · exact absurd (by rw [sign_neg a, sign_neg b]) hne
          · exact mul_neg_of_neg_of_pos a b
          · exact mul_neg_of_pos_of_neg a b
          · exact absurd (by rw [sign_pos a, sign_pos b]) hne
        set u := ψ 0 x / (ψ 0 x - ψ 0 y) with hu
        have hd : ψ 0 x - ψ 0 y ≠ 0 := fun h => by
          rw [sub_eq_zero] at h
          rw [h] at hxy
          nlinarith [mul_self_nonneg (ψ 0 y)]
        have hu0 : u * (ψ 0 x - ψ 0 y) = ψ 0 x := div_mul_cancel₀ _ hd
        have hu01 : 0 ≤ u ∧ u < 1 := by
          rcases lt_or_gt_of_ne hd with hlt | hgt
          · refine ⟨div_nonneg_of_nonpos ?_ hlt.le, (div_lt_one_of_neg hlt).2 ?_⟩ <;>
              nlinarith
          · refine ⟨div_nonneg ?_ hgt.le, (div_lt_one hgt).2 ?_⟩ <;> nlinarith
        refine ⟨AffineMap.lineMap x y u, ?_, signsAt_lineMap ?_ hu01.1 hu01.2⟩
        · rw [apply_lineMap_eq]
          linarith
        · intro i
          exact .inl (congrFun e i).symm
      let f : (Fin (N + 1) → SignType) → (Fin N → SignType) ⊕ ((Fin N → SignType) × Bool) :=
        fun σ => if σ 0 = 0 ∨ tail σ ∉ H then .inl (tail σ) else .inr (tail σ, decide (σ 0 = 1))
      have hcard : T.card ≤ (T'.disjSum (H ×ˢ (Finset.univ : Finset Bool))).card := by
        refine Finset.card_le_card_of_injOn f (fun σ hσ => ?_) fun σ hσ σ' hσ' e => ?_
        · simp only [f, Finset.mem_coe]
          split_ifs with h
          · exact Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem _ hσ)
          · push Not at h
            exact Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨h.2, Finset.mem_univ _⟩)
        · simp only [f] at e
          split_ifs at e with h h' h'
          · simp only [Sum.inl.injEq] at e
            refine hpair e (by_contra fun hne => ?_)
            have hm := hsplit σ hσ σ' hσ' e hne
            exact hne ((h.resolve_right (· hm)).trans (h'.resolve_right (· (e ▸ hm))).symm)
          · simp only [Sum.inr.injEq, Prod.mk.injEq, decide_eq_decide] at e
            refine hpair e.1 ?_
            push Not at h h'
            rcases SignType.trichotomy (σ 0) with a | a | a <;>
              rcases SignType.trichotomy (σ' 0) with b | b | b <;>
                simp_all
      rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
      refine hcard.trans ?_
      have h₁ := Nat.mul_le_mul_right 2 hH
      rw [← hker] at hT' ⊢
      calc T'.card + H.card * 2
          ≤ (2 * N + 1) ^ (Module.finrank ℝ (LinearMap.ker (ψ 0).linear) + 1) +
            (2 * N + 1) ^ Module.finrank ℝ (LinearMap.ker (ψ 0).linear) * 2 := Nat.add_le_add hT' h₁
        _ = (2 * N + 1) ^ Module.finrank ℝ (LinearMap.ker (ψ 0).linear) * (2 * (N + 1) + 1) := by
            ring
        _ ≤ (2 * (N + 1) + 1) ^ (Module.finrank ℝ (LinearMap.ker (ψ 0).linear) + 1) := by
            rw [pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-- A finite set has at most `(M + 1) ^ D` subsets with at most `D` elements. -/
theorem card_small_subsets_le {α : Type*} [DecidableEq α] {S : Finset α} {C : Finset (Finset α)}
    {D : ℕ} (hC : ∀ c ∈ C, c ⊆ S ∧ c.card ≤ D) : C.card ≤ (S.card + 1) ^ D := by
  classical
  refine (Finset.card_le_card_of_surjOn (s := Fintype.piFinset fun _ : Fin D => S.insertNone)
    (fun g => S.filter fun a => ∃ i, g i = some a) fun c hc => ?_).trans_eq ?_
  · obtain ⟨hsub, hcard⟩ := hC c hc
    refine ⟨fun i => if h : (i : ℕ) < c.card then some ((c.equivFin.symm ⟨i, h⟩ : c) : α) else none,
      Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
    · split_ifs with h
      · exact Finset.some_mem_insertNone.2 (hsub (c.equivFin.symm ⟨i, h⟩).2)
      · exact Finset.none_mem_insertNone
    · ext a
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨_, i, hi⟩ => ?_, fun ha => ⟨hsub ha, ⟨Fin.castLE hcard (c.equivFin ⟨a, ha⟩),
        by simp⟩⟩⟩
      split_ifs at hi with h
      · exact Option.some_injective _ hi ▸ (c.equivFin.symm ⟨i, h⟩).2
  · simp [Fintype.card_piFinset]

end LowDimensionalTopology.Tower
