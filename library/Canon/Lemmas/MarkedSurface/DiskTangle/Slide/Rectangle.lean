/-
A chart rectangle at a point where a closed set crosses an arc of a Jordan curve.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.Jordan.Annulus

/-!
# The rectangle at a crossing point

Let `α ∪ Γ` be a Jordan curve in the plane, the union of two arcs, and let the set `K` cross the
arc `α` at an inner point `x` (`MarkedSurface.CrossesAt`: in a chart `α` is the imaginary axis
and `K` is the real axis).  In that chart a closed half disc on the inner side of `α` is cut off
by the half circle; its image is a closed Jordan domain that meets `K` in a single arc from `x`
to the half circle.

## Main statements

* `Jordan.IsArc.exists_split_of_subset`: an arc inside an arc cuts it into three consecutive arcs.
* `MarkedSurface.exists_rectangle_of_injOn_ball`: the image of a half disc under an open
  embedding of a disc that straightens `α` and `K`.
* `MarkedSurface.exists_rectangle_of_crossesAt`: the rectangle at a crossing point.
-/

open Set Topology Metric

/-- An arc `A` inside an arc `α` from `a` to `b` that contains neither `a` nor `b` cuts `α` into
three consecutive arcs: its end points can be named `p` and `q` so that `α` runs from `a` to
`p`, then along `A` to `q`, then to `b`. -/
theorem Jordan.IsArc.exists_split_of_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {α A : Set X} {a b P Q : X} (hα : Jordan.IsArc α a b) (hA : Jordan.IsArc A P Q)
    (hAα : A ⊆ α) (ha : a ∉ A) (hb : b ∉ A) :
    ∃ (A₀ A₁ : Set X) (p q : X), (p = P ∧ q = Q ∨ p = Q ∧ q = P) ∧ Jordan.IsArc A₀ a p ∧
      Jordan.IsArc A₁ q b ∧ A₀ ∪ A ∪ A₁ = α ∧ A₀ ∩ A = {p} ∧ A ∩ A₁ = {q} ∧ Disjoint A₀ A₁ := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hα
  obtain ⟨δ, hδ, hδinj, rfl, rfl, rfl⟩ := hA
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- the parameter of `α` along `A`
  set θ : ℝ → ℝ := fun u => Function.invFunOn γ (Icc 0 1) (δ u) with hθ
  have hθmem : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Function.invFunOn_mem (hAα (mem_image_of_mem δ hu))
  have hθeq : ∀ u ∈ Icc (0 : ℝ) 1, γ (θ u) = δ u := fun u hu =>
    Function.invFunOn_eq (hAα (mem_image_of_mem δ hu))
  have hθc : ContinuousOn θ (Icc 0 1) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hγ hinj).comp hδ fun u hu =>
      hAα (mem_image_of_mem δ hu)
  have hθinj : InjOn θ (Icc 0 1) := fun u hu u' hu' h =>
    hδinj hu hu' (by rw [← hθeq u hu, ← hθeq u' hu', h])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 h01
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 h01
  -- its image is the interval between its end values
  have himg : θ '' Icc 0 1 = uIcc (θ 0) (θ 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      rcases hθc.strictMonoOn_of_injOn_Icc' h01 hθinj with h | h
      · exact Icc_subset_uIcc ⟨h.monotoneOn h0 hu hu.1, h.monotoneOn hu h1 hu.2⟩
      · exact Icc_subset_uIcc' ⟨h.antitoneOn hu h1 hu.2, h.antitoneOn h0 hu hu.1⟩
    · have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := θ)
        (by rwa [uIcc_of_le h01])
      rwa [uIcc_of_le h01] at this
  have hne : θ 0 ≠ θ 1 := fun h => zero_ne_one (hθinj h0 h1 h)
  set t₁ := min (θ 0) (θ 1) with ht₁
  set t₂ := max (θ 0) (θ 1) with ht₂
  have ht : t₁ < t₂ := min_lt_max.2 hne
  have hA : δ '' Icc 0 1 = γ '' Icc t₁ t₂ := by
    have : γ '' Icc t₁ t₂ = γ '' (θ '' Icc 0 1) := by rw [himg]; rfl
    rw [this, image_image]
    exact image_congr fun u hu => (hθeq u hu).symm
  have ht₁mem : t₁ ∈ Icc (0 : ℝ) 1 := by
    rcases min_choice (θ 0) (θ 1) with h | h <;> rw [ht₁, h]
    exacts [hθmem 0 h0, hθmem 1 h1]
  have ht₂mem : t₂ ∈ Icc (0 : ℝ) 1 := by
    rcases max_choice (θ 0) (θ 1) with h | h <;> rw [ht₂, h]
    exacts [hθmem 0 h0, hθmem 1 h1]
  have ht₁0 : 0 < t₁ := lt_of_le_of_ne ht₁mem.1 fun h =>
    ha (hA ▸ ⟨t₁, left_mem_Icc.2 ht.le, by rw [← h]⟩)
  have ht₂1 : t₂ < 1 := lt_of_le_of_ne ht₂mem.2 fun h =>
    hb (hA ▸ ⟨t₂, right_mem_Icc.2 ht.le, by rw [h]⟩)
  have hs₀ : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht₁mem.2
  have hs : Icc t₁ t₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₁mem.1 ht₂mem.2
  have hs₁ : Icc t₂ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₂mem.1 le_rfl
  refine ⟨γ '' Icc 0 t₁, γ '' Icc t₂ 1, γ t₁, γ t₂, ?_, Jordan.IsArc.of_Icc ht₁0 (hγ.mono hs₀)
    (hinj.mono hs₀), Jordan.IsArc.of_Icc ht₂1 (hγ.mono hs₁) (hinj.mono hs₁), ?_, ?_, ?_, ?_⟩
  · rcases le_total (θ 0) (θ 1) with h | h
    · left
      rw [ht₁, ht₂, min_eq_left h, max_eq_right h]
      exact ⟨hθeq 0 h0, hθeq 1 h1⟩
    · right
      rw [ht₁, ht₂, min_eq_right h, max_eq_left h]
      exact ⟨hθeq 1 h1, hθeq 0 h0⟩
  · rw [hA, ← image_union, ← image_union, Icc_union_Icc_eq_Icc ht₁mem.1 ht.le,
      Icc_union_Icc_eq_Icc ht₂mem.1 ht₂mem.2]
  · rw [hA, ← hinj.image_inter hs₀ hs, Icc_inter_Icc_eq_singleton ht₁mem.1 ht.le,
      image_singleton]
  · rw [hA, ← hinj.image_inter hs hs₁, Icc_inter_Icc_eq_singleton ht.le ht₂mem.2,
      image_singleton]
  · rw [disjoint_iff_inter_eq_empty, ← hinj.image_inter hs₀ hs₁, Icc_inter_Icc,
      Icc_eq_empty (by simp [ht, ht₁0.le, ht₂1.le]), image_empty]

namespace MarkedSurface

/-! ### The half disc -/

/-- The boundary of the right half of the closed disc of radius `s` is the union of two arcs
from `-s i` to `s i` with no other common point: the diameter on the imaginary axis, which
contains `0`, and the half circle, which contains `s` and lies in the open right half plane
apart from its end points. -/
private theorem exists_arcs_halfDisc {s : ℝ} (hs : 0 < s) :
    ∃ A N : Set ℂ, Jordan.IsArc A (-(s * Complex.I)) (s * Complex.I) ∧
      Jordan.IsArc N (-(s * Complex.I)) (s * Complex.I) ∧
      A ∩ N = {-(s * Complex.I), s * Complex.I} ∧ (∀ z ∈ A, z.re = 0) ∧
      (∀ z ∈ N, 0 < z.re ∨ z = -(s * Complex.I) ∨ z = s * Complex.I) ∧
      ({z : ℂ | 0 ≤ z.re} ∩ closedBall 0 s) \ ({z : ℂ | 0 < z.re} ∩ ball 0 s) = A ∪ N ∧
      (0 : ℂ) ∈ A ∧ (s : ℂ) ∈ N := by
  have hss : -s < s := by linarith
  set f : ℝ → ℂ := fun t => (t : ℂ) * Complex.I with hf
  set n : ℝ → ℂ := fun t => (Real.sqrt (s ^ 2 - t ^ 2) : ℂ) + t * Complex.I with hn
  have hfim : ∀ t, (f t).im = t := fun t => by simp [hf]
  have hfre : ∀ t, (f t).re = 0 := fun t => by simp [hf]
  have hnim : ∀ t, (n t).im = t := fun t => by simp [hn]
  have hnre : ∀ t, (n t).re = Real.sqrt (s ^ 2 - t ^ 2) := fun t => by simp [hn]
  have hA : Jordan.IsArc (f '' Icc (-s) s) (f (-s)) (f s) :=
    Jordan.IsArc.of_Icc hss (by fun_prop) fun t _ t' _ h => by
      simpa [hfim] using congrArg Complex.im h
  have hN : Jordan.IsArc (n '' Icc (-s) s) (n (-s)) (n s) :=
    Jordan.IsArc.of_Icc hss (by fun_prop) fun t _ t' _ h => by
      simpa [hnim] using congrArg Complex.im h
  have hfs : f s = s * Complex.I := rfl
  have hfs' : f (-s) = -(s * Complex.I) := by simp [hf]
  have hns : n s = s * Complex.I := by simp [hn]
  have hns' : n (-s) = -(s * Complex.I) := by simp [hn]
  have hsq : ∀ t ∈ Icc (-s) s, 0 ≤ s ^ 2 - t ^ 2 := fun t ht => by nlinarith [ht.1, ht.2]
  have hnnorm : ∀ t ∈ Icc (-s) s, ‖n t‖ = s := fun t ht => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hnre, hnim, Real.sq_sqrt (hsq t ht), sub_add_cancel,
      Real.sqrt_sq hs.le]
  have hfnorm : ∀ t ∈ Icc (-s) s, ‖f t‖ ≤ s := fun t ht => by
    simp only [hf, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact abs_le.2 ht
  have hNpos : ∀ z ∈ n '' Icc (-s) s, 0 < z.re ∨ z = -(s * Complex.I) ∨ z = s * Complex.I := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [← h, hns']))
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr (by rw [h', hns]))
    · left
      rw [hnre]
      exact Real.sqrt_pos.2 (by nlinarith)
  rw [← hfs', ← hfs] at *
  refine ⟨f '' Icc (-s) s, n '' Icc (-s) s, hA, ?_, ?_, ?_, hNpos, ?_, ?_, ?_⟩
  · rw [hfs', hfs, ← hns', ← hns]
    exact hN
  · ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzN⟩
      rcases hNpos _ hzN with h | h | h
      · rw [hfre] at h
        exact absurd h (lt_irrefl _)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem f (left_mem_Icc.2 hss.le),
          by rw [hfs', ← hns']; exact mem_image_of_mem n (left_mem_Icc.2 hss.le)⟩
      · exact ⟨mem_image_of_mem f (right_mem_Icc.2 hss.le),
          by rw [hfs, ← hns]; exact mem_image_of_mem n (right_mem_Icc.2 hss.le)⟩
  · rintro _ ⟨t, -, rfl⟩
    exact hfre t
  · ext z
    simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff,
      mem_ball_zero_iff, not_and, not_lt, mem_union]
    constructor
    · rintro ⟨⟨hre, hz⟩, hnot⟩
      have him : z.im ∈ Icc (-s) s := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
      rcases hre.eq_or_lt with h | h
      · left
        refine ⟨z.im, him, ?_⟩
        apply Complex.ext
        · rw [hfre, h]
        · rw [hfim]
      · right
        have hz' : ‖z‖ = s := le_antisymm hz (hnot h)
        refine ⟨z.im, him, ?_⟩
        have hsum : z.re ^ 2 + z.im ^ 2 = s ^ 2 := by
          rw [← hz', Complex.sq_norm, Complex.normSq_apply]
          ring
        apply Complex.ext
        · rw [hnre, ← hsum, add_sub_cancel_right, Real.sqrt_sq hre]
        · rw [hnim]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨⟨(hfre t).ge, hfnorm t ht⟩, fun h => absurd h (by rw [hfre]; exact lt_irrefl _)⟩
      · exact ⟨⟨by rw [hnre]; exact Real.sqrt_nonneg _, (hnnorm t ht).le⟩,
          fun _ => (hnnorm t ht).ge⟩
  · exact ⟨0, ⟨by linarith, hs.le⟩, by simp [hf]⟩
  · exact ⟨0, ⟨by linarith, hs.le⟩, by simp [hn, Real.sqrt_sq hs.le]⟩

/-- The closed right half disc of radius `s` meets the real axis in the segment from `0` to `s`,
an arc that lies in the open half disc apart from its end points. -/
private theorem exists_arc_halfDisc_real {s : ℝ} (hs : 0 < s) :
    ∃ τ : Set ℂ, Jordan.IsArc τ 0 s ∧ τ ⊆ ({z : ℂ | 0 < z.re} ∩ ball 0 s) ∪ {0, (s : ℂ)} ∧
      ({z : ℂ | 0 ≤ z.re} ∩ closedBall 0 s) ∩ {z : ℂ | z.im = 0} = τ := by
  have hτ : Jordan.IsArc ((fun t : ℝ => (t : ℂ)) '' Icc 0 s) ((0 : ℝ) : ℂ) (s : ℂ) :=
    Jordan.IsArc.of_Icc hs (by fun_prop) fun t _ t' _ h => Complex.ofReal_injective h
  refine ⟨_, by simpa using hτ, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [← h]; rfl))
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr (by rw [h']; exact mem_singleton _))
    · left
      refine ⟨by simpa using h, ?_⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
      exact h'
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨hre, hz⟩, him⟩
      exact ⟨z.re, ⟨hre, (Complex.re_le_norm z).trans hz⟩, Complex.ext rfl (by simp [him])⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨by simpa using ht.1, ?_⟩, by simp⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2

/-! ### The rectangle -/

/-- **The rectangle in a straightening chart.**  Let `g` be continuous, injective and open on the
disc of radius `ρ` about `0`, with image in `U`; let the points of the disc that `g` maps into
`α` be those of the imaginary axis and the points that `g` maps into `K` those of the real axis,
and let `g` map the open right half of the disc into `I`.  Then the image of a closed right half
disc is the closed Jordan domain of `A ∪ N`, where `A`, an arc of `α` through `g 0`, is the
image of the diameter and `N`, an arc in `I` apart from its end points, is the image of the half
circle; this domain lies in `U` and meets `K` in an arc `τ` from `g 0` to a point of `N` that
crosses it. -/
theorem exists_rectangle_of_injOn_ball {K α I U : Set ℂ} {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hgc : ContinuousOn g (ball 0 ρ)) (hgi : InjOn g (ball 0 ρ))
    (hgo : ∀ V ⊆ ball (0 : ℂ) ρ, IsOpen V → IsOpen (g '' V))
    (hgα : ∀ z ∈ ball (0 : ℂ) ρ, (g z ∈ α ↔ z.re = 0))
    (hgK : ∀ z ∈ ball (0 : ℂ) ρ, (g z ∈ K ↔ z.im = 0))
    (hgU : g '' ball 0 ρ ⊆ U) (hgI : ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.re → g z ∈ I) :
    ∃ (A N τ : Set ℂ) (p q w : ℂ), Jordan.IsArc A p q ∧ A ⊆ α ∧ g 0 ∈ A ∧ g 0 ≠ p ∧ g 0 ≠ q ∧
      Jordan.IsArc N p q ∧ N ⊆ I ∪ {p, q} ∧ Jordan.cell (A ∪ N) ⊆ U ∧ w ∈ N ∧
      Jordan.IsArc τ (g 0) w ∧ τ ⊆ Jordan.inside (A ∪ N) ∪ {g 0, w} ∧
      K ∩ Jordan.cell (A ∪ N) = τ := by
  have hs : 0 < ρ / 2 := by positivity
  obtain ⟨A', N', hA', hN', hAN', hA're, hN're, hfr, h0A, hsN⟩ := exists_arcs_halfDisc hs
  obtain ⟨τ', hτ', hτ'sub, hτ'eq⟩ := exists_arc_halfDisc_real hs
  set s := ρ / 2 with hsdef
  set D : Set ℂ := {z : ℂ | 0 ≤ z.re} ∩ closedBall 0 s with hD
  set D₀ : Set ℂ := {z : ℂ | 0 < z.re} ∩ ball 0 s with hD₀
  have hDρ : D ⊆ ball 0 ρ := fun z hz => closedBall_subset_ball (by linarith) hz.2
  have hD₀D : D₀ ⊆ D := fun z hz =>
    ⟨show (0 : ℝ) ≤ z.re from le_of_lt hz.1, ball_subset_closedBall hz.2⟩
  have hbd : A' ∪ N' ⊆ D := fun z hz => ((hfr ▸ hz : z ∈ D \ D₀)).1
  have hbd₀ : ∀ z ∈ A' ∪ N', z ∉ D₀ := fun z hz => ((hfr ▸ hz : z ∈ D \ D₀)).2
  have hA'D : A' ⊆ D := subset_union_left.trans hbd
  have hN'D : N' ⊆ D := subset_union_right.trans hbd
  have hDeq : D = D₀ ∪ (A' ∪ N') := by rw [← hfr, union_sdiff_cancel hD₀D]
  have hDc : IsCompact D :=
    (isCompact_closedBall 0 s).inter_left (isClosed_le continuous_const Complex.continuous_re)
  have hD₀o : IsOpen D₀ := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hD₀c : IsConnected D₀ := by
    refine ⟨⟨((s / 2 : ℝ) : ℂ), ?_, ?_⟩,
      ((convex_halfSpace_re_gt 0).inter (convex_ball 0 s)).isPreconnected⟩
    · simpa using hs
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have hgD : ContinuousOn g D := hgc.mono hDρ
  have hgDc : IsCompact (g '' D) := hDc.image_of_continuousOn hgD
  -- the two arcs and the Jordan curve
  have hA : Jordan.IsArc (g '' A') (g (-(s * Complex.I))) (g (s * Complex.I)) :=
    hA'.image (hgD.mono hA'D) (hgi.mono (hA'D.trans hDρ))
  have hN : Jordan.IsArc (g '' N') (g (-(s * Complex.I))) (g (s * Complex.I)) :=
    hN'.image (hgD.mono hN'D) (hgi.mono (hN'D.trans hDρ))
  have hAN : g '' A' ∩ g '' N' = {g (-(s * Complex.I)), g (s * Complex.I)} := by
    rw [← hgi.image_inter (hA'D.trans hDρ) (hN'D.trans hDρ), hAN', image_pair]
  have hJ : Jordan.IsJordanCurve (g '' A' ∪ g '' N') := hA.isJordanCurve_union hN.symm hAN
  -- the inside is the image of the open half disc
  have hin : Jordan.inside (g '' A' ∪ g '' N') = g '' D₀ := by
    have hopen : IsOpen (g '' D₀) := hgo D₀ (hD₀D.trans hDρ) hD₀o
    refine hJ.inside_eq_of_frontier_subset hopen (hD₀c.image g (hgD.mono hD₀D))
      (hgDc.isBounded.subset (image_mono hD₀D)) ?_ ?_
    · rw [frontier, hopen.interior_eq, ← image_union]
      rintro y ⟨hy, hy₀⟩
      obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hD₀D) hgDc.isClosed hy
      rw [hDeq] at hz
      rcases hz with hz | hz
      · exact absurd (mem_image_of_mem g hz) hy₀
      · exact mem_image_of_mem g hz
    · rw [← image_union, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      have : z' = z := hgi (hDρ (hbd hz')) (hDρ (hD₀D hz)) h
      exact hbd₀ z' hz' (this ▸ hz)
  have hcell : Jordan.cell (g '' A' ∪ g '' N') = g '' D := by
    rw [Jordan.cell, hin, ← image_union, ← image_union, ← hDeq]
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hsne : (s : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') Complex.I_ne_zero
  refine ⟨g '' A', g '' N', g '' τ', g (-(s * Complex.I)), g (s * Complex.I), g s, hA, ?_,
    mem_image_of_mem g h0A, ?_, ?_, hN, ?_, ?_, mem_image_of_mem g hsN, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hgα z (hDρ (hA'D hz))).2 (hA're z hz)
  · intro h
    have := hgi h0ρ (hDρ (hA'D hA'.left_mem)) h
    exact hsne (neg_eq_zero.1 this.symm)
  · intro h
    exact hsne (hgi h0ρ (hDρ (hA'D hA'.right_mem)) h).symm
  · rintro _ ⟨z, hz, rfl⟩
    rcases hN're z hz with h | rfl | rfl
    · exact Or.inl (hgI z (hDρ (hN'D hz)) h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [hcell]
    exact (image_mono hDρ).trans hgU
  · have hτ'D : τ' ⊆ D := hτ'eq ▸ inter_subset_left
    simpa using hτ'.image (hgD.mono hτ'D) (hgi.mono (hτ'D.trans hDρ))
  · rw [hin]
    rintro _ ⟨z, hz, rfl⟩
    rcases hτ'sub hz with h | rfl | rfl
    · exact Or.inl (mem_image_of_mem g h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [hcell, ← hτ'eq]
    ext y
    constructor
    · rintro ⟨hyK, z, hz, rfl⟩
      exact ⟨z, ⟨hz, (hgK z (hDρ hz)).1 hyK⟩, rfl⟩
    · rintro ⟨z, ⟨hz, him⟩, rfl⟩
      exact ⟨(hgK z (hDρ hz)).2 him, mem_image_of_mem g hz⟩

/-- **The rectangle at a crossing point** (SLIDE-RECT).  Let `α ∪ Γ` be a Jordan curve, the union
of two arcs from `a` to `b`, and let `K` cross `α` at the point `x` of `α` other than `a`, `b`.
Then, inside any open set `U` around `x`: `α` is the union of three consecutive arcs `A₀`, `A`,
`A₁` with `x` on the middle one `A` (from `p` to `q`), and there is an arc `N` from `p` to `q`
inside the Jordan domain of `α ∪ Γ` such that the closed Jordan domain of `A ∪ N` lies in `U`
and meets `K` exactly in an arc `τ` from `x` to a point `w` of `N`, which crosses the domain. -/
theorem exists_rectangle_of_crossesAt {K α Γ U : Set ℂ} {a b x : ℂ}
    (hα : Jordan.IsArc α a b) (hΓ : Jordan.IsArc Γ a b) (hαΓ : α ∩ Γ = {a, b})
    (hx : x ∈ α) (hxa : x ≠ a) (hxb : x ≠ b) (hcross : CrossesAt K α x)
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (A₀ A A₁ N τ : Set ℂ) (p q w : ℂ),
      Jordan.IsArc A₀ a p ∧ Jordan.IsArc A p q ∧ Jordan.IsArc A₁ q b ∧
      A₀ ∪ A ∪ A₁ = α ∧ A₀ ∩ A = {p} ∧ A ∩ A₁ = {q} ∧ Disjoint A₀ A₁ ∧
      x ∈ A ∧ x ≠ p ∧ x ≠ q ∧
      Jordan.IsArc N p q ∧ N ⊆ Jordan.inside (α ∪ Γ) ∪ {p, q} ∧
      Jordan.cell (A ∪ N) ⊆ U ∧
      w ∈ N ∧ Jordan.IsArc τ x w ∧ τ ⊆ Jordan.inside (A ∪ N) ∪ {x, w} ∧
      K ∩ Jordan.cell (A ∪ N) = τ := by
  obtain ⟨e, hxe, hex, heK, heα⟩ := hcross
  have hJ : Jordan.IsJordanCurve (α ∪ Γ) := hα.isJordanCurve_union hΓ.symm hαΓ
  have hxΓ : x ∉ Γ := fun h => by
    have : x ∈ ({a, b} : Set ℂ) := hαΓ ▸ ⟨hx, h⟩
    rcases this with h | h
    exacts [hxa h, hxb h]
  -- a disc in the chart whose preimage lies in `U` and misses `Γ`
  have hWo : IsOpen (e.source ∩ (U ∩ Γᶜ)) :=
    e.open_source.inter (hU.inter hΓ.isCompact.isClosed.isOpen_compl)
  have hsx : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
  have h0 : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ (U ∩ Γᶜ)) :=
    ⟨hex ▸ e.map_source hxe, by rw [mem_preimage, hsx]; exact ⟨hxe, hxU, hxΓ⟩⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hWo) 0 h0
  have hbt : ball 0 ρ ⊆ e.target := fun z hz => (hball hz).1
  have hbW : ∀ z ∈ ball (0 : ℂ) ρ, e.symm z ∈ U ∩ Γᶜ := fun z hz => (hball hz).2.2
  have hsα : ∀ z ∈ ball (0 : ℂ) ρ, (e.symm z ∈ α ↔ z.re = 0) := by
    intro z hz
    have hzt := hbt hz
    constructor
    · intro h
      have : e (e.symm z) ∈ e '' (α ∩ e.source) := mem_image_of_mem _ ⟨h, e.map_target hzt⟩
      rw [heα, e.right_inv hzt] at this
      exact this.1
    · intro h
      have : z ∈ e '' (α ∩ e.source) := by rw [heα]; exact ⟨h, hzt⟩
      obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := this
      rwa [e.left_inv hys]
  have hsK : ∀ z ∈ ball (0 : ℂ) ρ, (e.symm z ∈ K ↔ z.im = 0) := by
    intro z hz
    have hzt := hbt hz
    constructor
    · intro h
      have : e (e.symm z) ∈ e '' (K ∩ e.source) := mem_image_of_mem _ ⟨h, e.map_target hzt⟩
      rw [heK, e.right_inv hzt] at this
      exact this.1
    · intro h
      have : z ∈ e '' (K ∩ e.source) := by rw [heK]; exact ⟨h, hzt⟩
      obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := this
      rwa [e.left_inv hys]
  -- the two signs
  have hσball : ∀ σ : ℂ, σ = 1 ∨ σ = -1 → ∀ z ∈ ball (0 : ℂ) ρ, σ * z ∈ ball (0 : ℂ) ρ := by
    rintro σ (rfl | rfl) z hz <;> simpa using hz
  have hσc : ∀ σ : ℂ, σ = 1 ∨ σ = -1 → ContinuousOn (fun z => e.symm (σ * z)) (ball 0 ρ) :=
    fun σ hσ => e.continuousOn_symm.comp (continuous_const.mul continuous_id).continuousOn
      fun z hz => hbt (hσball σ hσ z hz)
  -- one of the two half discs lies inside the curve
  have hside : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.re → e.symm (σ * z) ∈ Jordan.inside (α ∪ Γ) := by
    have hxcl : x ∈ closure (Jordan.inside (α ∪ Γ)) := by
      rw [hJ.closure_inside]
      exact Or.inr (Or.inl hx)
    have hVo : IsOpen (e.symm '' ball 0 ρ) := e.isOpen_image_symm_of_subset_target isOpen_ball hbt
    obtain ⟨y, ⟨z₀, hz₀, rfl⟩, hyin⟩ := mem_closure_iff.1 hxcl _ hVo ⟨0, mem_ball_self hρ, hsx⟩
    have hre : z₀.re ≠ 0 := fun h =>
      (Jordan.disjoint_inside (α ∪ Γ)).le_bot ⟨hyin, Or.inl ((hsα z₀ hz₀).2 h)⟩
    have key : ∀ σ : ℂ, σ = 1 ∨ σ = -1 → 0 < (σ * z₀).re →
        ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.re → e.symm (σ * z) ∈ Jordan.inside (α ∪ Γ) := by
      intro σ hσ hpos z hz hzre
      have hH : IsPreconnected ({z : ℂ | 0 < z.re} ∩ ball 0 ρ) :=
        ((convex_halfSpace_re_gt 0).inter (convex_ball 0 ρ)).isPreconnected
      have hS := hH.image _ ((hσc σ hσ).mono inter_subset_right)
      have hdisj : Disjoint ((fun z => e.symm (σ * z)) '' ({z : ℂ | 0 < z.re} ∩ ball 0 ρ))
          (α ∪ Γ) := by
        rw [disjoint_left]
        rintro _ ⟨v, ⟨hvre, hv⟩, rfl⟩ (h | h)
        · have := (hsα _ (hσball σ hσ v hv)).1 h
          rcases hσ with rfl | rfl <;> simp at this <;> exact hvre.ne' this
        · exact (hbW _ (hσball σ hσ v hv)).2 h
      have hmem : e.symm z₀ ∈ (fun z => e.symm (σ * z)) '' ({z : ℂ | 0 < z.re} ∩ ball 0 ρ) := by
        refine ⟨σ * z₀, ⟨hpos, hσball σ hσ z₀ hz₀⟩, ?_⟩
        rcases hσ with rfl | rfl <;> simp
      exact Jordan.subset_inside_of_isPreconnected hS hdisj hmem hyin
        (mem_image_of_mem _ ⟨hzre, hz⟩)
    rcases lt_or_gt_of_ne hre with h | h
    · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by simpa using h)⟩
    · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by simpa using h)⟩
  obtain ⟨σ, hσ, hin⟩ := hside
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  -- the rectangle in the chart
  obtain ⟨A, N, τ, P, Q, w, hA, hAα, hxA, hxP, hxQ, hN, hNin, hcell, hwN, hτ, hτin, hKτ⟩ :=
    exists_rectangle_of_injOn_ball (K := K) (α := α) (I := Jordan.inside (α ∪ Γ))
      (U := U ∩ Γᶜ) (g := fun z => e.symm (σ * z)) hρ (hσc σ hσ)
      (fun z hz z' hz' h => by
        have h' := congrArg e h
        simp only at h'
        rw [e.right_inv (hbt (hσball σ hσ z hz)), e.right_inv (hbt (hσball σ hσ z' hz'))] at h'
        exact mul_left_cancel₀ hσ0 h')
      (fun V hV hVo => by
        have : (fun z => e.symm (σ * z)) '' V = e.symm '' ((fun z => σ * z) '' V) := by
          rw [image_image]
        rw [this]
        refine e.isOpen_image_symm_of_subset_target
          ((Homeomorph.mulLeft₀ σ hσ0).isOpenMap V hVo) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hbt (hσball σ hσ z (hV hz)))
      (fun z hz => by
        rw [hsα _ (hσball σ hσ z hz)]
        rcases hσ with rfl | rfl <;> simp)
      (fun z hz => by
        rw [hsK _ (hσball σ hσ z hz)]
        rcases hσ with rfl | rfl <;> simp)
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact hbW _ (hσball σ hσ z hz))
      hin
  have hg0 : e.symm (σ * 0) = x := by rw [mul_zero, hsx]
  rw [hg0] at hxA hxP hxQ hτ hτin
  have hAcell : A ⊆ U ∩ Γᶜ :=
    (subset_union_left.trans (Jordan.subset_cell (A ∪ N))).trans hcell
  obtain ⟨A₀, A₁, p, q, hpq, hA₀, hA₁, hun, hi₀, hi₁, hdisj⟩ :=
    hα.exists_split_of_subset hA hAα (fun h => (hAcell h).2 hΓ.left_mem)
      fun h => (hAcell h).2 hΓ.right_mem
  have hcellU : Jordan.cell (A ∪ N) ⊆ U := hcell.trans inter_subset_left
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨A₀, A, A₁, N, τ, p, q, w, hA₀, hA, hA₁, hun, hi₀, hi₁, hdisj, hxA, hxP, hxQ, hN, hNin,
      hcellU, hwN, hτ, hτin, hKτ⟩
  · exact ⟨A₀, A, A₁, N, τ, p, q, w, hA₀, hA.symm, hA₁, hun, hi₀, hi₁, hdisj, hxA, hxQ, hxP,
      hN.symm, by rwa [pair_comm], hcellU, hwN, hτ, hτin, hKτ⟩

end MarkedSurface
