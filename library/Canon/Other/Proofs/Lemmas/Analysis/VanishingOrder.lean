import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Functions that vanish to a given order at a point

A smooth real function vanishes to order `n` at a point when its derivatives of order below `n`
are zero there. Orders add under products, and composition with smooth maps does not lower them.
-/

noncomputable section

open Set Finset
open scoped ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : E → ℝ} {p : E} {m n : ℕ}

/-- The function is smooth at `p` and its derivatives of order below `n` vanish there. -/
def VanishesToOrder (n : ℕ) (f : E → ℝ) (p : E) : Prop :=
  ContDiffAt ℝ ∞ f p ∧ ∀ j < n, iteratedFDeriv ℝ j f p = 0

namespace VanishesToOrder

/-- Smooth functions vanish to order zero. -/
lemma zero_order (hf : ContDiffAt ℝ ∞ f p) : VanishesToOrder 0 f p :=
  ⟨hf, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A smooth function with value zero vanishes to order one. -/
lemma one_order (hf : ContDiffAt ℝ ∞ f p) (h : f p = 0) : VanishesToOrder 1 f p :=
  ⟨hf, fun j hj => by
    obtain rfl : j = 0 := by omega
    ext v
    simp [h]⟩

/-- Vanishing to some order gives vanishing to any lower one. -/
lemma mono (h : VanishesToOrder n f p) (hmn : m ≤ n) : VanishesToOrder m f p :=
  ⟨h.1, fun j hj => h.2 j (hj.trans_le hmn)⟩

/-- The value is zero. -/
lemma apply_eq_zero (h : VanishesToOrder n f p) (hn : 0 < n) : f p = 0 := by
  simpa using congrArg (fun T => T (0 : Fin 0 → E)) (h.2 0 hn)

/-- The zero function vanishes to all orders. -/
lemma zero_fun (n : ℕ) (p : E) : VanishesToOrder n (fun _ : E => (0 : ℝ)) p :=
  ⟨contDiffAt_const, fun j _ => by simp⟩

/-- Sums keep the order. -/
lemma add (hf : VanishesToOrder n f p) (hg : VanishesToOrder n g p) :
    VanishesToOrder n (fun x => f x + g x) p :=
  ⟨hf.1.add hg.1, fun j hj => by
    rw [show (fun x => f x + g x) = f + g from rfl,
      iteratedFDeriv_add_apply (hf.1.of_le (mod_cast le_top)) (hg.1.of_le (mod_cast le_top)),
      hf.2 j hj, hg.2 j hj, add_zero]⟩

/-- Negation keeps the order. -/
lemma neg (hf : VanishesToOrder n f p) : VanishesToOrder n (fun x => -f x) p :=
  ⟨hf.1.neg, fun j hj => by
    rw [show (fun x => -f x) = -f from rfl, iteratedFDeriv_neg_apply, hf.2 j hj, neg_zero]⟩

/-- Differences keep the order. -/
lemma sub (hf : VanishesToOrder n f p) (hg : VanishesToOrder n g p) :
    VanishesToOrder n (fun x => f x - g x) p := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums keep the order. -/
lemma sum {ι : Type*} {s : Finset ι} {u : ι → E → ℝ} (h : ∀ i ∈ s, VanishesToOrder n (u i) p) :
    VanishesToOrder n (fun x => ∑ i ∈ s, u i x) p := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero_fun n p
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons.2 (.inr hi)))

/-- A function smooth at `p` is `j` times differentiable on an open set around `p`, on which the
derivatives within the set are the derivatives. -/
lemma exists_open_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → G}
    (hu : ContDiffAt ℝ ∞ u p) (j : ℕ) :
    ∃ s : Set E, IsOpen s ∧ p ∈ s ∧ ContDiffOn ℝ j u s := by
  obtain ⟨s, hs, hus⟩ := hu.contDiffOn (m := j) (mod_cast le_top) (by simp)
  obtain ⟨t, hts, ht, hpt⟩ := mem_nhds_iff.1 hs
  exact ⟨t, ht, hpt, hus.mono hts⟩

/-- The orders of the factors add. -/
lemma mul (hf : VanishesToOrder m f p) (hg : VanishesToOrder n g p) :
    VanishesToOrder (m + n) (fun x => f x * g x) p := by
  refine ⟨hf.1.mul hg.1, fun j hj => norm_le_zero_iff.1 ?_⟩
  obtain ⟨s, hs, hps, hfs⟩ := exists_open_contDiffOn hf.1 j
  obtain ⟨t, ht, hpt, hgt⟩ := exists_open_contDiffOn hg.1 j
  have ho := hs.inter ht
  have e : ∀ (u : E → ℝ) (i : ℕ),
      iteratedFDerivWithin ℝ i u (s ∩ t) p = iteratedFDeriv ℝ i u p :=
    fun u i => iteratedFDerivWithin_of_isOpen i ho ⟨hps, hpt⟩
  rw [← e]
  refine (norm_iteratedFDerivWithin_mul_le (hfs.mono inter_subset_left)
    (hgt.mono inter_subset_right) ho.uniqueDiffOn ⟨hps, hpt⟩ le_rfl).trans_eq ?_
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [e, e]
  have := Finset.mem_range.1 hi
  rcases lt_or_ge i m with h | h
  · simp [hf.2 i h]
  · simp [hg.2 (j - i) (by omega)]

/-- A smooth factor keeps the order. -/
lemma mul_left (hf : ContDiffAt ℝ ∞ f p) (hg : VanishesToOrder n g p) :
    VanishesToOrder n (fun x => f x * g x) p := by
  simpa using (zero_order hf).mul hg

/-- A smooth factor keeps the order. -/
lemma mul_right (hf : VanishesToOrder n f p) (hg : ContDiffAt ℝ ∞ g p) :
    VanishesToOrder n (fun x => f x * g x) p := hf.mul (zero_order hg)

/-- Powers of a function with value zero vanish to the order of the exponent. -/
lemma pow (hf : ContDiffAt ℝ ∞ f p) (h : f p = 0) :
    ∀ n : ℕ, VanishesToOrder n (fun x => f x ^ n) p
  | 0 => zero_order (hf.pow 0)
  | n + 1 => by simpa [pow_succ] using (pow hf h n).mul (one_order hf h)

/-- Composition with a smooth map keeps the order. -/
lemma comp {u : F → E} {y : F} (hu : ContDiffAt ℝ ∞ u y)
    (hf : VanishesToOrder n f (u y)) : VanishesToOrder n (fun z => f (u z)) y := by
  refine ⟨hf.1.comp y hu, fun j hj => norm_le_zero_iff.1 ?_⟩
  obtain ⟨D, hD⟩ := ((Finset.range (j + 1)).image
    fun i => max 1 ‖iteratedFDeriv ℝ i u y‖).bddAbove
  have hD' : ∀ i ≤ j, max 1 ‖iteratedFDeriv ℝ i u y‖ ≤ D := fun i hi =>
    hD (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
  have hD1 : 1 ≤ D := (le_max_left _ _).trans (hD' 0 (Nat.zero_le _))
  obtain ⟨s, hs, hys, hfs⟩ := exists_open_contDiffOn hf.1 j
  obtain ⟨t, ht, hyt, hut⟩ := exists_open_contDiffOn hu j
  have ho : IsOpen (t ∩ u ⁻¹' s) := hut.continuousOn.isOpen_inter_preimage ht hs
  rw [← iteratedFDerivWithin_of_isOpen j ho ⟨hyt, hys⟩]
  refine (norm_iteratedFDerivWithin_comp_le (g := f) (f := u) (n := j) hfs
    (hut.mono inter_subset_left) le_rfl hs.uniqueDiffOn ho.uniqueDiffOn (fun z hz => hz.2)
    ⟨hyt, hys⟩ (C := 0) (D := D) (fun i hi => ?_) fun i h1 hi => ?_).trans_eq (by simp)
  · simp [iteratedFDerivWithin_of_isOpen i hs hys, hf.2 i (by omega)]
  · rw [iteratedFDerivWithin_of_isOpen i ho ⟨hyt, hys⟩]
    exact ((le_max_right _ _).trans (hD' i hi)).trans (le_self_pow₀ hD1 (by omega))

end VanishesToOrder

end Canon

end
