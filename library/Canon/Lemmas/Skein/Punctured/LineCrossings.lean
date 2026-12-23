/-
The crossings of the shadows of two curves over lifted curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Line

/-!
# Crossings of two curves of the once-punctured torus

Two curves of the thickened punctured torus which lie over two lifted simple closed curves `c₁`
and `c₂` of the plane have shadows which cross exactly at the images of the points of `c₁` that
differ from a point of `c₂` by a lattice vector.  For the straight lines of slopes `(1, 0)` and
`(0, 1)` this is one point, and for the straight lines of slopes `(1, -1)` and `(1, 1)` these
are two points.

## Main results

* `Skein.Punctured.crossingSet_fst_pair`: the crossings of the shadows of two curves over two
  lifted curves.
* `Skein.Punctured.crossingSet_fst_slopeLoop_base`: the curves of slopes `(1, 0)` and `(0, 1)`
  cross in the point under `(1 / 2, 1 / 2)`.
* `Skein.Punctured.crossingSet_fst_slopeLoop_diag`: the curves of slopes `(1, -1)` and `(1, 1)`
  cross in the two points under `(1 / 2, 0)` and `(0, 1 / 2)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.Fibred (crossingSet)

/-- **The crossings of two curves over lifted curves.**  Let the two curves `C 0` and `C 1` of
the thickened punctured torus lie over the lifted simple closed curves `c₁` and `c₂`.  The
crossings of their shadows are the images of the points of `c₁` which differ from a point of `c₂`
by a lattice vector. -/
theorem crossingSet_fst_pair {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} (h₁ : IsPLoop c₁ w₁)
    (h₂ : IsPLoop c₂ w₂) {C : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (hC₀ : ∀ s, (C 0 s).1 = proj (c₁ s)) (hC₁ : ∀ s, (C 1 s).1 = proj (c₂ s)) :
    crossingSet Prod.fst C = {y | ∃ s s', c₁ s - c₂ s' ∈ lattice ∧ proj (c₁ s) = y} := by
  have hl₁ := h₁.2.2.2.1
  have hl₂ := h₂.2.2.2.1
  ext y
  constructor
  · rintro ⟨i, j, s, s', hi, hj, hne⟩
    have hij : (C i s).1 = (C j s').1 := hi.trans hj.symm
    fin_cases i <;> fin_cases j
    · refine absurd ⟨rfl, h₁.2.2.2.2 s s' ((proj_eq_proj_iff (hl₁ s) (hl₁ s')).1 ?_)⟩ hne
      rw [← hC₀, ← hC₀]
      exact hij
    · refine ⟨s, s', (proj_eq_proj_iff (hl₁ s) (hl₂ s')).1 ?_, (hC₀ s).symm.trans hi⟩
      rw [← hC₀, ← hC₁]
      exact hij
    · refine ⟨s', s, (proj_eq_proj_iff (hl₁ s') (hl₂ s)).1 ?_, (hC₀ s').symm.trans hj⟩
      rw [← hC₀, ← hC₁]
      exact hij.symm
    · refine absurd ⟨rfl, h₂.2.2.2.2 s s' ((proj_eq_proj_iff (hl₂ s) (hl₂ s')).1 ?_)⟩ hne
      rw [← hC₁, ← hC₁]
      exact hij
  · rintro ⟨s, s', hl, rfl⟩
    refine ⟨0, 1, s, s', hC₀ s, ?_, fun h => absurd h.1 (by decide)⟩
    rw [hC₁]
    exact ((proj_eq_proj_iff (hl₁ s) (hl₂ s')).2 hl).symm

/-- The straight line of slope `(1, 0)`. -/
theorem slopeLoop_one_zero (s : ℝ) : slopeLoop (1, 0) s = (s, 1 / 2) := by
  simp [slopeLoop]

/-- The straight line of slope `(0, 1)`. -/
theorem slopeLoop_zero_one (s : ℝ) : slopeLoop (0, 1) s = (-(1 / 2), s) := by
  simp [slopeLoop]

/-- The straight line of slope `(1, -1)`. -/
theorem slopeLoop_one_neg_one (s : ℝ) : slopeLoop (1, -1) s = (1 / 4 + s, 1 / 4 - s) := by
  simp only [slopeLoop, Int.cast_one, Int.cast_neg, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

/-- The straight line of slope `(1, 1)`. -/
theorem slopeLoop_one_one (s : ℝ) : slopeLoop (1, 1) s = (-(1 / 4) + s, 1 / 4 + s) := by
  simp only [slopeLoop, Int.cast_one, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- A point of the plane whose first coordinate lies strictly between two consecutive integers is
off the lattice. -/
theorem notMem_lattice_of_fst {p : ℝ × ℝ} {m : ℤ} (h0 : (m : ℝ) < p.1) (h1 : p.1 < m + 1) :
    p ∉ lattice := by
  intro hp
  obtain ⟨a, -, ha, -⟩ := Cover.mem_lattice_iff_exists.1 hp
  rw [ha] at h0 h1
  have h0' : m < a := by exact_mod_cast h0
  have h1' : a < m + 1 := by exact_mod_cast h1
  omega

/-- A point of the plane whose second coordinate lies strictly between two consecutive integers
is off the lattice. -/
theorem notMem_lattice_of_snd {p : ℝ × ℝ} {m : ℤ} (h0 : (m : ℝ) < p.2) (h1 : p.2 < m + 1) :
    p ∉ lattice := by
  intro hp
  obtain ⟨-, a, -, ha⟩ := Cover.mem_lattice_iff_exists.1 hp
  rw [ha] at h0 h1
  have h0' : m < a := by exact_mod_cast h0
  have h1' : a < m + 1 := by exact_mod_cast h1
  omega

/-- **One crossing.**  The shadows of two curves over the straight lines of slopes `(1, 0)` and
`(0, 1)` cross in one point, the point under `(1 / 2, 1 / 2)`. -/
theorem crossingSet_fst_slopeLoop_base {C : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (hC₀ : ∀ s, (C 0 s).1 = proj (slopeLoop (1, 0) s))
    (hC₁ : ∀ s, (C 1 s).1 = proj (slopeLoop (0, 1) s)) :
    crossingSet Prod.fst C = {proj (1 / 2, 1 / 2)} := by
  have h₁ : IsPLoop (slopeLoop (1, 0)) (1, 0) := isPLoop_slopeLoop isCoprime_one_left
  have h₂ : IsPLoop (slopeLoop (0, 1)) (0, 1) := isPLoop_slopeLoop isCoprime_one_right
  have hmid : ((1 / 2, 1 / 2) : ℝ × ℝ) ∉ lattice :=
    notMem_lattice_of_fst (m := 0) (by norm_num) (by norm_num)
  rw [crossingSet_fst_pair h₁ h₂ hC₀ hC₁]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, slopeLoop_one_zero, slopeLoop_zero_one]
  constructor
  · rintro ⟨s, s', hl, rfl⟩
    obtain ⟨m, k, hm, -⟩ := Cover.mem_lattice_iff_exists.1 hl
    have hs : ((s, 1 / 2) : ℝ × ℝ) ∉ lattice := by
      have := h₁.2.2.2.1 s
      rwa [slopeLoop_one_zero] at this
    rw [proj_eq_proj_iff hs hmid]
    refine Cover.mem_lattice_iff_exists.2 ⟨m - 1, 0, ?_, ?_⟩
    · simp only [Prod.fst_sub] at hm
      simp only [Prod.fst_sub, Int.cast_sub, Int.cast_one]
      linarith
    · simp
  · rintro rfl
    refine ⟨1 / 2, 1 / 2, Cover.mem_lattice_iff_exists.2 ⟨1, 0, ?_, ?_⟩, rfl⟩
    · simp only [Prod.fst_sub, Int.cast_one]
      norm_num
    · simp

/-- **Two crossings.**  The shadows of two curves over the straight lines of slopes `(1, -1)`
and `(1, 1)` cross in two points, the points under `(1 / 2, 0)` and `(0, 1 / 2)`. -/
theorem crossingSet_fst_slopeLoop_diag {C : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (hC₀ : ∀ s, (C 0 s).1 = proj (slopeLoop (1, -1) s))
    (hC₁ : ∀ s, (C 1 s).1 = proj (slopeLoop (1, 1) s)) :
    crossingSet Prod.fst C = {proj (1 / 2, 0), proj (0, 1 / 2)} := by
  have h₁ : IsPLoop (slopeLoop (1, -1)) (1, -1) := isPLoop_slopeLoop isCoprime_one_left
  have h₂ : IsPLoop (slopeLoop (1, 1)) (1, 1) := isPLoop_slopeLoop isCoprime_one_left
  have ha : ((1 / 2, 0) : ℝ × ℝ) ∉ lattice :=
    notMem_lattice_of_fst (m := 0) (by norm_num) (by norm_num)
  have hb : ((0, 1 / 2) : ℝ × ℝ) ∉ lattice :=
    notMem_lattice_of_snd (m := 0) (by norm_num) (by norm_num)
  rw [crossingSet_fst_pair h₁ h₂ hC₀ hC₁]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, slopeLoop_one_neg_one,
    slopeLoop_one_one]
  constructor
  · rintro ⟨s, s', hl, rfl⟩
    obtain ⟨m, k, hm, hk⟩ := Cover.mem_lattice_iff_exists.1 hl
    simp only [Prod.fst_sub, Prod.snd_sub] at hm hk
    have hs : ((1 / 4 + s, 1 / 4 - s) : ℝ × ℝ) ∉ lattice := by
      have := h₁.2.2.2.1 s
      rwa [slopeLoop_one_neg_one] at this
    rcases Int.even_or_odd' (m - k) with ⟨j, hj | hj⟩
    · right
      have hj' : (m : ℝ) - k = 2 * j := by exact_mod_cast hj
      rw [proj_eq_proj_iff hs hb]
      refine Cover.mem_lattice_iff_exists.2 ⟨j, -j, ?_, ?_⟩
      · simp only [Prod.fst_sub]
        linarith
      · simp only [Prod.snd_sub, Int.cast_neg]
        linarith
    · left
      have hj' : (m : ℝ) - k = 2 * j + 1 := by exact_mod_cast hj
      rw [proj_eq_proj_iff hs ha]
      refine Cover.mem_lattice_iff_exists.2 ⟨j, -j, ?_, ?_⟩
      · simp only [Prod.fst_sub]
        linarith
      · simp only [Prod.snd_sub, Int.cast_neg]
        linarith
  · rintro (rfl | rfl)
    · refine ⟨1 / 4, -(1 / 4), Cover.mem_lattice_iff_exists.2 ⟨1, 0, ?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_sub, Int.cast_one]
        norm_num
      · simp only [Prod.snd_sub, Int.cast_zero]
        norm_num
      · norm_num
    · refine ⟨-(1 / 4), 1 / 4, Cover.mem_lattice_iff_exists.2 ⟨0, 0, ?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_sub, Int.cast_zero]
        norm_num
      · simp only [Prod.snd_sub, Int.cast_zero]
        norm_num
      · norm_num

end Skein.Punctured
