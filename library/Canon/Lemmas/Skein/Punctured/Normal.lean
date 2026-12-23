/-
Lifted curves in normal position with respect to the walls.
-/
import Canon.Lemmas.Skein.Punctured.Cell
import Canon.Lemmas.Skein.Punctured.Equispaced
import Canon.Lemmas.Skein.Punctured.NormalBase
import Canon.Lemmas.Skein.Punctured.NormalPeel
import Canon.Lemmas.Skein.Punctured.Return
import Canon.Lemmas.Skein.Punctured.Shear
import Canon.Lemmas.Skein.Punctured.Signs
import Canon.Lemmas.Skein.Punctured.Transverse

/-!
# Lifted curves in normal position with respect to the walls

A lifted simple closed curve of the once-punctured torus which crosses the walls transversally,
meets them and has no returning arc is, after a change of parameter, in normal position.  Its
arcs round the corners of the unit squares are of two kinds.  If it has none, it is parallel to a
wall.  If it has arcs of both kinds, it is the loop round the puncture.  If it has arcs of one
kind only, the number of its wall points is `|w.1| + |w.2|` for its period `w`, whose coordinates
are not zero; one of the four shears `(x ± y, y)`, `(x, y ± x)` makes this sum smaller, and the
image of the curve under this shear, made transverse and freed from returning arcs, has at most
as many wall points as the sum for its period, hence fewer than the curve.

## Main results

* `Skein.Punctured.exists_not_hasReturn`: the returning arcs of a curve are removed one by one.
* `Skein.Punctured.IsNormal.natCast_le`: a curve in normal position which advances by `w` has at
  most `|w.1| + |w.2|` wall points.
* `Skein.Punctured.reduces_of_normal`: a curve without returning arcs which meets the walls
  reduces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The returning arcs of a curve which crosses the walls transversally are removed one by
one: the curve is moved to a curve without returning arc, with a multiple of its class. -/
theorem exists_not_hasReturn {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (ht : IsTransverse c) :
    ∃ c' : ℝ → ℝ × ℝ, IsPLoop c' w ∧ IsTransverse c' ∧ ¬ HasReturn c' ∧
      ∃ r : R, pClass o' R A ![c] = r • pClass o' R A ![c'] := by
  induction hn : wallCount c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hr : HasReturn c
    · obtain ⟨c₁, hc₁, ht₁, hlt, r₁, hr₁⟩ := exists_of_hasReturn o' R A hc ht hr
      obtain ⟨c₂, hc₂, ht₂, hr₂, r₂, hcl⟩ := ih (wallCount c₁) (hn ▸ hlt) hc₁ ht₁ rfl
      exact ⟨c₂, hc₂, ht₂, hr₂, r₁ * r₂, by rw [hr₁, hcl, smul_smul]⟩
    · exact ⟨c, hc, ht, hr, 1, (one_smul _ _).symm⟩

variable {o' R A} in
/-- A multiple of a possible class of a curve is a possible class. -/
theorem IsStdLoop.smul {w : ℤ × ℤ} {y : SkeinAlgebra o' R A} (h : IsStdLoop o' R A w y)
    (r : R) : IsStdLoop o' R A w (r • y) := by
  obtain ⟨r', rfl | rfl | ⟨hw, rfl⟩⟩ := h
  · exact ⟨r * r', Or.inl (smul_smul _ _ _)⟩
  · exact ⟨r * r', Or.inr (Or.inl (smul_smul _ _ _))⟩
  · exact ⟨r * r', Or.inr (Or.inr ⟨hw, smul_smul _ _ _⟩)⟩

/-- A curve in normal position which advances by `w ≠ 0` has at most `|w.1| + |w.2|` wall
points. -/
theorem IsNormal.natCast_le {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w)
    (hw : w ≠ 0) : (N : ℤ) ≤ |w.1| + |w.2| := by
  by_cases ha : arcCount N (IsAlpha c) = 0 <;> by_cases hb : arcCount N (IsBeta c) = 0
  · rw [h.eq_one_of_no_corner ha hb]
    by_contra hlt
    have h1 := abs_nonneg w.1
    have h2 := abs_nonneg w.2
    have h3 : |w.1| = 0 := by push_cast at hlt; omega
    have h4 : |w.2| = 0 := by push_cast at hlt; omega
    exact hw (Prod.ext (abs_eq_zero.1 h3) (abs_eq_zero.1 h4))
  · exact (h.period_of_no_alpha ha hb).2.le
  · exact (h.period_of_no_beta ha hb).2.le
  · exact absurd (h.period_eq_zero_of_alpha_of_beta ha hb) hw

/-- **The shear step.**  Let the curve `c`, advancing by `w`, have `|w.1| + |w.2|` wall points,
and let an automorphism of the skein algebra carry its class to the class of a curve advancing
by `w' ≠ 0` with `|w'.1| + |w'.2| < |w.1| + |w.2|`, its inverse carrying the possible classes
for `w'` to those for `w`.  Then `c` reduces: the second curve is moved to a curve in normal
position, which has at most `|w'.1| + |w'.2|` wall points. -/
theorem reduces_of_shear {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hN : (wallCount c : ℤ) = |w.1| + |w.2|) {w' : ℤ × ℤ} {c₂ : ℝ → ℝ × ℝ}
    (hc₂ : IsPLoop c₂ w') (hw' : w' ≠ 0) (hlt : |w'.1| + |w'.2| < |w.1| + |w.2|)
    (Φ : SkeinAlgebra o' R A ≃ₐ[R] SkeinAlgebra o' R A)
    (hΦ : Φ (pClass o' R A ![c]) = pClass o' R A ![c₂])
    (hstd : ∀ y, IsStdLoop o' R A w' y → IsStdLoop o' R A w (Φ.symm y)) :
    Reduces o' R A w c := by
  obtain ⟨c₃, hc₃, ht₃, r₃, hr₃⟩ := exists_isTransverse o' R A hc₂
  obtain ⟨c₄, hc₄, ht₄, hnr₄, r₄, hr₄⟩ := exists_not_hasReturn o' R A hc₃ ht₃
  have hw₄ : ∃ s, IsWall c₄ s := by
    by_contra hno
    rw [not_exists] at hno
    obtain ⟨a, b, hab⟩ := Cell.exists_forall_mem_cell hc₄.1.continuous hno
    exact hw' (Cell.eq_zero_of_forall_mem_cell hc₄ hab)
  obtain ⟨N₅, c₅, h₅, -, hN₅⟩ := exists_equispaced hc₄ ht₄ hnr₄ hw₄
  have hle := h₅.natCast_le hw'
  refine Or.inr ⟨w', c₄, fun y => (r₃ * r₄) • Φ.symm y, hc₄, ht₄, ?_, ?_, ?_⟩
  · rw [hN₅]
    have : (N₅ : ℤ) < wallCount c := by omega
    exact_mod_cast this
  · exact fun y hy => (hstd y hy).smul _
  · change pClass o' R A ![c] = (r₃ * r₄) • Φ.symm (pClass o' R A ![c₄])
    rw [← map_smul, ← smul_smul, ← hr₄, ← hr₃, ← hΦ, AlgEquiv.symm_apply_apply]

/-- One step of Euclid's algorithm: if `b` is not larger than `a` in absolute value and has
the opposite sign (`k = 1`) or the same sign (`k = -1`), then `a + k * b` is smaller than `a` in
absolute value. -/
theorem abs_add_mul_lt_abs {a b k : ℤ} (hk : k = 1 ∨ k = -1) (hab : k * (a * b) < 0)
    (hle : |b| ≤ |a|) : |a + k * b| < |a| := by
  rcases hk with rfl | rfl
  · rcases mul_neg_iff.1 (by simpa using hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_neg h2] at hle
      rw [abs_of_pos h1, abs_lt]
      constructor <;> omega
    · rw [abs_of_neg h1, abs_of_pos h2] at hle
      rw [abs_of_neg h1, abs_lt]
      constructor <;> omega
  · rcases mul_pos_iff.1 (by simpa using hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2] at hle
      rw [abs_of_pos h1, abs_lt]
      constructor <;> omega
    · rw [abs_of_neg h1, abs_of_neg h2] at hle
      rw [abs_of_neg h1, abs_lt]
      constructor <;> omega

/-- **Euclid's step on the period.**  Let the curve `c`, advancing by `w`, have `|w.1| + |w.2|`
wall points, the coordinates of `w` having opposite signs (`k = 1`) or the same sign (`k = -1`).
Then `c` reduces, through the shear `(x + k y, y)` if `|w.2| ≤ |w.1|` and through the shear
`(x, y + k x)` otherwise. -/
theorem reduces_of_period {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (hN : (wallCount c : ℤ) = |w.1| + |w.2|) {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hw : k * (w.1 * w.2) < 0) : Reduces o' R A w c := by
  have h12 : w.1 * w.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hw; exact lt_irrefl _ hw
  rcases le_total |w.2| |w.1| with hle | hle
  · obtain ⟨Φ, hΦ, hstd⟩ := exists_algEquiv_shearX o' R A k
    refine reduces_of_shear o' R A hN (hc.shearX k) (fun h0 => h12 ?_)
      (add_lt_add_left (abs_add_mul_lt_abs hk hw hle) _) Φ (hΦ c w hc) (hstd w)
    rw [show w.2 = 0 from congrArg Prod.snd h0, mul_zero]
  · obtain ⟨Φ, hΦ, hstd⟩ := exists_algEquiv_shearY o' R A k
    refine reduces_of_shear o' R A hN (hc.shearY k) (fun h0 => h12 ?_)
      (add_lt_add_right (abs_add_mul_lt_abs hk (by rwa [mul_comm w.2]) hle) _) Φ (hΦ c w hc)
      (hstd w)
    rw [show w.1 = 0 from congrArg Prod.fst h0, zero_mul]

/-- **Normal position.**  A curve without returning arcs which meets the walls reduces: either
it crosses the walls of one direction only, once, and its class is a multiple of the class of
the curve of its slope; or it consists of four corner arcs round a lattice point, and its class
is a multiple of the class of the loop round the puncture; or all its corner arcs are of one
kind, and a shear lowers its number of wall points. -/
theorem reduces_of_normal {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (ht : IsTransverse c) (hr : ¬ HasReturn c) (hw : ∃ s, IsWall c s) : Reduces o' R A w c := by
  obtain ⟨N, c₁, h₁, hrange, hN⟩ := exists_equispaced hc ht hr hw
  have hcl : pClass o' R A ![c₁] = pClass o' R A ![c] := pClass_eq_of_range_eq o' R A hrange
  by_cases ha : arcCount N (IsAlpha c₁) = 0 <;> by_cases hb : arcCount N (IsBeta c₁) = 0
  · obtain ⟨hcop, r, hr⟩ := h₁.pClass_of_no_corner o' R A ha hb
    exact Or.inl ⟨r, Or.inr (Or.inr ⟨hcop, hcl ▸ hr⟩)⟩
  · obtain ⟨hpos, hNw⟩ := h₁.period_of_no_alpha ha hb
    exact reduces_of_period o' R A hc (hN ▸ hNw) (Or.inr rfl) (by linarith)
  · obtain ⟨hneg, hNw⟩ := h₁.period_of_no_beta ha hb
    exact reduces_of_period o' R A hc (hN ▸ hNw) (Or.inl rfl) (by linarith)
  · obtain ⟨r, hr⟩ := h₁.pClass_of_alpha_of_beta o' R A ha hb
    exact Or.inl ⟨r, Or.inr (Or.inl (hcl ▸ hr))⟩

end Skein.Punctured
