/-
A wave keeps its level when a circle of winding zero is met twice at most.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinLevel
import Mathlib.Data.Set.Card

/-!
# Waves against a circle that is met often

If each piece in a part meets a set at least as often as it turns, and the whole curve meets it
twice at most, then two disjoint waves have one turning piece each in the part: both cross a
strip of it, so each has a point of the set, and neither has room for another.  The one piece
turns once and the others not at all, so the waves keep a level there.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_level_of_encard_le`
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- The turn of a crossing is not zero. -/
private theorem add_mul_ne_zero {x y e : ℤ} (hcop : IsCoprime x y) (hy : 2 ≤ y) {q : ℤ}
    (hq : q = 1 ∨ q = -1) : x * q + y * e ≠ 0 := by
  intro h
  obtain ⟨u, v, huv⟩ := hcop
  rcases hq with rfl | rfl
  · have : y ∣ 1 := ⟨v - u * e, by linear_combination -huv + u * h⟩
    have := Int.le_of_dvd one_pos this
    omega
  · have : y ∣ 1 := ⟨v + u * e, by linear_combination -huv - u * h⟩
    have := Int.le_of_dvd one_pos this
    omega

/-- A passage across a strip is a piece that meets the set. -/
private theorem exists_mem_crossing {γ : ℝ → M} {a b : ℝ} {c : ℝ → ℂ} {i : Fin 3}
    {W : M → Circle} {S : Set M} (h : F.IsReturn γ a b c) (hW : F.IsPartTurn i W) (hi : i ≠ 0)
    (hcop : IsCoprime (α i) (β i)) (hβ : 2 ≤ β i)
    (hmeet : ∀ t₁ t₂ n, F.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ n →
      (n.natAbs : ℕ∞) ≤ (γ '' Ioo t₁ t₂ ∩ S).encard)
    {p : ℤ} (hp : 2 ≤ |p|) (hre : (c b).re = (c a).re + p) :
    ∃ k u w, ∃ x y : ℤ, stripPart k = i ∧ a < u ∧ u < w ∧ w < b ∧ (y - x = 1 ∨ y - x = -1) ∧
      (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (c u).re = ((k : ℝ) + x) / 2 ∧
      (c w).re = ((k : ℝ) + y) / 2 ∧
      (∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) ∧ F.IsPiece γ i u w ∧
      (γ '' Ioo u w ∩ S).Nonempty := by
  obtain ⟨k, u, w, hk, hu, huw, hw, hend, hin⟩ :=
    exists_part_passage hi h.lt h.continuousOn h.mem_start hp hre
  obtain ⟨x, y, hq, hx, hy, he₁, he₂⟩ : ∃ x y : ℤ, (y - x = 1 ∨ y - x = -1) ∧
      (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (c u).re = ((k : ℝ) + x) / 2 ∧
      (c w).re = ((k : ℝ) + y) / 2 := by
    rcases hend with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨0, 1, by simp, by simp, by simp, by simpa using e₁, by simpa using e₂⟩
    · exact ⟨1, 0, by simp, by simp, by simp, by simpa using e₁, by simpa using e₂⟩
  obtain ⟨hP, hn⟩ := h.isPiece_passage hW hk hu huw hw hin hx hy he₁ he₂
  refine ⟨k, u, w, x, y, hk, hu, huw, hw, hq, hx, hy, he₁, he₂, hin, hP, ?_⟩
  rw [← encard_pos]
  refine lt_of_lt_of_le ?_ (hmeet _ _ _ hP hn)
  exact_mod_cast Int.natAbs_pos.2 (add_mul_ne_zero hcop hβ hq)

/-- **A wave is level.** Of two disjoint waves, the first keeps a level in a part of which each
piece meets a set at least as often as it turns, if the curve meets the set twice at most. -/
theorem IsReturn.exists_level_of_encard_le {γ : ℝ → M} {a b a' b' : ℝ} {c c' : ℝ → ℂ}
    {i : Fin 3} {W : M → Circle} {S : Set M} (h : F.IsReturn γ a b c)
    (h' : F.IsReturn γ a' b' c') (hW : F.IsPartTurn i W) (hi : i ≠ 0)
    (hcop : IsCoprime (α i) (β i)) (hβ : 2 ≤ β i) (hinj : InjOn γ (Ioo a b))
    (hwaves : Disjoint (γ '' Ioo a b) (γ '' Ioo a' b'))
    (hmeet : ∀ t₁ t₂ n, F.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ n →
      (n.natAbs : ℕ∞) ≤ (γ '' Ioo t₁ t₂ ∩ S).encard)
    (hcount : (range γ ∩ S).encard ≤ 2)
    {p : ℤ} (hp : 2 ≤ |p|) (hre : (c b).re = (c a).re + p)
    {p' : ℤ} (hp' : 2 ≤ |p'|) (hre' : (c' b').re = (c' a').re + p') :
    ∃ d : ℤ, (α i + β i * d = 1 ∨ α i + β i * d = -1) ∧ IsLevelThrough d i c a b := by
  -- the second wave takes a point, so the first has one at most
  obtain ⟨-, u', w', -, -, -, hu', -, hw', -, -, -, -, -, -, -, z, hz, hzS⟩ :=
    exists_mem_crossing h' hW hi hcop hβ hmeet hp' hre'
  have hone : (γ '' Ioo a b ∩ S).encard ≤ 1 := by
    have hz' : z ∉ γ '' Ioo a b ∩ S := fun hmem =>
      disjoint_left.1 hwaves hmem.1 (image_mono (Ioo_subset_Ioo hu'.le hw'.le) hz)
    have hle : (insert z (γ '' Ioo a b ∩ S)).encard ≤ 2 :=
      (encard_le_encard (show insert z (γ '' Ioo a b ∩ S) ⊆ range γ ∩ S from insert_subset
        ⟨image_subset_range _ _ hz, hzS⟩
        (inter_subset_inter_left _ (image_subset_range _ _)))).trans hcount
    rw [encard_insert_of_notMem hz', show (2 : ℕ∞) = 1 + 1 from rfl] at hle
    exact (ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_le_add_iff_right.1 hle
  have hsmall : ∀ {t₁ t₂ : ℝ} {n : ℤ}, a < t₁ → t₂ < b → F.IsPiece γ i t₁ t₂ →
      HasWinding W γ t₁ t₂ n → n.natAbs ≤ 1 := fun h₁ h₂ hP hn => by
    exact_mod_cast ((hmeet _ _ _ hP hn).trans (encard_le_encard (inter_subset_inter_left _
      (image_mono (Ioo_subset_Ioo h₁.le h₂.le))))).trans hone
  -- the crossing of the first
  obtain ⟨k₀, u, w, x₀, y₀, hk₀, hu, huw, hw, hq, hx₀, hy₀, he₀, he₀', hin₀, hP₀, z₀, hz₀, hz₀S⟩ :=
    exists_mem_crossing h hW hi hcop hβ hmeet hp hre
  obtain ⟨hP₀', hn₀⟩ := h.isPiece_passage hW hk₀ hu huw hw hin₀ hx₀ hy₀ he₀ he₀'
  set e₀ := ⌊(c w).im⌋ - ⌊(c u).im⌋ with he₀def
  set d := (y₀ - x₀) * e₀ with hd
  have hd1 : α i + β i * d = 1 ∨ α i + β i * d = -1 := by
    have h1 := hsmall hu hw hP₀' hn₀
    have h0 := add_mul_ne_zero hcop hβ (e := e₀) hq
    have key : α i + β i * d = (y₀ - x₀) * (α i * (y₀ - x₀) + β i * e₀) := by
      rcases hq with g | g <;> rw [hd, g] <;> ring
    rw [key]
    rcases hq with g | g <;> rw [g] at h1 h0 ⊢ <;> omega
  refine ⟨d, hd1, fun k s t hk hs hst ht hsS htS hint => ?_⟩
  have hside : ∀ {v : ℂ}, v ∈ stripSides k →
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ v.re = (k + x) / 2 := fun hv => by
    rcases hv with e | e
    exacts [⟨0, Or.inl rfl, by simpa using e⟩, ⟨1, Or.inr rfl, by simpa using e⟩]
  obtain ⟨x, hx, ex⟩ := hside hsS
  obtain ⟨y, hy, ey⟩ := hside htS
  obtain ⟨hP, hn⟩ := h.isPiece_passage hW hk hs hst ht hint hx hy ex ey
  rw [sideLevel_of_re ex, sideLevel_of_re ey]
  congr 1
  rcases eq_or_ne (α i * (y - x) + β i * (⌊(c t).im⌋ - ⌊(c s).im⌋)) 0 with h0 | h0
  · -- a piece of no turn returns to its side at the same height
    have hxy : y - x = 0 := by
      by_contra hne
      exact add_mul_ne_zero hcop hβ (show y - x = 1 ∨ y - x = -1 by omega) h0
    obtain rfl : x = y := by omega
    rw [sub_self, mul_zero, zero_add, mul_eq_zero] at h0
    rcases h0 with h0 | h0 <;> omega
  -- a piece that turns is the crossing
  obtain ⟨z₁, hz₁, hz₁S⟩ : (γ '' Ioo s t ∩ S).Nonempty :=
    encard_pos.1 (lt_of_lt_of_le (by exact_mod_cast Int.natAbs_pos.2 h0) (hmeet _ _ _ hP hn))
  obtain rfl : z₁ = z₀ := encard_le_one_iff.1 hone _ _
    ⟨image_mono (Ioo_subset_Ioo hs.le ht.le) hz₁, hz₁S⟩
    ⟨image_mono (Ioo_subset_Ioo hu.le hw.le) hz₀, hz₀S⟩
  obtain ⟨r, hr, rfl⟩ := hz₁
  obtain ⟨r', hr', hrr⟩ := hz₀
  obtain rfl : r' = r := hinj ⟨hu.trans hr'.1, hr'.2.trans hw⟩ ⟨hs.trans hr.1, hr.2.trans ht⟩ hrr
  have hsu : s = u := by
    rcases lt_trichotomy s u with g | g | g
    · exact absurd hP₀.start_mem (hP.notMem u ⟨g, hr'.1.trans hr.2⟩)
    · exact g
    · exact absurd hP.start_mem (hP₀.notMem s ⟨g, hr.1.trans hr'.2⟩)
  have htw : t = w := by
    rcases lt_trichotomy t w with g | g | g
    · exact absurd hP.end_mem (hP₀.notMem t ⟨hr'.1.trans hr.2, g⟩)
    · exact g
    · exact absurd hP₀.end_mem (hP.notMem w ⟨hr.1.trans hr'.2, g⟩)
  subst hsu htw
  obtain rfl : k = k₀ := by
    obtain ⟨g₁, g₂⟩ := hint r' hr
    obtain ⟨g₃, g₄⟩ := hin₀ r' hr'
    have g : k < k₀ + 1 := by exact_mod_cast (show (k : ℝ) < k₀ + 1 by linarith)
    have g' : k₀ < k + 1 := by exact_mod_cast (show (k₀ : ℝ) < k + 1 by linarith)
    omega
  obtain rfl : x = x₀ := by exact_mod_cast (show (x : ℝ) = x₀ by linarith)
  obtain rfl : y = y₀ := by exact_mod_cast (show (y : ℝ) = y₀ by linarith)
  rcases hq with g | g <;> rw [hd, g, he₀def] <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

end Manifold3.SeifertIsotopy.LevelFrame
