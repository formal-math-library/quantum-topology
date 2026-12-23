/-
Windows in the bands of a loop of configurations.
-/
import Canon.Lemmas.SkeinStructure.CrossingWindow.Shear
import Canon.Lemmas.SkeinStructure.TorusLoops.Basic
import Canon.Lemmas.SkeinStructure.TurnSpeed

/-!
# Windows at given slots

The bands of a loop meet an angle in slots.  Given two slots other than the axis and a scaled
interval of angles, each slot determines a window in the band through its cycle, and two loops
which agree near an angle in two slots have bands which agree near the corresponding parameters
after an increasing affine change of parameter.

## Main definitions

* `SkeinStructure.TorusLoops.Switch.slotPoint`: the point of the band in a slot at an angle.

## Main results

* `SkeinStructure.TorusLoops.Switch.exists_windows`: the windows.
* `SkeinStructure.TorusLoops.Switch.exists_piece`: equal pieces of two loops.
-/

open Braid Set Filter Topology
open Homfly.LoopBands (angle)
open SkeinStructure.CrossingWindow (windowSet radius)

noncomputable section

namespace SkeinStructure.TorusLoops.Switch

variable {n m : ℕ} {o : Fin n} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

/-- The point at the position `t` across the band in the slot `a` at the angle `φ`. -/
def slotPoint (o : Fin n) (r z : Fin n → ℝ → ℝ) (ε : ℝ) (a : Fin n) (φ t : ℝ) :
    (Circle × Circle) × ℝ :=
  ((direction (rel o r z a φ) * Circle.exp (ε * t), Circle.exp φ), Real.log ‖rel o r z a φ‖)

/-- A band at an angle is in the slot to which the turns before it have carried it. -/
theorem band_eq_slotPoint (h : IsConfLoop π r z) (h0 : π o = o) {k : Fin n} {u φ : ℝ} {l : ℤ}
    (hu : angle π k u = φ + l * (2 * Real.pi)) (t : ℝ) :
    band o π r z ε k (u, t) = slotPoint o r z ε ((π ^ l) k) φ t := by
  simp only [band, slotPoint, hu, rel_add_turns h h0]
  exact Prod.ext (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨l, rfl⟩)) rfl

/-- Every slot other than the axis is met by a band at every angle. -/
theorem exists_param {f : Fin m → Fin n} (hf : IsAxisBase o π f) {a : Fin n} (ha : a ≠ o)
    (φ : ℝ) : ∃ (c : Fin m) (l : ℤ) (u : ℝ),
      angle π (f c) u = φ + l * (2 * Real.pi) ∧ (π ^ l) (f c) = a := by
  obtain ⟨c, ⟨l, hl⟩, -⟩ := hf.2 a ha
  exact ⟨c, l, (φ + l * (2 * Real.pi)) / (2 * Real.pi * Function.minimalPeriod π (f c)),
    mul_div_cancel₀ _ (two_pi_mul_minimalPeriod_pos π (f c)).ne', hl⟩

/-- **The windows at two slots.**  For two slots other than the axis there are windows in the
bands which at the coordinate `θ` are in the given slots at the angle `φ₀ + μ θ`, and a parameter
is in a window exactly when its band is in one of the slots at an angle inside. -/
theorem exists_windows {f : Fin m → Fin n} (hf : IsAxisBase o π f) {A : Fin 2 → Fin n}
    (hA : ∀ w, A w ≠ o) (φ₀ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (idx : Fin 2 → Fin m) (pos speed : Fin 2 → ℝ), (∀ w, 0 < speed w) ∧
      (∀ w θ, ∃ l : ℤ, angle π (f (idx w)) (pos w + speed w * θ) =
        φ₀ + μ * θ + l * (2 * Real.pi) ∧ (π ^ l) (f (idx w)) = A w) ∧
      ∀ c t, t ∈ windowSet idx pos speed c ↔ ∃ (w : Fin 2) (θ : ℝ) (l : ℤ), |θ| < radius ∧
        angle π (f c) t = φ₀ + μ * θ + l * (2 * Real.pi) ∧ (π ^ l) (f c) = A w := by
  choose idx lw pos hpos hlw using fun w => exists_param hf (hA w) φ₀
  set speed : Fin 2 → ℝ := fun w => μ / (2 * Real.pi * Function.minimalPeriod π (f (idx w)))
  have hspec : ∀ w θ, angle π (f (idx w)) (pos w + speed w * θ) =
      φ₀ + μ * θ + lw w * (2 * Real.pi) := fun w θ => by
    have h := hpos w
    simp only [angle] at h ⊢
    have hs : 2 * Real.pi * (Function.minimalPeriod π (f (idx w)) : ℝ) * speed w = μ :=
      mul_div_cancel₀ _ (two_pi_mul_minimalPeriod_pos π (f (idx w))).ne'
    linear_combination h + θ * hs
  refine ⟨idx, pos, speed, fun w => div_pos hμ (two_pi_mul_minimalPeriod_pos π _),
    fun w θ => ⟨lw w, hspec w θ, hlw w⟩, fun c t => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨w, q, θ⟩, hi, hθ, ht⟩
    simp only at hi hθ ht
    subst hi ht
    refine ⟨w, θ, lw w + q * Function.minimalPeriod π (f (idx w)), hθ, ?_, ?_⟩
    · have h := hspec w θ
      simp only [angle] at h ⊢
      rw [mul_add, h]
      push_cast
      ring
    · have hq : (π ^ (q * (Function.minimalPeriod π (f (idx w)) : ℤ))) (f (idx w)) = f (idx w) :=
        (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := π) (b := f (idx w))).2
          (dvd_mul_left _ _)
      rw [zpow_add, Equiv.Perm.mul_apply, hq, hlw]
  · rintro ⟨w, θ, l, hθ, ht, hl⟩
    obtain rfl : c = idx w :=
      (hf.2 (A w) (hA w)).unique ⟨l, hl⟩ ⟨lw w, hlw w⟩
    obtain ⟨q, hq⟩ : (Function.minimalPeriod π (f (idx w)) : ℤ) ∣ l - lw w := by
      refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := π) (b := f (idx w))).1 ?_
      have h : (π ^ (lw w)) (f (idx w)) = (π ^ l) (f (idx w)) := (hlw w).trans hl.symm
      show (π ^ (l - lw w)) (f (idx w)) = f (idx w)
      apply (π ^ (lw w)).injective
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, h]
    refine ⟨(w, q, θ), rfl, hθ, ?_⟩
    refine mul_left_cancel₀ (two_pi_mul_minimalPeriod_pos π (f (idx w))).ne' ?_
    have h := hspec w θ
    simp only [angle] at h ht ⊢
    rw [mul_add, h, ht]
    have hq' : (l : ℝ) - lw w = Function.minimalPeriod π (f (idx w)) * (q : ℝ) := by
      exact_mod_cast hq
    linear_combination (2 * Real.pi) * hq'

/-- **Equal pieces.**  If two loops agree near an angle in two slots, then near a parameter at
which a band of the first is in its slot it is a piece of a band of the second. -/
theorem exists_piece {π' : Equiv.Perm (Fin n)} {r' z' : Fin n → ℝ → ℝ} {m' : ℕ}
    {f' : Fin m' → Fin n} {f : Fin m → Fin n} (h' : IsConfLoop π' r' z') (h0' : π' o = o)
    (h : IsConfLoop π r z) (h0 : π o = o) (hf : IsAxisBase o π f) {c : Fin m'} {t φ : ℝ}
    {l : ℤ} {a : Fin n} (ht : angle π' (f' c) t = φ + l * (2 * Real.pi)) (ha : a ≠ o)
    (hrel : ∀ᶠ ψ in 𝓝 φ, rel o r' z' ((π' ^ l) (f' c)) ψ = rel o r z a ψ) (ε : ℝ) :
    ∃ (i : Fin m) (A v : ℝ) (q : ℤ), 0 < v ∧
      angle π (f i) (A + v * t) = φ + q * (2 * Real.pi) ∧ (π ^ q) (f i) = a ∧
      ∀ᶠ u in 𝓝 t, ∀ s, band o π' r' z' ε (f' c) (u, s) = band o π r z ε (f i) (A + v * u, s) := by
  obtain ⟨i, ⟨q, hq⟩, -⟩ := hf.2 a ha
  have hP := two_pi_mul_minimalPeriod_pos π (f i)
  have hP' := two_pi_mul_minimalPeriod_pos π' (f' c)
  refine ⟨i, (q - l) * (2 * Real.pi) / (2 * Real.pi * Function.minimalPeriod π (f i)),
    2 * Real.pi * Function.minimalPeriod π' (f' c) /
      (2 * Real.pi * Function.minimalPeriod π (f i)), q, div_pos hP' hP, ?_, hq, ?_⟩
  · simp only [angle] at ht ⊢
    rw [mul_add, mul_div_cancel₀ _ hP.ne', ← mul_assoc (2 * Real.pi * _), mul_div_cancel₀ _ hP.ne',
      ht]
    ring
  have hcont : Continuous fun u => angle π' (f' c) u - l * (2 * Real.pi) := by
    simp only [angle]
    fun_prop
  have htend := hcont.tendsto t
  rw [ht, add_sub_cancel_right] at htend
  filter_upwards [htend.eventually hrel] with u hu s
  set ψ := angle π' (f' c) u - l * (2 * Real.pi) with hψ
  rw [band_eq_slotPoint h' h0' (φ := ψ) (l := l) (sub_add_cancel _ _).symm,
    band_eq_slotPoint h h0 (φ := ψ) (l := q) ?_, hq, slotPoint, slotPoint, hu]
  rw [hψ]
  simp only [angle]
  rw [mul_add, mul_div_cancel₀ _ hP.ne', ← mul_assoc (2 * Real.pi * _), mul_div_cancel₀ _ hP.ne']
  ring

end SkeinStructure.TorusLoops.Switch
