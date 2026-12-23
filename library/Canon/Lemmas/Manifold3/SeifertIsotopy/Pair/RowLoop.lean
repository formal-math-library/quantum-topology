/-
A loop round two points of a row of squares is null when both edges of the row are.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The loop round two squares of a periodic row

A map of the row `[0, P] × [0, 1]` less an ellipse about the centres of its first two squares,
periodic at the two ends, carries the ellipse to a null-homotopic loop as soon as the two long
edges of the row go into the image of a closed disc by maps that close up in it: the edges shrink
in the disc, and what is left is an arc run there and back.

## Main definitions

* `Manifold3.SeifertIsotopy.bandGauge`: the quadratic form of the ellipse.

## Main results

* `Manifold3.SeifertIsotopy.nullhomotopic_rowLoop`
-/

open Set Function Topology Metric
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The form of the ellipse about `(1, 1/2)` with half axes `3/4` and `1/4`. -/
def bandGauge (z : ℝ × ℝ) : ℝ :=
  (4 / 3 * (z.1 - 1)) ^ 2 + (4 * (z.2 - 1 / 2)) ^ 2

theorem continuous_bandGauge : Continuous bandGauge := by
  unfold bandGauge
  fun_prop

/-- The ellipse. -/
def bandPoint (u : Circle) : ℝ × ℝ :=
  (1 + 3 / 4 * (u : ℂ).re, 1 / 2 + 1 / 4 * (u : ℂ).im)

theorem continuous_bandPoint : Continuous bandPoint := by
  unfold bandPoint
  fun_prop

theorem injective_bandPoint : Injective bandPoint := fun u v h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [bandPoint] at h1 h2
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

theorem range_bandPoint : range bandPoint = {z | bandGauge z = 1} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    have h := Complex.normSq_apply (u : ℂ)
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe] at h
    show bandGauge _ = 1
    simp only [bandGauge, bandPoint]
    nlinarith
  · intro hz
    simp only [bandGauge, mem_ofPred_eq] at hz
    have hn : ‖(⟨4 / 3 * (z.1 - 1), 4 * (z.2 - 1 / 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      linarith
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, by ext <;> simp [bandPoint] <;> ring⟩

/-- The bounds of the filled ellipse. -/
theorem abs_le_of_bandGauge_le {z : ℝ × ℝ} (h : bandGauge z ≤ 1) :
    |z.1 - 1| ≤ 3 / 4 ∧ |z.2 - 1 / 2| ≤ 1 / 4 := by
  simp only [bandGauge] at h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

variable {X : Type*} [TopologicalSpace X]

/-- **The loop round two squares is null** when the row is periodic and both its edges shrink in
a disc. -/
theorem nullhomotopic_rowLoop {P : ℝ} (hP : 2 ≤ P) {f : ℝ × ℝ → X}
    (hf : ContinuousOn f ((Icc 0 P ×ˢ Icc 0 1) ∩ {z | 1 ≤ bandGauge z}))
    (hper : ∀ y ∈ Icc (0 : ℝ) 1, f (P, y) = f (0, y)) (Δ : C(closedBall (0 : ℂ) 1, X))
    (β τ : C(ℝ, closedBall (0 : ℂ) 1)) (hβ : ∀ x ∈ Icc 0 P, Δ (β x) = f (x, 0))
    (hτ : ∀ x ∈ Icc 0 P, Δ (τ x) = f (x, 1)) (hβP : β P = β 0) (hτP : τ P = τ 0)
    (g : C(Circle, X)) (hg : ∀ u, g u = f (bandPoint u)) : g.Nullhomotopic := by
  set R : Set (ℝ × ℝ) := Icc 0 P ×ˢ Icc 0 1
  set K : Set (ℝ × ℝ) := R ∩ {z | 1 ≤ bandGauge z}
  -- the size of the ellipse in the row
  let v : Circle → ℝ × ℝ := fun u => (3 / 4 * (u : ℂ).re, 1 / 4 * (u : ℂ).im)
  let m : Circle → ℝ := fun u => max (2 * |(v u).2|) (max ((v u).1 / (P - 1)) (-(v u).1))
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have h := Complex.normSq_apply (u : ℂ)
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe] at h
    nlinarith
  have hP1 : 0 < P - 1 := by linarith
  have hm0 : ∀ u, 0 < m u := fun u => by
    rcases eq_or_ne (v u).2 0 with h | h
    · have him : (u : ℂ).im = 0 := by simp only [v] at h; linarith
      rcases lt_or_ge 0 (v u).1 with h1 | h1
      · exact lt_max_of_lt_right (lt_max_of_lt_left (div_pos h1 hP1))
      · refine lt_max_of_lt_right (lt_max_of_lt_right (neg_pos.2 (lt_of_le_of_ne h1 fun h0 => ?_)))
        have hre : (u : ℂ).re = 0 := by simp only [v] at h0; linarith
        have := hu u
        rw [hre, him] at this
        norm_num at this
    · exact lt_max_of_lt_left (by positivity)
  have hm1 : ∀ u, m u ≤ 1 := fun u => by
    have := hu u
    have h1 : |(u : ℂ).re| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h2 : |(u : ℂ).im| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [v]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    · rw [div_le_one hP1]
      simp only [v]; linarith
    · simp only [v]; linarith
  let γ : ℝ → Circle → ℝ × ℝ := fun c u => (1 + c * (v u).1, 1 / 2 + c * (v u).2)
  have hγR : ∀ c u, 0 ≤ c → c * m u ≤ 1 → γ c u ∈ R := fun c u hc h => by
    have h2 : |c * (v u).2| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hc]
      nlinarith [le_max_left (2 * |(v u).2|) (max ((v u).1 / (P - 1)) (-(v u).1))]
    have h1a : c * (v u).1 ≤ P - 1 := by
      have : (v u).1 / (P - 1) ≤ m u := le_max_of_le_right (le_max_left _ _)
      rw [div_le_iff₀ hP1] at this
      nlinarith
    have h1b : -1 ≤ c * (v u).1 := by
      have : -(v u).1 ≤ m u := le_max_of_le_right (le_max_right _ _)
      nlinarith
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    exact ⟨⟨by simp [γ]; linarith, by simp [γ]; linarith⟩,
      ⟨by simp [γ]; linarith, by simp [γ]; linarith⟩⟩
  have hγK : ∀ c u, 1 ≤ c → c * m u ≤ 1 → γ c u ∈ K := fun c u hc h => by
    refine ⟨hγR c u (by linarith) h, ?_⟩
    have e : bandGauge (γ c u) = c ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) := by
      simp only [bandGauge, γ, v]; ring
    show 1 ≤ bandGauge _
    rw [e, hu u]
    nlinarith
  have hvc : Continuous v := by fun_prop
  have hmc : Continuous m := by fun_prop
  let c : I → Circle → ℝ := fun s u => (1 - (s : ℝ)) + (s : ℝ) * (m u)⁻¹
  have hcc : Continuous fun p : I × Circle => c p.1 p.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((hmc.comp continuous_snd).inv₀ fun p => (hm0 p.2).ne'))
  have hγc : ∀ {Y : Type} [TopologicalSpace Y] {a : Y → ℝ} {b : Y → Circle}, Continuous a →
      Continuous b → Continuous fun y => γ (a y) (b y) := fun ha hb => by
    exact (continuous_const.add (ha.mul (continuous_fst.comp (hvc.comp hb)))).prodMk
      (continuous_const.add (ha.mul (continuous_snd.comp (hvc.comp hb))))
  have hinv : ∀ u, 1 ≤ (m u)⁻¹ := fun u => one_le_inv_iff₀.2 ⟨hm0 u, hm1 u⟩
  have hc1 : ∀ s u, 1 ≤ c s u ∧ c s u * m u ≤ 1 := fun s u => by
    have hs := s.2.1; have hs' := s.2.2
    refine ⟨by simp only [c]; nlinarith [hinv u], ?_⟩
    simp only [c, add_mul, mul_assoc, inv_mul_cancel₀ (hm0 u).ne']
    nlinarith [hm1 u]
  -- the edge of the row, and its squeeze onto the edges of the thirds
  let η : Circle → ℝ × ℝ := fun u => γ (m u)⁻¹ u
  have hηc : Continuous η := hγc (hmc.inv₀ fun u => (hm0 u).ne') continuous_id
  have hηR : ∀ u, η u ∈ R := fun u =>
    hγR _ u (inv_nonneg.2 (hm0 u).le) (inv_mul_cancel₀ (hm0 u).ne').le
  have hedge : ∀ u, (η u).2 = 0 ∨ (η u).2 = 1 ∨ (η u).1 = 0 ∨ (η u).1 = P := fun u => by
    have hk : (m u)⁻¹ * m u = 1 := inv_mul_cancel₀ (hm0 u).ne'
    rcases max_cases (2 * |(v u).2|) (max ((v u).1 / (P - 1)) (-(v u).1)) with ⟨e, -⟩ | ⟨e, -⟩
    · replace hk : (m u)⁻¹ * (2 * |(v u).2|) = 1 := by rw [← e]; exact hk
      rcases abs_cases (v u).2 with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hk
      · exact Or.inr (Or.inl (by simp only [η, γ]; linarith))
      · exact Or.inl (by simp only [η, γ]; linarith)
    · rcases max_cases ((v u).1 / (P - 1)) (-(v u).1) with ⟨e', -⟩ | ⟨e', -⟩
      · replace hk : (m u)⁻¹ * ((v u).1 / (P - 1)) = 1 := by rw [← e', ← e]; exact hk
        rw [mul_div, div_eq_iff hP1.ne'] at hk
        exact Or.inr (Or.inr (Or.inr (by simp only [η, γ]; linarith)))
      · replace hk : (m u)⁻¹ * (-(v u).1) = 1 := by rw [← e', ← e]; exact hk
        exact Or.inr (Or.inr (Or.inl (by simp only [η, γ]; linarith)))
  let ρ : ℝ → ℝ := fun y => max 0 (min 1 (3 * y - 1))
  have hρ : ∀ y, ρ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hKedge : ∀ z ∈ R, (z.2 = 0 ∨ z.2 = 1 ∨ z.1 = 0 ∨ z.1 = P) → z ∈ K := fun z hz h => by
    refine ⟨hz, ?_⟩
    show 1 ≤ bandGauge z
    simp only [bandGauge]
    rcases h with h | h | h | h <;> rw [h] <;> nlinarith [hz.1.1, hz.1.2]
  let q : I → Circle → ℝ × ℝ := fun s u =>
    ((η u).1, (1 - (s : ℝ)) * (η u).2 + (s : ℝ) * ρ (η u).2)
  have hqK : ∀ s u, q s u ∈ K := fun s u => by
    have hs := s.2.1; have hs' := s.2.2
    have h := hηR u
    have hy : (q s u).2 ∈ Icc (0 : ℝ) 1 := by
      have := hρ (η u).2
      simp only [q]
      exact ⟨by nlinarith [h.2.1, this.1], by nlinarith [h.2.2, this.2]⟩
    refine hKedge _ ⟨h.1, hy⟩ ?_
    rcases hedge u with e | e | e | e
    · exact Or.inl (by norm_num [q, e, ρ])
    · exact Or.inr (Or.inl (by simp only [q, e, ρ]; norm_num))
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  -- the map of the whole row
  let cl : ℝ → ℝ := fun x => max 0 (min P x)
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) P := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let sh : C(ℝ, closedBall (0 : ℂ) 1) → ℝ → ℝ → closedBall (0 : ℂ) 1 := fun b x w =>
    ⟨(1 - projIcc (0 : ℝ) 1 zero_le_one w : ℝ) • (b (cl x) : ℂ) +
      (projIcc (0 : ℝ) 1 zero_le_one w : ℝ) • (b 0 : ℂ),
      convex_closedBall (0 : ℂ) 1 (b _).2 (b _).2
        (sub_nonneg.2 (projIcc _ _ zero_le_one w).2.2) (projIcc _ _ zero_le_one w).2.1
        (sub_add_cancel _ _)⟩
  let mid : ℝ × ℝ → X := fun z => f (0, ρ z.2)
  have h0K : ∀ y ∈ Icc (0 : ℝ) 1, ((0 : ℝ), y) ∈ K := fun y hy =>
    hKedge _ ⟨⟨le_rfl, by linarith⟩, hy⟩ (Or.inr (Or.inr (Or.inl rfl)))
  have hmidc : Continuous mid :=
    hf.comp_continuous (by fun_prop) fun z => h0K _ (hρ _)
  have hshc : ∀ b, Continuous fun p : ℝ × ℝ => Δ (sh b p.1 p.2) := fun b => by
    refine Δ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  let G : ℝ × ℝ → X := fun z =>
    if z.2 ≤ 1 / 3 then Δ (sh β z.1 (3 * z.2))
    else if z.2 ≤ 2 / 3 then mid z else Δ (sh τ z.1 (3 - 3 * z.2))
  have hsh1 : ∀ b x w, 1 ≤ w → sh b x w = b 0 := fun b x w hw => Subtype.ext <| by
    simp [sh, projIcc_of_right_le zero_le_one hw]
  have hsh0 : ∀ b x, sh b x 0 = b (cl x) := fun b x => Subtype.ext <| by simp [sh]
  have hshP : ∀ (b : C(ℝ, closedBall (0 : ℂ) 1)) x w, b (cl x) = b 0 → sh b x w = b 0 :=
    fun b x w hb => Subtype.ext <| by
      show (1 - (projIcc (0 : ℝ) 1 zero_le_one w : ℝ)) • (b (cl x) : ℂ) + _ = _
      rw [hb, ← add_smul, sub_add_cancel, one_smul]
  have hGc : Continuous G := by
    refine Continuous.if_le
      ((hshc β).comp (g := fun p => Δ (sh β p.1 p.2)) (f := fun z : ℝ × ℝ => (z.1, 3 * z.2))
        (by fun_prop)) ?_ continuous_snd continuous_const fun z hz => ?_
    · refine Continuous.if_le hmidc ((hshc τ).comp (g := fun p => Δ (sh τ p.1 p.2))
        (f := fun z : ℝ × ℝ => (z.1, 3 - 3 * z.2)) (by fun_prop)) continuous_snd continuous_const
        fun z hz => ?_
      have : ρ z.2 = 1 := by rw [hz]; norm_num [ρ]
      rw [show mid z = f (0, 1) by simp [mid, this], hsh1 _ _ _ (by linarith),
        hτ 0 ⟨le_rfl, by linarith⟩]
    · have h2 : z.2 ≤ 2 / 3 := by linarith
      have : ρ z.2 = 0 := by rw [hz]; norm_num [ρ]
      rw [if_pos h2, show mid z = f (0, 0) by simp [mid, this], hsh1 _ _ _ (by linarith),
        hβ 0 ⟨le_rfl, by linarith⟩]
  have hcl0 : cl 0 = 0 := by simp [cl, show min P 0 = 0 from min_eq_right (by linarith)]
  have hclP : cl P = P := by simp [cl, show (0 : ℝ) ≤ P by linarith]
  have hGf : ∀ u, G (η u) = f (q 1 u) := by
    intro u
    have hq : q 1 u = ((η u).1, ρ (η u).2) := by simp [q]
    rw [hq]
    have h := hηR u
    have hx : cl (η u).1 = (η u).1 := by
      simp [cl, h.1.1, h.1.2]
    have side : ((η u).1 = 0 ∨ (η u).1 = P) → G (η u) = f ((η u).1, ρ (η u).2) := fun e => by
      have hb : β (cl (η u).1) = β 0 := by rcases e with e | e <;> simp [e, hcl0, hclP, hβP]
      have ht : τ (cl (η u).1) = τ 0 := by rcases e with e | e <;> simp [e, hcl0, hclP, hτP]
      have hf0 : f ((η u).1, ρ (η u).2) = f (0, ρ (η u).2) := by
        rcases e with e | e <;> rw [e]
        exact hper _ (hρ _)
      rw [hf0]
      simp only [G, mid]
      split_ifs with a b
      · rw [hshP β _ _ hb, hβ 0 ⟨le_rfl, by linarith⟩]
        congr 2
        simp [ρ, show min (1 : ℝ) (3 * (η u).2 - 1) ≤ 0 from (min_le_right _ _).trans (by linarith)]
      · rfl
      · rw [hshP τ _ _ ht, hτ 0 ⟨le_rfl, by linarith⟩]
        congr 2
        simp [ρ, min_eq_left (show (1 : ℝ) ≤ 3 * (η u).2 - 1 by linarith)]
    rcases hedge u with e | e | e | e
    · simp only [G, e]
      norm_num [ρ]
      rw [hsh0, hx]
      exact hβ _ h.1
    · simp only [G, e]
      norm_num [ρ]
      rw [hsh0, hx]
      exact hτ _ h.1
    · exact side (Or.inl e)
    · exact side (Or.inr e)
  -- the three homotopies
  let g₁ : C(Circle, X) := ⟨fun u => f (η u), hf.comp_continuous hηc fun u =>
    hKedge _ (hηR u) (hedge u)⟩
  let g₂ : C(Circle, X) := ⟨fun u => G (η u), hGc.comp hηc⟩
  have H1 : g.Homotopic g₁ := ⟨
    { toFun := fun p => f (γ (c p.1 p.2) p.2)
      continuous_toFun := hf.comp_continuous (hγc hcc continuous_snd) fun p =>
        hγK _ _ (hc1 _ _).1 (hc1 _ _).2
      map_zero_left := fun u => by
        simp [c, γ, hg, bandPoint, v]
      map_one_left := fun u => by simp [c, η, g₁] }⟩
  have H2 : g₁.Homotopic g₂ := ⟨
    { toFun := fun p => f (q p.1 p.2)
      continuous_toFun := hf.comp_continuous (by fun_prop) fun p => hqK _ _
      map_zero_left := fun u => by simp [q, g₁]
      map_one_left := fun u => by simp [g₂, hGf] }⟩
  have H3 : g₂.Homotopic (ContinuousMap.const Circle (G (1, 1 / 2))) := ⟨
    { toFun := fun p => G (γ ((1 - (p.1 : ℝ)) * (m p.2)⁻¹) p.2)
      continuous_toFun := hGc.comp (hγc ((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).mul ((hmc.comp continuous_snd).inv₀ fun p => (hm0 p.2).ne'))
        continuous_snd)
      map_zero_left := fun u => by simp [g₂, η]
      map_one_left := fun u => by simp [γ] }⟩
  exact ⟨_, H1.trans (H2.trans H3)⟩

end Manifold3.SeifertIsotopy

end
