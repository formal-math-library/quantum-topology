import Canon.Other.Proofs.Lemmas.Manifold.PL
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max

/-!
# Straightening a rounded corner by a piecewise affine shear

Near a corner with velocities `u` and `u + b` a rounded corner is the graph, in the direction of
`b`, of a rounded hinge. A shear along `b`, supported near the corner, carries a polygon inscribed
in it onto the corner.

## Main results

* `Canon.PLDisc.exists_interpolation`
* `Canon.PLDisc.exists_corner_shear`
-/

noncomputable section

open Set

namespace Canon.PLDisc

/-- Values at finitely many times extend to a piecewise affine function, affine between
neighbouring times and constant beyond the extreme ones, within the same bound. -/
theorem exists_interpolation (S : Finset ℝ) (φ : ℝ → ℝ) :
    ∃ f : ℝ → ℝ, IsPiecewiseAffineOn f univ ∧ (∀ x ∈ S, f x = φ x) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≤ b → (∀ s ∈ S, s ≤ a ∨ b ≤ s) → ∀ t ∈ Icc (0 : ℝ) 1,
        f (a + t * (b - a)) = φ a + t * (φ b - φ a)) ∧
      (∀ M ∈ S, (∀ s ∈ S, s ≤ M) → ∀ x, M ≤ x → f x = φ M) ∧
      (∀ M ∈ S, (∀ s ∈ S, M ≤ s) → ∀ x, x ≤ M → f x = φ M) ∧
      ∀ B, 0 ≤ B → (∀ x ∈ S, |φ x| ≤ B) → ∀ x, |f x| ≤ B := by
  have hconst : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ => c) univ := fun c =>
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ ℝ c) univ).congr
      fun _ _ => rfl
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, hconst 0, by simp, by simp, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, hS, hseg, htop, hbot, hB⟩ := ih
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => φ a, hconst _, by simp, fun x hx y hy _ _ t _ => ?_, by simp, by simp,
        fun B _ h x => h a (by simp)⟩
      rw [Finset.mem_insert, or_iff_left (Finset.notMem_empty _)] at hx hy
      simp [hx, hy]
    obtain ⟨M, hM, hMmax⟩ : ∃ M ∈ S, ∀ s ∈ S, s ≤ M := ⟨S.max' hne, S.max'_mem hne, S.le_max'⟩
    have hMa : M < a := ha M hM
    set c := (φ a - φ M) / (a - M)
    have hlow : ∀ x ≤ M, f x + c * (max 0 (min (x - M) (a - M))) = f x := fun x hx => by
      rw [min_eq_left (by linarith), max_eq_left (by linarith), mul_zero, add_zero]
    have hmid : ∀ x ∈ Icc M a, f x + c * (max 0 (min (x - M) (a - M))) =
        φ M + c * (x - M) := fun x hx => by
      rw [htop M hM hMmax x hx.1, min_eq_left (by linarith [hx.2]),
        max_eq_right (sub_nonneg.2 hx.1)]
    have hca : c * (a - M) = φ a - φ M := div_mul_cancel₀ _ (sub_pos.2 hMa).ne'
    have hhigh : ∀ x, a ≤ x → f x + c * (max 0 (min (x - M) (a - M))) =
        φ a := fun x hx => by
      rw [htop M hM hMmax x (hMa.le.trans hx), min_eq_right (by linarith),
        max_eq_right (sub_pos.2 hMa).le]
      linarith
    refine ⟨fun x => f x + c * (max 0 (min (x - M) (a - M))), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : IsPiecewiseAffineOn (fun x : ℝ => max 0 (min (x - M) (a - M))) univ :=
        (hconst 0).max (((isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ M) univ).congr
            fun x _ => by simp).min (hconst _))
      refine ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
        univ).comp (hf.prodMk h1) (mapsTo_univ _ _)).congr fun x _ => by simp
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hhigh x le_rfl
      · exact (hlow x (hMmax x hx)).trans (hS x hx)
    · intro x hx y hy hxy hgap t ht
      show f (x + t * (y - x)) + c * (max 0 (min (x + t * (y - x) - M) (a - M))) = _
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · rcases Finset.mem_insert.1 hx with rfl | hxS
        · rw [sub_self, mul_zero, add_zero, hhigh x le_rfl, sub_self, mul_zero, add_zero]
        obtain rfl : x = M := le_antisymm (hMmax x hxS) <| by
          rcases hgap M (Finset.mem_insert_of_mem hM) with h | h
          · exact h
          · exact absurd h hMa.not_ge
        rw [hmid _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
        linear_combination t * hca
      · have hyM := hMmax y hyS
        have hxS : x ∈ S := (Finset.mem_insert.1 hx).resolve_left fun e =>
          (hxy.trans hyM).not_gt (e ▸ hMa)
        rw [hlow _ (by nlinarith [ht.2])]
        exact hseg x hxS y hyS hxy (fun s hs => hgap s (Finset.mem_insert_of_mem hs)) t ht
    · intro M' hM' hmax x hx
      obtain rfl : M' = a := le_antisymm
        ((Finset.mem_insert.1 hM').elim le_of_eq fun h => (ha M' h).le)
        (hmax a (Finset.mem_insert_self a S))
      exact hhigh x hx
    · intro M' hM' hmin x hx
      have hM'S : M' ∈ S := (Finset.mem_insert.1 hM').resolve_left fun e =>
        (e ▸ hmin M (Finset.mem_insert_of_mem hM)).not_gt hMa
      refine (hlow x (hx.trans (hMmax M' hM'S))).trans ?_
      exact hbot M' hM'S (fun s hs => hmin s (Finset.mem_insert_of_mem hs)) x hx
    · intro B hB0 hφ x
      show |f x + c * (max 0 (min (x - M) (a - M)))| ≤ B
      rcases le_total x M with hx | hx
      · rw [hlow x hx]; exact hB B hB0 (fun s hs => hφ s (Finset.mem_insert_of_mem hs)) x
      rcases le_total a x with hx' | hx'
      · rw [hhigh x hx']; exact hφ a (Finset.mem_insert_self a S)
      rw [hmid x ⟨hx, hx'⟩]
      have h1 := abs_le.1 (hφ M (Finset.mem_insert_of_mem hM))
      have h2 := abs_le.1 (hφ a (Finset.mem_insert_self a S))
      rw [abs_le]
      rcases le_total 0 c with hc | hc
      · constructor <;> nlinarith [mul_le_mul_of_nonneg_left (show x - M ≤ a - M by linarith) hc]
      · constructor <;>
          nlinarith [mul_le_mul_of_nonpos_left (show x - M ≤ a - M by linarith) hc]

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A shear along the bend `b` straightens a polygon inscribed at the times `S` in the rounded
corner `x ↦ p + x • u + r x • b`, fixing what is away from the corner. -/
theorem exists_corner_shear (p u b : E) (hub : b = 0 ∨ LinearIndependent ℝ ![u, b]) {δ : ℝ}
    (hδ : 0 < δ) {r : ℝ → ℝ} (hr : ∀ x, |max x 0 - r x| ≤ δ) (hlo : r (-δ) = 0) (hhi : r δ = δ)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Icc (-δ) δ) (h0 : (0 : ℝ) ∈ S) (hneg : -δ ∈ S)
    (hpos : δ ∈ S) :
    ∃ g : E → E, IsPiecewiseAffineOn g univ ∧ Function.Injective g ∧
      (∀ z, (‖u‖ + 4 * ‖b‖ + 6) * δ ≤ ‖z - p‖ → g z = z) ∧
      (∀ x y : ℝ, δ ≤ |x| → g (p + x • u + y • b) = p + x • u + y • b) ∧
      ∀ x₀ ∈ S, ∀ x₁ ∈ S, x₀ ≤ x₁ → (∀ s ∈ S, s ≤ x₀ ∨ x₁ ≤ s) → ∀ a ∈ Icc (0 : ℝ) 1,
        g (p + x₀ • u + r x₀ • b + a • ((p + x₁ • u + r x₁ • b) - (p + x₀ • u + r x₀ • b))) =
          p + x₀ • u + max x₀ 0 • b +
            a • ((p + x₁ • u + max x₁ 0 • b) - (p + x₀ • u + max x₀ 0 • b)) := by
  rcases hub with rfl | hind
  · exact ⟨id, (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) univ).congr
      fun _ _ => rfl, Function.injective_id, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩
  -- coordinates along the two vectors
  obtain ⟨A, B, hAu, hAb, hBu, hBb⟩ : ∃ A B : E →L[ℝ] ℝ, A u = 1 ∧ A b = 0 ∧ B u = 0 ∧ B b = 1 := by
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℝ ![u, b]).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hind))
    have e : ∀ c : Fin 2 → ℝ, L (c 0 • u + c 1 • b) = c := fun c => by
      simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using LinearMap.congr_fun hL c
    have e0 : L u = ![1, 0] := by simpa using e ![1, 0]
    have e1 : L b = ![0, 1] := by simpa using e ![0, 1]
    exact ⟨LinearMap.toContinuousLinearMap ((LinearMap.proj 0).comp L),
      LinearMap.toContinuousLinearMap ((LinearMap.proj 1).comp L),
      by simp [e0], by simp [e1], by simp [e0], by simp [e1]⟩
  obtain ⟨f, hf, hfS, hfseg, hftop, hfbot, hfbd⟩ := exists_interpolation S fun x => max x 0 - r x
  have hfδ : ∀ x, |f x| ≤ δ := hfbd δ hδ.le fun x _ => hr x
  have hf0 : ∀ x, δ ≤ |x| → f x = 0 := fun x hx => by
    rcases le_abs.1 hx with h | h
    · rw [hftop δ hpos (fun s hs => (hS hs).2) x h, max_eq_left hδ.le, hhi, sub_self]
    · rw [hfbot (-δ) hneg (fun s hs => (hS hs).1) x (by linarith),
        max_eq_right (by linarith), hlo, sub_self]
  -- the height along `b` above the rounded corner, the rest, and the room left
  let res : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.smulRight u - B.smulRight b
  let co : Fin 3 → E →L[ℝ] ℝ := fun i => (EuclideanSpace.proj i).comp res
  let hgt : E → ℝ := fun z => B (z - p) - (max (A (z - p)) 0 - f (A (z - p)))
  let rest : E → ℝ := fun z => max (max |co 0 (z - p)| |co 1 (z - p)|) |co 2 (z - p)|
  let room : E → ℝ := fun z => max 0 ((2 * δ - |hgt z| - rest z) / 2)
  let σ : E → ℝ := fun z => max (-room z) (min (f (A (z - p))) (room z))
  have hres : ∀ x y : ℝ, res (x • u + y • b) = 0 := fun x y => by
    simp [res, hAu, hAb, hBu, hBb]
  have shift : ∀ (z : E) (s : ℝ), A (z + s • b - p) = A (z - p) ∧
      B (z + s • b - p) = B (z - p) + s ∧ rest (z + s • b) = rest z := fun z s => by
    have e : z + s • b - p = (z - p) + s • b := by module
    have hb0 : res (s • b) = 0 := by simpa using hres 0 s
    refine ⟨by simp [e, hAb], by simp [e, hBb], ?_⟩
    simp only [rest, co, ContinuousLinearMap.comp_apply, e, map_add, hb0, add_zero]
  have hPA : IsPiecewiseAffineOn (fun z => z + σ z • b) univ := by
    have aff : ∀ ℓ : E →L[ℝ] ℝ, IsPiecewiseAffineOn (fun z => ℓ (z - p)) univ := fun ℓ =>
      (isPiecewiseAffineOn_continuousAffineMap
        (ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (ℓ p)) univ).congr
        fun z _ => by simp
    have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : E => c) univ := fun c =>
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) univ).congr
        fun _ _ => rfl
    have lin : ∀ {g₁ g₂ : E → ℝ}, IsPiecewiseAffineOn g₁ univ → IsPiecewiseAffineOn g₂ univ →
        ∀ c₁ c₂ : ℝ, IsPiecewiseAffineOn (fun z => c₁ * g₁ z + c₂ * g₂ z) univ :=
      fun h₁ h₂ c₁ c₂ => ((isPiecewiseAffineOn_continuousAffineMap
        (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
          ).toContinuousAffineMap univ).comp (h₁.prodMk h₂) (mapsTo_univ _ _)).congr
        fun z _ => by simp
    have habs : ∀ {g : E → ℝ}, IsPiecewiseAffineOn g univ →
        IsPiecewiseAffineOn (fun z => |g z|) univ := fun hg =>
      (isPiecewiseAffineOn_abs univ).comp hg (mapsTo_univ _ _)
    have hfA : IsPiecewiseAffineOn (fun z => f (A (z - p))) univ :=
      hf.comp (aff A) (mapsTo_univ _ _)
    have hh : IsPiecewiseAffineOn hgt univ :=
      (lin (aff B) (lin ((aff A).max (hc 0)) hfA (-1) 1) 1 1).congr
        fun z _ => by simp only [hgt]; ring
    have hrest : IsPiecewiseAffineOn rest univ :=
      ((habs (aff (co 0))).max (habs (aff (co 1)))).max (habs (aff (co 2)))
    have hroom : IsPiecewiseAffineOn room univ :=
      (hc 0).max ((lin (lin (hc (2 * δ)) (habs hh) 1 (-1)) hrest (1 / 2) (-(1 / 2))).congr
        fun z _ => by ring)
    have hσ : IsPiecewiseAffineOn σ univ :=
      ((lin hroom (hc 0) (-1) 0).congr fun z _ => by ring).max (hfA.min hroom)
    exact ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight b
        ).toContinuousAffineMap univ).comp
      ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) univ).prodMk hσ)
      (mapsTo_univ _ _)).congr fun z _ => by simp
  have hlip : ∀ z s, |σ (z + s • b) - σ z| ≤ |s| / 2 := fun z s => by
    obtain ⟨hA', hB', hrest'⟩ := shift z s
    have hh : |hgt (z + s • b) - hgt z| ≤ |s| := by
      simp only [hgt, hA', hB']
      exact le_of_eq (congrArg _ (by ring))
    have hroom : |room (z + s • b) - room z| ≤ |s| / 2 := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by simp [div_nonneg (abs_nonneg s) zero_le_two]) ?_)
      rw [hrest']
      have := abs_abs_sub_abs_le_abs_sub (hgt z) (hgt (z + s • b))
      rw [abs_sub_comm (hgt z)] at this
      rw [show (2 * δ - |hgt (z + s • b)| - rest z) / 2 - (2 * δ - |hgt z| - rest z) / 2 =
        (|hgt z| - |hgt (z + s • b)|) / 2 by ring, abs_div, abs_two]
      linarith
    simp only [σ, hA']
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rwa [neg_sub_neg, abs_sub_comm]
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
        (by simp [div_nonneg (abs_nonneg s) zero_le_two]) hroom)
  refine ⟨fun z => z + σ z • b, hPA, fun z z' e => ?_, fun z hz => ?_, fun x y hx => ?_, ?_⟩
  · have e' : z' = z + (σ z - σ z') • b := by linear_combination (norm := module) e.symm
    have := hlip z (σ z - σ z')
    rw [← e', abs_sub_comm] at this
    have h0 : σ z - σ z' = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg (σ z - σ z')])
      (abs_nonneg _))
    rw [e', h0, zero_smul, add_zero]
  · -- away from the corner
    suffices σ z = 0 by simp [this]
    set x := A (z - p)
    rcases le_or_gt δ |x| with hx | hx
    · show max (-room z) (min (f x) (room z)) = 0
      rw [hf0 _ hx, min_eq_left (le_max_left _ _), max_eq_right (neg_nonpos.2 (le_max_left _ _))]
    rcases le_or_gt ((2 * δ - |hgt z| - rest z) / 2) 0 with hroom | hroom
    · simp [σ, room, max_eq_left hroom]
    exfalso
    have hrest0 : 0 ≤ rest z := (abs_nonneg _).trans (le_max_right _ _)
    have hy : |B (z - p)| < 4 * δ := by
      have h1 : |hgt z| < 2 * δ := by linarith
      have h2 := abs_lt.1 h1
      have h3 := abs_le.1 (hfδ x)
      have h4 := abs_lt.1 hx
      simp only [hgt] at h2
      have h5 : max x 0 < δ ∧ 0 ≤ max x 0 := ⟨max_lt h4.2 hδ, le_max_right _ _⟩
      rw [abs_lt]
      constructor <;> linarith
    have hres2 : ‖res (z - p)‖ ≤ 6 * δ := by
      have hco : ∀ i, |co i (z - p)| ≤ 2 * δ := fun i => by
        have h1 : rest z ≤ 2 * δ := by linarith [abs_nonneg (hgt z)]
        fin_cases i
        · exact ((le_max_left _ _).trans (le_max_left _ _)).trans h1
        · exact ((le_max_right _ _).trans (le_max_left _ _)).trans h1
        · exact (le_max_right _ _).trans h1
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsq : ∀ i, (co i (z - p)) ^ 2 ≤ (2 * δ) ^ 2 := fun i =>
        sq_le_sq' (abs_le.1 (hco i)).1 (abs_le.1 (hco i)).2
      have h1 := hsq 0
      have h2 := hsq 1
      have h3 := hsq 2
      simp only [co, ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h1 h2 h3
      nlinarith
    have hdec : z - p = x • u + B (z - p) • b + res (z - p) := by simp [res, x]
    have hn : ‖z - p‖ ≤ |x| * ‖u‖ + |B (z - p)| * ‖b‖ + 6 * δ := by
      conv_lhs => rw [hdec]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have hb0 : b ≠ 0 := fun e => by simp [e] at hBb
    nlinarith [norm_nonneg u, norm_pos_iff.2 hb0,
      mul_le_mul_of_nonneg_right hx.le (norm_nonneg u),
      mul_lt_mul_of_pos_right hy (norm_pos_iff.2 hb0)]
  · have hA' : A (p + x • u + y • b - p) = x := by
      rw [show p + x • u + y • b - p = x • u + y • b by module]; simp [hAu, hAb]
    suffices σ (p + x • u + y • b) = 0 by simp [this]
    show max (-room _) (min (f (A (p + x • u + y • b - p))) (room _)) = 0
    rw [hA', hf0 x hx, min_eq_left (le_max_left _ _),
      max_eq_right (neg_nonpos.2 (le_max_left _ _))]
  · intro x₀ h₀ x₁ h₁ hle hgap a ha
    set x := x₀ + a * (x₁ - x₀)
    have hkink : max x 0 = max x₀ 0 + a * (max x₁ 0 - max x₀ 0) := by
      rcases hgap 0 h0 with h | h
      · rw [max_eq_left h, max_eq_left (h.trans hle),
          max_eq_left (show 0 ≤ x by nlinarith [ha.1])]
      · rw [max_eq_right h, max_eq_right (hle.trans h),
          max_eq_right (show x ≤ 0 by nlinarith [ha.2]), sub_self, mul_zero, add_zero]
    have hfx := hfseg x₀ h₀ x₁ h₁ hle hgap a ha
    change f x = _ at hfx
    set z := p + x₀ • u + r x₀ • b + a • ((p + x₁ • u + r x₁ • b) - (p + x₀ • u + r x₀ • b))
    have hz : z - p = x • u + (max x 0 - f x) • b := by
      rw [hkink, hfx]; simp only [z, x]; module
    have hA' : A (z - p) = x := by simp [hz, hAu, hAb]
    have hB' : B (z - p) = max x 0 - f x := by simp [hz, hBu, hBb]
    have hrest' : rest z = 0 := by
      simp only [rest, co, ContinuousLinearMap.comp_apply, hz, hres, map_zero, abs_zero, max_self]
    have hroom' : room z = δ := by
      simp only [room, hgt, hA', hB', hrest', sub_self, abs_zero, sub_zero]
      rw [max_eq_right (by linarith)]; ring
    have hσ : σ z = f x := by
      obtain ⟨hl, hh⟩ := abs_le.1 (hfδ x)
      simp only [σ, hA', hroom']
      rw [min_eq_left hh, max_eq_right hl]
    show z + σ z • b = _
    rw [hσ, hfx]
    simp only [z]
    module

end Canon.PLDisc
