/-
Rules for functions on the product of the line with a three-manifold that converge exponentially.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.VonNeumann.Modular.Kernel

/-!
# Rules for sections with ends

Functions on the product of the line with a closed three-manifold that are constant for large times
converge exponentially, and so do sums with functions that decay.

## Main results

* `SeibergWitten.VortexSurface.hasEnd_of_eq`: functions that are constant for large times.
* `SeibergWitten.VortexSurface.HasEnd.add`: sums with functions that decay.
* `SeibergWitten.VortexSurface.integrable_norm_sq_of_decay`: they are square integrable.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Derivatives vanish where the function does. -/
theorem pathDerivs_eq_zero {f : ℝ → Y → V} {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
    (h : ∀ p ∈ Ω, f p.1 p.2 = 0) (l : List (Fin 4)) : ∀ p ∈ Ω, pathDerivs e f l p.1 p.2 = 0 := by
  induction l with
  | nil => exact h
  | cons k l ih =>
    intro p hp
    have h1 := pathDeriv_congr (e := e) (g := fun _ _ => (0 : V))
      ((hΩ.eventually_mem hp).mono ih)
    refine (congrFun h1 (unit k)).trans ?_
    have h2 (i : Fin 3) : frameDeriv e i (fun _ => (0 : V)) p.2 = 0 := by
      simp only [frameDeriv, mfderiv_const]
      rfl
    simp [VortexSurface.pathDeriv, h2]

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- Derivatives commute with linear maps. -/
theorem pathDerivs_clm (L : V →L[ℝ] W) {f : ℝ → Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2) (l : List (Fin 4)) :
    pathDerivs e (fun t y => L (f t y)) l = fun t y => L (pathDerivs e f l t y) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    funext t y
    rw [pathDerivs, ih]
    have h := pathDeriv_comp (e := e) (g := L)
      ((contMDiff_pathDerivs he hf l).mdifferentiableAt (x := (t, y)) (by simp)) L.differentiableAt
      (unit k)
    rwa [L.fderiv] at h

/-- **Sums with functions that decay** converge exponentially. -/
theorem HasEnd.add {x : Y → ℍ[ℝ]} {σ η : ℝ → Y → ℍ[ℝ]} (h : HasEnd e x σ)
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hd : ∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e η l t y‖ ≤ B * Real.exp (-(δ * |t|))) :
    HasEnd e x fun t y => σ t y + η t y := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', hd⟩ := hd
  refine ⟨min δ δ', lt_min hδ hδ', fun l => ?_⟩
  obtain ⟨C, hC⟩ := h l
  obtain ⟨B, hB⟩ := hd l
  refine ⟨|C| + |B|, fun t ht y => ?_⟩
  have h1 : (fun s z => σ s z + η s z - x z) = fun s z => (σ s z - x z) + η s z := by
    funext s z
    abel
  rw [h1, pathDerivs_add he (hσ.sub (hx.comp contMDiff_snd)) hη, add_mul]
  have hB' := hB t y
  rw [abs_of_nonneg ht] at hB'
  refine (norm_add_le _ _).trans (add_le_add ((hC t ht y).trans ?_) (hB'.trans ?_)) <;>
    gcongr <;> first | exact le_abs_self _ | exact min_le_left _ _ | exact min_le_right _ _

omit he [IsManifold (𝓡 3) ∞ Y] in
/-- Functions that decay are bounded. -/
theorem exists_norm_le_of_decay {f : ℝ → Y → V} {l : List (Fin 4)}
    (hd : ∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e f l t y‖ ≤ B * Real.exp (-(δ * |t|))) :
    ∃ B, ∀ t y, ‖pathDerivs e f l t y‖ ≤ B := by
  obtain ⟨δ, hδ, h⟩ := hd
  obtain ⟨B, hB⟩ := h l
  have h1 (t : ℝ) : Real.exp (-(δ * |t|)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact ⟨|B|, fun t p => (hB t p).trans ((mul_le_mul_of_nonneg_right (le_abs_self B)
    (Real.exp_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg B) (h1 t)))⟩

variable [CompactSpace Y]

/-- **Functions that are constant for large times** converge exponentially. -/
theorem hasEnd_of_eq {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {R : ℝ}
    (hR : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t → ∀ y, σ (s * t) y = σ (s * R) y) :
    HasEnd e (σ R) σ := by
  refine ⟨1, one_pos, fun l => ?_⟩
  obtain ⟨B, hB⟩ := exists_norm_pathDerivs_le he (f := fun t y => σ t y - σ R y)
    (hσ.sub ((IsSmoothFunctionFamily.contMDiff hσ R).comp contMDiff_snd))
    (fun s hs t ht y => by rw [hR s hs t ht y]) l
  refine ⟨|B| * Real.exp R, fun t ht y => ?_⟩
  rcases le_or_gt t R with h | h
  · refine ((hB t y).trans (le_abs_self B)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp (by linarith))
  · rw [pathDerivs_eq_zero (Ω := {p : ℝ × Y | R < p.1}) (isOpen_lt continuous_const continuous_fst)
      (fun p hp => ?_) l (t, y) h, norm_zero]
    · positivity
    · have h1 := hR 1 (by simp) p.1 (le_of_lt hp) p.2
      rw [one_mul, one_mul] at h1
      exact sub_eq_zero.2 h1

/-- Functions that are constant for large times converge exponentially at both ends, also after
the addition of functions that decay. -/
theorem hasEnd_add_of_eq {σ z : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → V}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2) {R : ℝ}
    (hz : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t → σ (s * t) = z s)
    (hd : ∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e f l t y‖ ≤ B * Real.exp (-(δ * |t|)))
    (L : V →L[ℝ] ℍ[ℝ]) : HasEnd e (z 1) (fun t y => σ t y + L (f t y)) ∧
      HasEnd e (z (-1)) fun t y => σ (-t) y + L (f (-t) y) := by
  have key {σ z : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → V}
      (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
      (hz : ∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, R ≤ t → σ (s * t) = z s)
      (hd : ∃ δ > 0, ∀ l, ∃ B, ∀ t y, ‖pathDerivs e f l t y‖ ≤ B * Real.exp (-(δ * |t|))) :
      HasEnd e (z 1) fun t y => σ t y + L (f t y) := by
    have h1 : HasEnd e (σ R) σ :=
      hasEnd_of_eq he hσ fun s hs t ht y => by rw [hz s hs t ht, hz s hs R le_rfl]
    have h2 := hz 1 (by simp) R le_rfl
    rw [one_mul] at h2
    rw [← h2]
    obtain ⟨δ, hδ, hd⟩ := hd
    refine h1.add he (IsSmoothFunctionFamily.contMDiff hσ R) hσ (L.contMDiff.comp hf)
      ⟨δ, hδ, fun l => ?_⟩
    obtain ⟨B, hB⟩ := hd l
    refine ⟨‖L‖ * B, fun t y => ?_⟩
    rw [pathDerivs_clm he L hf, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB t y) (norm_nonneg L))
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨δ, hδ, hd'⟩ := hd
  refine ⟨key hσ hf hz ⟨δ, hδ, hd'⟩, key (σ := fun t => σ (-t)) (z := fun s => z (-s))
    (f := fun t => f (-t)) (hσ.comp h1) (hf.comp h1) (fun s hs t ht => ?_) ⟨δ, hδ, fun l => ?_⟩⟩
  · rw [← neg_mul]
    exact hz (-s) (by rcases hs with rfl | rfl <;> simp) t ht
  · obtain ⟨B, hB⟩ := hd' l
    refine ⟨B, fun t y => ?_⟩
    rw [norm_pathDerivs_neg_time he hf, ← abs_neg t]
    exact hB (-t) y

variable [MeasurableSpace Y] [BorelSpace Y]

omit [NormedSpace ℝ V] in
/-- **Functions that decay are square integrable.** -/
theorem integrable_norm_sq_of_decay {f : ℝ → Y → V} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    {δ B : ℝ} (hδ : 0 < δ) (h : ∀ t y, ‖f t y‖ ≤ B * Real.exp (-(δ * |t|))) :
    Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h1 := (TomitaTakesaki.integrable_exp_neg_abs (c := 2 * δ) (by positivity)).comp_fst
    (frameVolume e)
  refine (h1.const_mul (B ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable (.of_forall fun p => ?_)
  refine (Real.norm_of_nonneg (by positivity)).trans_le
    ((pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2).trans_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

end SeibergWitten.VortexSurface
