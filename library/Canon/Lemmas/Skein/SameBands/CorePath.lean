/-
Moving one embedded closed curve inside a set.
-/
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps

/-!
# Moving one embedded closed curve inside a set

To join the cores of two parametrisations of the same bands by a family of core systems
(`Skein.Fibred.IsCoreFamily`) we move one core at a time, inside an open set which contains its
band and misses the other bands.  This file holds the bookkeeping for one moving curve.

## Main definitions

* `Skein.IsCoreLoop I V c`: the curve `c : ℝ → M` is an embedded closed curve of period `2π` in
  the interior of `M`, inside the set `V`.
* `Skein.IsCorePath I V c`: the curves `c u`, for `0 ≤ u ≤ 1`, form a smooth family of such
  curves.

## Main results

* `Skein.IsCorePath.comp`, `Skein.IsCorePath.trans`, `Skein.IsCorePath.mono`: change of the
  parameter of the family, concatenation, and a larger set.
* `Skein.isCorePath_comp`: the image of a family of immersed plane or space curves under a map
  which is an immersion along them.
* `Skein.isCoreFamily_of_isCorePath`: moving curves inside pairwise disjoint sets form a family
  of core systems.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The curve `c : ℝ → M` is an **embedded closed curve** of period `2π` inside `V`: it has
period `2π` and nowhere vanishing velocity, two of its points coincide only at parameters
differing by a multiple of `2π`, and its points are interior points of `M` in `V`. -/
def IsCoreLoop (I : ModelWithCorners ℝ E H) (V : Set M) (c : ℝ → M) : Prop :=
  (∀ s, c (s + 2 * Real.pi) = c s) ∧
  (∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I c s)) ∧
  (∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k * (2 * Real.pi)) ∧
  ∀ s, I.IsInteriorPoint (c s) ∧ c s ∈ V

/-- The curves `c u`, for `0 ≤ u ≤ 1`, form a smooth family of embedded closed curves of period
`2π` inside `V`: the map `(u, s) ↦ c u s` is smooth and every `c u` with `u` in `[0, 1]` is an
embedded closed curve inside `V`. -/
def IsCorePath (I : ModelWithCorners ℝ E H) (V : Set M) (c : ℝ → ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => c q.1 q.2) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, IsCoreLoop I V (c u)

variable {V W : Set M}

/-- An embedded closed curve inside `V` is one inside every larger set. -/
theorem IsCoreLoop.mono {c : ℝ → M} (hc : IsCoreLoop I V c) (hVW : V ⊆ W) : IsCoreLoop I W c :=
  ⟨hc.1, hc.2.1, hc.2.2.1, fun s => ⟨(hc.2.2.2 s).1, hVW (hc.2.2.2 s).2⟩⟩

namespace IsCorePath

variable {c c' : ℝ → ℝ → M}

/-- A family of embedded closed curves inside `V` is one inside every larger set. -/
theorem mono (hc : IsCorePath I V c) (hVW : V ⊆ W) : IsCorePath I W c :=
  ⟨hc.1, fun u hu => (hc.2 u hu).mono hVW⟩

/-- A family of embedded closed curves reparametrised by a smooth map that carries the parameter
interval `[0, 1]` into itself is a family of embedded closed curves. -/
theorem comp (hc : IsCorePath I V c) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h01 : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1) : IsCorePath I V fun u => c (φ u) := by
  refine ⟨?_, fun u hu => hc.2 _ (h01 u hu)⟩
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (φ q.1, q.2) :=
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  exact hc.1.comp h

/-- **Concatenation of families of embedded closed curves.**  If a family ends where a second
one begins, there is a family from the beginning of the first to the end of the second: the
first run through on `[0, 1/2]` and the second on `[1/2, 1]`, each slowed down to a halt near
its ends. -/
theorem trans (hc : IsCorePath I V c) (hc' : IsCorePath I V c') (h : c 1 = c' 0) :
    ∃ c'' : ℝ → ℝ → M, IsCorePath I V c'' ∧ c'' 0 = c 0 ∧ c'' 1 = c' 1 := by
  classical
  refine ⟨fun u => if u ≤ 1 / 2 then c (Fibred.step (2 * u)) else c' (Fibred.step (2 * u - 1)),
    ⟨?_, fun u hu => ?_⟩, ?_, ?_⟩
  · -- near every point the family is one of two smooth families
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c (Fibred.step (2 * q.1)) q.2 :=
      (hc.comp (φ := fun u => Fibred.step (2 * u)) (Fibred.contDiff_step.comp (by fun_prop))
        fun u _ => Fibred.step_mem_Icc _).1
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c' (Fibred.step (2 * q.1 - 1)) q.2 :=
      (hc'.comp (φ := fun u => Fibred.step (2 * u - 1)) (Fibred.contDiff_step.comp (by fun_prop))
        fun u _ => Fibred.step_mem_Icc _).1
    intro q
    rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (h1 q).congr_of_eventuallyEq ?_
      have hU : {p : ℝ × ℝ | p.1 < 5 / 8} ∈ nhds q :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hq
      filter_upwards [hU] with p hp
      by_cases hp' : p.1 ≤ 1 / 2
      · simp only [hp', if_true]
      · simp only [hp', if_false]
        have hp1 : p.1 < 5 / 8 := hp
        rw [Fibred.step_eq_zero (by linarith), Fibred.step_eq_one (by linarith [not_le.1 hp']), h]
    · refine (h2 q).congr_of_eventuallyEq ?_
      have hU : {p : ℝ × ℝ | 3 / 8 < p.1} ∈ nhds q :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (3 / 8 : ℝ) < q.1 by linarith)
      filter_upwards [hU] with p hp
      by_cases hp' : p.1 ≤ 1 / 2
      · simp only [hp', if_true]
        have hp1 : 3 / 8 < p.1 := hp
        rw [Fibred.step_eq_one (by linarith), Fibred.step_eq_zero (by linarith), h]
      · simp only [hp', if_false]
  · by_cases hu' : u ≤ 1 / 2
    · simp only [hu', if_true]
      exact hc.2 _ (Fibred.step_mem_Icc _)
    · simp only [hu', if_false]
      exact hc'.2 _ (Fibred.step_mem_Icc _)
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h0, if_true]
    rw [Fibred.step_eq_zero (by norm_num)]
  · have h1 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h1, if_false]
    rw [Fibred.step_eq_one (by norm_num)]

/-- Each curve of a family of embedded closed curves is smooth. -/
theorem contMDiff_apply (hc : IsCorePath I V c) (u : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (c u) :=
  hc.1.comp (contDiff_const.prodMk contDiff_id).contMDiff

end IsCorePath

/-- **Moving curves inside pairwise disjoint sets form a family of core systems**, after the
change of parameter from period `2π` to period `1`. -/
theorem isCoreFamily_of_isCorePath {n : ℕ} {V : Fin n → Set M} {c : Fin n → ℝ → ℝ → M}
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) (hc : ∀ i, IsCorePath I (V i) (c i)) :
    Fibred.IsCoreFamily I fun u i s => c i u (2 * Real.pi * s) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => ?_, fun u hu => ⟨fun i => ?_, fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_,
    fun i s => (((hc i).2 u hu).2.2.2 _).1⟩⟩
  · have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 2 * Real.pi * q.2) := by fun_prop
    exact (hc i).1.comp h.contMDiff
  · have h : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := by fun_prop
    exact ((hc i).contMDiff_apply u).comp h.contMDiff
  · show c i u (2 * Real.pi * (s + 1)) = c i u (2 * Real.pi * s)
    rw [mul_add, mul_one]
    exact ((hc i).2 u hu).1 _
  · -- the velocity is `2π` times the velocity of `c i u`
    have hd : DifferentiableAt ℝ (fun s : ℝ => 2 * Real.pi * s) s := by fun_prop
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (c i u) (2 * Real.pi * s) :=
      ((hc i).contMDiff_apply u _).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun s => c i u (2 * Real.pi * s)) s =
        (mfderiv 𝓘(ℝ, ℝ) I (c i u) (2 * Real.pi * s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) s) :=
      mfderiv_comp s hcd hd.mdifferentiableAt
    rw [hcomp, mfderiv_eq_fderiv]
    have hinj' : Injective (fderiv ℝ (fun s : ℝ => 2 * Real.pi * s) s) := fun t t' htt' => by
      have hder : deriv (fun s : ℝ => 2 * Real.pi * s) s = 2 * Real.pi := by
        simp
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, hder] at htt'
      exact smul_left_injective ℝ hpi htt'
    exact (((hc i).2 u hu).2.1 _).comp hinj'
  · have h' : c i u (2 * Real.pi * s) = c j u (2 * Real.pi * s') := h
    have hij : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hV hij) (((hc i).2 u hu).2.2.2 _).2
        (h' ▸ (((hc j).2 u hu).2.2.2 _).2)
    subst hij
    obtain ⟨k, hk⟩ := ((hc i).2 u hu).2.2.1 _ _ h'
    refine ⟨rfl, k, ?_⟩
    have : 2 * Real.pi * s' = 2 * Real.pi * (s + k) := by rw [hk]; ring
    exact mul_left_cancel₀ hpi this

/-- **Families of curves in the image of an immersion.**  Let `Γ u`, for `0 ≤ u ≤ 1`, be a
smooth family of curves with nowhere vanishing velocity in a normed space, and let `f` be a
smooth map into `M` which along these curves is an immersion with values in the interior of `M`
and in `V`.  If the curves `f ∘ Γ u` close up after `2π` and pass through each point once per
period, they form a family of embedded closed curves inside `V`. -/
theorem isCorePath_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) {Γ : ℝ → ℝ → F}
    (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2)
    (hf' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, Injective (mfderiv 𝓘(ℝ, F) I f (Γ u s)) ∧
      I.IsInteriorPoint (f (Γ u s)) ∧ f (Γ u s) ∈ V)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, f (Γ u (s + 2 * Real.pi)) = f (Γ u s))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (Γ u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', f (Γ u s) = f (Γ u s') →
      ∃ k : ℤ, s' = s + k * (2 * Real.pi)) :
    IsCorePath I V fun u s => f (Γ u s) := by
  refine ⟨hf.comp hΓ.contMDiff, fun u hu => ⟨hper u hu, fun s => ?_, hinj u hu,
    fun s => (hf' u hu s).2⟩⟩
  -- the velocity of `f ∘ Γ u` is the image of the velocity of `Γ u`
  have hΓu : ContDiff ℝ ∞ (Γ u) :=
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  have hd : DifferentiableAt ℝ (Γ u) s := (hΓu.differentiable (by simp)) s
  have hfd : MDifferentiableAt 𝓘(ℝ, F) I f (Γ u s) := (hf (Γ u s)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (fun s => f (Γ u s)) s =
      (mfderiv 𝓘(ℝ, F) I f (Γ u s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (Γ u) s) :=
    mfderiv_comp s hfd hd.mdifferentiableAt
  rw [hcomp, mfderiv_eq_fderiv]
  have hinj' : Injective (fderiv ℝ (Γ u) s) := fun t t' htt' => by
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at htt'
    exact smul_left_injective ℝ (hderiv u hu s) htt'
  exact (hf' u hu s).1.comp hinj'

end Skein
