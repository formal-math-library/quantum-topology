/-
Tubes on one side of a reflection of the 3-sphere.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.UnitInterval

/-!
# Tubes and their reflections

An involution of the 3-sphere exchanges a closed set with the rest, up to its fixed points.  A tube
outside the closed set that meets it in its ends is completed by its reflection to a solid torus, so
the reflection of the tube without its wall is open in the closed set.

## Main results

* `ReflectedTube.isOpen_of_reflection`.
-/

open Metric Set Topology Module

open scoped unitInterval

noncomputable section

namespace ReflectedTube

private abbrev S : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K : Set S} {ρ : C(S, S)}

/-- The ends of a tube are fixed by the reflection. -/
theorem apply_end_eq (hK : IsClosed K) (hcov : ∀ s, s ∈ K ∨ ρ s ∈ K)
    (hfix : ∀ s ∈ K, ρ s ∈ K → ρ s = s) {f : C(I, S)} (hf : ∀ t, f t ∈ K ↔ t = 0 ∨ t = 1) {t : I}
    (ht : t = 0 ∨ t = 1) : ρ (f t) = f t := by
  refine hfix _ ((hf t).2 ht) ?_
  have h1 : Ioo (0 : I) 1 ⊆ {t | ρ (f t) ∈ K} := fun s hs =>
    (hcov (f s)).resolve_left fun h => ((hf s).1 h).elim hs.1.ne' hs.2.ne
  have h2 : closure (Ioo (0 : I) 1) ⊆ {t | ρ (f t) ∈ K} :=
    closure_minimal h1 (hK.preimage (ρ.continuous.comp f.continuous))
  rw [closure_Ioo zero_ne_one] at h2
  exact h2 ⟨t.2.1, t.2.2⟩

/-- Three quarters of a tube, from one end, with the reflection. -/
theorem isOpen_part (hK : IsClosed K) (hρ : ∀ s, ρ (ρ s) = s) (hcov : ∀ s, s ∈ K ∨ ρ s ∈ K)
    (hfix : ∀ s ∈ K, ρ s ∈ K → ρ s = s) {f : C(closedBall (0 : ℂ) 1 × I, S)}
    (hf : Function.Injective f) (hfK : ∀ z t, f (z, t) ∈ K ↔ t = 0 ∨ t = 1) :
    IsOpen {s | ∃ (z : closedBall (0 : ℂ) 1) (t : I), ‖(z : ℂ)‖ < 1 ∧ (t : ℝ) < 3 / 4 ∧
      (s = f (z, t) ∨ s = ρ (f (z, t)))} := by
  have hend : ∀ z, ρ (f (z, 0)) = f (z, 0) := fun z =>
    apply_end_eq hK hcov hfix (f := f.comp ⟨fun t => (z, t), by fun_prop⟩) (hfK z) (Or.inl rfl)
  have hx1 : ∀ x : closedBall (0 : ℂ × ℝ) 1, (x : ℂ × ℝ).1 ∈ closedBall (0 : ℂ) 1 := fun x =>
    mem_closedBall_zero_iff.2 ((norm_fst_le _).trans (mem_closedBall_zero_iff.1 x.2))
  have hx2 : ∀ x : closedBall (0 : ℂ × ℝ) 1, 3 / 4 * |(x : ℂ × ℝ).2| ∈ I := fun x => by
    have h := (norm_snd_le _).trans (mem_closedBall_zero_iff.1 x.2)
    rw [Real.norm_eq_abs] at h
    constructor <;> linarith [abs_nonneg (x : ℂ × ℝ).2]
  let e : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ) 1 × I := fun x =>
    (⟨_, hx1 x⟩, ⟨_, hx2 x⟩)
  have he : Continuous e := by fun_prop
  let F : closedBall (0 : ℂ × ℝ) 1 → S := fun x =>
    if 0 ≤ (x : ℂ × ℝ).2 then f (e x) else ρ (f (e x))
  have hF : Continuous F := by
    refine Continuous.if_le (f.continuous.comp he) (ρ.continuous.comp (f.continuous.comp he))
      continuous_const (by fun_prop) fun x hx => ?_
    have h : e x = (⟨_, hx1 x⟩, 0) := Prod.ext rfl (Subtype.ext (by
      change 3 / 4 * |(x : ℂ × ℝ).2| = 0
      rw [← hx, abs_zero, mul_zero]))
    rw [h, hend]
  have hne : ∀ x : closedBall (0 : ℂ × ℝ) 1, (e x).2 ≠ 1 := fun x h => by
    have h1 : 3 / 4 * |(x : ℂ × ℝ).2| = 1 := congrArg Subtype.val h
    have h2 := (norm_snd_le _).trans (mem_closedBall_zero_iff.1 x.2)
    rw [Real.norm_eq_abs] at h2
    linarith
  have hcross : ∀ x y : closedBall (0 : ℂ × ℝ) 1, f (e x) = ρ (f (e y)) → (e y).2 = 0 := by
    intro x y h
    by_contra hy
    have h1 : f (e y) ∉ K := fun h2 => ((hfK _ _).1 h2).elim hy (hne y)
    have h2 : f (e x) ∈ K := h ▸ (hcov _).resolve_left h1
    have h3 : (e x).2 = 0 := ((hfK _ _).1 h2).resolve_right (hne x)
    have h4 : ρ (f (e x)) = f (e x) := by
      rw [show e x = ((e x).1, 0) from Prod.ext rfl h3, hend]
    rw [h, hρ] at h4
    exact h1 (h4 ▸ h ▸ h2)
  have hsame : ∀ x y : closedBall (0 : ℂ × ℝ) 1, e x = e y →
      (0 ≤ (x : ℂ × ℝ).2 ↔ 0 ≤ (y : ℂ × ℝ).2) → x = y := by
    intro x y h hxy
    have h1 : (x : ℂ × ℝ).1 = (y : ℂ × ℝ).1 := congrArg (fun a => (a.1 : ℂ)) h
    have h2 : 3 / 4 * |(x : ℂ × ℝ).2| = 3 / 4 * |(y : ℂ × ℝ).2| :=
      congrArg (fun a => (a.2 : ℝ)) h
    refine Subtype.ext (Prod.ext h1 ?_)
    by_cases hx : 0 ≤ (x : ℂ × ℝ).2
    · rw [abs_of_nonneg hx, abs_of_nonneg (hxy.1 hx)] at h2
      linarith
    · rw [abs_of_neg (not_le.1 hx), abs_of_neg (not_le.1 (mt hxy.2 hx))] at h2
      linarith
  have hzero : ∀ x : closedBall (0 : ℂ × ℝ) 1, (e x).2 = 0 → 0 ≤ (x : ℂ × ℝ).2 := fun x h => by
    have h1 : 3 / 4 * |(x : ℂ × ℝ).2| = 0 := congrArg Subtype.val h
    exact (abs_eq_zero.1 (by linarith)).ge
  have hFi : Function.Injective F := by
    intro x y h
    by_cases hx : 0 ≤ (x : ℂ × ℝ).2 <;> by_cases hy : 0 ≤ (y : ℂ × ℝ).2
    · simp only [F, if_pos hx, if_pos hy] at h
      exact hsame x y (hf h) (iff_of_true hx hy)
    · simp only [F, if_pos hx, if_neg hy] at h
      exact absurd (hzero y (hcross x y h)) hy
    · simp only [F, if_neg hx, if_pos hy] at h
      exact absurd (hzero x (hcross y x h.symm)) hx
    · simp only [F, if_neg hx, if_neg hy] at h
      have h1 := congrArg ρ h
      rw [hρ, hρ] at h1
      exact hsame x y (hf h1) (iff_of_false hx hy)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h := Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ × ℝ)
    (F := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_id Function.injective_id
    (fun q : S => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hF hFi
  convert h using 1
  ext s
  constructor
  · rintro ⟨z, t, hz, ht, hs⟩
    have key : ∀ r : ℝ, |r| = 4 / 3 * t → ∃ x : closedBall (0 : ℂ × ℝ) 1, ‖(x : ℂ × ℝ)‖ < 1 ∧
        (x : ℂ × ℝ).2 = r ∧ e x = (z, t) := by
      intro r hr
      have h1 : ‖((z : ℂ), r)‖ < 1 := by
        rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, hr]
        exact ⟨hz, by linarith⟩
      refine ⟨⟨_, mem_closedBall_zero_iff.2 h1.le⟩, h1, rfl, Prod.ext rfl (Subtype.ext ?_)⟩
      change 3 / 4 * |r| = t
      rw [hr]
      ring
    have h43 : (0 : ℝ) ≤ 4 / 3 * t := mul_nonneg (by norm_num) t.2.1
    obtain rfl | rfl := hs
    · obtain ⟨x, hx, h1, h2⟩ := key (4 / 3 * t) (abs_of_nonneg h43)
      exact ⟨x, hx, (if_pos (h1 ▸ h43)).trans (by rw [h2])⟩
    · obtain ⟨x, hx, h1, h2⟩ := key (-(4 / 3 * t)) ((abs_neg _).trans (abs_of_nonneg h43))
      refine ⟨x, hx, ?_⟩
      by_cases h3 : 0 ≤ (x : ℂ × ℝ).2
      · have h4 : t = 0 := Subtype.ext (by
          change (t : ℝ) = 0
          rw [h1] at h3
          linarith)
        exact (if_pos h3).trans (by rw [h2, h4, hend])
      · exact (if_neg h3).trans (by rw [h2])
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖(x : ℂ × ℝ)‖ < 1 := hx
    refine ⟨(e x).1, (e x).2, (norm_fst_le _).trans_lt hx', ?_, ?_⟩
    · have h2 := (norm_snd_le _).trans_lt hx'
      rw [Real.norm_eq_abs] at h2
      change 3 / 4 * |(x : ℂ × ℝ).2| < 3 / 4
      linarith
    · by_cases hx : 0 ≤ (x : ℂ × ℝ).2
      · exact Or.inl (if_pos hx)
      · exact Or.inr (if_neg hx)

/-- **Reflected tubes.**  The tubes `T i` lie outside the closed set `K` but for their ends, and the
involution `ρ` takes the complement of `K` into `K`, with fixed points only where both meet.  The
points of `K` whose reflections lie in the tubes without their walls are an open part of `K`. -/
theorem isOpen_of_reflection {ι : Type*} [TopologicalSpace ι] {K : Set S} (hK : IsClosed K)
    {ρ : C(S, S)} (hρ : ∀ s, ρ (ρ s) = s) (hcov : ∀ s, s ∈ K ∨ ρ s ∈ K)
    (hfix : ∀ s ∈ K, ρ s ∈ K → ρ s = s) {T : C(ι × closedBall (0 : ℂ) 1 × I, S)}
    (hT : Function.Injective T) (hTK : ∀ i z t, T (i, z, t) ∈ K ↔ t = 0 ∨ t = 1) :
    IsOpen {k : K | ρ k ∈ T '' {x | ‖(x.2.1 : ℂ)‖ < 1}} := by
  let f (i : ι) : C(closedBall (0 : ℂ) 1 × I, S) := T.comp ⟨fun x => (i, x), by fun_prop⟩
  let f' (i : ι) : C(closedBall (0 : ℂ) 1 × I, S) :=
    T.comp ⟨fun x => (i, x.1, unitInterval.symm x.2), by fun_prop⟩
  have hf := fun i => isOpen_part hK hρ hcov hfix (f := f i)
    (fun x y h => (Prod.mk.inj (hT h)).2) (hTK i)
  have hf' := fun i => isOpen_part hK hρ hcov hfix (f := f' i)
    (fun x y h => Prod.ext (congrArg (fun a => a.2.1) (hT h))
      (unitInterval.symm_bijective.injective (congrArg (fun a => a.2.2) (hT h))))
    (fun z t => (hTK i z _).trans (by simp [or_comm]))
  have hmem : ∀ (k : K) i z t, (k : S) = T (i, z, t) ∨ (k : S) = ρ (T (i, z, t)) →
      ρ k = T (i, z, t) := by
    rintro k i z t (h | h)
    · have h1 := apply_end_eq hK hcov hfix (f := (f i).comp ⟨fun t => (z, t), by fun_prop⟩)
        (hTK i z) ((hTK i z t).1 (h ▸ k.2))
      exact (congrArg ρ h).trans h1
    · rw [h, hρ]
  convert (isOpen_iUnion fun i => (hf i).union (hf' i)).preimage continuous_subtype_val using 1
  ext k
  rw [mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨⟨i, z, t⟩, hz, h⟩
    have hk : (k : S) = ρ (T (i, z, t)) := by rw [h, hρ]
    by_cases ht : (t : ℝ) < 3 / 4
    · exact ⟨i, Or.inl ⟨z, t, hz, ht, Or.inr hk⟩⟩
    · refine ⟨i, Or.inr ⟨z, unitInterval.symm t, hz, ?_, Or.inr ?_⟩⟩
      · rw [unitInterval.coe_symm_eq]
        linarith
      · rw [hk]
        exact congrArg (fun a => ρ (T (i, z, a))) (unitInterval.symm_symm t).symm
  · rintro ⟨i, ⟨z, t, hz, -, h⟩ | ⟨z, t, hz, -, h⟩⟩
    · exact ⟨(i, z, t), hz, (hmem k i z t h).symm⟩
    · exact ⟨(i, z, unitInterval.symm t), hz, (hmem k i z _ h).symm⟩

end ReflectedTube
