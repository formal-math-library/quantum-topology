/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Skein.Fibred.StandardChart
import Canon.Lemmas.Skein.Wall.HeightShear
import Canon.Lemmas.Skein.Wall.LineClamp

/-!
# A window of a core about a wall point is made straight

Let a core of a germ of a tangle cross the wall of a wall chart `ψ` at the parameter `s₀`, its
shadow being transverse to the lines parallel to the wall along a window about `s₀`.  Then there
are another wall chart `ψ'` and a family of changes of heights, the identity over the wall and
off the domain of the chart, after which the window of the core is the straight segment
`s ↦ ψ' (s - s₀, 0, z₀)`; more precisely the points `ψ (γ s + (0, y, z))` near the window, `γ`
the core read in `ψ`, are taken to `ψ' (s - s₀, ε y, z₀ + z)`.

The core read in the chart is first extended from the window to the whole line by a monotone
clamp `ρ` of the parameter, `Γ t = γ (s₀ + ρ t)`.  The new base chart is the old one followed by
the inverse of the diffeomorphism `(t, y) ↦ (G t, Γ₁ t + ε y)` of the plane, where
`G t = Γ₀ t + v (t - ρ t)` with `v` the derivative of `γ₀` at `s₀`: the derivative of `G` is a
convex combination of values of the derivative of `γ₀` on the window and of `v`, which all have
the same sign.  The heights are sheared by the height of the core, cut off in the new chart; the
shear vanishes over the wall because `z₀` is the height of the wall point.

## Main statements

* `Skein.KRel.exists_contDiff_monotone_clamp`: a smooth clamp of the line with derivative
  between `0` and `1`.
* `Skein.KRel.exists_clamp_contDiff_inverse`: a function with nonvanishing derivative on an
  interval agrees near the centre with a diffeomorphism of the line.
* `Skein.KRel.exists_straight_window`: the straightening of a window of a core.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **A window of a core about a wall point is made straight.**  Let a core of a germ of a
tangle lie over the domain of the wall chart `ψ` along a window about the parameter `s₀` of a
wall point, the first coordinate of its shadow having nonvanishing derivative along the window.
Then there are a wall chart `ψ'` and a smooth family of changes of heights
`(x, z) ↦ (x, f u x z)`, the identity at the time `0`, over the wall and off the domain of the
given chart, whose last member takes the point `ψ (γ s + (0, y, z))` near the window, `γ` the
core read in the given chart, to `ψ' (s - s₀, ε y, z₀ + z)`, for a sign `ε`. -/
theorem exists_straight_window [T2Space S]
    {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source)
    (h0 : e (core c a k₀ s₀).1 0 = 0)
    (htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c a k₀ s').1 0) s ≠ 0) :
    ∃ (e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ) (f : ℝ → S → ℝ → ℝ) (δ' z₀ ε : ℝ),
      0 < δ' ∧ δ' ≤ δ ∧ (ε = 1 ∨ ε = -1) ∧ IsWallChart o W e' ψ' ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2) ∧
      (∀ u x z, 0 < deriv (f u x) z) ∧ (∀ x z, f 0 x z = z) ∧
      (∀ u x, x ∈ W ∨ x ∉ e.source → ∀ z, f u x z = z) ∧
      ∀ s y z : ℝ, |s - s₀| ≤ δ' → |y| ≤ δ' → |z| ≤ δ' →
        ((ψ (Fibred.fibreInv ψ (core c a k₀ s) + !₂[0, y, z])).1,
          f 1 (ψ (Fibred.fibreInv ψ (core c a k₀ s) + !₂[0, y, z])).1
            (ψ (Fibred.fibreInv ψ (core c a k₀ s) + !₂[0, y, z])).2) =
          ψ' !₂[s - s₀, ε * y, z₀ + z] := by
  have hF := hψ.isFibreChart
  -- the core read in the chart
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => Fibred.fibreInv ψ (core c a k₀ s) with hγ
  have hmemI : ∀ s, |s - s₀| ≤ δ → s ∈ Icc (s₀ - δ) (s₀ + δ) := fun s hs => by
    rw [abs_le] at hs
    exact ⟨by linarith, by linarith⟩
  have hcore : ∀ s, |s - s₀| ≤ δ →
      ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (core c a k₀) s := fun s hs =>
    hψ.contMDiffAt_core hg (interior_subset (hwin (hmemI s hs))) (hsrc s (hmemI s hs))
  have hrange : ∀ s, |s - s₀| ≤ δ → core c a k₀ s ∈ range ψ := fun s hs =>
    hψ.mem_range_iff.2 (hsrc s (hmemI s hs))
  have hγs : ∀ s, |s - s₀| ≤ δ → ContDiffAt ℝ ∞ γ s := fun s hs =>
    (hF.deriv_chart_shadow (hcore s hs) (hrange s hs)).1
  -- its first coordinate
  set g : ℝ → ℝ := fun s => γ s 0 with hgdef
  have hgs : ∀ s, |s - s₀| ≤ δ → ContDiffAt ℝ ∞ g s := fun s hs =>
    contDiffAt_euclidean.1 (hγs s hs) 0
  have hgd : ∀ s, |s - s₀| ≤ δ → deriv g s ≠ 0 := by
    intro s hs
    have hev : (fun s' => e (core c a k₀ s').1 0) =ᶠ[𝓝 s] g := by
      filter_upwards [(hcore s hs).continuousAt.preimage_mem_nhds
        (hF.isOpen_range.mem_nhds (hrange s hs))] with t ht
      exact hψ.chart_fst_apply_zero (hψ.mem_range_iff.1 ht)
    rw [← hev.deriv_eq]
    exact htr s (hmemI s hs)
  have hg0 : g s₀ = 0 := by
    rw [← h0]
    exact (hψ.chart_fst_apply_zero (hsrc s₀ (hmemI s₀ (by simpa using hδ.le)))).symm
  -- the clamp and the diffeomorphism of the first coordinate
  obtain ⟨ρ, G', hρ, hρid, hρδ, hGs, hG's, hG'G₀, hGG'₀⟩ :=
    exists_clamp_contDiff_inverse hδ hgs hgd
  set G : ℝ → ℝ := fun t => g (s₀ + ρ t) + deriv g s₀ * (t - ρ t) with hG
  have hG'G : ∀ t, G' (G t) = t := hG'G₀
  have hGG' : ∀ y, G (G' y) = y := hGG'₀
  have hρ0 : ρ 0 = 0 := hρid 0 (by simpa using (half_pos hδ).le)
  have hG0 : G 0 = 0 := by simp [hG, hρ0, hg0]
  have hGinj : ∀ t, G t = 0 → t = 0 := fun t ht => by
    rw [← hG'G t, ← hG'G 0]
    exact congrArg G' (ht.trans hG0.symm)
  -- the core extended to the line
  set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => γ (s₀ + ρ t) with hΓ
  have hΓs : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := γ) (f := fun t => s₀ + ρ t) t
      (hγs (s₀ + ρ t) (by simpa using hρδ t)) (contDiffAt_const.add hρ.contDiffAt)
  have hcoord0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have hcoord1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
    contDiff_euclidean.1 contDiff_id 1
  -- the change of the base chart
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => !₂[G (w 0), Γ (w 0) 1 + w 1] with hk
  set k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => !₂[G' (w 0), w 1 - Γ (G' (w 0)) 1] with hk'
  have hks : ContDiff ℝ ∞ k := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hGs.comp hcoord0
    · exact ((contDiff_euclidean.1 hΓs 1).comp hcoord0).add hcoord1
  have hk's : ContDiff ℝ ∞ k' := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hG's.comp hcoord0
    · exact hcoord1.sub ((contDiff_euclidean.1 hΓs 1).comp (hG's.comp hcoord0))
  have hkk' : ∀ w, k' (k w) = w := fun w => by
    ext i
    fin_cases i
    · simpa [hk, hk'] using hG'G (w 0)
    · simp [hk, hk', hG'G]
  have hk'k : ∀ w, k (k' w) = w := fun w => by
    ext i
    fin_cases i
    · simpa [hk, hk'] using hGG' (w 0)
    · simp [hk, hk']
  obtain ⟨τ, e', hτ, he'⟩ := hF.exists_comp_fibreShift hks hk's hkk' hk'k
    (α := fun _ => 0) contDiff_const (β := 1) one_ne_zero
  have hττ : τ * τ = 1 := by
    rcases (abs_eq zero_le_one).1 hτ with h | h <;> rw [h] <;> norm_num
  set ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ :=
    fun q => ψ (Fibred.fibreShift k (fun _ => 0) 1 !₂[q 0, τ * q 1, q 2]) with hψ'
  have hshift : ∀ q : EuclideanSpace ℝ (Fin 3),
      Fibred.fibreShift k (fun _ => 0) 1 !₂[q 0, τ * q 1, q 2] =
        !₂[G (q 0), Γ (q 0) 1 + τ * q 1, q 2] := fun q => by
    ext i
    fin_cases i <;> simp [Fibred.fibreShift, hk]
  have hψ'a : ∀ q : EuclideanSpace ℝ (Fin 3),
      ψ' q = (e.symm !₂[G (q 0), Γ (q 0) 1 + τ * q 1], q 2) := fun q => by
    show ψ (Fibred.fibreShift k (fun _ => 0) 1 !₂[q 0, τ * q 1, q 2]) = _
    rw [hshift, hψ.apply_eq]
    simp
  have hsymm : ∀ w : EuclideanSpace ℝ (Fin 2),
      e'.symm w = e.symm !₂[G (w 0), Γ (w 0) 1 + τ * w 1] := by
    intro w
    have h1 := he'.proj !₂[w 0, w 1, 0]
    have h2 : (!₂[(!₂[w 0, w 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[w 0, w 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = w := by
      ext i
      fin_cases i <;> simp
    rw [hψ'a, h2] at h1
    simpa using h1.symm
  have hsrc' : ∀ x ∈ e'.source, x ∈ e.source ∧ e x 0 = G (e' x 0) := by
    intro x hx
    have h1 : e.symm !₂[G (e' x 0), Γ (e' x 0) 1 + τ * e' x 1] = x := by
      rw [← hsymm, e'.left_inv hx]
    have h2 := e.right_inv (x := !₂[G (e' x 0), Γ (e' x 0) 1 + τ * e' x 1])
      (by rw [hF.target_eq]; exact mem_univ _)
    rw [h1] at h2
    refine ⟨h1 ▸ hψ.symm_mem_source _, ?_⟩
    rw [h2]
    simp
  have hW' : IsWallChart o W e' ψ' := by
    refine ⟨he', fun q => ?_, fun x hx => ?_⟩
    · rw [hψ'a]
    · obtain ⟨hxe, hex⟩ := hsrc' x hx
      rw [hψ.mem_wall_iff x hxe, hex]
      exact ⟨hGinj _, fun h => by rw [h, hG0]⟩
  -- the shear of the heights
  set z₀ : ℝ := Γ 0 2 with hz₀
  let μ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨δ, 2 * δ, hδ, by linarith⟩
  set d : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => μ w * (Γ (w 0) 2 - z₀) with hd
  have hds : ContDiff ℝ ∞ d :=
    μ.contDiff.mul (((contDiff_euclidean.1 hΓs 2).comp hcoord0).sub contDiff_const)
  have hdc : HasCompactSupport d := μ.hasCompactSupport.mul_right
  obtain ⟨hD, -⟩ := hW'.contMDiff_extend hds hdc
  set D : S → ℝ := fun x => (e'.source).indicator (fun y => d (e' y)) x with hDdef
  refine ⟨e', ψ', fun u x z => z - u * D x, δ / 2, z₀, τ, half_pos hδ, by linarith,
    (abs_eq zero_le_one).1 hτ, hW', ?_, fun u x z => ?_, fun x z => by simp,
    fun u x hx z => ?_, fun s y z hs hy hz => ?_⟩
  · have hz : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => q.2.2) := contMDiff_snd.comp contMDiff_snd
    have hu : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => q.1) := contMDiff_fst
    have hx : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) I ∞
        (fun q : ℝ × S × ℝ => q.2.1) := contMDiff_fst.comp contMDiff_snd
    exact hz.sub (hu.mul (hD.comp hx))
  · have h1 : HasDerivAt (fun z : ℝ => z - u * D x) 1 z := (hasDerivAt_id z).sub_const _
    rw [h1.deriv]
    exact one_pos
  · have hDx : D x = 0 := by
      by_cases hx' : x ∈ e'.source
      · rcases hx with hxW | hxe
        · have h1 : e' x 0 = 0 := (hW'.mem_wall_iff x hx').1 hxW
          simp [hDdef, indicator_of_mem hx', hd, h1, hz₀]
        · exact absurd (hsrc' x hx').1 hxe
      · exact indicator_of_notMem hx' _
    simp [hDx]
  · have hρs : ρ (s - s₀) = s - s₀ := hρid _ hs
    have hΓs' : Γ (s - s₀) = γ s := by simp [hΓ, hρs]
    have hGs' : G (s - s₀) = γ s 0 := by simp [hG, hρs, hgdef]
    have hy' : τ * (τ * y) = y := by rw [← mul_assoc, hττ, one_mul]
    have hP : γ s + !₂[0, y, z] = !₂[γ s 0, γ s 1 + y, γ s 2 + z] := by
      ext i
      fin_cases i <;> simp
    have hL : ψ (γ s + !₂[0, y, z]) = (e.symm !₂[γ s 0, γ s 1 + y], γ s 2 + z) := by
      rw [hP, hψ.apply_eq]
      simp
    have hR : ψ' !₂[s - s₀, τ * y, z₀ + z] = (e.symm !₂[γ s 0, γ s 1 + y], z₀ + z) := by
      rw [hψ'a]
      simp [hGs', hΓs', hy']
    have hx : e.symm !₂[γ s 0, γ s 1 + y] = e'.symm !₂[s - s₀, τ * y] := by
      rw [hsymm]
      simp [hGs', hΓs', hy']
    have hxs : e.symm !₂[γ s 0, γ s 1 + y] ∈ e'.source := hx ▸ hW'.symm_mem_source _
    have hex : e' (e.symm !₂[γ s 0, γ s 1 + y]) = !₂[s - s₀, τ * y] := by
      rw [hx]
      exact e'.right_inv (by rw [he'.target_eq]; exact mem_univ _)
    have hμ : μ !₂[s - s₀, τ * y] = 1 := by
      refine μ.one_of_mem_closedBall ?_
      have hτy : |τ * y| ≤ δ / 2 := by rwa [abs_mul, hτ, one_mul]
      have h1 := abs_le.1 hs
      have h2 := abs_le.1 hτy
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨hδ.le, ?_⟩
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      show (s - s₀) ^ 2 + (τ * y) ^ 2 ≤ δ ^ 2
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hDx : D (e.symm !₂[γ s 0, γ s 1 + y]) = γ s 2 - z₀ := by
      simp [hDdef, indicator_of_mem hxs, hex, hd, hμ, hΓs']
    rw [hL, hR]
    refine Prod.ext rfl ?_
    show γ s 2 + z - 1 * D (e.symm !₂[γ s 0, γ s 1 + y]) = z₀ + z
    rw [hDx]
    ring

end Skein.KRel
