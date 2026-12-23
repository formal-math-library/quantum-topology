/-
Rectangles which leave the boundary of a region transversally: a criterion.
-/
import Canon.Skein.Relative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rectangles transverse to the boundary of a region

A criterion for `Skein.IsTransverseToBoundary`: near an end point of a rectangle, the points at
which some functions are greater than at the end point are off the boundary of the region, and
these functions grow along the rectangle.

## Main results

* `Skein.isTransverseToBoundary_of_isEmpty`: a family without rectangles is transverse.
* `Skein.IsTransverseToBoundary.append`: two families of transverse rectangles.
* `Skein.IsTransverseToBoundary.of_pos`: the criterion, for finitely many functions.
* `Skein.IsTransverseToBoundary.of_hasDerivWithinAt`: the criterion for one function that is
  constant on the end, in terms of its derivative along the lengthwise curves of the rectangle.
* `Skein.IsRelLinkParam.isRelBandSystem`, `Skein.IsRelLinkParam.isDirectedRelLink`: transverse
  rectangles which respect the directions of the framed points.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Skein

/-- A function with a positive derivative from the right grows at once. -/
theorem eventually_lt_of_hasDerivWithinAt {g : ℝ → ℝ} {c : ℝ} (h : HasDerivWithinAt g c (Icc 0 1) 0)
    (hc : 0 < c) : ∀ᶠ u in 𝓝[>] (0 : ℝ), g 0 < g u := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ fun u hu => ⟨⟨hu.1.le, hu.2⟩, hu.1.ne'⟩
  filter_upwards [((hasDerivWithinAt_iff_tendsto_slope.1 h).mono_left hle).eventually_const_lt hc,
    self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hu0'] at hu
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A family without rectangles is transverse to the boundary of every region. -/
theorem isTransverseToBoundary_of_isEmpty (N : Set W) {m : ℕ} [IsEmpty (Fin m)]
    (a : Fin m → ℝ × ℝ → W) : IsTransverseToBoundary I N a := fun j => isEmptyElim j

/-- Two families of rectangles which are transverse to the boundary form one. -/
theorem IsTransverseToBoundary.append {N : Set W} {m m' : ℕ} {a : Fin m → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} (h : IsTransverseToBoundary I N a)
    (h' : IsTransverseToBoundary I N a') : IsTransverseToBoundary I N (Fin.append a a') := by
  intro j
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact h j
  | right j =>
    rw [Fin.append_right]
    exact h' j

/-- **A criterion for transversality.**  Suppose that for every end point of a rectangle there are
finitely many functions, differentiable there, such that no point near the end point at which all of
them are greater than at the end point lies on the boundary of the region, and such that their
derivatives are positive in the directions which point into the rectangle.  Then the rectangles are
transverse to the boundary. -/
theorem IsTransverseToBoundary.of_pos {N : Set W} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (h : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
      ∃ (ι : Type) (_ : Finite ι) (f : ι → W → ℝ),
        (∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) (a j q)) ∧
        (∀ i, ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q'.1 ≠ q.1 →
          (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) (f i) (a j q)
            (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) q (q' - q))) ∧
        ∀ᶠ x in 𝓝 (a j q), (∀ i, f i (a j q) < f i x) → x ∉ regionBoundary I N) :
    IsTransverseToBoundary I N a := by
  intro j q hq hend q' hq' hne p hp hpN hp0 heq
  obtain ⟨ι, _, f, hf, hpos, hoff⟩ := h j q hq hend
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I p (Icc 0 1) 0 :=
    (hp 0 h0).mdifferentiableWithinAt (by simp)
  -- each of the functions grows along the path
  have hgrow : ∀ i, ∀ᶠ u in 𝓝[>] (0 : ℝ), f i (p 0) < f i (p u) := fun i => by
    have hfi := hf i
    rw [← hp0] at hfi
    let T : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (f i) (p 0)
    let P : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I p (Icc 0 1) 0
    have key : HasFDerivWithinAt (fun u => f i (p u)) (T.comp P) (Icc 0 1) 0 :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (hfi.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hpd.hasMFDerivWithinAt)
    refine eventually_lt_of_hasDerivWithinAt key.hasDerivWithinAt ?_
    have hname : ∀ y, y = p 0 → (mfderiv I 𝓘(ℝ, ℝ) (f i) y : E →L[ℝ] ℝ) = T := by
      rintro _ rfl
      rfl
    have h1 := hpos i q' hq' hne
    have h2 : ∀ (T' : E →L[ℝ] ℝ) (v w : E), T' = T → w = v → 0 < T' v → 0 < T w := by
      rintro _ _ _ rfl rfl h
      exact h
    exact h2 _ _ _ (hname _ hp0.symm) heq h1
  rw [← hp0] at hoff
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i, f i (p 0) < f i (p u) := eventually_all.2 hgrow
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hIoc : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Icc (0 : ℝ) 1 := hle self_mem_nhdsWithin
  obtain ⟨u, hu, hu1, hu2⟩ := (hev.and (hIoc.and
    ((hpd.continuousWithinAt.mono_left hle).eventually hoff))).exists
  exact hu2 hu (hpN u hu1)

/-- **A criterion for transversality**, for smooth rectangles.  Suppose that for every end point of
a rectangle there is a function, differentiable there and constant on the end, such that no point
near the end point at which it is greater than at the end point lies on the boundary of the region,
and such that it grows along the lengthwise curve of the rectangle which leaves the end point.  Then
the rectangles are transverse to the boundary. -/
theorem IsTransverseToBoundary.of_hasDerivWithinAt {N : Set W} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (h : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, ∃ f : W → ℝ, ∃ c : ℝ,
      0 < (1 - 2 * s) * c ∧ MDifferentiableAt I 𝓘(ℝ, ℝ) f (a j (s, t)) ∧
      (∀ t' ∈ Icc (-1 : ℝ) 1, f (a j (s, t')) = f (a j (s, t))) ∧
      HasDerivWithinAt (fun u => f (a j (u, t))) c (Icc 0 1) s ∧
      ∀ᶠ x in 𝓝 (a j (s, t)), f (a j (s, t)) < f x → x ∉ regionBoundary I N) :
    IsTransverseToBoundary I N a := by
  refine .of_pos fun j q hq hend => ?_
  obtain ⟨s, t⟩ := q
  have hs01 : s ∈ ({0, 1} : Set ℝ) := hend
  have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
  have ht : t ∈ Icc (-1 : ℝ) 1 := hq.2
  obtain ⟨f, c, hc, hf, hconst, hd, hoff⟩ := h j s hs01 t ht
  refine ⟨Unit, inferInstance, fun _ => f, fun _ => hf, fun _ q' hq' hne => ?_, ?_⟩
  · have had : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) (s, t) :=
      (ha j (s, t) hq).mdifferentiableWithinAt (by simp)
    let T : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (a j (s, t))
    let D : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) (s, t)
    have key : HasFDerivWithinAt (fun p => f (a j p)) (T.comp D) (Icc 0 1 ×ˢ Icc (-1) 1) (s, t) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (hf.hasMFDerivAt.comp_hasMFDerivWithinAt (s, t) had.hasMFDerivWithinAt)
    -- the derivative along the rectangle and along its end
    have h1 : T.comp D (1, 0) = c := by
      have hcurve : HasDerivWithinAt (fun u : ℝ => (u, t)) (1, 0) (Icc 0 1) s :=
        (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t)).hasDerivWithinAt
      have hk : HasDerivWithinAt (fun u => f (a j (u, t))) (T.comp D (1, 0)) (Icc 0 1) s :=
        HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun p => f (a j p)) (f := fun u => (u, t)) s
          key hcurve fun u hu => (⟨hu, ht⟩ : (u, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ hk hd
    have h2 : T.comp D (0, 1) = 0 := by
      have hcurve : HasDerivWithinAt (fun u : ℝ => (s, u)) (0, 1) (Icc (-1) 1) t :=
        (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t)).hasDerivWithinAt
      have hk : HasDerivWithinAt (fun u => f (a j (s, u))) (T.comp D (0, 1)) (Icc (-1) 1) t :=
        HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun p => f (a j p)) (f := fun u => (s, u)) t
          key hcurve fun u hu => (⟨hs, hu⟩ : (s, u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      exact (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ hk
        ((hasDerivWithinAt_const t (Icc (-1) 1) (f (a j (s, t)))).congr (fun u hu => hconst u hu)
          rfl)
    have h3 : T.comp D (q' - (s, t)) = (q'.1 - s) * c := by
      have e : q' - (s, t) = (q'.1 - s) • ((1, 0) : ℝ × ℝ) + (q'.2 - t) • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [e, map_add, map_smul, map_smul, h1, h2, smul_zero, add_zero, smul_eq_mul]
    have h4 : 0 < (q'.1 - s) * c := by
      have hq1 := hq'.1
      have hne' : q'.1 ≠ s := hne
      rcases hs01 with rfl | rfl
      · have : 0 < q'.1 := lt_of_le_of_ne hq1.1 hne'.symm
        have hc' : 0 < c := by linarith
        nlinarith
      · have : q'.1 < 1 := lt_of_le_of_ne hq1.2 hne'
        have hc' : c < 0 := by linarith
        nlinarith
    exact h4.trans_eq h3.symm
  · filter_upwards [hoff] with x hx hlt
    exact hx (hlt ())

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- Bands which respect the directions of the framed points, with transverse rectangles, are the
bands of a relative framed link. -/
theorem IsRelLinkParam.isRelBandSystem (h : IsRelLinkParam I N ξ b a)
    (ht : IsTransverseToBoundary I N a) : IsRelBandSystem I N ξ b a :=
  ⟨⟨fun _ => 1, fun _ => abs_one, by simpa only [one_mul] using h⟩, ht⟩

/-- Bands which respect the directions of the framed points, with transverse rectangles, sweep out a
relative framed link which respects these directions. -/
theorem IsRelLinkParam.isDirectedRelLink (h : IsRelLinkParam I N ξ b a)
    (ht : IsTransverseToBoundary I N a) : IsDirectedRelLink I N ξ (bandSet b ∪ arcSet a) :=
  ⟨⟨n, m, b, a, h.isRelBandSystem ht, rfl⟩, n, m, b, a, h, rfl⟩

end Skein
