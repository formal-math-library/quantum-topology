/-
A tube along a Möbius band in an oriented three-manifold.
-/
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.SameBands.Components

/-!
# A tube along a Möbius band

Let `f : ℝ × ℝ → M` be a Möbius band in an oriented three-manifold: a smooth map with
`f (s + 2π, u) = f (s, -u)` whose differential is injective along its core `s ↦ f (s, 0)`, an
embedded closed curve in the interior of `M`.  This file thickens a thin part of the band to a
*tube*: a smooth map `N` of three variables with `N (s, u, 0) = f (s, u)` which is invariant
under the glide `(s, u, v) ↦ (s + 2π, -u, -v)`, and which for `|u|, |v| ≤ l` is an immersion,
injective up to the powers of the glide, with values in a given open set containing the core
(`Skein.MoebiusTube.exists_tube`).

The tube along the core of a band of `Skein.CoreTube` does not apply: inside a Möbius band no
transverse direction along the core closes up.  The construction of that file is repeated for the
doubled band `β (x, y) = f (4πx, y)`, of period `1`, which runs twice around the Möbius band with
`β (x + 1/2, y) = β (x, -y)`; it is made invariant under the glide
`(x, y, z) ↦ (x + 1/2, -y, -z)` of `ℝ³` by pairing each step over a window about `s₀` along the
vector `m₀` with the step over the window about `s₀ + 1/2` along `-m₀`
(`Skein.MoebiusTube.exists_step`): the second step restores the invariance, and it again adds a
positive amount to the Jacobian determinant, since the half shift reverses the second tangent
direction of the band.

## Main definitions

* `Skein.MoebiusTube.glide`, `Skein.MoebiusTube.glidePow`: the glide of `ℝ³` and its powers.

## Main results

* `Skein.MoebiusTube.exists_step`: a double step of the construction keeps the invariance under
  the glide.
* `Skein.MoebiusTube.exists_preservesAt_axis`: the doubled band extends to a map of `ℝ³`,
  invariant under the glide, which preserves orientation along the first axis.
* `Skein.MoebiusTube.exists_tube`: the tube along a Möbius band.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.MoebiusTube

open CoreTube

/-! ### The glide -/

/-- The glide of `ℝ³`: half a unit forward along the first axis and a half turn about it. -/
def glide (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 + 1 / 2, -q 1, -q 2]

/-- The glide twice is the translation by the first basis vector. -/
theorem glide_glide (q : EuclideanSpace ℝ (Fin 3)) :
    glide (glide q) = q + EuclideanSpace.single 0 1 := by
  ext j
  fin_cases j <;> simp [glide]
  ring

/-- The first coordinate of the glide of a point. -/
@[simp]
theorem glide_apply_zero (q : EuclideanSpace ℝ (Fin 3)) : glide q 0 = q 0 + 1 / 2 := by
  simp [glide]

/-- The second coordinate of the glide of a point. -/
@[simp]
theorem glide_apply_one (q : EuclideanSpace ℝ (Fin 3)) : glide q 1 = -q 1 := by
  simp [glide]

/-- The third coordinate of the glide of a point. -/
@[simp]
theorem glide_apply_two (q : EuclideanSpace ℝ (Fin 3)) : glide q 2 = -q 2 := by
  simp [glide]

/-- The cutoff is an even function. -/
theorem cutoff_neg (ρ t : ℝ) : cutoff ρ (-t) = cutoff ρ t := by
  unfold cutoff
  rw [neg_div, neg_sq]

/-- The weight of the step over the window about `s₀ + 1/2` at the glide of a point is the
weight of the step over the window about `s₀` at the point. -/
theorem stepWeight_add_half_glide (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    stepWeight (s₀ + 1 / 2) δ ρ (glide q) = stepWeight s₀ δ ρ q := by
  unfold stepWeight windowBump
  rw [glide_apply_zero, glide_apply_one, glide_apply_two, cutoff_neg, cutoff_neg,
    show 2 * Real.pi * (q 0 + 1 / 2 - (s₀ + 1 / 2)) = 2 * Real.pi * (q 0 - s₀) by ring]

/-- The weight of the step over the window about `s₀` at the glide of a point is the weight of
the step over the window about `s₀ + 1/2` at the point. -/
theorem stepWeight_glide (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    stepWeight s₀ δ ρ (glide q) = stepWeight (s₀ + 1 / 2) δ ρ q := by
  unfold stepWeight windowBump
  rw [glide_apply_zero, glide_apply_one, glide_apply_two, cutoff_neg, cutoff_neg,
    show 2 * Real.pi * (q 0 + 1 / 2 - s₀) =
      2 * Real.pi * (q 0 - (s₀ + 1 / 2)) + 2 * Real.pi by ring, Real.cos_add_two_pi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Double steps -/

section Step

variable {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}
  {Ψ : EuclideanSpace ℝ (Fin 3) → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The double step at a point which `Ψ` sends into the range of the chart: the two weights are
subtracted. -/
theorem stepMap_stepMap_of_mem (hinj : Injective ι) (m₀ : EuclideanSpace ℝ (Fin 3))
    (s₀ δ ρ : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : Ψ q ∈ range ι) :
    stepMap ι (stepMap ι Ψ m₀ s₀ δ ρ) (-m₀) (s₀ + 1 / 2) δ ρ q =
      ι (Function.invFunOn ι univ (Ψ q) +
        ((stepWeight s₀ δ ρ q - stepWeight (s₀ + 1 / 2) δ ρ q) * q 2) • m₀) := by
  have h1 := stepMap_of_mem (Ψ := Ψ) m₀ s₀ δ ρ hq
  have h2 : stepMap ι Ψ m₀ s₀ δ ρ q ∈ range ι := by
    rw [h1]
    exact mem_range_self _
  rw [stepMap_of_mem (-m₀) (s₀ + 1 / 2) δ ρ h2, h1,
    hinj.injOn.leftInvOn_invFunOn (mem_univ _)]
  congr 1
  module

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The double step changes nothing at a point which `Ψ` does not send into the range of the
chart. -/
theorem stepMap_stepMap_of_notMem (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ ρ : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : Ψ q ∉ range ι) :
    stepMap ι (stepMap ι Ψ m₀ s₀ δ ρ) (-m₀) (s₀ + 1 / 2) δ ρ q = Ψ q := by
  have h1 : stepMap ι Ψ m₀ s₀ δ ρ q = Ψ q := if_neg hq
  have h2 : stepMap ι (stepMap ι Ψ m₀ s₀ δ ρ) (-m₀) (s₀ + 1 / 2) δ ρ q =
      stepMap ι Ψ m₀ s₀ δ ρ q := if_neg (by rwa [h1])
  rw [h2, h1]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **A double step keeps the invariance under the glide.** -/
theorem stepMap_stepMap_glide (hinj : Injective ι) (hglide : ∀ q, Ψ (glide q) = Ψ q)
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    stepMap ι (stepMap ι Ψ m₀ s₀ δ ρ) (-m₀) (s₀ + 1 / 2) δ ρ (glide q) =
      stepMap ι (stepMap ι Ψ m₀ s₀ δ ρ) (-m₀) (s₀ + 1 / 2) δ ρ q := by
  by_cases hq : Ψ q ∈ range ι
  · rw [stepMap_stepMap_of_mem hinj m₀ s₀ δ ρ (by rwa [hglide]),
      stepMap_stepMap_of_mem hinj m₀ s₀ δ ρ hq, hglide, stepWeight_glide,
      stepWeight_add_half_glide]
    have e : (stepWeight (s₀ + 1 / 2) δ ρ q - stepWeight s₀ δ ρ q) * glide q 2 =
        (stepWeight s₀ δ ρ q - stepWeight (s₀ + 1 / 2) δ ρ q) * q 2 := by
      rw [glide_apply_two]
      ring
    rw [e]
  · rw [stepMap_stepMap_of_notMem m₀ s₀ δ ρ (by rwa [hglide]),
      stepMap_stepMap_of_notMem m₀ s₀ δ ρ hq, hglide]

/-- **A double step of the construction of a tube along a Möbius band.**  Let `β` be a band with
`β (s + 1/2, t) = β (s, -t)` and `Ψ` a smooth map of `ℝ³` into `M`, invariant under the glide,
which is the band on the plane of the first two coordinates and such that at every point of the
first axis the derivative in the third direction vanishes or `Ψ` preserves orientation.  Let `ι`
be a smooth injective orientation-preserving chart which contains the core of the band over a
periodic window, and `m₀` a vector which, read in the chart over the window, completes the two
tangent directions of the band to a positive frame.  Then there is a map `Ψ'` with the same
properties which moreover preserves orientation at the points of the first axis over the interior
of the window, and wherever `Ψ` did. -/
theorem exists_step (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) {β : ℝ × ℝ → M}
    (hhalf : ∀ s t, β (s + 1 / 2, t) = β (s, -t))
    (hΨ : ContMDiff (𝓡 3) I ∞ Ψ) (hglide : ∀ q, Ψ (glide q) = Ψ q)
    (hΨb : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = β (q 0, q 1))
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ : ℝ)
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      β (s, 0) ∈ range ι ∧
        0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ β) (s, 0) (1, 0))
          (fderiv ℝ (Function.invFunOn ι univ ∘ β) (s, 0) (0, 1)), m₀⟫_ℝ)
    (hdich : ∀ s,
      mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
      (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) :
    ∃ Ψ' : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ' ∧
      (∀ q, Ψ' (glide q) = Ψ' q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ' q = β (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I Ψ' !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0]) ∧
      (∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0]) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0] := by
  have hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q := fun q => by
    rw [← glide_glide, hglide, hglide]
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hrange : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      Ψ !₂[s, 0, 0] ∈ range ι := fun s hs => by
    rw [hΨb _ (by simp)]
    exact (hwin s hs).1
  obtain ⟨ρ, hρ, hbox⟩ := exists_pos_forall_mem_of_window (O := Ψ ⁻¹' range ι)
    (hopen.preimage hΨ.continuous) (fun q => by rw [mem_preimage, mem_preimage, hper]) hrange
  -- the step over the window about `s₀`
  obtain ⟨h1sm, h1per, h1b, h1dich, h1keep, h1gain⟩ :=
    stepMap_spec hι hinj ho hΨ hper hΨb m₀ s₀ δ hwin hdich hρ hbox
  -- the box over the window about `s₀ + 1/2` is the glide of the first box
  have hbox₂ : ∀ q : EuclideanSpace ℝ (Fin 3), Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - (s₀ + 1 / 2))) → |q 1| ≤ ρ → |q 2| ≤ ρ →
      stepMap ι Ψ m₀ s₀ δ ρ q ∈ range ι := by
    intro q h0 h1 h2
    have hq : Ψ q ∈ range ι := by
      have e : glide !₂[q 0 - 1 / 2, -q 1, -q 2] = q := by
        ext j
        fin_cases j <;> simp [glide]
      rw [← e, hglide]
      refine hbox _ ?_ ?_ ?_
      · have e0 : (!₂[q 0 - 1 / 2, -q 1, -q 2] : EuclideanSpace ℝ (Fin 3)) 0 - s₀ =
            q 0 - (s₀ + 1 / 2) := by
          simp
          ring
        rw [e0]
        exact h0
      · simpa using h1
      · simpa using h2
    rw [stepMap_of_mem m₀ s₀ δ ρ hq]
    exact mem_range_self _
  -- over it the vector `-m₀` completes the tangent directions of the band to a positive frame
  have hwin₂ : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - (s₀ + 1 / 2))) →
      β (s, 0) ∈ range ι ∧
        0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ β) (s, 0) (1, 0))
          (fderiv ℝ (Function.invFunOn ι univ ∘ β) (s, 0) (0, 1)), -m₀⟫_ℝ := by
    intro s hs
    obtain ⟨h1, h2⟩ := hwin (s - 1 / 2) (by
      rw [show s - 1 / 2 - s₀ = s - (s₀ + 1 / 2) by ring]
      exact hs)
    have hβs : β (s, 0) = β (s - 1 / 2, 0) := by
      have := hhalf (s - 1 / 2) 0
      rwa [sub_add_cancel, neg_zero] at this
    refine ⟨hβs ▸ h1, ?_⟩
    set g := Function.invFunOn ι univ ∘ β with hg
    set R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ) with hR
    have hRapp : ∀ p : ℝ × ℝ, R p = (p.1, -p.2) := fun p => rfl
    have hgR : g = (fun p => g (p + (-(1 / 2 : ℝ), (0 : ℝ)))) ∘ R := by
      funext p
      have := hhalf (p.1 - 1 / 2) p.2
      rw [sub_add_cancel] at this
      simp only [hg, Function.comp_apply, hRapp, Prod.mk_add_mk, add_zero]
      rw [← sub_eq_add_neg]
      exact congrArg _ this
    have hfd : fderiv ℝ g (s, 0) =
        (fderiv ℝ g (s - 1 / 2, 0)).comp (R : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      conv_lhs => rw [hgR]
      rw [ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right, hRapp]
      simp only [Prod.mk_add_mk, neg_zero, add_zero]
      rw [← sub_eq_add_neg]
    have key : ∀ a c m : EuclideanSpace ℝ (Fin 3),
        ⟪Knot.cross a (-c), -m⟫_ℝ = ⟪Knot.cross a c, m⟫_ℝ := by
      intro a c m
      rw [Knot.inner_eq_three, Knot.inner_eq_three]
      simp [Knot.cross]
      ring
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hRapp, hRapp,
      show (((0 : ℝ), (1 : ℝ)).1, -((0 : ℝ), (1 : ℝ)).2) = -((0 : ℝ), (1 : ℝ)) by simp,
      show (((1 : ℝ), (0 : ℝ)).1, -((1 : ℝ), (0 : ℝ)).2) = ((1 : ℝ), (0 : ℝ)) by simp,
      map_neg, key]
    exact h2
  -- the step over the window about `s₀ + 1/2`
  obtain ⟨h2sm, -, h2b, h2dich, h2keep, -⟩ :=
    stepMap_spec hι hinj ho h1sm h1per h1b (-m₀) (s₀ + 1 / 2) δ hwin₂ h1dich hρ hbox₂
  exact ⟨_, h2sm, stepMap_stepMap_glide hinj hglide m₀ s₀ δ ρ, h2b, h2dich,
    fun s h => h2keep s (h1keep s h), fun s h => h2keep s (h1gain s h)⟩

end Step

/-! ### The extension of the doubled band -/

/-- **Orientation along the core of a Möbius band.**  For a band `β` in an oriented
three-manifold with `β (s + 1/2, t) = β (s, -t)` there is a smooth map `Ψ` of `ℝ³`, invariant
under the glide, which is the band on the plane of the first two coordinates and preserves
orientation at every point of the first axis. -/
theorem exists_preservesAt_axis (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hhalf : ∀ s t, β (s + 1 / 2, t) = β (s, -t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0))) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (glide q) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = β (q 0, q 1)) ∧
      ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
  have hper : ∀ s t, β (s + 1, t) = β (s, t) := fun s t => by
    have h1 := hhalf (s + 1 / 2) t
    rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring] at h1
    rw [h1, hhalf, neg_neg]
  choose ι m₀ δ hι hιinj ho hδ hδ' hwin using CoreTube.exists_window o hE hβ hper hinj hint
  set U : ℝ → Set ℝ := fun s₀ =>
    {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))} with hU
  have hUo : ∀ s₀, IsOpen (U s₀) := fun s₀ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo
    (fun s (_ : s ∈ Icc (0 : ℝ) 1) => mem_iUnion.2 ⟨s, cos_lt_cos_self (hδ s) (hδ' s) s⟩)
  have key : ∀ t : Finset ℝ, ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (glide q) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = β (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) ∧
      ∀ s₀ ∈ t, ∀ s ∈ U s₀, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨β ∘ planeProj, hβ.comp planeProj.contMDiff, fun q => ?_, fun q _ => rfl,
        fun s => Or.inl ?_, fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
      · simp only [Function.comp_apply, planeProj_apply, glide_apply_zero, glide_apply_one]
        rw [hhalf, neg_neg]
      · have h := mfderiv_comp (I := (𝓡 3)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
          (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (g := β) (f := planeProj)
          (hβ.mdifferentiableAt (by simp)) planeProj.differentiableAt.mdifferentiableAt
        have hz : planeProj (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [planeProj_apply]
          simp
        have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj !₂[s, 0, 0]
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [mfderiv_eq_fderiv, planeProj.fderiv]
          exact hz
        refine (DFunLike.congr_fun h _).trans ?_
        exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (planeProj !₂[s, 0, 0])) h2).trans (map_zero _)
    | insert a t _ ih =>
      obtain ⟨Ψ, hΨ, hΨg, hΨb, hdich, hpres⟩ := ih
      obtain ⟨Ψ', hΨ', hΨ'g, hΨ'b, hdich', hkeep, hgain⟩ :=
        exists_step (hι a) (hιinj a) (ho a) hhalf hΨ hΨg hΨb (m₀ a) a (δ a) (hwin a) hdich
      refine ⟨Ψ', hΨ', hΨ'g, hΨ'b, hdich', fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hpres s₀ h s hs)
  obtain ⟨Ψ, hΨ, hΨg, hΨb, -, hpres⟩ := key t
  refine ⟨Ψ, hΨ, hΨg, hΨb, fun s => ?_⟩
  have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hfr)
  refine hpres s₀ hs₀ s ?_
  have h1 : Real.cos (2 * Real.pi * (Int.fract s - s₀)) = Real.cos (2 * Real.pi * (s - s₀)) := by
    rw [Int.fract, show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) -
      ⌊s⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have h2 : Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (Int.fract s - s₀)) := hmem
  rw [h1] at h2
  exact h2

/-! ### Powers of the glide -/

/-- The `k`-th power of the glide of `ℝ³`, for an integer `k`. -/
def glidePow (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 + k / 2, (-1) ^ k * q 1, (-1) ^ k * q 2]

/-- The power zero of the glide is the identity. -/
@[simp]
theorem glidePow_zero (q : EuclideanSpace ℝ (Fin 3)) : glidePow 0 q = q := by
  ext j
  fin_cases j <;> simp [glidePow]

/-- The powers of the glide compose by adding the exponents. -/
theorem glidePow_add (k l : ℤ) (q : EuclideanSpace ℝ (Fin 3)) :
    glidePow (k + l) q = glidePow k (glidePow l q) := by
  have h : ((-1 : ℝ)) ^ (k + l) = (-1) ^ k * (-1) ^ l := zpow_add₀ (by norm_num) k l
  ext j
  fin_cases j
  · simp [glidePow]
    ring
  · simp [glidePow, h, mul_assoc]
  · simp [glidePow, h, mul_assoc]

/-- The first power of the glide is the glide. -/
theorem glidePow_one (q : EuclideanSpace ℝ (Fin 3)) : glidePow 1 q = glide q := by
  ext j
  fin_cases j <;> simp [glidePow, glide]

/-- An even power of the glide is a translation along the first axis. -/
theorem glidePow_two_mul (n : ℤ) (q : EuclideanSpace ℝ (Fin 3)) :
    glidePow (2 * n) q = !₂[q 0 + n, q 1, q 2] := by
  have h : ((-1 : ℝ)) ^ (2 * n) = 1 := (even_two_mul n).neg_one_zpow
  ext j
  fin_cases j <;> simp [glidePow, h]

/-- The powers of the glide are continuous. -/
theorem continuous_glidePow (k : ℤ) : Continuous (glidePow k) := by
  have h : glidePow k = fun q : EuclideanSpace ℝ (Fin 3) =>
      (q 0 + k / 2) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
        ((-1) ^ k * q 1) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) +
        ((-1) ^ k * q 2) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
    funext q
    ext j
    fin_cases j <;> simp [glidePow]
  have hc : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  rw [h]
  exact ((((hc 0).add continuous_const).smul continuous_const).add
    ((continuous_const.mul (hc 1)).smul continuous_const)).add
    ((continuous_const.mul (hc 2)).smul continuous_const)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A map invariant under the glide is invariant under its powers. -/
theorem apply_glidePow {Ψ : EuclideanSpace ℝ (Fin 3) → M} (hglide : ∀ q, Ψ (glide q) = Ψ q)
    (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) : Ψ (glidePow k q) = Ψ q := by
  induction k using Int.induction_on with
  | zero => rw [glidePow_zero]
  | succ n ih =>
    rw [add_comm, glidePow_add, glidePow_one, hglide, ih]
  | pred n ih =>
    have h := hglide (glidePow (-(n : ℤ) - 1) q)
    rw [← glidePow_one, ← glidePow_add, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring] at h
    rw [← h, ih]

/-! ### The tube -/

/-- **The tube along the doubled band.**  Let `β` be a smooth band in an oriented three-manifold
with `β (s + 1/2, t) = β (s, -t)`, with injective differential along its core, whose core meets
itself only at parameters differing by half-integers and lies in the interior of `M` and in an
open set `V`.  Then `β` extends to a smooth map `Ψ` of `ℝ³`, invariant under the glide, which on
the tube of some radius `r` about the first axis preserves orientation, takes its values in `V`
and is injective up to the powers of the glide. -/
theorem exists_glide_tube [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hhalf : ∀ s t, β (s + 1 / 2, t) = β (s, -t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, 0)))
    (hcore : ∀ s s', β (s, 0) = β (s', 0) → ∃ k : ℤ, s' = s + k / 2)
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0))) {V : Set M} (hV : IsOpen V)
    (hβV : ∀ s, β (s, 0) ∈ V) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ), 0 < r ∧ ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (glide q) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = β (q 0, q 1)) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q ∧ Ψ q ∈ V) ∧
      ∀ q q' : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r → |q' 1| ≤ r → |q' 2| ≤ r →
        Ψ q = Ψ q' → ∃ k : ℤ, q' = glidePow k q := by
  obtain ⟨Ψ, hΨ, hΨg, hΨb, hpres⟩ := exists_preservesAt_axis o hE hβ hhalf hinj hint
  have hΨper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q := fun q => by
    rw [← glide_glide, hΨg, hΨg]
  have hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = β (s, 0) := fun s => by
    rw [hΨb _ (by simp)]
    simp
  have hΨper' : ∀ q : EuclideanSpace ℝ (Fin 3),
      Ψ (q + -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) = Ψ q := fun q => by
    rw [← hΨper (q + -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))), neg_add_cancel_right]
  -- orientation and values near the axis
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_pos_forall_mem_of_window
    (O := {q | (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q} ∩ Ψ ⁻¹' V)
    (by
      rw [isOpen_iff_mem_nhds]
      rintro q ⟨hq, hqV⟩
      exact Filter.inter_mem (hq.eventually (hΨ.contMDiffAt.of_le (by simp)))
        ((hV.preimage hΨ.continuous).mem_nhds hqV))
    (fun q => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨preservesAt_of_add hΨ hΨper h1, by rwa [mem_preimage, hΨper] at h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨preservesAt_of_add hΨ hΨper' ?_, by rwa [mem_preimage, hΨper]⟩
        rwa [add_neg_cancel_right])
    (s₀ := 0) (δ := 1 / 2) (fun s _ => ⟨hpres s, by rw [mem_preimage, hax]; exact hβV s⟩)
  have hall : ∀ x : ℝ, Real.cos (2 * Real.pi * (1 / 2)) ≤ Real.cos (2 * Real.pi * (x - 0)) :=
    fun x => by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      exact Real.neg_one_le_cos _
  -- injectivity near the axis up to the powers of the glide
  obtain ⟨ε, hε, hε'⟩ := NormalBand.exists_pos_forall_injOn_shift (ι := Unit)
    (Φ := fun _ => Ψ) (fun _ => hΨ.continuous) (τ := glidePow) continuous_glidePow
    isCompact_box (h := fun q : EuclideanSpace ℝ (Fin 3) => max |q 1| |q 2|)
    (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.abs).max
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.abs))
    (by
      intro _ _ x _ y _ hx0 hy0 hxy
      refine ⟨rfl, ?_⟩
      have hx1 : x 1 = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hx0)
      have hx2 : x 2 = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hx0)
      have hy1 : y 1 = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hy0)
      have hy2 : y 2 = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hy0)
      have hx : x = !₂[x 0, 0, 0] := by
        ext j
        fin_cases j <;> simp [hx1, hx2]
      have hy : y = !₂[y 0, 0, 0] := by
        ext j
        fin_cases j <;> simp [hy1, hy2]
      have hxy' : β (x 0, 0) = β (y 0, 0) := by
        rw [← hax, ← hax, ← hx, ← hy]
        exact hxy
      obtain ⟨k, hk⟩ := hcore _ _ hxy'
      obtain ⟨B, hB, -⟩ := hpres (x 0)
      obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_of_injective_mfderiv hΨ
        (x₀ := !₂[x 0, 0, 0]) fun v w hvw => B.injective ((hB v).trans (hvw.trans (hB w).symm))
      have hxU : x ∈ interior U := by
        rw [hx]
        exact mem_interior_iff_mem_nhds.2 hU
      refine ⟨-k, interior U, isOpen_interior, hUinj.mono interior_subset, hxU, ?_⟩
      have e : glidePow (-k) y = x := by
        ext j
        fin_cases j
        · simp [glidePow, hk]
          ring
        · simp [glidePow, hx1, hy1]
        · simp [glidePow, hx2, hy2]
      rw [e]
      exact hxU)
  set r : ℝ := min r₁ (min ε 1) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hε one_pos)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Ψ, r, hr0, hΨ, hΨg, hΨb, fun q h1 h2 =>
    hbox₁ q (hall _) (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _)),
    fun q q' h1 h2 h1' h2' hqq' => ?_⟩
  -- both points are brought over the interval `[0, 1]` by translations
  have hbox : ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ r → |p 2| ≤ r →
      glidePow (2 * -⌊p 0⌋) p ∈
        {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (0 : ℝ) 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} ∧
      max |(glidePow (2 * -⌊p 0⌋) p) 1| |(glidePow (2 * -⌊p 0⌋) p) 2| ≤ ε := by
    intro p hp1 hp2
    rw [glidePow_two_mul]
    have e0 : (!₂[p 0 + (-⌊p 0⌋ : ℤ), p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0 =
        Int.fract (p 0) := by
      show p 0 + ((-⌊p 0⌋ : ℤ) : ℝ) = Int.fract (p 0)
      rw [Int.fract, Int.cast_neg]
      ring
    have e1 : (!₂[p 0 + (-⌊p 0⌋ : ℤ), p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1 = p 1 := by simp
    have e2 : (!₂[p 0 + (-⌊p 0⌋ : ℤ), p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2 = p 2 := by simp
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [e0]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [e1]
      exact hp1.trans hr1
    · rw [e2]
      exact hp2.trans hr1
    · rw [e1, e2]
      exact max_le (hp1.trans hrε) (hp2.trans hrε)
  obtain ⟨hxK, hxε⟩ := hbox q h1 h2
  obtain ⟨hyK, hyε⟩ := hbox q' h1' h2'
  obtain ⟨-, k, U, -, hUinj, hxU, hyU⟩ := hε' () () _ hxK _ hyK hxε hyε
    (by rw [apply_glidePow hΨg, apply_glidePow hΨg, hqq'])
  have hkey := hUinj hyU hxU (by
    rw [apply_glidePow hΨg, apply_glidePow hΨg, apply_glidePow hΨg, hqq'])
  refine ⟨-(k + 2 * -⌊q' 0⌋) + 2 * -⌊q 0⌋, ?_⟩
  calc q' = glidePow (-(k + 2 * -⌊q' 0⌋)) (glidePow (k + 2 * -⌊q' 0⌋) q') := by
        rw [← glidePow_add, neg_add_cancel, glidePow_zero]
    _ = glidePow (-(k + 2 * -⌊q' 0⌋)) (glidePow (2 * -⌊q 0⌋) q) := by
        rw [glidePow_add k, hkey]
    _ = glidePow (-(k + 2 * -⌊q' 0⌋) + 2 * -⌊q 0⌋) q := (glidePow_add _ _ _).symm

/-! ### The tube along a Möbius band -/

/-- The linear map which carries the parameters `(s, u, v)` of the tube along a Möbius band to
the point `(s / 4π, u, v)` of `ℝ³`. -/
def tubeParam : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((1 / (4 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))

/-- The coordinates of the point of `ℝ³` of given parameters. -/
theorem tubeParam_apply (p : ℝ × ℝ × ℝ) :
    tubeParam p = !₂[p.1 / (4 * Real.pi), p.2.1, p.2.2] := by
  ext j
  fin_cases j <;> simp [tubeParam, div_eq_inv_mul]

/-- Different parameters give different points of `ℝ³`. -/
theorem injective_tubeParam : Injective tubeParam := by
  intro p p' h
  rw [tubeParam_apply, tubeParam_apply] at h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact Prod.ext ((div_left_inj' hpi).1 h0) (Prod.ext h1 h2)

/-- **The tube along a Möbius band.**  Let `f` be a Möbius band in an oriented three-manifold
`M`: a smooth map with `f (s + 2π, u) = f (s, -u)` whose differential is injective along its core
`s ↦ f (s, 0)`, an embedded closed curve in the interior of `M`, and let `V` be an open set
containing the core.  Then there are `l > 0` and a smooth map `N` of three variables with
`N (s, u, 0) = f (s, u)`, invariant under the glide `(s, u, v) ↦ (s + 2π, -u, -v)`, which at the
points with `|u|, |v| ≤ l` has injective differential and takes its values in the interior of `M`
and in `V`, and which takes the same value at two such points only if they differ by a power of
the glide. -/
theorem exists_tube [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hanti : ∀ s u, f (s + 2 * Real.pi, u) = f (s, -u))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)))
    (hcore : ∀ s s', f (s, 0) = f (s', 0) → ∃ k : ℤ, s' = s + k * (2 * Real.pi))
    (hint : ∀ s, I.IsInteriorPoint (f (s, 0))) {V : Set M} (hV : IsOpen V)
    (hfV : ∀ s, f (s, 0) ∈ V) :
    ∃ (l : ℝ) (N : ℝ × ℝ × ℝ → M), 0 < l ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ N ∧
      (∀ s u, N (s, u, 0) = f (s, u)) ∧
      (∀ s u v, N (s + 2 * Real.pi, -u, -v) = N (s, u, v)) ∧
      (∀ s u v, |u| ≤ l → |v| ≤ l →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I N (s, u, v)) ∧
          I.IsInteriorPoint (N (s, u, v)) ∧ N (s, u, v) ∈ V) ∧
      ∀ s u v s' u' v', |u| ≤ l → |v| ≤ l → |u'| ≤ l → |v'| ≤ l →
        N (s, u, v) = N (s', u', v') →
        ∃ k : ℤ, s' = s + k * (2 * Real.pi) ∧ u' = (-1) ^ k * u ∧ v' = (-1) ^ k * v := by
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  -- the doubled band
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((4 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLapp : ∀ p : ℝ × ℝ, L p = (4 * Real.pi * p.1, p.2) := fun p => rfl
  have hLinj : Injective L := by
    intro p p' h
    rw [hLapp, hLapp, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hpi.ne' h.1) h.2
  have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (f ∘ L) := hf.comp L.contMDiff
  have hhalf : ∀ s t, (f ∘ L) (s + 1 / 2, t) = (f ∘ L) (s, -t) := fun s t => by
    show f (4 * Real.pi * (s + 1 / 2), t) = f (4 * Real.pi * s, -t)
    rw [show 4 * Real.pi * (s + 1 / 2) = 4 * Real.pi * s + 2 * Real.pi by ring, hanti]
  have hβinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ L) (s, 0)) := fun s => by
    have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      ((s, 0) : ℝ × ℝ) (g := f) (f := L) (hf.mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    rw [h, mfderiv_eq_fderiv, L.fderiv]
    exact (hinj (4 * Real.pi * s)).comp hLinj
  have hβcore : ∀ s s', (f ∘ L) (s, 0) = (f ∘ L) (s', 0) → ∃ k : ℤ, s' = s + k / 2 := by
    intro s s' h
    obtain ⟨k, hk⟩ := hcore (4 * Real.pi * s) (4 * Real.pi * s') h
    refine ⟨k, ?_⟩
    have h1 : 4 * Real.pi * s' = 4 * Real.pi * (s + k / 2) := by
      rw [hk]
      ring
    exact mul_left_cancel₀ hpi.ne' h1
  obtain ⟨Ψ, r, hr, hΨ, hΨg, hΨb, hΨin, hΨinj⟩ := exists_glide_tube o hE hβ hhalf hβinj
    hβcore (fun s => hint _) hV (fun s => hfV _)
  have hcoord : ∀ (p : ℝ × ℝ × ℝ), tubeParam p 0 = p.1 / (4 * Real.pi) ∧
      tubeParam p 1 = p.2.1 ∧ tubeParam p 2 = p.2.2 := fun p => by
    rw [tubeParam_apply]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨r, fun p => Ψ (tubeParam p), hr, hΨ.comp tubeParam.contMDiff, fun s u => ?_,
    fun s u v => ?_, fun s u v hu hv => ?_, fun s u v s' u' v' hu hv hu' hv' h => ?_⟩
  · show Ψ (tubeParam (s, u, 0)) = f (s, u)
    rw [hΨb _ (hcoord (s, u, 0)).2.2, (hcoord (s, u, 0)).1, (hcoord (s, u, 0)).2.1]
    show f (4 * Real.pi * (s / (4 * Real.pi)), u) = f (s, u)
    rw [mul_div_cancel₀ _ hpi.ne']
  · have e : tubeParam (s + 2 * Real.pi, -u, -v) = glide (tubeParam (s, u, v)) := by
      rw [tubeParam_apply, tubeParam_apply]
      ext j
      fin_cases j
      · simp [glide]
        field_simp
        ring
      · simp [glide]
      · simp [glide]
    show Ψ (tubeParam (s + 2 * Real.pi, -u, -v)) = Ψ (tubeParam (s, u, v))
    rw [e, hΨg]
  · obtain ⟨hq, hqV⟩ := hΨin (tubeParam (s, u, v)) (by rwa [(hcoord (s, u, v)).2.1])
      (by rwa [(hcoord (s, u, v)).2.2])
    obtain ⟨B, hB, -⟩ := hq
    refine ⟨?_, ?_, hqV⟩
    · have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓡 3) (I'' := I)
        ((s, u, v) : ℝ × ℝ × ℝ) (g := Ψ) (f := tubeParam) (hΨ.mdifferentiableAt (by simp))
        tubeParam.differentiableAt.mdifferentiableAt
      rw [show (fun p => Ψ (tubeParam p)) = Ψ ∘ tubeParam from rfl, h, mfderiv_eq_fderiv,
        tubeParam.fderiv]
      have hBinj : Injective (mfderiv (𝓡 3) I Ψ (tubeParam (s, u, v))) := fun v w hvw =>
        B.injective ((hB v).trans (hvw.trans (hB w).symm))
      exact hBinj.comp injective_tubeParam
    · exact (hΨ.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (fun w => ⟨B.symm w, by rw [← hB, B.apply_symm_apply]⟩)
        BoundarylessManifold.isInteriorPoint
  · obtain ⟨k, hk⟩ := hΨinj _ _ (by rwa [(hcoord (s, u, v)).2.1])
      (by rwa [(hcoord (s, u, v)).2.2]) (by rwa [(hcoord (s', u', v')).2.1])
      (by rwa [(hcoord (s', u', v')).2.2]) h
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hk
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hk
    have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hk
    simp only [glidePow, (hcoord (s, u, v)).1, (hcoord (s, u, v)).2.1, (hcoord (s, u, v)).2.2,
      (hcoord (s', u', v')).1, (hcoord (s', u', v')).2.1, (hcoord (s', u', v')).2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    refine ⟨k, ?_, h1, h2⟩
    have h3 : s' / (4 * Real.pi) * (4 * Real.pi) = (s / (4 * Real.pi) + k / 2) * (4 * Real.pi) :=
      congrArg (· * (4 * Real.pi)) h0
    rw [div_mul_cancel₀ _ hpi.ne', add_mul, div_mul_cancel₀ _ hpi.ne'] at h3
    rw [h3]
    ring

end Skein.MoebiusTube
