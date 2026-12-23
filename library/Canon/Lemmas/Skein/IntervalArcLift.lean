/-
Vertical bands over an arc that is given as a map of the interval `[0, 1]`: they are tangles, and
all of them have one class in the skein module.
-/
import Canon.Lemmas.Skein.TwoArcsLift
import Mathlib.Topology.Separation.Connected

/-!
# Vertical bands over an embedded arc of the interval

Let `α : [0, 1] → M` be a smooth injective immersion of the interval into a surface that meets
the boundary exactly at its two ends, which lie in an end locus `X`, in different connected
components of it.  Then the vertical band over `α`, at any smooth height and with any positive
half-width, is a boundary tangle with one rectangle, and all the tangles whose points are those
of such bands have one class in the skein module.

## Main statements

* `Skein.IntervalArcLift.connectedComponentIn_eq_singleton_of_finite`: the connected components
  of a finite subset of a `T₁` space are its points.
* `Skein.IntervalArcLift.mfderivWithin_comp_projIcc_ne_zero`: an immersion of the interval, read
  on the line through the projection onto the interval, has nonzero velocity within `[0, 1]`.
* `Skein.IntervalArcLift.exists_statedTangle_band`: a tangle whose points are those of the
  vertical band over `α` exists, at every smooth height and for every positive half-width.
* `Skein.IntervalArcLift.mk_eq_of_band`: two tangles whose points are those of vertical bands
  over `α` have the same class in the skein module.
* `Skein.IntervalArcLift.mk_eq_of_band_family`: two tangles whose points are those of vertical
  bands over two arcs of a smooth family of such arcs have the same class in the skein module.
-/

open scoped Manifold ContDiff Topology
open Set Skein MullerSkein

namespace Skein.IntervalArcLift

/-- A point of a finite subset of a `T₁` space is a connected component of the subset. -/
theorem connectedComponentIn_eq_singleton_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {A : Set X} (hA : A.Finite) {p : X} (hp : p ∈ A) : connectedComponentIn A p = {p} := by
  refine Set.Subsingleton.eq_singleton_of_mem ?_ (mem_connectedComponentIn hp)
  by_contra hne
  exact (IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
    (Set.not_subsingleton_iff.1 hne)) (hA.subset (connectedComponentIn_subset A p))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {α : Icc (0 : ℝ) 1 → M}

/-- An immersion of the interval `[0, 1]`, read on the real line through the projection onto the
interval, has nonzero velocity within `[0, 1]` at every point of the interval. -/
theorem mfderivWithin_comp_projIcc_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hα : MDifferentiableAt (𝓡∂ 1) I α (projIcc 0 1 zero_le_one t))
    (hd : Function.Injective (mfderiv (𝓡∂ 1) I α (projIcc 0 1 zero_le_one t))) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun s => α (projIcc 0 1 zero_le_one s)) (Icc 0 1) t ≠ 0 := by
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
      (Icc 0 1) t := (contMDiffOn_projIcc (n := 1) t ht).mdifferentiableWithinAt one_ne_zero
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) I (α ∘ projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t =
      (mfderiv (𝓡∂ 1) I α (projIcc 0 1 zero_le_one t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin t hα hproj hu
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (projIcc 0 1 zero_le_one t) :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hcomp' : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (projIcc 0 1 zero_le_one t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin t hval hproj hu
  have hid : fderivWithin ℝ ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc (0 : ℝ) 1 zero_le_one)
      (Icc 0 1) t = ContinuousLinearMap.id ℝ ℝ := by
    rw [fderivWithin_congr (f := id) (fun s hs => by simp [projIcc_of_mem _ hs])
      (by simp [projIcc_of_mem _ ht])]
    exact fderivWithin_id ((uniqueDiffOn_Icc zero_lt_one) t ht)
  intro h0
  have hD : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t = 0 := by
    refine ContinuousLinearMap.ext fun v => hd ?_
    have h1 := congrArg (fun L => L v) (hcomp.symm.trans h0)
    simpa using h1
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t
      (1 : ℝ) = (0 : ℝ) := by
    rw [hcomp', hD, ContinuousLinearMap.comp_zero]
    rfl
  rw [mfderivWithin_eq_fderivWithin, hid] at h1
  exact one_ne_zero (α := ℝ) h1

/-- The points of the vertical band over a map of the interval. -/
theorem band_eq_comp_projIcc {F : Type*} (α : Icc (0 : ℝ) 1 → F) (η : Icc (0 : ℝ) 1 → ℝ)
    (r : ℝ) :
    {p : F × ℝ | ∃ c, p.1 = α c ∧ |p.2 - η c| ≤ r} =
      {p | ∃ c : Icc (0 : ℝ) 1, p.1 = α (projIcc 0 1 zero_le_one c) ∧ |p.2 - η c| ≤ r} := by
  simp only [projIcc_val]

variable {X : Set M}

/-- **The vertical band over an embedded arc of the interval is a tangle.**  Let `α` be a smooth
injective immersion of the interval `[0, 1]` into a surface that meets the boundary exactly at
its two ends, which lie in the end locus `X`, in different connected components of it.  Then the
vertical band over `α`, at a smooth height `η` and with a half-width `r > 0`, read over the
parameters of the line through the projection onto the interval, is a boundary tangle with one
rectangle. -/
theorem isTangleParam_verticalBand (hα : ContMDiff (𝓡∂ 1) I ∞ α)
    (hd : ∀ c, Function.Injective (mfderiv (𝓡∂ 1) I α c)) (hinj : Function.Injective α)
    (hbd : ∀ c, α c ∈ I.boundary M ↔ c = ⊥ ∨ c = ⊤) (hX : α ⊥ ∈ X ∧ α ⊤ ∈ X)
    (hcomp : connectedComponentIn X (α ⊥) ≠ connectedComponentIn X (α ⊤))
    {η : Icc (0 : ℝ) 1 → ℝ} (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) {r : ℝ} (hr : 0 < r) :
    IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => α (projIcc 0 1 zero_le_one t))
        (fun t => η (projIcc 0 1 zero_le_one t)) r) := by
  have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = ⊥ := projIcc_left _
  have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⊤ := projIcc_right _
  refine isTangleParam_verticalArc _ (hα.comp_contMDiffOn contMDiffOn_projIcc)
    (fun t ht => mfderivWithin_comp_projIcc_ne_zero ht ((hα _).mdifferentiableAt (by simp))
      (hd _))
    (TwoArcsLift.contDiffOn_comp_projIcc hη) hr (fun s hs t ht e => ?_) (fun t ht => ?_)
    (by rw [h0]; exact hX.1) (by rw [h1]; exact hX.2) (fun e => absurd e (by rw [h0, h1]; exact hcomp))
  · have h2 := hinj e
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h2
    exact congrArg Subtype.val h2
  · rw [projIcc_of_mem _ ht, hbd]
    exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- **A vertical band over an embedded arc of the interval is a tangle**, at every smooth height
and for every positive half-width: there is a boundary tangle with end locus `X` whose points
are the points `(α c, h)` with `|h - η c| ≤ r`. -/
theorem exists_statedTangle_band (hα : ContMDiff (𝓡∂ 1) I ∞ α)
    (hd : ∀ c, Function.Injective (mfderiv (𝓡∂ 1) I α c)) (hinj : Function.Injective α)
    (hbd : ∀ c, α c ∈ I.boundary M ↔ c = ⊥ ∨ c = ⊤) (hX : α ⊥ ∈ X ∧ α ⊤ ∈ X)
    (hcomp : connectedComponentIn X (α ⊥) ≠ connectedComponentIn X (α ⊤))
    {η : Icc (0 : ℝ) 1 → ℝ} (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) {r : ℝ} (hr : 0 < r) :
    ∃ T : StatedTangle I X Unit, T.1.1 = {p : M × ℝ | ∃ c, p.1 = α c ∧ |p.2 - η c| ≤ r} := by
  refine ⟨arcTangle (isTangleParam_verticalBand hα hd hinj hbd hX hcomp hη hr) () (), ?_⟩
  rw [arcTangle_bands, image_verticalBand_bandRect _ _ hr, band_eq_comp_projIcc]
  exact (TwoArcsLift.band_eq _ η r).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **All the vertical bands over an embedded arc of the interval have one class.**  Let `α` be
a smooth injective immersion of the interval `[0, 1]` into a surface that meets the boundary
exactly at its two ends, which lie in the end locus `X`, in different connected components of
it.  Two tangles whose points are those of vertical bands over `α`, at smooth heights and with
positive half-widths, have the same class in the skein module. -/
theorem mk_eq_of_band (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (q : Rˣ)
    (hα : ContMDiff (𝓡∂ 1) I ∞ α) (hd : ∀ c, Function.Injective (mfderiv (𝓡∂ 1) I α c))
    (hinj : Function.Injective α) (hbd : ∀ c, α c ∈ I.boundary M ↔ c = ⊥ ∨ c = ⊤)
    (hX : α ⊥ ∈ X ∧ α ⊤ ∈ X)
    (hcomp : connectedComponentIn X (α ⊥) ≠ connectedComponentIn X (α ⊤))
    {T T' : StatedTangle I X Unit} {η η' : Icc (0 : ℝ) 1 → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) (hη' : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η')
    (hT : T.1.1 = {p : M × ℝ | ∃ c, p.1 = α c ∧ |p.2 - η c| ≤ r})
    (hT' : T'.1.1 = {p : M × ℝ | ∃ c, p.1 = α c ∧ |p.2 - η' c| ≤ r'}) :
    mk o X R q T = mk o X R q T' := by
  have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = ⊥ := projIcc_left _
  have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⊤ := projIcc_right _
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => α (projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
    hα.comp_contMDiffOn contMDiffOn_projIcc
  have hγ' : ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) I (fun t => α (projIcc 0 1 zero_le_one t)) (Icc 0 1) t ≠ 0 :=
    fun t ht => mfderivWithin_comp_projIcc_ne_zero ht ((hα _).mdifferentiableAt (by simp)) (hd _)
  have hinj' : InjOn (fun t => α (projIcc 0 1 zero_le_one t)) (Icc 0 1) := fun s hs t ht e => by
    have h2 := hinj e
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h2
    exact congrArg Subtype.val h2
  have hbd' : ∀ t ∈ Icc (0 : ℝ) 1,
      (α (projIcc 0 1 zero_le_one t) ∈ I.boundary M ↔ t = 0 ∨ t = 1) := fun t ht => by
    rw [projIcc_of_mem _ ht, hbd]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  have hX' : α (projIcc 0 1 zero_le_one 0) ∈ X ∧ α (projIcc 0 1 zero_le_one 1) ∈ X := by
    rw [h0, h1]
    exact hX
  have hcomp' : connectedComponentIn X (α (projIcc 0 1 zero_le_one 0)) ≠
      connectedComponentIn X (α (projIcc 0 1 zero_le_one 1)) := by
    rw [h0, h1]
    exact hcomp
  have href := isTangleParam_verticalBand hα hd hinj hbd hX hcomp hη hr
  rw [band_eq_comp_projIcc] at hT hT'
  rw [TwoArcsLift.mk_eq_of_band_arc o R q hγ hγ' hinj' hbd' hX' hcomp' hr href hr hη hT,
    TwoArcsLift.mk_eq_of_band_arc o R q hγ hγ' hinj' hbd' hX' hcomp' hr href hr' hη' hT']

/-- **The vertical bands over the arcs of a smooth family have one class.**  Let `G` be a smooth
map of the square `[0, 1] × [0, 1]` into a surface, and let `s₀ ≤ s₁` be two parameters such
that for every `s` between them the arc `c ↦ G (s, c)` is an injective immersion that meets the
boundary exactly at its two ends, which lie in the end locus `X`, in different connected
components of it.  Then a tangle whose points are those of a vertical band over the arc number
`s₀` and a tangle whose points are those of a vertical band over the arc number `s₁` have the
same class in the skein module: the bands of height `0` and half-width `1` over the arcs between
them are an isotopy. -/
theorem mk_eq_of_band_family (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (q : Rˣ)
    {G : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → M} (hG : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) I ∞ G)
    {s₀ s₁ : Icc (0 : ℝ) 1} (hs : s₀ ≤ s₁)
    (hd : ∀ s, s₀ ≤ s → s ≤ s₁ → ∀ c,
      Function.Injective (mfderiv (𝓡∂ 1) I (fun c => G (s, c)) c))
    (hinj : ∀ s, s₀ ≤ s → s ≤ s₁ → Function.Injective fun c => G (s, c))
    (hbd : ∀ s, s₀ ≤ s → s ≤ s₁ → ∀ c, G (s, c) ∈ I.boundary M ↔ c = ⊥ ∨ c = ⊤)
    (hX : ∀ s, s₀ ≤ s → s ≤ s₁ → G (s, ⊥) ∈ X ∧ G (s, ⊤) ∈ X)
    (hcomp : ∀ s, s₀ ≤ s → s ≤ s₁ →
      connectedComponentIn X (G (s, ⊥)) ≠ connectedComponentIn X (G (s, ⊤)))
    {T T' : StatedTangle I X Unit} {η η' : Icc (0 : ℝ) 1 → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) (hη' : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η')
    (hT : T.1.1 = {p : M × ℝ | ∃ c, p.1 = G (s₀, c) ∧ |p.2 - η c| ≤ r})
    (hT' : T'.1.1 = {p : M × ℝ | ∃ c, p.1 = G (s₁, c) ∧ |p.2 - η' c| ≤ r'}) :
    mk o X R q T = mk o X R q T' := by
  -- the smooth step from `s₀` to `s₁`
  have hσmem : ∀ u : ℝ, (s₀ : ℝ) + ((s₁ : ℝ) - s₀) * Real.smoothTransition u ∈
      Icc (s₀ : ℝ) s₁ := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have h2 : (0 : ℝ) ≤ (s₁ : ℝ) - s₀ := sub_nonneg.2 hs
    exact ⟨by nlinarith, by nlinarith⟩
  have hσ01 : ∀ u : ℝ, (s₀ : ℝ) + ((s₁ : ℝ) - s₀) * Real.smoothTransition u ∈
      Icc (0 : ℝ) 1 := fun u => ⟨s₀.2.1.trans (hσmem u).1, (hσmem u).2.trans s₁.2.2⟩
  let τ : ℝ → Icc (0 : ℝ) 1 := fun u =>
    projIcc 0 1 zero_le_one ((s₀ : ℝ) + ((s₁ : ℝ) - s₀) * Real.smoothTransition u)
  have hτval : ∀ u, (τ u : ℝ) = (s₀ : ℝ) + ((s₁ : ℝ) - s₀) * Real.smoothTransition u :=
    fun u => congrArg Subtype.val (projIcc_of_mem zero_le_one (hσ01 u))
  have hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ τ := by
    have hsm : ContDiff ℝ ∞
        (fun u : ℝ => (s₀ : ℝ) + ((s₁ : ℝ) - s₀) * Real.smoothTransition u) :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    exact contMDiffOn_projIcc.comp_contMDiff hsm.contMDiff hσ01
  have hτ0 : τ 0 = s₀ := Subtype.ext (by rw [hτval, Real.smoothTransition.zero]; ring)
  have hτ1 : τ 1 = s₁ := Subtype.ext (by rw [hτval, Real.smoothTransition.one]; ring)
  have hτle : ∀ u, s₀ ≤ τ u ∧ τ u ≤ s₁ := fun u =>
    ⟨Subtype.coe_le_coe.1 (by rw [hτval]; exact (hσmem u).1),
      Subtype.coe_le_coe.1 (by rw [hτval]; exact (hσmem u).2)⟩
  -- the family of bands
  have hslice : ∀ s : Icc (0 : ℝ) 1, ContMDiff (𝓡∂ 1) I ∞ fun c => G (s, c) := fun s =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hfam : ∀ u : ℝ, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => G (τ u, projIcc 0 1 zero_le_one t))
        (fun _ => 0) 1) := fun u =>
    isTangleParam_verticalBand (α := fun c => G (τ u, c)) (hslice _)
      (hd _ (hτle u).1 (hτle u).2) (hinj _ (hτle u).1 (hτle u).2) (hbd _ (hτle u).1 (hτle u).2)
      (hX _ (hτle u).1 (hτle u).2) (hcomp _ (hτle u).1 (hτle u).2)
      (η := fun _ => 0) contMDiff_const one_pos
  have hset : ∀ u : ℝ, (arcTangle (hfam u) () ()).1.1 =
      {p : M × ℝ | ∃ c, p.1 = G (τ u, c) ∧ |p.2 - (fun _ : Icc (0 : ℝ) 1 => (0 : ℝ)) c| ≤ 1} := by
    intro u
    rw [arcTangle_bands, image_verticalBand_bandRect _ _ one_pos]
    ext p
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      exact ⟨projIcc 0 1 zero_le_one t, h1, h2⟩
    · rintro ⟨c, h1, h2⟩
      exact ⟨c, c.2, by rw [projIcc_val]; exact h1, h2⟩
  have hiso : (arcTangle (hfam 0) () ()).IsotopicB (arcTangle (hfam 1) () ()) := by
    refine ⟨0, 1, fun _ i => i.elim0,
      fun u _ => verticalBand (fun t => G (τ u, projIcc 0 1 zero_le_one t)) (fun _ => 0) 1,
      fun _ b => bif b then () else (), ⟨fun i => i.elim0, fun _ => ?_⟩, fun u _ => hfam u,
      rfl, rfl⟩
    have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
        (fun p : ℝ × ℝ × ℝ => (τ p.1, projIcc (0 : ℝ) 1 zero_le_one p.2.1))
        (univ ×ˢ bandRect) :=
      (hτ.comp contDiff_fst.contMDiff).contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub)
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ × ℝ => G (τ p.1, projIcc (0 : ℝ) 1 zero_le_one p.2.1))
        (univ ×ˢ bandRect) := hG.comp_contMDiffOn hpair
    have hsnd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (0 : ℝ) + 1 * p.2.2) := by fun_prop
    exact hfst.prodMk hsnd.contMDiff.contMDiffOn
  have hclass : mk o X R q (arcTangle (hfam 0) () ()) = mk o X R q (arcTangle (hfam 1) () ()) := by
    unfold MullerSkein.mk
    rw [Quot.sound hiso]
  have h0 : (arcTangle (hfam 0) () ()).1.1 =
      {p : M × ℝ | ∃ c, p.1 = G (s₀, c) ∧ |p.2 - (fun _ : Icc (0 : ℝ) 1 => (0 : ℝ)) c| ≤ 1} := by
    rw [hset 0, hτ0]
  have h1 : (arcTangle (hfam 1) () ()).1.1 =
      {p : M × ℝ | ∃ c, p.1 = G (s₁, c) ∧ |p.2 - (fun _ : Icc (0 : ℝ) 1 => (0 : ℝ)) c| ≤ 1} := by
    rw [hset 1, hτ1]
  rw [mk_eq_of_band o R q (hslice s₀) (hd s₀ le_rfl hs) (hinj s₀ le_rfl hs) (hbd s₀ le_rfl hs)
      (hX s₀ le_rfl hs) (hcomp s₀ le_rfl hs) hr one_pos hη contMDiff_const hT h0,
    hclass,
    mk_eq_of_band o R q (hslice s₁) (hd s₁ hs le_rfl) (hinj s₁ hs le_rfl) (hbd s₁ hs le_rfl)
      (hX s₁ hs le_rfl) (hcomp s₁ hs le_rfl) one_pos hr' contMDiff_const hη' h1 hT']

end Skein.IntervalArcLift
