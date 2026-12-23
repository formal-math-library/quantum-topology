/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndOrder
import Canon.Lemmas.Skein.Wall.FramingFlip
import Canon.Lemmas.Skein.Wall.FramingSide
import Canon.Lemmas.Skein.Wall.ReparamCoreGood
import Canon.Lemmas.Skein.Wall.ReparamParam
import Canon.Lemmas.Skein.Wall.Spectator
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.WallEquiv

/-!
# A transverse tangle and the germs of its parametrisations

Let `T` be a stated tangle transverse to the wall over `W`, with a parametrisation `(cl, al)`
which crosses `W × ℝ` vertically and transversally, and let `(c, a)` be a germ of a tangle which
is this parametrisation with other parameters, to first order along the cores
(`Skein.KRel.IsReparam`).  Then the cores of `(c, a)` are in good position, and `T` is
equivalent, under the moves of the wall presentation, to every vertical realisation of `(c, a)`
with the states of `T`.

The parametrisation read with the parameters of the germ is a parametrisation of `T`
(`Skein.IsTangleParam.reparam`); its germ has the cores and the tangent planes of `(c, a)`, so
that its closed bands are on the side of those of `(c, a)` or on the other side, all along
(`Skein.KRel.forall_pos_or_forall_neg_of_range_eq`), and its bands with ends are on the side of
those of `(c, a)` (`Skein.KRel.pos_of_range_eq_of_isTangleGerm`).  Turning over the closed bands
of `(c, a)` on the other side (`Skein.KRel.framingHomotopic_flip`) gives a framing nowhere
opposite to the germ of the parametrisation, and the two are in the same class
(`Skein.KRel.framingHomotopic_of_not_opposite`).  So the thin bands of the parametrisation are a
vertical realisation of `(c, a)`, joined to `T` by a wall isotopy
(`Skein.KRel.isWallIsotopic_thinBand_of_isTangleParam`).

## Main results

* `Skein.KRel.range_mfderiv_comp_fst`, `Skein.KRel.range_mfderivWithin_comp_prodMap`: the
  tangent planes along the core of a band read with other parameters.
* `Skein.KRel.wallEquiv_of_isReparam_of`: the statement above, from the uniqueness of vertical
  realisations up to the moves of the wall presentation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### Tangent planes of bands with other parameters -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential along the core of a band run through with another parameter. -/
theorem mfderiv_comp_fst_apply {f : ℝ × ℝ → M} {r : ℝ → ℝ} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (r s, 0)) (hr : DifferentiableAt ℝ r s)
    (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (r p.1, p.2)) (s, 0) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (r s, 0) (deriv r s * v.1, v.2) := by
  have hφ : HasFDerivAt (fun p : ℝ × ℝ => (r p.1, p.2))
      ((deriv r s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, (0 : ℝ)) :=
    (hr.hasDerivAt.comp_hasFDerivAt (s, (0 : ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hφ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (r p.1, p.2))
      (s, (0 : ℝ)) := hφ.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp_of_eq hf hφ' rfl
  have h2 : (fun p : ℝ × ℝ => f (r p.1, p.2)) = f ∘ fun p : ℝ × ℝ => (r p.1, p.2) := rfl
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (r p.1, p.2)) (s, (0 : ℝ)) v =
      (deriv r s * v.1, v.2) := by
    rw [mfderiv_eq_fderiv, hφ.fderiv]
    rfl
  rw [h2, h1]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) I f (r s, 0)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (r p.1, p.2)) (s, (0 : ℝ)) v) = _
  rw [h3]

/-- The tangent plane along the core of a band run through with another parameter. -/
theorem range_mfderiv_comp_fst {f : ℝ × ℝ → M} {r : ℝ → ℝ} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (r s, 0)) (hr : DifferentiableAt ℝ r s)
    (hr' : deriv r s ≠ 0) :
    LinearMap.range
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (r p.1, p.2)) (s, 0)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (r s, 0)).toLinearMap := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(deriv r s * v.1, v.2), (mfderiv_comp_fst_apply hf hr v).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(u.1 / deriv r s, u.2), ?_⟩
    have h1 := mfderiv_comp_fst_apply hf hr (u.1 / deriv r s, u.2)
    rw [mul_div_cancel₀ _ hr'] at h1
    exact h1

/-- The differential, within the rectangle, along the core of a band with ends read with other
parameters along and across the band. -/
theorem mfderivWithin_comp_prodMap_apply {f : ℝ × ℝ → M} {k χ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f bandRect (k t, χ 0))
    (hk : DifferentiableAt ℝ k t) (hχ : DifferentiableAt ℝ χ 0)
    (hmaps : MapsTo (fun p : ℝ × ℝ => (k p.1, χ p.2)) bandRect bandRect) (v : ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (k p.1, χ p.2)) bandRect (t, 0) v =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect (k t, χ 0) (deriv k t * v.1, deriv χ 0 * v.2) := by
  have hmem : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num, zero_le_one⟩
  have hu : UniqueDiffWithinAt ℝ bandRect ((t, 0) : ℝ × ℝ) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _ hmem
  have hφ : HasFDerivAt (fun p : ℝ × ℝ => (k p.1, χ p.2))
      ((deriv k t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv χ 0 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, (0 : ℝ)) :=
    (hk.hasDerivAt.comp_hasFDerivAt (t, (0 : ℝ)) hasFDerivAt_fst).prodMk
      (HasDerivAt.comp_hasFDerivAt (t, (0 : ℝ)) hχ.hasDerivAt hasFDerivAt_snd)
  have hφ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun p : ℝ × ℝ => (k p.1, χ p.2)) bandRect (t, (0 : ℝ)) :=
    hφ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have h1 := mfderivWithin_comp (t, (0 : ℝ)) hf hφ' hmaps
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  have h2 : (fun p : ℝ × ℝ => f (k p.1, χ p.2)) = f ∘ fun p : ℝ × ℝ => (k p.1, χ p.2) := rfl
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (k p.1, χ p.2)) bandRect
      (t, (0 : ℝ)) v = (deriv k t * v.1, deriv χ 0 * v.2) := by
    rw [mfderivWithin_eq_fderivWithin, hφ.hasFDerivWithinAt.fderivWithin hu]
    rfl
  rw [h2, h1]
  change mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect (k t, χ 0)
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (k p.1, χ p.2)) bandRect
      (t, (0 : ℝ)) v) = _
  rw [h3]

/-- The tangent plane, within the rectangle, along the core of a band with ends read with other
parameters along and across the band. -/
theorem range_mfderivWithin_comp_prodMap {f : ℝ × ℝ → M} {k χ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f bandRect (k t, χ 0))
    (hk : DifferentiableAt ℝ k t) (hk' : deriv k t ≠ 0) (hχ : DifferentiableAt ℝ χ 0)
    (hχ' : deriv χ 0 ≠ 0)
    (hmaps : MapsTo (fun p : ℝ × ℝ => (k p.1, χ p.2)) bandRect bandRect) :
    LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (k p.1, χ p.2)) bandRect
        (t, 0)).toLinearMap =
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect (k t, χ 0)).toLinearMap := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(deriv k t * v.1, deriv χ 0 * v.2),
      (mfderivWithin_comp_prodMap_apply ht hf hk hχ hmaps v).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(u.1 / deriv k t, u.2 / deriv χ 0), ?_⟩
    have h1 := mfderivWithin_comp_prodMap_apply ht hf hk hχ hmaps (u.1 / deriv k t, u.2 / deriv χ 0)
    rw [mul_div_cancel₀ _ hk', mul_div_cancel₀ _ hχ'] at h1
    exact h1

end Manifold

/-- The derivative of the clamp at `0` is `1`. -/
theorem deriv_bandClamp_zero : deriv bandClamp 0 = 1 := by
  rw [bandClamp_eventuallyEq.deriv_eq]
  exact deriv_id 0

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Crossing the wall vertically and transversally at a parameter of the strip `|s| ≤ 1` depends
only on the values of the band on this strip. -/
theorem IsVerticalCrossing.congr {W : Set S} {b b' : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W b p) (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (hb : ∀ t, ∀ s ∈ Icc (-1 : ℝ) 1, b' (t, s) = b (t, s)) : IsVerticalCrossing I W b' p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpe : b' p = b p := by
    rw [← Prod.mk.eta (p := p)]
    exact hb p.1 p.2 hp
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [hb p.1 s hs, hpe]
    exact h1 s hs
  · exact h2.congr fun s hs => by simp only [hb p.1 s hs]
  · have h4 : (fun t => (b' (t, p.2)).1) = fun t => (b (t, p.2)).1 :=
      funext fun t => by rw [hb t p.2 hp]
    rw [h4]
    exact h3

/-! ### The transverse tangle and the vertical realisations -/

/-- A combination of the images of `(1, -0)` and `(0, -1)` under a linear map of the plane, as a
combination of the images of `(1, 0)` and `(0, 1)`. -/
theorem eq_smul_add_neg_smul_of_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ × ℝ →L[ℝ] V} {x : V} {α β : ℝ} (h : x = α • L (1, -0) + β • L (0, -1)) :
    x = α • L (1, 0) + (-β) • L (0, 1) := by
  have h1 : L (0, -1) = -L (0, 1) := by
    rw [← map_neg]
    congr 1
    ext <;> simp
  rw [h, neg_zero, h1, smul_neg, neg_smul]

/-- **From the uniqueness of vertical realisations.**  A tangle transverse to the wall and
the germs of its parametrisations: if `(cl, al)` is a parametrisation of `T` which crosses the
wall vertically and transversally, and `(c, a)` is a germ of a tangle which is this
parametrisation with other parameters, to first order along the cores, then the cores of
`(c, a)` are in good position and `T` is equivalent under the moves of the wall presentation to
every vertical realisation of `(c, a)` with the states of `T`, provided that any two vertical
realisations of `(c, a)` with the same states are equivalent (`huniq`). -/
theorem wallEquiv_of_isReparam_of [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (huniq : ∀ {σ : Fin m → Bool → ℤˣ} {T₁ T₂ : StatedSurfaceTangle I S},
      IsVerticalRealisation I W c a σ T₁ → IsVerticalRealisation I W c a σ T₂ →
      WallEquiv o W T₁ T₂)
    {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse W) {n' m' : ℕ}
    {cl : Fin n' → ℝ × ℝ → S × ℝ} {al : Fin m' → ℝ × ℝ → S × ℝ} {σ' : Fin m' → Bool → ℤˣ}
    (hp : IsTangleParam I (I.boundary S) cl al)
    (hTp : T.1 = (bandSystemSet cl al, bandEnds al σ'))
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing I W (cl i) p)
    (hal : ∀ j, ∀ p ∈ bandRect, (al j p).1 ∈ W → IsVerticalCrossing I W (al j) p)
    (hg : IsTangleGerm I (I.boundary S) c a) (hre : IsReparam I c a cl al) :
    IsCoreGood o W c a ∧ ∀ σ : Fin m → Bool → ℤˣ,
      (∀ j, a j (0, 0) ∈ T.1.2 (σ j false) ∧ a j (1, 0) ∈ T.1.2 (σ j true)) →
      ∀ T', IsVerticalRealisation I W c a σ T' → WallEquiv o W T T' := by
  classical
  -- the heights over each component of the wall are distinct
  have hdist : ∀ p ∈ bandSystemSet cl al, ∀ q ∈ bandSystemSet cl al, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hh⟩ := hT
    rw [hTp] at hh
    exact hh
  refine ⟨isCoreGood_of_isReparam o hcl hal hdist hg hre, fun σ hσ T' hT' => ?_⟩
  obtain ⟨σe, τ, ρ, κ, hρ, hκ⟩ := hre
  have hρd : ∀ i s, DifferentiableAt ℝ (ρ i) s := fun i s =>
    ((hρ i).1.differentiable (by simp)).differentiableAt
  have hκd : ∀ j t, DifferentiableAt ℝ (κ j) t := fun j t =>
    ((hκ j).1.differentiable (by simp)).differentiableAt
  have hκmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, κ j t ∈ Icc (0 : ℝ) 1 := fun j t ht =>
    (hκ j).2.2.1 ▸ mem_image_of_mem _ ht
  -- the parametrisation of `T` with the parameters of the germ
  set cr : Fin n → ℝ × ℝ → S × ℝ := fun i p => cl (σe i) (ρ i p.1, p.2) with hcr
  set ar : Fin m → ℝ × ℝ → S × ℝ := fun j p => al (τ j) (κ j p.1, p.2) with har
  have hrep := hp.reparam σe τ (fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1⟩)
    (fun j => ⟨(hκ j).1, (hκ j).2.1, (hκ j).2.2.1⟩)
  have hpr : IsTangleParam I (I.boundary S) cr ar := hrep.1
  have hset : bandSystemSet cr ar = bandSystemSet cl al := hrep.2.1
  obtain ⟨σn, hends⟩ : ∃ σn : Fin m → Bool → ℤˣ, bandEnds ar σn = bandEnds al σ' :=
    ⟨_, hrep.2.2 σ'⟩
  have hcr_v : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cr i p).1 ∈ W →
      IsVerticalCrossing I W (cr i) p := fun i p hp2 hpW =>
    isVerticalCrossing_comp_fst (hρd i p.1) ((hρ i).2.1 p.1)
      (hcl (σe i) (ρ i p.1, p.2) hp2 hpW)
  have har_v : ∀ j, ∀ p ∈ bandRect, (ar j p).1 ∈ W → IsVerticalCrossing I W (ar j) p :=
    fun j p hp hpW => isVerticalCrossing_comp_fst (hκd j p.1) ((hκ j).2.1 p.1)
      (hal (τ j) (κ j p.1, p.2) (prodMap_mem_bandRect (hκ j).2.2.1 hp) hpW)
  have hdist' : ∀ p ∈ bandSystemSet cr ar, ∀ q ∈ bandSystemSet cr ar, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
    rw [hset]
    exact hdist
  -- its germ has the cores and the tangent planes of the given germ
  have hgr : IsTangleGerm I (I.boundary S) cr (clampArc ar) := hpr.isTangleGerm_clampArc
  have hcore_c : ∀ i s, cr i (s, 0) = c i (s, 0) := fun i s => ((hρ i).2.2.2 s).1
  have hcore_a : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, clampArc ar j (t, 0) = a j (t, 0) := fun j t ht => by
    rw [clampArc_zero]
    exact ((hκ j).2.2.2 t ht).1
  have hmd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) := fun i s =>
    (hg.closed.1 i).mdifferentiable (by simp) (s, 0)
  have hrange_c : ∀ i s,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)).toLinearMap :=
    fun i s => (range_mfderiv_comp_fst ((hp.1.1.1 (σe i)).mdifferentiable (by simp) _)
      (hρd i s) ((hρ i).2.1 s)).trans ((hρ i).2.2.2 s).2
  have hrange_a : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (clampArc ar j) bandRect
        (t, 0)).toLinearMap =
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (t, 0)).toLinearMap := by
    intro j t ht
    have hmem : ((κ j t, bandClamp 0) : ℝ × ℝ) ∈ bandRect := ⟨hκmem j t ht, bandClamp_mem_Icc 0⟩
    have h1 := range_mfderivWithin_comp_prodMap (I := I.prod 𝓘(ℝ, ℝ)) (f := al (τ j))
      (k := κ j) (χ := bandClamp) ht
      ((hp.1.2.1 (τ j) _ hmem).mdifferentiableWithinAt (by simp)) (hκd j t) ((hκ j).2.1 t)
      ((contDiff_bandClamp.differentiable (by simp)).differentiableAt)
      (by rw [deriv_bandClamp_zero]; exact one_ne_zero)
      (fun p hp => ⟨hκmem j p.1 hp.1, bandClamp_mem_Icc _⟩)
    rw [bandClamp_zero] at h1
    exact h1.trans ((hκ j).2.2.2 t ht).2
  -- the closed bands of the given germ which are to be turned over
  have hside := fun i => forall_pos_or_forall_neg_of_range_eq (hg.closed.1 i) (hpr.1.1.1 i)
    (hcore_c i) (hg.closed.2.2.1 i) (hrange_c i)
  let δ : Fin n → Bool := fun i => !decide (∀ s, ∀ α β : ℝ,
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0) (0, 1) =
      α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) +
        β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (0, 1) → 0 < β)
  set cδ : Fin n → ℝ × ℝ → S × ℝ := fun i p => c i (p.1, if δ i then -p.2 else p.2) with hcδ
  have hF1 : FramingHomotopic I (I.boundary S) c cδ a a := framingHomotopic_flip hE o hg δ
  have hF2 : FramingHomotopic I (I.boundary S) cδ cr a (clampArc ar) := by
    refine framingHomotopic_of_not_opposite hF1.isTangleGerm_right hgr ?_ ?_
      fun j => pos_of_range_eq_of_isTangleGerm hg hgr j (hcore_a j) (hrange_a j)
    · rintro (i | j) s hs
      · change c i (s, if δ i then -0 else 0) = cr i (s, 0)
        rw [hcore_c, neg_zero, ite_self]
      · exact (hcore_a j s hs).symm
    · intro i s α β hab
      cases hi : δ i
      · have hP : ∀ s, ∀ α β : ℝ,
            mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cr i) (s, 0) (0, 1) =
              α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) +
                β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (0, 1) → 0 < β := by
          simpa [δ] using hi
        have e : cδ i = c i := by
          funext p
          simp [hcδ, hi]
        rw [e] at hab
        exact hP s α β hab
      · have hQ := (hside i).resolve_left (by simpa [δ] using hi)
        have e : cδ i = fun p : ℝ × ℝ => c i (p.1, -p.2) := by
          funext p
          simp [hcδ, hi]
        rw [e, mfderiv_comp_neg_snd (hmd i s), mfderiv_comp_neg_snd (hmd i s)] at hab
        have h2 := eq_smul_add_neg_smul_of_eq (V := E × ℝ)
          (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)) hab
        have h3 := hQ s α (-β) h2
        linarith
  have hF : FramingHomotopic I (I.boundary S) c cr a (clampArc ar) := hF1.trans hF2
  -- the thin bands of the germ of the parametrisation are a vertical realisation
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hw1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hstrip : ∀ s ∈ Icc (-1 : ℝ) 1, (1 / 2 : ℝ) * s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcongr : ∀ j, ∀ p ∈ bandRect,
      thinBand (1 / 2) (clampArc ar) j p = thinBand (1 / 2) ar j p :=
    fun j p hp => thinBand_clampArc ar hw le_rfl j hp.2
  have hT₂ : IsTangleParam I (I.boundary S) (thinBand (1 / 2) cr)
      (thinBand (1 / 2) (clampArc ar)) := (hpr.thinBand hw hw1).congr_arcs hcongr
  have hval : (StatedTangle.ofParam hT₂ σ).1 =
      (bandSystemSet (thinBand (1 / 2) cr) (thinBand (1 / 2) ar),
        bandEnds (thinBand (1 / 2) ar) σ) := by
    change (bandSystemSet (thinBand (1 / 2) cr) (thinBand (1 / 2) (clampArc ar)),
      bandEnds (thinBand (1 / 2) (clampArc ar)) σ) = _
    rw [bandSystemSet, arcBandSet_congr hcongr, bandEnds_congr hcongr]
    rfl
  have hVR : IsVerticalRealisation I W c a σ (StatedTangle.ofParam hT₂ σ) := by
    refine isVerticalRealisation_ofParam σ hw hF hT₂ ⟨fun i p hp2 hpW => ?_,
      fun j p hp hpW => ?_, ?_⟩
    · obtain ⟨s, t⟩ := p
      rw [thinBand_apply] at hpW
      exact isVerticalCrossing_thinBand hw hw1 (hcr_v i (s, 1 / 2 * t) (hstrip t hp2) hpW)
    · obtain ⟨t, s⟩ := p
      rw [hcongr j _ hp, thinBand_apply] at hpW
      have h1 : IsVerticalCrossing I W (thinBand (1 / 2) ar j) (t, s) :=
        isVerticalCrossing_thinBand hw hw1
          (har_v j (t, 1 / 2 * s) ⟨hp.1, hstrip s hp.2⟩ hpW)
      exact IsVerticalCrossing.congr h1 hp.2 fun t' s' hs' =>
        thinBand_clampArc ar hw le_rfl j (p := (t', s')) hs'
    · have hsub : bandSystemSet (thinBand (1 / 2) cr) (thinBand (1 / 2) (clampArc ar)) ⊆
          bandSystemSet cr ar := by
        rw [bandSystemSet, arcBandSet_congr hcongr]
        exact bandSystemSet_thinBand_subset hw hw1 cr ar
      exact fun p hp q hq => hdist' p (hsub hp) q (hsub hq)
  -- the states are those of the parametrisation
  have hTe : T.1.2 = bandEnds ar σn := by
    rw [hTp]
    exact hends.symm
  have key : ∀ j b, a j (endParam b, 0) ∈ bandEnds ar σn (σ j b) → σ j b = σn j b := by
    intro j b hx
    have hx0 : a j (endParam b, 0) ∈ endSegment ar (j, b) :=
      ⟨0, ⟨by norm_num, zero_le_one⟩, ((hκ j).2.2.2 _ (endParam_mem_Icc b)).1⟩
    obtain ⟨j', s, hs, ⟨hl, hx'⟩ | ⟨hl, hx'⟩⟩ := hx
    · have h1 : a j (endParam b, 0) ∈ endSegment ar (j', false) := ⟨s, hs, by simpa using hx'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpr.eq_of_mem_endSegment hx0 h1)
      exact hl.symm
    · have h1 : a j (endParam b, 0) ∈ endSegment ar (j', true) := ⟨s, hs, by simpa using hx'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpr.eq_of_mem_endSegment hx0 h1)
      exact hl.symm
  have hσeq : σ = σn := by
    funext j b
    cases b
    · exact key j false (by simpa [hTe] using (hσ j).1)
    · exact key j true (by simpa [hTe] using (hσ j).2)
  -- the wall isotopy to the thin bands
  have hTr : T.1 = (bandSystemSet cr ar, bandEnds ar σ) := by
    rw [hTp, hσeq, hset, hends]
  have hiso : StatedTangle.IsWallIsotopic W T (StatedTangle.ofParam hT₂ σ) :=
    isWallIsotopic_thinBand_of_isTangleParam hpr hcr_v har_v hdist' σ hw hw1 hTr hval
  exact (wallEquiv_of_isWallIsotopic o hiso).trans (huniq hVR hT')

end Skein.KRel
