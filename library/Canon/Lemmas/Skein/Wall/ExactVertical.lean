/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Wall.CoreCrossing
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.StripSlice
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinWall
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallGap
import Canon.Lemmas.Skein.Wall.WallUpward

/-!
# From bands vertical at the wall to first order to exactly vertical bands

A family of germs of tangles which is vertical at the wall to first order
(`Skein.KRel.IsVerticalAtWall`) is made exactly vertical near the wall, without moving the cores
or changing the heights: the shadow of the transversal at the parameter `s` of a core is run
through with the speed `ℓ s`, where `ℓ s = 0` when the point of the core lies over a
neighbourhood of the wall and `ℓ s = 1` away from it.  Thin bands of the new family then cross
`W × ℝ` vertically.

## Main definitions

* `Skein.KRel.verticalize ℓ b`: the band `(s, t) ↦ (shadow of b (s, ℓ s * t), height of b (s, t))`.
* `Skein.KRel.IsVerticalizable I T b s₀`: for all constant factors in `[0, 1]` the band so
  obtained has an injective differential at the point `(s₀, 0)` of the core.
* `Skein.KRel.verticalizeBy θ r b`: the band `b` with the factor `1 - r * θ x` at the parameters
  of the core over the point `x` of the surface.

## Main results

* `Skein.KRel.mfderivWithin_verticalize`: the differential of `verticalize ℓ b` along the core.
* `Skein.KRel.eventually_isVerticalizable`: verticalizable parameters form an open set, in the
  time and the parameter.
* `Skein.KRel.IsVerticalAtWall.isVerticalizable`: wall parameters of a germ which is vertical at
  the wall are verticalizable.
* `Skein.KRel.IsTangleGermFamily.verticalizeBy`: a family of germs of tangles, straightened with
  a strength which vanishes at the parameters which are not verticalizable, is a family of germs
  of tangles.
* `Skein.KRel.IsTangleGermFamily.exists_verticalizing`: the function `θ` on the surface, equal
  to `1` near the wall and to `0` at the points of the cores which are not verticalizable.
* `Skein.KRel.exists_verticalizeBy_isVerticalCrossing`: a straightened family whose thin bands of
  one width are tangles at all times and cross `W × ℝ` vertically and transversally, with distinct
  heights over each component of the wall, at the times of a closed set at which the cores are in
  good position.
* `Skein.KRel.exists_thinBand_isVerticalCrossing`: the family is joined by framings of the same
  cores to a family with these properties.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Straightening the transversals of a band -/

/-- The band `b` with its transversals straightened by the factor `ℓ`: the point of parameter
`(s, t)` has the shadow of `b (s, ℓ s * t)` and the height of `b (s, t)`.  Where `ℓ s = 1`
nothing changes; where `ℓ s = 0` the transversal at `s` becomes a vertical line over the point
of the core. -/
def verticalize (ℓ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (p : ℝ × ℝ) : S × ℝ :=
  ((b (p.1, ℓ p.1 * p.2)).1, (b p).2)

omit [TopologicalSpace S] in
theorem verticalize_apply (ℓ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (s t : ℝ) :
    verticalize ℓ b (s, t) = ((b (s, ℓ s * t)).1, (b (s, t)).2) :=
  rfl

omit [TopologicalSpace S] in
/-- Straightening does not move the core. -/
@[simp]
theorem verticalize_core (ℓ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (s : ℝ) :
    verticalize ℓ b (s, 0) = b (s, 0) := by
  simp [verticalize]

omit [TopologicalSpace S] in
/-- Straightening by the factor `0` makes the transversal vertical over the point of the core. -/
theorem verticalize_of_eq_zero {ℓ : ℝ → ℝ} (b : ℝ × ℝ → S × ℝ) {s : ℝ} (h : ℓ s = 0) (t : ℝ) :
    verticalize ℓ b (s, t) = ((b (s, 0)).1, (b (s, t)).2) := by
  simp [verticalize, h]

/-- The change of parameters of the straightening has, within a product `T ×ˢ univ` and at a point
of the core, the derivative `(σ, τ) ↦ (σ, ℓ s₀ * τ)`. -/
theorem hasFDerivWithinAt_verticalizeParam {T : Set ℝ} {ℓ : ℝ → ℝ} {s₀ : ℝ}
    (hℓ : DifferentiableWithinAt ℝ ℓ T s₀) :
    HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1, ℓ p.1 * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ℓ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (T ×ˢ (univ : Set ℝ)) (s₀, 0) := by
  have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ => ℓ p.1)
      ((fderivWithin ℝ ℓ T s₀).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (T ×ˢ (univ : Set ℝ))
      (s₀, 0) :=
    HasFDerivWithinAt.comp (s₀, (0 : ℝ)) (by exact hℓ.hasFDerivWithinAt) hasFDerivWithinAt_fst
      fun p hp => hp.1
  have h2 := h1.mul (hasFDerivWithinAt_snd (p := (s₀, (0 : ℝ))) (s := T ×ˢ (univ : Set ℝ)))
  have h3 : ℓ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ =
      ℓ (s₀, (0 : ℝ)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (s₀, (0 : ℝ)).2 • (fderivWithin ℝ ℓ T s₀).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    simp
  rw [h3]
  exact hasFDerivWithinAt_fst.prodMk h2

/-- The differential of a straightened band in terms of the differential `L` of the band, for
the factor `r` at the point: the vector `(σ, τ)` is sent to the vector whose shadow is the shadow
of `L (σ, r * τ)` and whose height is the height of `L (σ, τ)`. -/
def verticalizeL (L : ℝ × ℝ →L[ℝ] E × ℝ) (r : ℝ) : ℝ × ℝ →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.fst ℝ E ℝ).comp
    (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).comp L)

theorem verticalizeL_apply (L : ℝ × ℝ →L[ℝ] E × ℝ) (r : ℝ) (v : ℝ × ℝ) :
    verticalizeL L r v = ((L (v.1, r * v.2)).1, (L v).2) :=
  rfl

/-- For the factor `1` the differential is not changed. -/
theorem verticalizeL_one (L : ℝ × ℝ →L[ℝ] E × ℝ) : verticalizeL L 1 = L := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [verticalizeL_apply]

/-- If the transverse derivative of the band is vertical, the differential is not changed,
whatever the factor. -/
theorem verticalizeL_of_vertical {L : ℝ × ℝ →L[ℝ] E × ℝ} (h : (L (0, 1)).1 = 0) (r : ℝ) :
    verticalizeL L r = L := by
  have key : ∀ v : ℝ × ℝ, ∀ c : ℝ, (L (v.1, c)).1 = (L (v.1, 0)).1 := by
    intro v c
    have h1 : ((v.1, c) : ℝ × ℝ) = (v.1, 0) + c • (0, 1) := by simp
    rw [h1, map_add, map_smul, Prod.fst_add, Prod.smul_fst, h, smul_zero, add_zero]
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl
  rw [verticalizeL_apply]
  exact (key v _).trans (key v v.2).symm

/-- **The differential of a straightened band at a point of the core.**  Within a product
`T ×ˢ univ`, it is obtained from the differential of the band as in `Skein.KRel.verticalizeL`,
for the value of the factor at the point. -/
theorem mfderivWithin_verticalize {T : Set ℝ} (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ)))
    {b : ℝ × ℝ → S × ℝ} {ℓ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))
    (hℓ : DifferentiableWithinAt ℝ ℓ T s₀) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalize ℓ b) (T ×ˢ univ) (s₀, 0) =
      verticalizeL (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0)) (ℓ s₀) := by
  set D : Set (ℝ × ℝ) := T ×ˢ (univ : Set ℝ) with hD
  have hs₀D : ((s₀, 0) : ℝ × ℝ) ∈ D := ⟨hs₀, mem_univ _⟩
  have hx : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D (s₀, 0) := (hT _ hs₀D).uniqueMDiffWithinAt
  set m : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ℓ p.1 * p.2) with hm
  have hmd := hasFDerivWithinAt_verticalizeParam hℓ
  have hmm : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m D (s₀, 0) :=
    hmd.differentiableWithinAt.mdifferentiableWithinAt
  have hm0 : m (s₀, 0) = (s₀, 0) := by simp [hm]
  have hmaps : D ⊆ m ⁻¹' D := fun p hp => ⟨hp.1, mem_univ _⟩
  have hbm : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b ∘ m) D (s₀, 0) :=
    MDifferentiableWithinAt.comp_of_eq (s₀, 0) hb hmm hmaps hm0
  have e1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b ∘ m) D (s₀, 0) =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b D (s₀, 0)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m D (s₀, 0)) :=
    mfderivWithin_comp_of_eq hb hmm hmaps hx hm0
  have e2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m D (s₀, 0) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ℓ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hmd.fderivWithin (hT _ hs₀D)
  have hf1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ (b ∘ m)) D (s₀, 0) :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ hbm
  have e3 := mfderiv_comp_mfderivWithin (I'' := I) (g := Prod.fst) (s₀, (0 : ℝ))
    mdifferentiableAt_fst hbm hx
  have hf2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd ∘ b) D (s₀, 0) :=
    mdifferentiableAt_snd.comp_mdifferentiableWithinAt _ hb
  have e4 := mfderiv_comp_mfderivWithin (I'' := 𝓘(ℝ, ℝ)) (g := Prod.snd) (s₀, (0 : ℝ))
    mdifferentiableAt_snd hb hx
  have e5 := mfderivWithin_prodMk hf1 hf2 hx
  have e6 : verticalize ℓ b = fun p => ((Prod.fst ∘ (b ∘ m)) p, (Prod.snd ∘ b) p) := rfl
  rw [e6, e5, e3, e4, e1, e2, mfderiv_fst, mfderiv_snd]
  rfl

/-- The band `b` is *verticalizable* at the parameter `s₀` of its core, within the product
`T ×ˢ univ`: for every constant factor `r` in `[0, 1]` the band straightened by `r` has an
injective differential at the point `(s₀, 0)` of the core. -/
def IsVerticalizable (I : ModelWithCorners ℝ E H) (T : Set ℝ) (b : ℝ × ℝ → S × ℝ) (s₀ : ℝ) :
    Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
    (verticalize (fun _ => r) b) (T ×ˢ univ) (s₀, 0))

section Differential

variable {T : Set ℝ} {b : ℝ × ℝ → S × ℝ} {ℓ : ℝ → ℝ} {s₀ : ℝ}

/-- At a verticalizable parameter, the band straightened by a factor with a value in `[0, 1]`
there has an injective differential. -/
theorem IsVerticalizable.injective_mfderivWithin (h : IsVerticalizable I T b s₀)
    (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) (hs₀ : s₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))
    (hℓ : DifferentiableWithinAt ℝ ℓ T s₀) (h01 : ℓ s₀ ∈ Icc (0 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalize ℓ b) (T ×ˢ univ)
      (s₀, 0)) := by
  intro v w hvw
  have e := mfderivWithin_verticalize hT hs₀ hb hℓ
  have e' := mfderivWithin_verticalize (ℓ := fun _ => ℓ s₀) hT hs₀ hb
    (differentiableWithinAt_const _)
  exact h (ℓ s₀) h01 ((DFunLike.congr_fun e' v).trans ((((DFunLike.congr_fun e v).symm.trans
    hvw).trans (DFunLike.congr_fun e w)).trans (DFunLike.congr_fun e' w).symm))

/-- Where the factor is `1`, the straightened band has an injective differential as soon as the
band has. -/
theorem injective_mfderivWithin_verticalize_of_eq_one
    (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) (hs₀ : s₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))
    (hℓ : DifferentiableWithinAt ℝ ℓ T s₀) (h1 : ℓ s₀ = 1)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalize ℓ b) (T ×ˢ univ)
      (s₀, 0)) := by
  intro v w hvw
  have e := mfderivWithin_verticalize hT hs₀ hb hℓ
  rw [h1] at e
  have e1 := verticalizeL_one
    (L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))
  exact hinj (((DFunLike.congr_fun e1 v).symm.trans (((DFunLike.congr_fun e v).symm.trans
    hvw).trans (DFunLike.congr_fun e w))).trans (DFunLike.congr_fun e1 w))

/-- A parameter of the core at which the differential of the band is injective and the
transverse derivative of the band is vertical is verticalizable. -/
theorem isVerticalizable_of_vertical (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) (hs₀ : s₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0))
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0)))
    (hv : ContinuousLinearMap.fst ℝ E ℝ
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0) (0, 1)) = 0) :
    IsVerticalizable I T b s₀ := by
  intro r _ v w hvw
  have e := mfderivWithin_verticalize (ℓ := fun _ => r) hT hs₀ hb (differentiableWithinAt_const _)
  have e1 := verticalizeL_of_vertical
    (L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0)) hv r
  exact hinj (((DFunLike.congr_fun e1 v).symm.trans (((DFunLike.congr_fun e v).symm.trans
    hvw).trans (DFunLike.congr_fun e w))).trans (DFunLike.congr_fun e1 w))

end Differential

/-! ### Straightening with a strength read on the surface -/

/-- The band `b` straightened with the strength `r * θ`, where `θ` is a function on the surface
read at the points of the core: the transversal at `s` is straightened by the factor
`1 - r * θ x`, for the point `x` of the surface under the point `b (s, 0)` of the core. -/
def verticalizeBy (θ : S → ℝ) (r : ℝ) (b : ℝ × ℝ → S × ℝ) : ℝ × ℝ → S × ℝ :=
  verticalize (fun s => 1 - r * θ (b (s, 0)).1) b

section VerticalizeBy

variable (θ : S → ℝ) (r : ℝ) (b : ℝ × ℝ → S × ℝ)

omit [TopologicalSpace S] in
theorem verticalizeBy_apply (s t : ℝ) :
    verticalizeBy θ r b (s, t) = ((b (s, (1 - r * θ (b (s, 0)).1) * t)).1, (b (s, t)).2) :=
  rfl

omit [TopologicalSpace S] in
/-- Straightening does not move the core. -/
@[simp]
theorem verticalizeBy_core (s : ℝ) : verticalizeBy θ r b (s, 0) = b (s, 0) :=
  verticalize_core _ b s

omit [TopologicalSpace S] in
/-- With the strength `0` nothing changes. -/
@[simp]
theorem verticalizeBy_zero : verticalizeBy θ 0 b = b := by
  funext p
  simp [verticalizeBy, verticalize]

variable {θ b}

omit [TopologicalSpace S] in
/-- With the full strength, where `θ` is `1` at the point of the core, the transversal becomes
a vertical line over the point of the core. -/
theorem verticalizeBy_one_of_eq_one {s : ℝ} (h : θ (b (s, 0)).1 = 1) (t : ℝ) :
    verticalizeBy θ 1 b (s, t) = ((b (s, 0)).1, (b (s, t)).2) :=
  verticalize_of_eq_zero b (by simp [h]) t

end VerticalizeBy

/-- A smooth family of bands straightened with the strength `lam u * θ` is a smooth family. -/
theorem contMDiffOn_verticalizeBy_family {T : Set ℝ} {Φ : ℝ × ℝ × ℝ → S × ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ (univ ×ˢ (T ×ˢ univ)))
    {θ : S → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => verticalizeBy θ (lam q.1) (fun p => Φ (q.1, p)) q.2)
      (univ ×ˢ (T ×ˢ univ)) := by
  set D : Set (ℝ × ℝ × ℝ) := univ ×ˢ (T ×ˢ univ) with hD
  -- the core point as a function of the three variables
  have hι : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (0 : ℝ)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have hcore : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ × ℝ => θ (Φ (q.1, q.2.1, 0)).1) D :=
    hθ.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
      (hΦ.comp hι.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩))
  have hfac : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (1 - lam q.1 * θ (Φ (q.1, q.2.1, 0)).1) * q.2.2)
      D :=
    ((contDiffOn_const.sub ((hlam.comp contDiff_fst).contDiffOn.mul hcore.contDiffOn)).mul
      (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1, (1 - lam q.1 * θ (Φ (q.1, q.2.1, 0)).1) * q.2.2)) D :=
    contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hfac)
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ =>
      (Φ (q.1, q.2.1, (1 - lam q.1 * θ (Φ (q.1, q.2.1, 0)).1) * q.2.2)).1) D :=
    contMDiff_fst.comp_contMDiffOn
      (hΦ.comp hm.contMDiffOn fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ × ℝ => (Φ q).2) D :=
    contMDiff_snd.comp_contMDiffOn hΦ
  exact h1.prodMk h2

/-- A smooth band straightened with the strength `r * θ` is smooth. -/
theorem contMDiffOn_verticalizeBy {T : Set ℝ} {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (r : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (verticalizeBy θ r b) (T ×ˢ univ) := by
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => b q.2)
      (univ ×ˢ (T ×ˢ univ)) :=
    hb.comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2
  have h := contMDiffOn_verticalizeBy_family hΦ hθ (contDiff_const (c := r))
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => ((0 : ℝ), p) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact h.comp hι.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩

/-- The factor of a straightening with a strength read on the surface is differentiable along
the core. -/
theorem differentiableWithinAt_verticalizeBy_factor {T : Set ℝ} {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (r : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ T) :
    DifferentiableWithinAt ℝ (fun s => 1 - r * θ (b (s, 0)).1) T s₀ := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => θ (b (s, 0)).1) T :=
    hθ.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
      (hb.comp hι.contMDiffOn fun s hs => ⟨hs, mem_univ _⟩))
  exact ((h.contDiffOn.differentiableOn (by simp)) s₀ hs₀).const_mul r |>.const_sub 1

/-- **Injective differentials along the core of a straightened band.**  If the band has an
injective differential at a point of its core, and this parameter is verticalizable unless `θ`
vanishes at the point, then the band straightened with the strength `r * θ`, `0 ≤ r ≤ 1`,
`0 ≤ θ ≤ 1`, has an injective differential there. -/
theorem injective_mfderivWithin_verticalizeBy {T : Set ℝ}
    (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0)))
    (hstr : θ (b (s₀, 0)).1 ≠ 0 → IsVerticalizable I T b s₀) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalizeBy θ r b) (T ×ˢ univ)
      (s₀, 0)) := by
  have hbd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0) :=
    (hb _ ⟨hs₀, mem_univ _⟩).mdifferentiableWithinAt (by simp)
  have hℓ := differentiableWithinAt_verticalizeBy_factor hb hθ r hs₀
  by_cases h0 : θ (b (s₀, 0)).1 = 0
  · exact injective_mfderivWithin_verticalize_of_eq_one hT hs₀ hbd hℓ (by simp [h0]) hinj
  · refine (hstr h0).injective_mfderivWithin hT hs₀ hbd hℓ ⟨?_, ?_⟩
    · have := mul_le_one₀ hr.2 (hθ01 (b (s₀, 0)).1).1 (hθ01 (b (s₀, 0)).1).2
      linarith
    · have := mul_nonneg hr.1 (hθ01 (b (s₀, 0)).1).1
      linarith

/-! ### Straightening a germ of a tangle -/

section Germ

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **Straightening a germ of a tangle.**  Let `θ` be a smooth function on the surface with
values in `[0, 1]`, and suppose that every parameter of a core at whose point `θ` does not
vanish is verticalizable.  Then the bands of the germ straightened with the strength `r * θ`,
`0 ≤ r ≤ 1`, form a germ of a tangle, with the same cores and heights. -/
theorem IsTangleGerm.verticalizeBy (hg : IsTangleGerm I X c a) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, θ (core c a k s).1 ≠ 0 →
      IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s) :
    IsTangleGerm I X (fun i => KRel.verticalizeBy θ r (c i))
      fun j => KRel.verticalizeBy θ r (a j) where
  closed := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hg.closed
    have hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c i)
        ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) := fun i => (h1 i).contMDiffOn
    refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · have h := contMDiffOn_verticalizeBy (hc i) hθ r
      rw [univ_prod_univ, contMDiffOn_univ] at h
      exact h
    · simp only [verticalizeBy_apply, h2]
    · have hinj := injective_mfderivWithin_verticalizeBy
        (by rw [univ_prod_univ]; exact uniqueDiffOn_univ) (hc i) hθ hθ01 hr (mem_univ s)
        (by rw [univ_prod_univ, mfderivWithin_univ]; exact h3 i s)
        (hstr (Sum.inl i) s (mem_univ s))
      rw [univ_prod_univ, mfderivWithin_univ] at hinj
      exact hinj
    · simp only [verticalizeBy_core] at h
      exact h4 i j s s' h
    · simp only [verticalizeBy_core]
      exact h5 i s
  contMDiffOn := fun j => contMDiffOn_verticalizeBy (hg.contMDiffOn j) hθ r
  injective_mfderivWithin := fun j t ht =>
    injective_mfderivWithin_verticalizeBy uniqueDiffOn_strip (hg.contMDiffOn j) hθ hθ01 hr ht
      (hg.injective_mfderivWithin j t ht) (hstr (Sum.inr j) t ht)
  arc_injective := fun j j' t ht t' ht' h => by
    simp only [verticalizeBy_core] at h
    exact hg.arc_injective j j' t ht t' ht' h
  closed_ne_arc := fun i s j t ht => by
    simp only [verticalizeBy_core]
    exact hg.closed_ne_arc i s j t ht
  mem_boundary_iff := fun j t ht s => by
    rw [← hg.mem_boundary_iff j t ht ((1 - r * θ (a j (t, 0)).1) * s),
      TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
    rfl
  end_vertical := fun j t ht s => by
    have h := hg.end_vertical j t ht
    simp only [verticalizeBy_core]
    exact ⟨(h _).1, (h 0).2⟩
  end_upward := fun j t ht => hg.end_upward j t ht
  end_height := fun j j' t ht t' ht' hc hh => by
    simp only [verticalizeBy_core] at hc hh
    exact hg.end_height j j' t ht t' ht' hc hh

variable {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **Straightening a family of germs of tangles.**  Let `θ` be a smooth function on the surface
with values in `[0, 1]`, and suppose that at all times every parameter of a core at whose point
`θ` does not vanish is verticalizable.  Then the bands of the family straightened at the time
`u` with the strength `lam u * θ`, for a smooth function `lam` of the time with values in
`[0, 1]`, form a family of germs of tangles. -/
theorem IsTangleGermFamily.verticalizeBy (hG : IsTangleGermFamily I X C A) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hlam01 : MapsTo lam (Icc 0 1) (Icc 0 1))
    (hstr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      θ (core (C u) (A u) k s).1 ≠ 0 →
      IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C u) (A u) k) s) :
    IsTangleGermFamily I X (fun u i => KRel.verticalizeBy θ (lam u) (C u i))
      fun u j => KRel.verticalizeBy θ (lam u) (A u j) := by
  refine ⟨fun i => ?_, fun j => contMDiffOn_verticalizeBy_family (hG.2.1 j) hθ hlam,
    fun u hu => (hG.2.2 u hu).verticalizeBy hθ hθ01 (hlam01 hu) (hstr u hu)⟩
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => C q.1 i q.2) (univ ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set ℝ))) :=
    (hG.1 i).contMDiffOn
  have h := contMDiffOn_verticalizeBy_family hΦ hθ hlam
  rw [univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at h
  exact h

end Germ

/-! ### Bands vertical to first order -/

section Vertical

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- If, read in the base chart of a fibre chart, the shadow of the transversal `t ↦ b (s₀, t)` of
a band has zero velocity at the core, then the transverse derivative of the band at `(s₀, 0)` is
vertical: its shadow vanishes. -/
theorem fst_mfderivWithin_transversal_eq_zero {o : Manifold.Orientation I S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ) {T : Set ℝ}
    (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) {b : ℝ × ℝ → S × ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ))
    (hmem : b (s₀, 0) ∈ range ψ) (hv : deriv (fun t => e (b (s₀, t)).1) 0 = 0) :
    ContinuousLinearMap.fst ℝ E ℝ
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0) (0, 1)) = 0 := by
  set D : Set (ℝ × ℝ) := T ×ˢ (univ : Set ℝ) with hD
  have hs₀D : ((s₀, 0) : ℝ × ℝ) ∈ D := ⟨hs₀, mem_univ _⟩
  have hx : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D (s₀, 0) := (hT _ hs₀D).uniqueMDiffWithinAt
  set ι : ℝ → ℝ × ℝ := fun t => (s₀, t) with hι
  have hιd : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const s₀ (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hιc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ι :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  set β : ℝ → S × ℝ := fun t => b (s₀, t) with hβ
  have hβc : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ β :=
    hb.comp_contMDiff hιc fun t => ⟨hs₀, mem_univ _⟩
  obtain ⟨hΓ, hderiv⟩ := hψ.deriv_chart_shadow (σ := β) (s := 0) hβc.contMDiffAt hmem
  set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Fibred.fibreInv ψ (β t) with hΓdef
  have hsh : Reidemeister.shadowL (deriv Γ 0) = 0 := by rw [← hderiv]; exact hv
  -- the shadow of the transversal through the fibre chart
  set G : EuclideanSpace ℝ (Fin 2) → S := fun v => (ψ (Fibred.planeLift v)).1 with hG
  have hGc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ G :=
    contMDiff_fst.comp (hψ.contMDiff.comp Fibred.planeLift.contMDiff)
  have heq : (fun t => (β t).1) =ᶠ[𝓝 0] fun t => G (Reidemeister.shadowL (Γ t)) := by
    filter_upwards [hβc.continuous.continuousAt.preimage_mem_nhds
      (hψ.isOpen_range.mem_nhds hmem)] with t ht
    have h1 : β t = ψ (Γ t) := (hψ.apply_fibreInv ht).symm
    have h2 := hψ.proj (Γ t)
    have h3 := hψ.proj (Fibred.planeLift (Reidemeister.shadowL (Γ t)))
    simp only [hG]
    rw [h1, h2, h3]
    simp [Fibred.planeLift]
  have hsΓ : HasDerivAt (fun t => Reidemeister.shadowL (Γ t)) 0 0 := by
    have h4 : HasDerivAt Γ (deriv Γ 0) 0 := (hΓ.differentiableAt (by simp)).hasDerivAt
    have h5 := Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    rw [hsh] at h5
    exact h5
  have hz : mfderiv 𝓘(ℝ, ℝ) I (fun t => (β t).1) 0 = 0 := by
    rw [heq.mfderiv_eq]
    have h6 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun t => Reidemeister.shadowL (Γ t)) 0 := hsΓ.differentiableAt.mdifferentiableAt
    have h7 := mfderiv_comp (0 : ℝ) (hGc.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I G (Reidemeister.shadowL (Γ 0))) h6
    have h8 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun t => Reidemeister.shadowL (Γ t)) 0 = 0 := by
      rw [mfderiv_eq_fderiv, hsΓ.hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext fun x => ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
      rfl
    change mfderiv 𝓘(ℝ, ℝ) I (G ∘ fun t => Reidemeister.shadowL (Γ t)) 0 = 0
    rw [h7, h8]
    exact ContinuousLinearMap.comp_zero _
  -- the same differential through the band
  have hfb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ b) D (s₀, 0) :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt _
      ((hb _ hs₀D).mdifferentiableWithinAt (by simp))
  have e1 := mfderiv_comp_mfderivWithin (I'' := I) (g := Prod.fst) (s₀, (0 : ℝ))
    mdifferentiableAt_fst ((hb _ hs₀D).mdifferentiableWithinAt (by simp)) hx
  have hιm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ι univ 0 :=
    hιd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have e2 := mfderivWithin_comp_of_eq (x := (0 : ℝ)) (f := ι) (g := Prod.fst ∘ b)
    (I'' := I) hfb hιm (fun t _ => ⟨hs₀, mem_univ _⟩) (uniqueMDiffWithinAt_univ _) rfl
  rw [mfderivWithin_univ, mfderivWithin_univ] at e2
  have e3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ι 0 = ContinuousLinearMap.inr ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv, hιd.fderiv]
  have e4 : (fun t => (β t).1) = (Prod.fst ∘ b) ∘ ι := rfl
  rw [e4, e2, e1, e3, mfderiv_fst] at hz
  exact DFunLike.congr_fun hz (1 : ℝ)

end Vertical

/-! ### Verticalizable parameters -/

section Verticalizable

/-- Verticalizable parameters of a band on the whole plane, in terms of the differential. -/
theorem isVerticalizable_univ_iff {b : ℝ × ℝ → S × ℝ} {s₀ : ℝ} :
    IsVerticalizable I univ b s₀ ↔ ∀ r ∈ Icc (0 : ℝ) 1, Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalize (fun _ => r) b) (s₀, 0)) := by
  simp only [IsVerticalizable, univ_prod_univ, mfderivWithin_univ]

/-- Along a smooth band of period `1`, a parameter which differs by an integer from a
verticalizable parameter is verticalizable. -/
theorem IsVerticalizable.add_int {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b) (hper : ∀ s t, b (s + 1, t) = b (s, t))
    {s₀ : ℝ} (h : IsVerticalizable I univ b s₀) (z : ℤ) :
    IsVerticalizable I univ b (s₀ + z) := by
  rw [isVerticalizable_univ_iff] at h ⊢
  intro r hr
  have e : verticalize (fun _ => r) b = verticalizeBy (fun _ => (1 : ℝ)) (1 - r) b := by
    funext p
    simp [verticalizeBy, verticalize]
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (verticalize (fun _ => r) b) := by
    have h1 := contMDiffOn_verticalizeBy (T := univ) (b := b) (by
      rw [univ_prod_univ]
      exact hb.contMDiffOn) (θ := fun _ => (1 : ℝ)) contMDiff_const (1 - r)
    rw [univ_prod_univ, contMDiffOn_univ, ← e] at h1
    exact h1
  exact injective_mfderiv_add_int_of_periodic hf
    (fun s t => by simp only [verticalize_apply, hper]) z (h r hr)

variable [IsManifold I ∞ S]

/-- **Verticalizable parameters form an open set.**  For a smooth family of bands, the parameters
near a verticalizable parameter, at the nearby times, are verticalizable. -/
theorem eventually_isVerticalizable {T : Set ℝ} (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ)))
    {Φ : ℝ × ℝ × ℝ → S × ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ (univ ×ˢ (T ×ˢ univ)))
    {u₀ s₀ : ℝ} (hs₀ : s₀ ∈ T) (h : IsVerticalizable I T (fun p => Φ (u₀, p)) s₀) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), q.2 ∈ T → IsVerticalizable I T (fun p => Φ (q.1, p)) q.2 := by
  -- the bands straightened by a constant factor, the factor being a parameter
  set Ψ : (ℝ × ℝ) × (ℝ × ℝ) → S × ℝ :=
    fun x => verticalize (fun _ => x.1.2) (fun p => Φ (x.1.1, p)) x.2 with hΨdef
  have hm₁ : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2.1, x.1.2 * x.2.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)))
  have hm₂ : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hΨ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ Ψ
      (univ ×ˢ (T ×ˢ univ)) :=
    (contMDiff_fst.comp_contMDiffOn (hΦ.comp hm₁.contMDiff.contMDiffOn
      fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩)).prodMk
      (contMDiff_snd.comp_contMDiffOn (hΦ.comp hm₂.contMDiff.contMDiffOn
        fun x hx => ⟨mem_univ _, hx.2⟩))
  set g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun y => ((y.1.1, y.2), (y.1.2, 0)) with hg
  have hgc : Continuous g := by fun_prop
  have key : ∀ r₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ y : (ℝ × ℝ) × ℝ in 𝓝 ((u₀, s₀), r₀), y.1.2 ∈ T →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (verticalize (fun _ => y.2) (fun p => Φ (y.1.1, p))) (T ×ˢ univ) (y.1.2, 0)) := by
    intro r₀ hr₀
    have hx₀ : (((u₀, r₀), (s₀, 0)) : (ℝ × ℝ) × (ℝ × ℝ)) ∈
        (univ : Set (ℝ × ℝ)) ×ˢ (T ×ˢ (univ : Set ℝ)) := ⟨mem_univ _, hs₀, mem_univ _⟩
    have ev := eventually_injective_mfderivWithin_slice_prod hT hΨ hx₀ (h r₀ hr₀)
    have ht : Filter.Tendsto g (𝓝[{y : (ℝ × ℝ) × ℝ | y.1.2 ∈ T}] ((u₀, s₀), r₀))
        (𝓝[univ ×ˢ (T ×ˢ univ)] ((u₀, r₀), (s₀, 0))) :=
      hgc.continuousWithinAt.tendsto_nhdsWithin fun y hy => ⟨mem_univ _, hy, mem_univ _⟩
    exact eventually_nhdsWithin_iff.1 (ht.eventually ev)
  have hall := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (q : ℝ × ℝ) (r : ℝ) => q.2 ∈ T →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (verticalize (fun _ => r) (fun p => Φ (q.1, p))) (T ×ˢ univ) (q.2, 0))) key
  filter_upwards [hall] with q hq hqT r hr using hq r hr hqT

variable [FiniteDimensional ℝ E]

/-- A parameter of the core of a band whose point lies over a wall chart, and at which the band
has an injective differential and is vertical to first order, is verticalizable. -/
theorem IsWallChart.isVerticalizable {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {T : Set ℝ}
    (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ))) {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (s₀, 0)))
    (hsrc : (b (s₀, 0)).1 ∈ e.source) (hv : deriv (fun t => e (b (s₀, t)).1) 0 = 0) :
    IsVerticalizable I T b s₀ :=
  isVerticalizable_of_vertical hT hs₀
    ((hb _ ⟨hs₀, mem_univ _⟩).mdifferentiableWithinAt (by simp)) hinj
    (fst_mfderivWithin_transversal_eq_zero hψ.isFibreChart hT hs₀ hb
      (hψ.isFibreChart.mem_range _ (isInteriorPoint_prod_real_iff.2 (hψ.isInteriorPoint hsrc))
        hsrc) hv)

end Verticalizable

/-! ### The straightening function of a family vertical at the wall -/

section Cutoff

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The bands of a germ which is vertical at the wall, read component by component: at a wall
point over a wall chart the shadow of the transverse derivative vanishes and the height
increases along the transversal. -/
theorem IsVerticalAtWall.deriv_transversal {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsVerticalAtWall o W c a)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {k : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source)
    (h0 : e (core c a k s).1 0 = 0) :
    deriv (fun t => e (Sum.elim c a k (s, t)).1) 0 = 0 ∧
      0 < deriv (fun t => (Sum.elim c a k (s, t)).2) 0 := by
  rcases k with i | j
  · exact (h e ψ hψ).1 i s hsrc h0
  · exact (h e ψ hψ).2 j s hs hsrc h0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The components of a family of germs of tangles are smooth on the product of the line of
times with the strips of their parameters. -/
theorem IsTangleGermFamily.contMDiffOn_sumElim (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => Sum.elim (C q.1) (A q.1) k q.2)
      (univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)) := by
  rcases k with i | j
  · exact (hG.1 i).contMDiffOn
  · exact hG.2.1 j

/-- The wall parameters of a germ of a tangle which is vertical at the wall are
verticalizable. -/
theorem IsVerticalAtWall.isVerticalizable {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsVerticalAtWall o W c a)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hW : (core c a k s).1 ∈ W) :
    IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW
  have hv := (h.deriv_transversal hψ hs hsrc ((hψ.mem_wall_iff _ hsrc).1 hW)).1
  rcases k with i | j
  · have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c i)
        ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) := (hg.closed.1 i).contMDiffOn
    exact hψ.isVerticalizable (uniqueDiffOn_univ.prod uniqueDiffOn_univ) hc (mem_univ s)
      (by rw [univ_prod_univ, mfderivWithin_univ]; exact hg.closed.2.2.1 i s) hsrc hv
  · exact hψ.isVerticalizable uniqueDiffOn_strip (hg.contMDiffOn j) hs
      (hg.injective_mfderivWithin j s hs) hsrc hv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A parameter of a core of a germ of a tangle which is the same point as a verticalizable
parameter is verticalizable. -/
theorem IsVerticalizable.of_sameParam {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s)
    (hss' : SameParam k k s s') :
    IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s' := by
  obtain ⟨-, rfl | ⟨hk, z, rfl⟩⟩ := hss'
  · exact h
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    exact IsVerticalizable.add_int (hg.closed.1 i) (hg.closed.2.1 i) h z

/-- **The straightening function.**  For a family of germs of tangles which is vertical at the
wall at all times there are a smooth function `θ` on the surface with values in `[0, 1]`, equal
to `1` on an open set `N` which contains the wall, such that at all times every parameter of a
core at whose point `θ` does not vanish is verticalizable. -/
theorem IsTangleGermFamily.exists_verticalizing [T2Space S] (hG : IsTangleGermFamily I X C A)
    (hW : IsClosed W) (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) :
    ∃ (θ : S → ℝ) (N : Set S), ContMDiff I 𝓘(ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen N ∧
      W ⊆ N ∧ (∀ x ∈ N, θ x = 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        θ (core (C u) (A u) k s).1 ≠ 0 →
        IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C u) (A u) k) s := by
  -- the parameters in the unit square which are not verticalizable
  set B : Fin n ⊕ Fin m → Set (ℝ × ℝ) := fun k => {q | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
    ¬IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C q.1) (A q.1) k) q.2} with hB
  have hBclosed : ∀ k, IsClosed (B k) := by
    intro k
    refine isClosed_iff_frequently.2 fun x hx => ?_
    have hx1 : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      isClosed_iff_frequently.1 (isClosed_Icc.prod isClosed_Icc) x (hx.mono fun y hy => hy.1)
    refine ⟨hx1, fun hstr => ?_⟩
    have hT : UniqueDiffOn ℝ (coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ)) := by
      rcases k with i | j
      · exact uniqueDiffOn_univ.prod uniqueDiffOn_univ
      · exact uniqueDiffOn_strip
    have ev := eventually_isVerticalizable hT (hG.contMDiffOn_sumElim k)
      (u₀ := x.1) (s₀ := x.2) (Icc_subset_coreDom k hx1.2) hstr
    obtain ⟨y, hy, hy'⟩ := (hx.and_eventually ev).exists
    exact hy.2 (hy' (Icc_subset_coreDom k hy.1.2))
  have hBcompact : ∀ k, IsCompact (B k) := fun k =>
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hBclosed k) fun q hq => hq.1
  -- their points on the surface
  set K : Set S := ⋃ k, (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1) '' B k with hK
  have hKcompact : IsCompact K :=
    isCompact_iUnion fun k => (hBcompact k).image_of_continuousOn
      ((continuous_fst.comp_continuousOn (hG.continuousOn_core k)).mono fun q hq =>
        ⟨mem_univ _, Icc_subset_coreDom k hq.1.2⟩)
  have hKW : K ⊆ Wᶜ := by
    intro x hx hxW
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, rfl⟩ := hk
    exact hq.2 ((hvert q.1 hq.1.1).isVerticalizable hchart (hG.2.2 q.1 hq.1.1)
      (Icc_subset_coreDom k hq.1.2) hxW)
  obtain ⟨χ, hχ, hχ0, hχ1, hχK, hχW⟩ :=
    exists_contMDiff_cutoff_of_isCompact (I := I) hKcompact hW.isOpen_compl hKW
  refine ⟨fun x => 1 - Real.smoothTransition (3 * χ x - 1), {x | χ x < 1 / 3},
    contMDiff_const.sub (Real.smoothTransition.contDiff.comp_contMDiff
      ((contMDiff_const.mul hχ).sub contMDiff_const)), fun x => ⟨?_, ?_⟩,
    isOpen_lt hχ.continuous continuous_const, fun x hx => ?_, fun x hx => ?_,
    fun u hu k s hs hθ => ?_⟩
  · have := Real.smoothTransition.le_one (3 * χ x - 1)
    linarith
  · have := Real.smoothTransition.nonneg (3 * χ x - 1)
    linarith
  · have h0 : χ x = 0 := hχW x fun h => h hx
    show χ x < 1 / 3
    rw [h0]
    norm_num
  · have hx' : χ x < 1 / 3 := hx
    show 1 - Real.smoothTransition (3 * χ x - 1) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · by_contra hns
    obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
    have hg := hG.2.2 u hu
    have hmem : (core (C u) (A u) k s).1 ∈ K := by
      refine mem_iUnion.2 ⟨k, (u, s₀), ⟨⟨hu, hs₀⟩, fun h => hns ?_⟩, ?_⟩
      · exact IsVerticalizable.of_sameParam hg h hsame.symm
      · show (core (C u) (A u) k s₀).1 = (core (C u) (A u) k s).1
        rw [hsame.core_eq hg]
    apply hθ
    show 1 - Real.smoothTransition (3 * χ (core (C u) (A u) k s).1 - 1) = 0
    rw [hχK _ hmem, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]

end Cutoff

/-! ### The components of a straightened germ -/

section Components

variable {n m : ℕ}

omit [TopologicalSpace S] in
/-- The core of a component is the transversal at the height `0`. -/
theorem core_eq_sumElim (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) : core c a k s = Sum.elim c a k (s, 0) := by
  rcases k with i | j <;> rfl

omit [TopologicalSpace S] in
/-- The components of a straightened germ are the straightened components. -/
theorem sumElim_verticalizeBy (θ : S → ℝ) (r : ℝ) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) :
    Sum.elim (fun i => verticalizeBy θ r (c i)) (fun j => verticalizeBy θ r (a j)) k =
      verticalizeBy θ r (Sum.elim c a k) := by
  rcases k with i | j <;> rfl

omit [TopologicalSpace S] in
/-- Straightening does not move the cores. -/
@[simp]
theorem core_verticalizeBy (θ : S → ℝ) (r : ℝ) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) (s : ℝ) :
    core (fun i => verticalizeBy θ r (c i)) (fun j => verticalizeBy θ r (a j)) k s =
      core c a k s := by
  rw [core_eq_sumElim, sumElim_verticalizeBy, verticalizeBy_core, core_eq_sumElim]

omit [TopologicalSpace S] in
/-- With the full strength, where `θ` is `1` at the point of the core, the transversal of a
component lies over the point of the core. -/
theorem sumElim_verticalizeBy_one_fst {θ : S → ℝ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {k : Fin n ⊕ Fin m} {s : ℝ} (h : θ (core c a k s).1 = 1)
    (t : ℝ) :
    (Sum.elim (fun i => verticalizeBy θ 1 (c i)) (fun j => verticalizeBy θ 1 (a j)) k (s, t)).1 =
      (core c a k s).1 := by
  rw [core_eq_sumElim] at h ⊢
  rw [sumElim_verticalizeBy, verticalizeBy_one_of_eq_one h]

omit [TopologicalSpace S] in
/-- A straightened family moves only where the family moves. -/
theorem IsLocalTangleFamilyOn.verticalizeBy {D : Set S} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsLocalTangleFamilyOn D C A) (θ : S → ℝ) (r : ℝ) :
    IsLocalTangleFamilyOn D (fun u i => KRel.verticalizeBy θ r (C u i))
      fun u j => KRel.verticalizeBy θ r (A u j) := by
  intro k s hs
  rcases h k s hs with h1 | h2
  · refine Or.inl fun u hu t => ?_
    rw [sumElim_verticalizeBy, sumElim_verticalizeBy]
    simp only [verticalizeBy_apply, h1 u hu]
  · refine Or.inr fun u hu => ?_
    rw [core_verticalizeBy]
    exact h2 u hu

/-- Parameters which are the same point of the tangle have the same transversal, for germs of
tangles. -/
theorem SameParam.sumElim_eq {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k k' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam k k' s s') (t : ℝ) : Sum.elim c a k (s, t) = Sum.elim c a k' (s', t) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    exact (apply_add_int_of_periodic (hg.closed.2.1 i) z s t).symm

omit [TopologicalSpace S] in
/-- A point of the thin bands of a germ is a point of a transversal of a component. -/
theorem exists_of_mem_bandSystemSet_thinBand {w : ℝ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {p : S × ℝ}
    (hp : p ∈ bandSystemSet (thinBand w c) (thinBand w a)) :
    ∃ k, ∃ s ∈ coreDom (n := n) (m := m) k, ∃ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a k (s, w * t) = p := by
  rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
  · exact ⟨Sum.inl i, s, mem_univ s, t, abs_le.1 ht, (thinBand_apply w c i s t).symm⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨⟨s, t⟩, hq, rfl⟩ := hj
    exact ⟨Sum.inr j, s, hq.1, t, hq.2, (thinBand_apply w a j s t).symm⟩

end Components

/-! ### Germs vertical at the wall, straightened -/

section Wall

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A germ which is vertical at the wall stays so when it is straightened with the full strength
of a function equal to `1` on the wall; its transversals at the wall points are then vertical
lines. -/
theorem IsVerticalAtWall.verticalizeBy_one (h : IsVerticalAtWall o W c a) {θ : S → ℝ}
    (hθW : ∀ x ∈ W, θ x = 1) :
    IsVerticalAtWall o W (fun i => verticalizeBy θ 1 (c i)) fun j => verticalizeBy θ 1 (a j) := by
  intro e ψ hψ
  have key : ∀ (b : ℝ × ℝ → S × ℝ) (s : ℝ), (b (s, 0)).1 ∈ e.source → e (b (s, 0)).1 0 = 0 →
      deriv (fun t => e (verticalizeBy θ 1 b (s, t)).1) 0 = 0 := by
    intro b s hsrc h0
    have hx : θ (b (s, 0)).1 = 1 := hθW _ ((hψ.mem_wall_iff _ hsrc).2 h0)
    have he : (fun t => e (verticalizeBy θ 1 b (s, t)).1) = fun _ => e (b (s, 0)).1 := by
      funext t
      rw [verticalizeBy_one_of_eq_one hx]
    rw [he]
    exact deriv_const _ _
  refine ⟨fun i s hsrc h0 => ?_, fun j s hs hsrc h0 => ?_⟩
  · simp only [verticalizeBy_core] at hsrc h0
    exact ⟨key (c i) s hsrc h0, ((h e ψ hψ).1 i s hsrc h0).2⟩
  · simp only [verticalizeBy_core] at hsrc h0
    exact ⟨key (a j) s hsrc h0, ((h e ψ hψ).2 j s hs hsrc h0).2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A germ of a tangle and the germ straightened with the full strength are framings of the
same cores in the same class. -/
theorem IsTangleGerm.framingHomotopic_verticalizeBy (hg : IsTangleGerm I X c a) {θ : S → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, θ (core c a k s).1 ≠ 0 →
      IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s) :
    FramingHomotopic I X c (fun i => KRel.verticalizeBy θ 1 (c i)) a
      fun j => KRel.verticalizeBy θ 1 (a j) :=
  ⟨fun v i => KRel.verticalizeBy θ v (c i), fun v j => KRel.verticalizeBy θ v (a j),
    hg.isTangleGermFamily_const.verticalizeBy hθ hθ01 (lam := id) contDiff_id (fun _ hv => hv)
      fun _ _ => hstr,
    funext fun i => verticalizeBy_zero θ (c i), funext fun j => verticalizeBy_zero θ (a j), rfl,
    rfl, fun v _ k s _ => core_verticalizeBy θ v c a k s⟩

end Wall

/-! ### From first order to exactly vertical -/

section Main

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {X : Set S} {n m : ℕ}

/-- From first order to exactly vertical: a family of germs of tangles with cores in good position
on a closed set `F` of times, vertical at the wall at all times, can be straightened, with a
strength `θ` read on the surface, to a family whose thin bands of one width are tangles for all
times and cross `W × ℝ` vertically and transversally, with distinct heights over each component of
the wall, for the times in `F`. -/
theorem exists_verticalizeBy_isVerticalCrossing [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {F : Set ℝ} (hF : IsClosed F)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u))
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) :
    ∃ (θ : S → ℝ) (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ) (w : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ W, θ x = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        θ (core (C u) (A u) k s).1 ≠ 0 →
          IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C u) (A u) k) s) ∧
      (C' = fun u i => verticalizeBy θ 1 (C u i)) ∧ (A' = fun u j => verticalizeBy θ 1 (A u j)) ∧
      0 < w ∧ (∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (thinBand w (C' u)) (thinBand w (A' u))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F →
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C' u) i p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w (C' u) i) p) ∧
        (∀ j, ∀ p ∈ bandRect, (thinBand w (A' u) j p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w (A' u) j) p) ∧
        ∀ p ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)),
          ∀ q ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)), p.1 ∈ W → q.1 ∈ W →
          connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  have hchart := hW.exists_isWallChart hE o
  have hWc := hW.isClosed
  obtain ⟨θ, N, hθ, hθ01, hN, hWN, hθN, hstr⟩ := hG.exists_verticalizing hWc hchart hvert
  have hθW : ∀ x ∈ W, θ x = 1 := fun x hx => hθN x (hWN hx)
  -- the straightened family
  have hG' : IsTangleGermFamily I X (fun u i => verticalizeBy θ 1 (C u i))
      fun u j => verticalizeBy θ 1 (A u j) :=
    hG.verticalizeBy hθ hθ01 (lam := fun _ => 1) contDiff_const
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) hstr
  have hvert' : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (fun i => verticalizeBy θ 1 (C u i))
      fun j => verticalizeBy θ 1 (A u j) := fun u hu => (hvert u hu).verticalizeBy_one hθW
  -- the widths
  obtain ⟨ε₀, hε₀, h₀⟩ := hG'.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε₁, hε₁, h₁⟩ := hG'.exists_pos_forall_core_mem_of_mem_wall hWc hN hWN
  obtain ⟨ε₂, hε₂, h₂⟩ := hG'.exists_pos_forall_strictMonoOn_height_of_mem_wall hWc
    fun u hu k s hs hsW => by
      obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hsW
      exact ((hvert' u hu).deriv_transversal hψ hs hsrc ((hψ.mem_wall_iff _ hsrc).1 hsW)).2
  obtain ⟨γ, hγ, hgap⟩ := hG.exists_pos_forall_le_abs_wallHeight_sub hWc hchart hF hgood
  obtain ⟨ε₃, hε₃, h₃⟩ := hG'.exists_pos_forall_abs_height_sub_lt (γ := γ / 3) (by positivity)
  obtain ⟨w, hw, hwi⟩ := NormalBand.exists_pos_forall_le ![ε₀, ε₁, ε₂, ε₃] (by
    intro i
    fin_cases i <;> simpa)
  have hw0 : w ≤ ε₀ := hwi 0
  have hw1 : w ≤ ε₁ := hwi 1
  have hw2 : w ≤ ε₂ := hwi 2
  have hw3 : w ≤ ε₃ := hwi 3
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  -- a point of a thin band over the wall lies on the transversal of a wall point
  have hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k
        (s, w * t)).1 ∈ W →
      (core (C u) (A u) k s).1 ∈ N ∧ (core (C u) (A u) k s).1 ∈ W := by
    intro u hu k s hs t ht hmem
    have hxN : (core (C u) (A u) k s).1 ∈ N := by
      have := h₁ u hu k s hs (w * t) ((habs t ht).trans hw1) hmem
      rwa [core_verticalizeBy] at this
    refine ⟨hxN, ?_⟩
    rwa [sumElim_verticalizeBy_one_fst (hθN _ hxN)] at hmem
  -- the crossings, component by component
  have hcross : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k
        (s, w * t)).1 ∈ W →
      IsVerticalCrossing I W (fun p : ℝ × ℝ =>
        Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k
          (p.1, w * p.2)) (s, t) := by
    intro u hu huF k s hs t ht hmem
    obtain ⟨hxN, hxW⟩ := hkey u hu k s hs t ht hmem
    have hθx := hθN _ hxN
    refine ⟨fun τ _ => ?_, fun τ₁ h₁' τ₂ h₂' h12 => ?_, ?_⟩
    · show (Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k
          (s, w * τ)).1 =
        (Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k
          (s, w * t)).1
      rw [sumElim_verticalizeBy_one_fst hθx, sumElim_verticalizeBy_one_fst hθx]
    · have hmono := h₂ u hu k s hs (by rwa [core_verticalizeBy])
      have hm : ∀ τ ∈ Icc (-1 : ℝ) 1, w * τ ∈ Icc (-ε₂) ε₂ := fun τ hτ =>
        abs_le.1 ((habs τ hτ).trans hw2)
      exact hmono (hm τ₁ h₁') (hm τ₂ h₂') (mul_lt_mul_of_pos_left h12 hw)
    · refine (hgood u hu huF).1.isTransverseAtB hchart hs hxW ?_
      obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hxW
      have hcont := continuous_fst.continuousAt.comp (hψ.continuousAt_core (hG.2.2 u hu) hs hsrc)
      filter_upwards [hcont.eventually (hN.mem_nhds hxN)] with s' hs'
      exact sumElim_verticalizeBy_one_fst (hθN _ hs') _
  refine ⟨θ, _, _, w, hθ, hθ01, hθW, hstr, rfl, rfl, hw, fun u hu => h₀ u hu w hw hw0,
    fun u hu huF => ⟨fun i p hp hmem => ?_, fun j p hp hmem => ?_,
      fun p hp q hq hpW hqW hcomp hpq => ?_⟩⟩
  · have he : thinBand w (fun i => verticalizeBy θ 1 (C u i)) i = fun p : ℝ × ℝ =>
        Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j))
          (Sum.inl i) (p.1, w * p.2) := by
      funext p
      exact thinBand_apply w _ i p.1 p.2
    rw [he] at hmem ⊢
    exact hcross u hu huF (Sum.inl i) p.1 (mem_univ _) p.2 hp hmem
  · have he : thinBand w (fun j => verticalizeBy θ 1 (A u j)) j = fun p : ℝ × ℝ =>
        Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j))
          (Sum.inr j) (p.1, w * p.2) := by
      funext p
      exact thinBand_apply w _ j p.1 p.2
    rw [he] at hmem ⊢
    exact hcross u hu huF (Sum.inr j) p.1 hp.1 p.2 hp.2 hmem
  · obtain ⟨k, s, hs, t, ht, rfl⟩ := exists_of_mem_bandSystemSet_thinBand hp
    obtain ⟨k', s', hs', t', ht', rfl⟩ := exists_of_mem_bandSystemSet_thinBand hq
    obtain ⟨hxN, hxW⟩ := hkey u hu k s hs t ht hpW
    obtain ⟨hxN', hxW'⟩ := hkey u hu k' s' hs' t' ht' hqW
    rw [sumElim_verticalizeBy_one_fst (hθN _ hxN), sumElim_verticalizeBy_one_fst (hθN _ hxN')]
      at hcomp
    have hd := h₃ u hu k s hs (w * t) ((habs t ht).trans hw3)
    have hd' := h₃ u hu k' s' hs' (w * t') ((habs t' ht').trans hw3)
    rw [core_verticalizeBy] at hd hd'
    have hsame : SameParam k k' s s' := by
      by_contra hne
      have hg := hgap u hu huF k k' s hs s' hs' hxW hxW' hcomp hne
      rw [hpq] at hd
      have h1 := abs_sub_abs_le_abs_sub ((core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2) 0
      have h2 : |(core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2| ≤ γ / 3 + γ / 3 := by
        have e1 : (core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2 =
            ((Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k'
              (s', w * t')).2 - (core (C u) (A u) k' s').2) -
            ((Sum.elim (fun i => verticalizeBy θ 1 (C u i)) (fun j => verticalizeBy θ 1 (A u j)) k'
              (s', w * t')).2 - (core (C u) (A u) k s).2) := by ring
        rw [e1]
        exact (abs_sub _ _).trans (add_le_add hd'.le hd.le)
      linarith
    have hg' := hG'.2.2 u hu
    have hmono := h₂ u hu k s hs (by rwa [core_verticalizeBy])
    have hm : ∀ τ ∈ Icc (-1 : ℝ) 1, w * τ ∈ Icc (-ε₂) ε₂ := fun τ hτ =>
      abs_le.1 ((habs τ hτ).trans hw2)
    rw [← hsame.sumElim_eq hg' (w * t')] at hpq ⊢
    rw [hmono.injOn (hm t ht) (hm t' ht') hpq]

/-- From first order to exactly vertical: a family of germs of tangles with cores in
good position on a closed set `F` of times, vertical at the wall at all times, is joined, by
framings of the same cores, to a family whose thin bands of one width are tangles for all times
and cross `W × ℝ` vertically and transversally, with distinct heights over each component of the
wall, for the times in `F`. -/
theorem exists_thinBand_isVerticalCrossing [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {F : Set ℝ} (hF : IsClosed F)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u))
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) :
    ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), 0 < w ∧
      IsTangleGermFamily I X C' A' ∧
      (∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u) ∧
        IsVerticalAtWall o W (C' u) (A' u) ∧
        FramingHomotopic I X (C u) (C' u) (A u) (A' u) ∧
        IsTangleParam I X (thinBand w (C' u)) (thinBand w (A' u))) ∧
      (∀ e, IsLocalTangleFamily e C A → IsLocalTangleFamily e C' A') ∧
      ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F →
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C' u) i p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w (C' u) i) p) ∧
        (∀ j, ∀ p ∈ bandRect, (thinBand w (A' u) j p).1 ∈ W →
          IsVerticalCrossing I W (thinBand w (A' u) j) p) ∧
        ∀ p ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)),
          ∀ q ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)), p.1 ∈ W → q.1 ∈ W →
          connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  obtain ⟨θ, _, _, w, hθ, hθ01, hθW, hstr, rfl, rfl, hw, hparam, hcross⟩ :=
    exists_verticalizeBy_isVerticalCrossing hE o hW hG hF hgood hvert
  exact ⟨_, _, w, hw, hG.verticalizeBy hθ hθ01 (lam := fun _ => 1) contDiff_const
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) hstr,
    fun u hu => ⟨fun k s _ => core_verticalizeBy θ 1 (C u) (A u) k s,
      (hvert u hu).verticalizeBy_one hθW,
      (hG.2.2 u hu).framingHomotopic_verticalizeBy hθ hθ01 (hstr u hu), hparam u hu⟩,
    fun e he => he.verticalizeBy θ 1, hcross⟩

end Main

end Skein.KRel
