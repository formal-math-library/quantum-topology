/-
The image germ as a kernel at the seam, and its differences in polar coordinates.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ImageModel
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermFlat

/-!
# The image germ as a kernel at the seam

In straightened coordinates at a seam the horizontal part `G` of the immersion does not depend on
the height.  The image germ is then a kernel of a seam point and a difference from it: the mean of
the angular form of the differentials in both directions, minus its reflection.  The difference
of the images of the seam point `z` and of `z + ρ θ` is `ρ` times a smooth map, which is at radius
zero the differential at `z` applied to `θ`, and whose velocities are then the differential after
the shear.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.germKernel`: the kernel.
* `QuantisationTheory.BVBFV.CrossPropagator.germShear`: the shear at a seam point.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.germShear_mirror`
* `QuantisationTheory.BVBFV.CrossPropagator.exists_seamQuotient`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function AngularForm
open scoped ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- The height of a vector. -/
abbrev heightForm (n : ℕ) : Coord (n + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

/-- The image of a point. -/
def seamImage (G : Coord (n + 1) → Coord N) (ν : Coord N) (x : Coord (n + 1)) : Coord N :=
  G x + heightForm n x • ν

/-- The differential of the image. -/
abbrev imageDeriv (G : Coord (n + 1) → Coord N) (ν : Coord N) :
    Coord (n + 1) → Coord (n + 1) →L[ℝ] Coord N :=
  seamDeriv G ν (heightForm n)

/-- The angular form at `b` of the difference of the images of two points. -/
def pairAngular (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : ℝ)
    (G : Coord (n + 1) → Coord N) (ν : Coord N) (p : Coord (n + 1) × Coord (n + 1)) :
    (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  (fieldAngular g U (fun _ => c) (imageDeriv G ν)
      (p.2, seamImage G ν p.1 - seamImage G ν p.2)).compContinuousLinearMap
    ((ContinuousLinearMap.snd ℝ _ _).prod ((imageDeriv G ν p.1).comp (ContinuousLinearMap.fst ℝ _ _)
      - (imageDeriv G ν p.2).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The seam point and the point at a difference from it. -/
def seamEnds : SeamPair n →L[ℝ] Coord (n + 1) × Coord (n + 1) :=
  (seamInclusion.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (seamInclusion.comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.snd ℝ _ _)

/-- The mean of the angular form in both directions, at a seam point and a difference. -/
def germPair (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : ℝ) (G : Coord (n + 1) → Coord N)
    (ν : Coord N) (p : SeamPair n) : SeamPair n [⋀^Fin n]→L[ℝ] ℝ :=
  (pairAngular g U c G ν (seamEnds p)).compContinuousLinearMap seamEnds +
    (-1 : ℝ) ^ (n + 1) • (pairAngular g U c G ν (seamEnds p).swap).compContinuousLinearMap
      (((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)).comp seamEnds)

/-- The reflection of the difference. -/
def reflectPair : SeamPair n →L[ℝ] SeamPair n :=
  (ContinuousLinearMap.id ℝ _).prodMap mirror

/-- **The image germ as a kernel at the seam.** -/
def germKernel (g : Coord N → ℝ) (U : Set (Coord (n + 1))) (c : ℝ) (G : Coord (n + 1) → Coord N)
    (ν : Coord N) (p : SeamPair n) : SeamPair n [⋀^Fin n]→L[ℝ] ℝ :=
  germPair g U c G ν p - (germPair g U c G ν (reflectPair p)).compContinuousLinearMap reflectPair

/-- The shear of a direction along a motion of the seam point. -/
def germShear (G : Coord (n + 1) → Coord N) (ν : Coord N) (w : EuclideanSpace ℝ (Fin n)) :
    Coord (n + 1) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] Coord (n + 1) :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1)) (Coord (n + 1))).flip
    seamInclusion).comp (seamShear (imageDeriv G ν) G (seamInclusion w))

/-- The horizontal part of a seam vector. -/
@[simp] theorem horizontal_seamInclusion (z : EuclideanSpace ℝ (Fin n)) :
    horizontal (seamInclusion z) = z := by
  ext i
  simp

/-- The horizontal part of the vertical vector. -/
@[simp] theorem horizontal_normalVector :
    horizontal (normalVector : Coord (n + 1)) = 0 := by
  ext i
  simp

/-- A vector of height zero is fixed by the mirror. -/
theorem mirror_eq_self {v : Coord (n + 1)} (h : v 0 = 0) : mirror v = v := by
  ext i
  induction i using Fin.cases <;> simp [h]

/-- The mirror changes a vector by a multiple of the vertical one. -/
theorem mirror_eq_sub (v : Coord (n + 1)) : mirror v = v - (2 * v 0) • normalVector := by
  ext i
  induction i using Fin.cases <;> simp; ring

variable {g : Coord N → ℝ} {εg : ℝ} {G : Coord (n + 1) → Coord N} {ν : Coord N}
  {U : Set (Coord (n + 1))} (hF : IsSeamChart G ν (heightForm n) U)
  (hGh : ∀ x, G x = G (seamInclusion (horizontal x)))

include hF hGh

/-- The vertical vector does not move the horizontal part of the image. -/
theorem fderiv_normalVector {x : Coord (n + 1)} (hx : seamInclusion (horizontal x) ∈ U) :
    fderiv ℝ G x normalVector = 0 := by
  set π := (seamInclusion (n := n)).comp horizontal
  have h : HasFDerivAt G ((fderiv ℝ G (π x)).comp π) x := by
    refine (((hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x π.hasFDerivAt).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hGh y
  rw [h.fderiv]
  simp [π]

/-- The second derivative does not see the vertical vector. -/
theorem secondDeriv_normalVector {w : EuclideanSpace ℝ (Fin n)} (hw : seamInclusion w ∈ U)
    (d : Coord (n + 1)) :
    fderiv ℝ (fderiv ℝ G) (seamInclusion w) normalVector d = 0 := by
  set x := seamInclusion w
  have hn : U ∈ 𝓝 x := hF.isOpen.mem_nhds hw
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ G) x a b = fderiv ℝ (fderiv ℝ G) x b a :=
    (hF.contDiffOn.contDiffAt hn).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hsym]
  have hG' : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x :=
    ((hF.contDiffOn_fderiv.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ G y normalVector)
      ((ContinuousLinearMap.apply ℝ (Coord N) normalVector).comp
        (fderiv ℝ (fderiv ℝ G) x)) x :=
    (ContinuousLinearMap.apply ℝ (Coord N) normalVector).hasFDerivAt.comp x hG'
  have hev : ∀ᶠ y in 𝓝 x, seamInclusion (horizontal y) ∈ U :=
    ((seamInclusion.comp horizontal).continuous.continuousAt (x := x)).eventually
      (hF.isOpen.mem_nhds (by simpa [x] using hw))
  have h2 : HasFDerivAt (fun y => fderiv ℝ G y normalVector)
      (0 : Coord (n + 1) →L[ℝ] Coord N) x :=
    (hasFDerivAt_const (0 : Coord N) x).congr_of_eventuallyEq
      (hev.mono fun y hy => fderiv_normalVector hF hGh hy)
  exact DFunLike.congr_fun (h1.unique h2) d

/-- The shear keeps heights and does not see a mirror. -/
theorem germShear_mirror {w : EuclideanSpace ℝ (Fin n)} (hw : seamInclusion w ∈ U)
    (θ : Coord (n + 1)) (b : EuclideanSpace ℝ (Fin n)) :
    germShear G ν w θ b 0 = 0 ∧ germShear G ν w (mirror θ) b = germShear G ν w θ b := by
  refine ⟨(hF.seamShear_apply hw θ (seamInclusion b)).1, ?_⟩
  show seamShear (imageDeriv G ν) G (seamInclusion w) (mirror θ) (seamInclusion b) =
    seamShear (imageDeriv G ν) G (seamInclusion w) θ (seamInclusion b)
  simp [seamShear, mirror_eq_sub, map_sub, map_smul, secondDeriv_normalVector hF hGh hw]

/-- **The difference of the images in polar coordinates.**  Near radius zero over `z₀` it is `ρ`
times a smooth map, with velocities the differentials of the images; at radius zero this map is
the differential of the direction, and its velocities are sheared. -/
theorem exists_seamQuotient {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : seamInclusion z₀ ∈ U) :
    ∃ (V : PolarVector n → Coord N) (O : Set (PolarVector n)), ContDiff ℝ ∞ V ∧ IsOpen O ∧
      (∀ θ : Coord (n + 1), ‖θ‖ = 1 → (0, (z₀, θ)) ∈ O) ∧ ∀ q ∈ O,
        (seamInclusion q.2.1 ∈ U ∧ seamInclusion q.2.1 + q.1 • q.2.2 ∈ U) ∧
        (rangeProj (imageDeriv G ν (seamInclusion q.2.1)) (V q) ≠ 0 ∧
          rangeProj (imageDeriv G ν (seamInclusion q.2.1 + q.1 • q.2.2)) (-V q) ≠ 0) ∧
        seamImage G ν (seamInclusion q.2.1 + q.1 • q.2.2) -
          seamImage G ν (seamInclusion q.2.1) = q.1 • V q ∧
        (∀ v : PolarVector n, imageDeriv G ν (seamInclusion q.2.1 + q.1 • q.2.2)
            (seamInclusion v.2.1 + (v.1 • q.2.2 + q.1 • v.2.2)) -
              imageDeriv G ν (seamInclusion q.2.1) (seamInclusion v.2.1) =
            v.1 • V q + q.1 • fderiv ℝ V q v) ∧
        (q.1 = 0 → V q = imageDeriv G ν (seamInclusion q.2.1) q.2.2 ∧
          ∀ (ż : EuclideanSpace ℝ (Fin n)) (θ' : Coord (n + 1)),
            leftInv (imageDeriv G ν (seamInclusion q.2.1)) (fderiv ℝ V q (0, (ż, θ'))) =
              θ' + germShear G ν q.2.1 q.2.2 ż) := by
  set A := imageDeriv G ν
  obtain ⟨H, W, hH, hWo, hW₀, hHeq, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => G (seamInclusion p.2))
    (a := z₀) (by
      have h := ((seamInclusion (n := n)).continuous.comp continuous_snd).continuousAt
        (x := (z₀, z₀))
      filter_upwards [h.eventually (hF.isOpen.mem_nhds hz₀)] with x hx
      exact (hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds hx)).comp x
        ((seamInclusion (n := n)).contDiff.comp contDiff_snd).contDiffAt)
  let V : PolarVector n → Coord N := fun q =>
    H (q.2.1, q.1, horizontal q.2.2) + heightForm n q.2.2 • ν
  have hV : ContDiff ℝ ∞ V := by fun_prop
  let e : PolarVector n → Coord (n + 1) := fun q => seamInclusion q.2.1 + q.1 • q.2.2
  have he : Continuous e := by fun_prop
  -- the open set
  have hP : ContinuousOn (fun x => rangeProj (A x)) U :=
    (contDiffOn_rangeProj.comp hF.contDiffOn_seamDeriv hF.immersive).continuousOn
  set O₀ : Set (PolarVector n) := {q | seamInclusion q.2.1 ∈ U} ∩ e ⁻¹' U
  have hO₀ : IsOpen O₀ :=
    (hF.isOpen.preimage (by fun_prop)).inter (hF.isOpen.preimage he)
  set O : Set (PolarVector n) := (O₀ ∩ (fun q => (rangeProj (A (seamInclusion q.2.1)) (V q),
      rangeProj (A (e q)) (-V q))) ⁻¹' ({x | x ≠ 0} ×ˢ {x | x ≠ 0})) ∩
    ((fun q => ((q.2.1, q.2.1), (q.2.1, q.2.1 + q.1 • horizontal q.2.2))) ⁻¹' (W ×ˢ W))
  have hO : IsOpen O := by
    refine (ContinuousOn.isOpen_inter_preimage ?_ hO₀ (isOpen_ne.prod isOpen_ne)).inter
      ((hWo.prod hWo).preimage (by fun_prop))
    exact ((hP.comp (by fun_prop) fun q hq => hq.1).clm_apply hV.continuous.continuousOn).prodMk
      ((hP.comp he.continuousOn fun q hq => hq.2).clm_apply hV.continuous.neg.continuousOn)
  have hzero : ∀ q : PolarVector n, (q.2.1, q.2.1) ∈ W → seamInclusion q.2.1 ∈ U → q.1 = 0 →
      V q = A (seamInclusion q.2.1) q.2.2 := by
    intro q h1 h2 h0
    have hd : fderiv ℝ (fun x => G (seamInclusion x)) q.2.1 =
        (fderiv ℝ G (seamInclusion q.2.1)).comp seamInclusion :=
      (((hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds h2)).differentiableAt
        (by simp)).hasFDerivAt.comp q.2.1 seamInclusion.hasFDerivAt).fderiv
    have hn := fderiv_normalVector hF hGh (x := seamInclusion q.2.1) (by simpa using h2)
    show H (q.2.1, q.1, horizontal q.2.2) + _ = _
    rw [h0, hH0 _ _ h1, hd]
    conv_rhs => rw [eq_height_add_horizontal q.2.2]
    simp [A, seamDeriv, hn, add_comm]
  have himg : ∀ q ∈ O, seamImage G ν (e q) - seamImage G ν (seamInclusion q.2.1) = q.1 • V q := by
    rintro q ⟨-, h1, h2⟩
    have h := hHeq q.2.1 q.1 (horizontal q.2.2) h1 h2
    have hh : seamInclusion (horizontal (e q)) =
        seamInclusion (q.2.1 + q.1 • horizontal q.2.2) := by simp [e]
    simp only [seamImage, V, smul_add, h, hGh (e q), hh]
    simp [e, heightForm, smul_smul, add_sub_right_comm]
  refine ⟨V, O, hV, hO, fun θ hθ => ?_, fun q hq => ⟨hq.1.1, hq.1.2, himg q hq, fun v => ?_,
    fun h0 => ⟨hzero q hq.2.1 hq.1.1.1 h0, fun ż θ' => ?_⟩⟩⟩
  · have he0 : e (0, (z₀, θ)) = seamInclusion z₀ := by simp [e]
    have hV0 := hzero (0, (z₀, θ)) hW₀ hz₀ rfl
    have hne : rangeProj (A (seamInclusion z₀)) (A (seamInclusion z₀) θ) ≠ 0 :=
      rangeProj_map_ne_zero (hF.immersive _ hz₀) (fun h => by simp [h] at hθ)
    refine ⟨⟨⟨hz₀, by simpa [he0] using hz₀⟩, ?_, ?_⟩, hW₀, by simpa using hW₀⟩
    · simpa [hV0] using hne
    · simpa [hV0, he0] using hne
  · have hdI : ∀ x ∈ U, HasFDerivAt (seamImage G ν) (A x) x := fun x hx =>
      ((hF.contDiffOn.contDiffAt (hF.isOpen.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.add ((heightForm n).hasFDerivAt.smul_const ν)
    let pz : PolarVector n →L[ℝ] Coord (n + 1) := seamInclusion.comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × Coord (n + 1))))
    have hp : HasFDerivAt (fun p : PolarVector n => seamInclusion p.2.1) pz q :=
      pz.hasFDerivAt
    have he' := hp.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (Coord (n + 1))).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt)
    have h1 := ((hdI _ hq.1.1.2).comp q he').sub ((hdI _ hq.1.1.1).comp q hp)
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul
      ((hV.differentiable (by simp)) q).hasFDerivAt
    have h := DFunLike.congr_fun ((h1.congr_of_eventuallyEq
      ((hO.eventually_mem hq).mono fun p hp => (himg p hp).symm)).unique h2) v
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, pz,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h
    rw [add_comm (v.1 • V q), add_comm (v.1 • q.2.2)]
    exact h
  · obtain ⟨ρ, z, θ⟩ := q
    obtain rfl : ρ = 0 := h0
    set x := seamInclusion z
    have hn : U ∈ 𝓝 x := hF.isOpen.mem_nhds hq.1.1.1
    have hA : HasFDerivAt A (fderiv ℝ (fderiv ℝ G) x) x :=
      (((hF.contDiffOn_fderiv.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.add_const
        ((heightForm n).smulRight ν))
    have hev : (fun p : SeamPair n => V (0, p)) =ᶠ[𝓝 (z, θ)]
        fun p => A (seamInclusion p.1) p.2 := by
      have hmem : ∀ᶠ p : SeamPair n in 𝓝 (z, θ), ((0 : ℝ), p) ∈ O :=
        ((continuous_const.prodMk continuous_id).tendsto (z, θ)).eventually (hO.eventually_mem hq)
      exact hmem.mono fun p hp => hzero _ hp.2.1 hp.1.1.1 rfl
    have h1 : HasFDerivAt (fun p : SeamPair n => A (seamInclusion p.1) p.2) _ (z, θ) :=
      (hA.comp (z, θ) (seamInclusion.comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (Coord (n + 1)))).hasFDerivAt).clm_apply hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : SeamPair n => V (0, p)) _ (z, θ) :=
      ((hV.differentiable (by simp)) (0, (z, θ))).hasFDerivAt.comp (z, θ)
        (hasFDerivAt_prodMk_right (0 : ℝ) (z, θ))
    have h := DFunLike.congr_fun (h2.unique (h1.congr_of_eventuallyEq hev)) (ż, θ')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
    rw [h]
    have hsym : ∀ a b, fderiv ℝ (fderiv ℝ G) x a b = fderiv ℝ (fderiv ℝ G) x b a :=
      (hF.contDiffOn.contDiffAt hn).isSymmSndFDerivAt
        (by simp; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    show leftInv (A x) (A x θ' + fderiv ℝ (fderiv ℝ G) x (seamInclusion ż) θ) =
      θ' + leftInv (A x) (fderiv ℝ (fderiv ℝ G) x θ (seamInclusion ż))
    rw [map_add, leftInv_apply_self (hF.immersive x hq.1.1.1), hsym θ]

end QuantisationTheory.BVBFV.CrossPropagator

end
