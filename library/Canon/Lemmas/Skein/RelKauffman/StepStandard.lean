/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.StepPlateau
import Canon.Lemmas.Skein.RelKauffman.GatedTransfer
import Canon.Lemmas.Skein.Kauffman.PlateauStandard

/-!
# From a plateau to the standard crossing, in a gated family

A gated family of bands with a plateau at a crossing is moved by a vertical map, supported in
the column over a small square, to a gated family which is in standard position at the
crossing, seen through the lift of the straightening diffeomorphism of the plane.

The vertical maps are those of `Skein.KauffmanSphere.plateauMap`, with the parameter `u`
replaced over each point by `u` times a cut-off function of the first two coordinates, which is
`1` over the square of half-side `12 w'` about the crossing and `0` outside the square of
half-side `16 w'`.  For `u` in `[0, 1]` they are diffeomorphisms of `ℝ³` which keep every
vertical line and the order of the heights on it.

## Main definitions

* `Skein.RelKauffmanCylinder.squareCut`: the cut-off function.
* `Skein.RelKauffmanCylinder.plateauCutMap`, `Skein.RelKauffmanCylinder.plateauCutInv`: the
  cut-off vertical maps and their inverses.
* `Skein.RelKauffmanCylinder.liftCutMap`, `Skein.RelKauffmanCylinder.liftCutInv`: the same
  maps, seen through the lift of a diffeomorphism of the plane.

## Main results

* `Skein.RelKauffmanCylinder.IsPlateauCrossing.isGated_liftCutMap`: the moved bands are gated.
* `Skein.RelKauffmanCylinder.IsPlateauCrossing.bandSet_inter_image`: inside the cubes of the
  chart the moved bands are the standard crossing.
* `Skein.RelKauffmanCylinder.exists_isStandardCrossing_of_isPlateauCrossing`: the standard
  position.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink boxChart crossBox IsStandardCrossing plateauMap plateauInv
  plateauSlope plateauShift plateauTop plateauCut)

/-- The cut-off of the vertical maps around the point `q₀`, at the scale `w`: a smooth function
of the first two coordinates with values in `[0, 1]`, equal to `1` over the square of half-side
`12 w` about `q₀` and to `0` outside the square of half-side `16 w`. -/
def squareCut (q₀ : E3) (w : ℝ) (q : E3) : ℝ :=
  Real.smoothTransition ((256 - ((q 0 - q₀ 0) / w) ^ 2) / 112) *
    Real.smoothTransition ((256 - ((q 1 - q₀ 1) / w) ^ 2) / 112)

/-- The coordinates of a point of `ℝ³` are smooth functions of it. -/
private theorem contDiff_apply (k : Fin 3) : ContDiff ℝ ∞ fun q : E3 => q k :=
  contDiff_piLp_apply 2

/-- The cut-off is smooth. -/
theorem contDiff_squareCut (q₀ : E3) (w : ℝ) : ContDiff ℝ ∞ (squareCut q₀ w) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 =>
      Real.smoothTransition ((256 - ((q k - q₀ k) / w) ^ 2) / 112) := fun k =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      ((((contDiff_apply k).sub contDiff_const).div_const w).pow 2)).div_const 112)
  exact (h 0).mul (h 1)

/-- The cut-off is nonnegative. -/
theorem squareCut_nonneg (q₀ : E3) (w : ℝ) (q : E3) : 0 ≤ squareCut q₀ w q :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cut-off is at most `1`. -/
theorem squareCut_le_one (q₀ : E3) (w : ℝ) (q : E3) : squareCut q₀ w q ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The cut-off is `1` over the square of half-side `12 w`. -/
theorem squareCut_eq_one (q₀ : E3) {w : ℝ} (hw : 0 < w) {q : E3}
    (h0 : |q 0 - q₀ 0| ≤ 12 * w) (h1 : |q 1 - q₀ 1| ≤ 12 * w) : squareCut q₀ w q = 1 := by
  have h : ∀ a : ℝ, |a| ≤ 12 * w →
      Real.smoothTransition ((256 - (a / w) ^ 2) / 112) = 1 := fun a ha => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h2 : |a / w| ≤ 12 := by
      rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
      exact ha
    have h3 : (a / w) ^ 2 ≤ 12 ^ 2 := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
    linarith
  rw [squareCut, h _ h0, h _ h1, one_mul]

/-- The cut-off vanishes outside the square of half-side `16 w`. -/
theorem squareCut_eq_zero (q₀ : E3) {w : ℝ} (hw : 0 < w) {q : E3}
    (h : 16 * w < |q 0 - q₀ 0| ∨ 16 * w < |q 1 - q₀ 1|) : squareCut q₀ w q = 0 := by
  have h' : ∀ a : ℝ, 16 * w < |a| →
      Real.smoothTransition ((256 - (a / w) ^ 2) / 112) = 0 := fun a ha => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h2 : 16 < |a / w| := by
      rw [abs_div, abs_of_pos hw, lt_div_iff₀ hw]
      exact ha
    have h3 : (16 : ℝ) ^ 2 < (a / w) ^ 2 := by
      rw [← sq_abs (a / w)]
      exact pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    linarith
  rcases h with h | h
  · rw [squareCut, h' _ h, zero_mul]
  · rw [squareCut, h' _ h, mul_zero]

/-- The cut-off depends on the first two coordinates only. -/
theorem squareCut_congr (q₀ : E3) (w : ℝ) {q q' : E3} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) :
    squareCut q₀ w q = squareCut q₀ w q' := by
  rw [squareCut, squareCut, h0, h1]

/-- A parameter of `[0, 1]` times the cut-off is a parameter of `[0, 1]`. -/
theorem mul_squareCut_mem (q₀ : E3) (w : ℝ) (q : E3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u * squareCut q₀ w q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 (squareCut_nonneg q₀ w q),
    mul_le_one₀ hu.2 (squareCut_nonneg q₀ w q) (squareCut_le_one q₀ w q)⟩

/-- The vertical map of parameter `u` around the point `q₀`, at the scales `4 w` and `η`, cut off
outside the square of half-side `16 w`: over the point `q` it is the vertical map of parameter
`u` times the cut-off. -/
def plateauCutMap (q₀ : E3) (w η u : ℝ) (q : E3) : E3 :=
  plateauMap q₀ (4 * w) η (u * squareCut q₀ w q) q

/-- The inverse of the cut-off vertical map of parameter `u`, for `u` in `[0, 1]`. -/
def plateauCutInv (q₀ : E3) (w η u : ℝ) (q : E3) : E3 :=
  plateauInv q₀ (4 * w) η (u * squareCut q₀ w q) q

/-- The cut-off vertical map of parameter `0` is the identity. -/
theorem plateauCutMap_zero (q₀ : E3) (w η : ℝ) (q : E3) : plateauCutMap q₀ w η 0 q = q := by
  rw [plateauCutMap, zero_mul]
  exact KauffmanSphere.plateauMap_zero q₀ (4 * w) η q

/-- The cut-off vertical maps keep the first coordinate. -/
theorem plateauCutMap_apply_zero (q₀ : E3) (w η u : ℝ) (q : E3) :
    plateauCutMap q₀ w η u q 0 = q 0 :=
  rfl

/-- The cut-off vertical maps keep the second coordinate. -/
theorem plateauCutMap_apply_one (q₀ : E3) (w η u : ℝ) (q : E3) :
    plateauCutMap q₀ w η u q 1 = q 1 :=
  rfl

/-- The cut-off vertical maps keep the vertical projection. -/
theorem vertProj_plateauCutMap (q₀ : E3) (w η u : ℝ) (q : E3) :
    vertProj (plateauCutMap q₀ w η u q) = vertProj q :=
  rfl

/-- The inverse of a cut-off vertical map undoes it. -/
theorem plateauCutInv_plateauCutMap (q₀ : E3) (w η : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (q : E3) :
    plateauCutInv q₀ w η u (plateauCutMap q₀ w η u q) = q := by
  have h : squareCut q₀ w (plateauCutMap q₀ w η u q) = squareCut q₀ w q := rfl
  rw [plateauCutInv, h]
  exact KauffmanSphere.plateauInv_plateauMap q₀ (4 * w) η (mul_squareCut_mem q₀ w q hu) q

/-- The cut-off vertical maps depend smoothly on the parameter and the point. -/
theorem contDiff_plateauCutMap (q₀ : E3) (w η : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => plateauCutMap q₀ w η p.1 p.2 :=
  (KauffmanSphere.contDiff_plateauMap q₀ (4 * w) η).comp
    ((contDiff_fst.mul ((contDiff_squareCut q₀ w).comp contDiff_snd)).prodMk contDiff_snd)

/-- The inverse of a cut-off vertical map of parameter in `[0, 1]` is smooth. -/
theorem contDiff_plateauCutInv (q₀ : E3) (w η : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (plateauCutInv q₀ w η u) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_apply 0
  · exact contDiff_apply 1
  · have hκ : ContDiff ℝ ∞ fun q : E3 => u * squareCut q₀ w q :=
      contDiff_const.mul (contDiff_squareCut q₀ w)
    have h1 : ContDiff ℝ ∞ fun q : E3 => 1 - u * squareCut q₀ w q +
        u * squareCut q₀ w q * plateauSlope q₀ (4 * w) q :=
      (contDiff_const.sub hκ).add (hκ.mul (KauffmanSphere.contDiff_plateauSlope q₀ (4 * w)))
    have h2 : ContDiff ℝ ∞ fun q : E3 => q 2 - q₀ 2 -
        u * squareCut q₀ w q * η * plateauShift q₀ (4 * w) q :=
      ((contDiff_apply 2).sub contDiff_const).sub
        ((hκ.mul contDiff_const).mul (KauffmanSphere.contDiff_plateauShift q₀ (4 * w)))
    exact contDiff_const.add (h2.div h1 fun q =>
      (KauffmanSphere.plateauSlope_family_pos q₀ (4 * w) q (mul_squareCut_mem q₀ w q hu)).ne')

/-- A cut-off vertical map of parameter in `[0, 1]` keeps the order of the points of a vertical
line. -/
theorem plateauCutMap_lt_iff (q₀ : E3) (w η : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q q' : E3}
    (h0 : q 0 = q' 0) (h1 : q 1 = q' 1) :
    plateauCutMap q₀ w η u q 2 < plateauCutMap q₀ w η u q' 2 ↔ q 2 < q' 2 := by
  rw [plateauCutMap, plateauCutMap, ← squareCut_congr q₀ w h0 h1]
  exact KauffmanSphere.plateauMap_lt_iff q₀ (4 * w) η (mul_squareCut_mem q₀ w q hu) h0 h1

/-- Over the square of half-side `12 w` the cut-off vertical map of parameter `1` is the vertical
map of parameter `1`. -/
theorem plateauCutMap_one_of_mem (q₀ : E3) {w : ℝ} (hw : 0 < w) (η : ℝ) {q : E3}
    (h0 : |q 0 - q₀ 0| ≤ 12 * w) (h1 : |q 1 - q₀ 1| ≤ 12 * w) :
    plateauCutMap q₀ w η 1 q = plateauMap q₀ (4 * w) η 1 q := by
  rw [plateauCutMap, squareCut_eq_one q₀ hw h0 h1, mul_one]

/-- Outside the square of half-side `16 w` the cut-off vertical maps are the identity. -/
theorem plateauCutMap_of_lt (q₀ : E3) {w : ℝ} (hw : 0 < w) (η u : ℝ) {q : E3}
    (h : 16 * w < |q 0 - q₀ 0| ∨ 16 * w < |q 1 - q₀ 1|) : plateauCutMap q₀ w η u q = q := by
  rw [plateauCutMap, squareCut_eq_zero q₀ hw h, mul_zero]
  exact KauffmanSphere.plateauMap_zero q₀ (4 * w) η q

/-- The height function of the vertical maps has values in `[0, 1]`. -/
theorem plateauTop_mem_Icc (x y : ℝ) : plateauTop x y ∈ Icc (0 : ℝ) 1 := by
  have h1 := KauffmanSphere.plateauCut_nonneg y
  have h2 := KauffmanSphere.plateauCut_le_one y
  have h3 := hill_nonneg x
  have h4 := hill_le_one x
  constructor
  · exact h3.trans (KauffmanSphere.hill_le_plateauTop x y)
  · unfold KauffmanSphere.plateauTop
    nlinarith

/-- A cut-off vertical map of parameter in `[0, 1]` keeps the points of the two planes at the
heights `q₀ 2 + η` and `q₀ 2 - η` between these planes. -/
theorem abs_plateauCutMap_sub_le (q₀ : E3) (w : ℝ) {η u : ℝ} (hη : 0 < η) (hu : u ∈ Icc (0 : ℝ) 1)
    {q : E3} (h : q 2 = q₀ 2 + η ∨ q 2 = q₀ 2 - η) : |plateauCutMap q₀ w η u q 2 - q₀ 2| ≤ η := by
  obtain ⟨hv0, hv1⟩ := mul_squareCut_mem q₀ w q hu
  obtain ⟨hT0, hT1⟩ := plateauTop_mem_Icc ((q 0 - q₀ 0) / (4 * w)) ((q 1 - q₀ 1) / (4 * w))
  obtain ⟨hS0, hS1⟩ := plateauTop_mem_Icc ((q 1 - q₀ 1) / (4 * w)) ((q 0 - q₀ 0) / (4 * w))
  rw [plateauCutMap, KauffmanSphere.plateauMap_apply_two, plateauSlope, plateauShift]
  generalize u * squareCut q₀ w q = v at hv0 hv1
  generalize plateauTop ((q 0 - q₀ 0) / (4 * w)) ((q 1 - q₀ 1) / (4 * w)) = T at hT0 hT1
  generalize plateauTop ((q 1 - q₀ 1) / (4 * w)) ((q 0 - q₀ 0) / (4 * w)) = S at hS0 hS1
  rw [abs_le]
  rcases h with h | h
  · rw [h]
    have e : q₀ 2 + (1 - v + v * ((T + S) / 2)) * (q₀ 2 + η - q₀ 2) + v * η * ((T - S) / 2) -
        q₀ 2 = η * (1 - v + v * T) := by ring
    rw [e]
    have h5 : 0 ≤ 1 - v + v * T := by nlinarith
    have h6 : 1 - v + v * T ≤ 1 := by nlinarith
    constructor <;> nlinarith
  · rw [h]
    have e : q₀ 2 + (1 - v + v * ((T + S) / 2)) * (q₀ 2 - η - q₀ 2) + v * η * ((T - S) / 2) -
        q₀ 2 = -(η * (1 - v + v * S)) := by ring
    rw [e]
    have h5 : 0 ≤ 1 - v + v * S := by nlinarith
    have h6 : 1 - v + v * S ≤ 1 := by nlinarith
    constructor <;> nlinarith


/-! ### The vertical maps seen through the lift of a diffeomorphism of the plane -/

/-- The cut-off vertical map of parameter `u`, seen through the lift of the diffeomorphism `g`
of the plane. -/
def liftCutMap (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (q₀ : E3) (w η u : ℝ) (p : E3) : E3 :=
  liftPlane g.symm (plateauCutMap q₀ w η u (liftPlane g p))

/-- The inverse of the cut-off vertical map of parameter `u` in `[0, 1]`, seen through the lift
of the diffeomorphism `g` of the plane. -/
def liftCutInv (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (q₀ : E3) (w η u : ℝ) (p : E3) : E3 :=
  liftPlane g.symm (plateauCutInv q₀ w η u (liftPlane g p))

section lift

variable (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
  𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (q₀ : E3) (w η : ℝ)

/-- The lift of `g` carries the map seen through the lift to the cut-off vertical map. -/
theorem liftPlane_liftCutMap (u : ℝ) (p : E3) :
    liftPlane g (liftCutMap g q₀ w η u p) = plateauCutMap q₀ w η u (liftPlane g p) :=
  KauffmanSphere.liftPlane_liftPlane_symm g _

/-- The map of parameter `0` seen through the lift is the identity. -/
theorem liftCutMap_zero (p : E3) : liftCutMap g q₀ w η 0 p = p := by
  rw [liftCutMap, plateauCutMap_zero]
  exact KauffmanSphere.liftPlane_symm_liftPlane g p

/-- The maps seen through the lift keep the vertical projection. -/
theorem vertProj_liftCutMap (u : ℝ) (p : E3) :
    vertProj (liftCutMap g q₀ w η u p) = vertProj p := by
  rw [liftCutMap, vertProj_liftPlane, vertProj_plateauCutMap, vertProj_liftPlane]
  exact g.symm_apply_apply _

/-- The height of the image of a point under a map seen through the lift. -/
theorem liftCutMap_apply_two (u : ℝ) (p : E3) :
    liftCutMap g q₀ w η u p 2 = plateauCutMap q₀ w η u (liftPlane g p) 2 :=
  liftPlane_apply_two _ _

/-- The inverse seen through the lift undoes the map seen through the lift. -/
theorem liftCutInv_liftCutMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : E3) :
    liftCutInv g q₀ w η u (liftCutMap g q₀ w η u p) = p := by
  rw [liftCutInv, liftPlane_liftCutMap, plateauCutInv_plateauCutMap q₀ w η hu]
  exact KauffmanSphere.liftPlane_symm_liftPlane g p

/-- The maps seen through the lift depend smoothly on the parameter and the point. -/
theorem contDiff_liftCutMap :
    ContDiff ℝ ∞ fun p : ℝ × E3 => liftCutMap g q₀ w η p.1 p.2 :=
  (KauffmanSphere.contDiff_liftPlane g.symm.contDiff).comp ((contDiff_plateauCutMap q₀ w η).comp
    (contDiff_fst.prodMk ((KauffmanSphere.contDiff_liftPlane g.contDiff).comp contDiff_snd)))

/-- Each map seen through the lift is smooth. -/
theorem contDiff_liftCutMap_right (u : ℝ) : ContDiff ℝ ∞ (liftCutMap g q₀ w η u) := by
  have hu : ContDiff ℝ ∞ fun p : E3 => ((u, p) : ℝ × E3) := contDiff_const.prodMk contDiff_id
  have h := (contDiff_liftCutMap g q₀ w η).comp hu
  exact h

/-- The inverse of a map of parameter in `[0, 1]` seen through the lift is smooth. -/
theorem contDiff_liftCutInv {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (liftCutInv g q₀ w η u) :=
  (KauffmanSphere.contDiff_liftPlane g.symm.contDiff).comp ((contDiff_plateauCutInv q₀ w η hu).comp
    (KauffmanSphere.contDiff_liftPlane g.contDiff))

/-- A map of parameter in `[0, 1]` seen through the lift carries a family of bands to a family
of bands. -/
theorem isBandFamily_liftCutMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℕ}
    {b : Fin k → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    IsBandFamily 𝓘(ℝ, E3) fun i p => liftCutMap g q₀ w η u (b i p) := by
  have hΦ := contDiff_liftCutMap_right g q₀ w η u
  have hΨ := contDiff_liftCutInv g q₀ w η hu
  have hΨΦ := liftCutInv_liftCutMap g q₀ w η hu
  exact hb.comp_of_injOn (f := liftCutMap g q₀ w η u) hΦ.contMDiff
    (Function.LeftInverse.injective hΨΦ).injOn
    (fun x _ => injective_mfderiv_of_leftInverse (hΦ.contMDiff.mdifferentiableAt (by simp))
      (hΨ.contMDiff.mdifferentiableAt (by simp)) hΨΦ)
    (fun x _ => BoundarylessManifold.isInteriorPoint)

/-- A map of parameter in `[0, 1]` seen through the lift keeps the vertical projection of the
cores of a family of bands, with its overcrossings. -/
theorem isProjectionOf_liftCutMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℕ}
    {b : Fin k → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink b hb))
    (hb' : IsBandFamily 𝓘(ℝ, E3) fun i p => liftCutMap g q₀ w η u (b i p)) :
    D.IsProjectionOf (coreLink (fun i p => liftCutMap g q₀ w η u (b i p)) hb') := by
  have hcore : ∀ i t, coreLink (fun i p => liftCutMap g q₀ w η u (b i p)) hb' i t =
      liftCutMap g q₀ w η u (coreLink b hb i t) := fun i t => rfl
  refine ⟨fun i t => ?_, fun i j s t hst hns => ?_⟩
  · rw [hcore, vertProj_liftCutMap]
    exact hD.1 i t
  · rw [hD.2 i j s t hst hns, hcore, hcore, liftCutMap_apply_two, liftCutMap_apply_two]
    have h := hst
    rw [hD.1, hD.1] at h
    have h' : g (vertProj (coreLink b hb j t)) = g (vertProj (coreLink b hb i s)) :=
      congrArg g h.symm
    have h0 : liftPlane g (coreLink b hb j t) 0 = liftPlane g (coreLink b hb i s) 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
    have h1 : liftPlane g (coreLink b hb j t) 1 = liftPlane g (coreLink b hb i s) 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
    rw [plateauCutMap_lt_iff q₀ w η hu h0 h1, liftPlane_apply_two, liftPlane_apply_two]

end lift

/-! ### The plateau under the vertical maps -/

/-- The affine chart in coordinates. -/
private theorem boxChart_eq (q₀ : E3) (ε η : ℝ) (p : E3) :
    boxChart q₀ ε η p = !₂[q₀ 0 + ε * p 0, q₀ 1 + ε * p 1, q₀ 2 + η * p 2] := by
  ext k
  fin_cases k <;> simp [boxChart]

/-- The image under the affine chart of a point of the cube of half-side `R` lies in the box of
half-sides `ε R`, `ε R`, `η R` about the centre. -/
theorem abs_boxChart_sub_le (q₀ : E3) {ε η R : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) {p : E3}
    (hp : ∀ k, |p k| ≤ R) :
    |boxChart q₀ ε η p 0 - q₀ 0| ≤ ε * R ∧ |boxChart q₀ ε η p 1 - q₀ 1| ≤ ε * R ∧
      |boxChart q₀ ε η p 2 - q₀ 2| ≤ η * R := by
  have h : ∀ a c : ℝ, 0 ≤ c → ∀ k, |a + c * p k - a| ≤ c * R := fun a c hc k => by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hp k) hc
  rw [boxChart_eq]
  exact ⟨h _ _ hε 0, h _ _ hε 1, h _ _ hη 2⟩

/-- The vertical map of parameter `1` carries the upper flat strip to the upper band of the
standard crossing, in the chart `boxChart (x₀, z₀) (4 w) η`. -/
theorem plateauMap_one_flat_over (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ η : ℝ) {w : ℝ}
    (hw : 0 < w) (x : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η 1 !₂[x₀ 0 + 4 * w * x, x₀ 1 + w * s, z₀ + η] =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η (overStrip (x, s)) := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  rw [KauffmanSphere.plateauMap_one_of_over _ h4w η
    (by simp [abs_mul, abs_of_pos hw]; nlinarith) (by simp), boxChart_eq]
  ext k
  fin_cases k <;> simp [overStrip]
  · ring
  · left
    congr 1
    field_simp

/-- The vertical map of parameter `1` carries the lower flat strip to the lower band of the
standard crossing, in the chart `boxChart (x₀, z₀) (4 w) η`. -/
theorem plateauMap_one_flat_under (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ η : ℝ) {w : ℝ}
    (hw : 0 < w) (y : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w) η 1 !₂[x₀ 0 + w * s, x₀ 1 + 4 * w * y, z₀ - η] =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w) η (underStrip (y, s)) := by
  have h4w : (0 : ℝ) < 4 * w := by linarith
  rw [KauffmanSphere.plateauMap_one_of_under _ h4w η
    (by simp [abs_mul, abs_of_pos hw]; nlinarith) (by simp), boxChart_eq]
  ext k
  fin_cases k <;> simp [underStrip]
  · ring
  · have h3 : 4 * w * y / (4 * w) = y := by
      field_simp
    rw [h3]
    ring

section plateau

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
  {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
  {i₁ i₂ : Fin k} {θ₁ θ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {v₁ v₂ σ' ρ' w' z₀ η₀ : ℝ}

/-- The points of a family of bands with a plateau which lie over the square of half-side
`16 w'` are on the two flat strips. -/
theorem IsPlateauCrossing.flat (hp : IsPlateauCrossing Ψ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀)
    (hΨ : IsBandFamily 𝓘(ℝ, E3) Ψ) (hσ' : |σ'| = 1) {i : Fin k} {s t : ℝ} (ht : |t| ≤ 1)
    (h0 : |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ≤ 16 * w')
    (h1 : |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| ≤ 16 * w') :
    ∃ t' : ℝ, |t'| ≤ 1 ∧
      ((liftPlane g (Ψ i (s, t)) 1 = x₀ 1 + w' * t' ∧ liftPlane g (Ψ i (s, t)) 2 = z₀ + η₀) ∨
        (liftPlane g (Ψ i (s, t)) 0 = x₀ 0 + w' * t' ∧
          liftPlane g (Ψ i (s, t)) 2 = z₀ - η₀)) := by
  obtain ⟨ϑ, m, hϑ, ⟨rfl, hs⟩ | ⟨rfl, hs⟩⟩ := hp.sep i s t ht h0 h1
  · refine ⟨t, ht, Or.inl ?_⟩
    rw [hs, hΨ.apply_add_int, hp.over ϑ t hϑ ht]
    exact ⟨rfl, rfl⟩
  · refine ⟨-σ' * t, by rw [abs_mul, abs_neg, hσ', one_mul]; exact ht, Or.inr ?_⟩
    rw [hs, hΨ.apply_add_int, hp.under ϑ t hϑ ht]
    refine ⟨?_, rfl⟩
    show x₀ 0 - σ' * w' * t = x₀ 0 + w' * (-σ' * t)
    ring

/-- The upper flat strip of a plateau, with the parameters of the upper band of the standard
crossing. -/
theorem IsPlateauCrossing.lift_over
    (hp : IsPlateauCrossing Ψ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀) (hv₁ : 0 < v₁) {x s : ℝ}
    (hx : |x| ≤ 3) (hs : |s| ≤ 1) :
    liftPlane g (Ψ i₁ (θ₁ / (2 * Real.pi) + 4 * w' / (2 * Real.pi * v₁) * x, 1 * s)) =
      !₂[x₀ 0 + 4 * w' * x, x₀ 1 + w' * s, z₀ + η₀] := by
  obtain ⟨hw, -, -⟩ := hp.pos
  have h4w : (0 : ℝ) < 4 * w' := by linarith
  have hϑ : |4 * w' * x / v₁| ≤ ρ' := by
    rw [abs_div, abs_of_pos hv₁, div_le_iff₀ hv₁, abs_mul, abs_of_pos h4w]
    nlinarith [hp.le.1]
  have e : θ₁ / (2 * Real.pi) + 4 * w' / (2 * Real.pi * v₁) * x =
      (θ₁ + 4 * w' * x / v₁) / (2 * Real.pi) := by
    field_simp
  have e2 : v₁ * (4 * w' * x / v₁) = 4 * w' * x := by
    field_simp
  rw [e, one_mul, hp.over _ _ hϑ hs, e2]

/-- The lower flat strip of a plateau, with the parameters of the lower band of the standard
crossing. -/
theorem IsPlateauCrossing.lift_under
    (hp : IsPlateauCrossing Ψ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀) (hv₂ : 0 < v₂)
    (hσ' : |σ'| = 1) {y s : ℝ} (hy : |y| ≤ 3) (hs : |s| ≤ 1) :
    liftPlane g (Ψ i₂ (θ₂ / (2 * Real.pi) + σ' * (4 * w' / (2 * Real.pi * v₂)) * y, -σ' * s)) =
      !₂[x₀ 0 + w' * s, x₀ 1 + 4 * w' * y, z₀ - η₀] := by
  obtain ⟨hw, -, -⟩ := hp.pos
  have h4w : (0 : ℝ) < 4 * w' := by linarith
  have hσ2 : σ' * σ' = 1 := by
    rw [← abs_mul_abs_self, hσ', mul_one]
  have hϑ : |σ' * (4 * w' * y / v₂)| ≤ ρ' := by
    rw [abs_mul, hσ', one_mul, abs_div, abs_of_pos hv₂, div_le_iff₀ hv₂, abs_mul,
      abs_of_pos h4w]
    nlinarith [hp.le.2]
  have ht : |-σ' * s| ≤ 1 := by
    rw [abs_mul, abs_neg, hσ', one_mul]
    exact hs
  have e : θ₂ / (2 * Real.pi) + σ' * (4 * w' / (2 * Real.pi * v₂)) * y =
      (θ₂ + σ' * (4 * w' * y / v₂)) / (2 * Real.pi) := by
    field_simp
  have e1 : x₀ 0 - σ' * w' * (-σ' * s) = x₀ 0 + w' * s := by
    have h3 : x₀ 0 - σ' * w' * (-σ' * s) = x₀ 0 + σ' * σ' * (w' * s) := by ring
    rw [h3, hσ2, one_mul]
  have e2 : σ' * v₂ * (σ' * (4 * w' * y / v₂)) = 4 * w' * y := by
    have h3 : σ' * v₂ * (σ' * (4 * w' * y / v₂)) = σ' * σ' * (4 * w' * y) := by
      field_simp
    rw [h3, hσ2, one_mul]
  rw [e, hp.under _ _ hϑ ht, e1, e2]

/-- The bands of a gated family with a plateau, moved by a vertical map of parameter in `[0, 1]`
seen through the lift, are gated with the same window data. -/
theorem IsPlateauCrossing.isGated_liftCutMap {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}
    {σ : Fin n → ℝ × ℝ → E3} (hσ : IsOuterStrips θ w σ) {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (hσ' : |σ'| = 1)
    (hp : IsPlateauCrossing Ψ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGated σ (fun i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ u (Ψ i p)) iW tW cW eW := by
  obtain ⟨hw, hη, -⟩ := hp.pos
  have hcol : ∀ i s t, |t| ≤ 1 → |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ≤ 16 * w' →
      |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| ≤ 16 * w' →
      liftPlane g (Ψ i (s, t)) 2 = z₀ + η₀ ∨ liftPlane g (Ψ i (s, t)) 2 = z₀ - η₀ := by
    intro i s t ht h0 h1
    obtain ⟨t', -, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := hp.flat hg.band hσ' ht h0 h1
    · exact Or.inl h2
    · exact Or.inr h2
  refine hg.of_eq_off hσ (isBandFamily_liftCutMap g _ w' η₀ hu hg.band)
    (B := liftPlane g.symm '' {p : E3 | |p 0 - x₀ 0| ≤ 16 * w' ∧ |p 1 - x₀ 1| ≤ 16 * w' ∧
      |p 2 - z₀| ≤ 3 * η₀}) ?_ ?_ ?_ ?_
  · rintro _ ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    exact hp.room p h0 h1 h2
  · intro i s t ht hB
    have hout : 16 * w' < |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ∨
        16 * w' < |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      refine hB ⟨liftPlane g (Ψ i (s, t)), ⟨hcon.1, hcon.2, ?_⟩,
        KauffmanSphere.liftPlane_symm_liftPlane g _⟩
      rcases hcol i s t ht hcon.1 hcon.2 with h2 | h2
      · rw [h2, add_sub_cancel_left, abs_of_pos hη]
        linarith
      · rw [h2, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
        linarith
    show liftPlane g.symm (plateauCutMap _ w' η₀ u (liftPlane g (Ψ i (s, t)))) = Ψ i (s, t)
    rw [plateauCutMap_of_lt _ hw η₀ u hout]
    exact KauffmanSphere.liftPlane_symm_liftPlane g _
  · rintro x ⟨i, s, t, ht, rfl⟩
    by_cases hin : |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ≤ 16 * w' ∧
        |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| ≤ 16 * w'
    · refine Or.inr ⟨plateauCutMap !₂[x₀ 0, x₀ 1, z₀] w' η₀ u (liftPlane g (Ψ i (s, t))),
        ⟨hin.1, hin.2, ?_⟩, rfl⟩
      have h3 := abs_plateauCutMap_sub_le !₂[x₀ 0, x₀ 1, z₀] w' hη hu
        (q := liftPlane g (Ψ i (s, t))) (hcol i s t ht hin.1 hin.2)
      have h4 : |plateauCutMap !₂[x₀ 0, x₀ 1, z₀] w' η₀ u (liftPlane g (Ψ i (s, t))) 2 - z₀| ≤
          η₀ := h3
      linarith
    · refine Or.inl ⟨i, s, t, ht, ?_⟩
      have hout : 16 * w' < |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ∨
          16 * w' < |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hin hcon
      show Ψ i (s, t) = liftPlane g.symm (plateauCutMap _ w' η₀ u (liftPlane g (Ψ i (s, t))))
      rw [plateauCutMap_of_lt _ hw η₀ u hout]
      exact (KauffmanSphere.liftPlane_symm_liftPlane g _).symm
  · intro i s
    exact vertProj_liftCutMap g _ w' η₀ u _

/-- Inside a cube of the chart of half-side at most `3`, the bands of a family with a plateau,
moved by the vertical map of parameter `1` seen through the lift, are the standard crossing,
seen through the lift. -/
theorem IsPlateauCrossing.bandSet_inter_image
    (hp : IsPlateauCrossing Ψ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀)
    (hΨ : IsBandFamily 𝓘(ℝ, E3) Ψ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ' : |σ'| = 1) {R : ℝ}
    (hR : R ≤ 3) :
    bandSet (fun i p => liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ i p))) ∩
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ '' {p : E3 | ∀ k, |p k| ≤ R} =
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ ''
        (crossingTangle ∩ {p : E3 | ∀ k, |p k| ≤ R}) := by
  obtain ⟨hw, hη, -⟩ := hp.pos
  have h4w : (0 : ℝ) < 4 * w' := by linarith
  have hσn : |-σ'| = 1 := by rw [abs_neg, hσ']
  have hover : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 (liftPlane g (Ψ i₁
        (θ₁ / (2 * Real.pi) + 4 * w' / (2 * Real.pi * v₁) * t, 1 * s))) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (overStrip (t, s)) := fun t ht s hs => by
    rw [hp.lift_over hv₁ (abs_le.2 ht) (abs_le.2 hs)]
    exact plateauMap_one_flat_over x₀ z₀ η₀ hw t (abs_le.2 hs)
  have hunder : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 (liftPlane g (Ψ i₂
        (θ₂ / (2 * Real.pi) + σ' * (4 * w' / (2 * Real.pi * v₂)) * t, -σ' * s))) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (underStrip (t, s)) := fun t ht s hs => by
    rw [hp.lift_under hv₂ hσ' (abs_le.2 ht) (abs_le.2 hs)]
    exact plateauMap_one_flat_under x₀ z₀ η₀ hw t (abs_le.2 hs)
  have hflat : ∀ i s t, |t| ≤ 1 → |liftPlane g (Ψ i (s, t)) 0 - x₀ 0| ≤ w' * 12 →
      |liftPlane g (Ψ i (s, t)) 1 - x₀ 1| ≤ w' * 12 →
      ∃ t' : ℝ, |t'| ≤ 1 ∧
        ((liftPlane g (Ψ i (s, t)) 1 = x₀ 1 + w' * t' ∧
            liftPlane g (Ψ i (s, t)) 2 = z₀ + η₀) ∨
          (liftPlane g (Ψ i (s, t)) 0 = x₀ 0 + w' * t' ∧
            liftPlane g (Ψ i (s, t)) 2 = z₀ - η₀)) := fun i s t ht h0 h1 =>
    hp.flat hΨ hσ' ht (h0.trans (by linarith)) (h1.trans (by linarith))
  rw [← KauffmanSphere.bandSet_plateauMap_inter_image
    (b := fun i p => liftPlane g (Ψ i p)) hη hw abs_one hσn hover hunder hflat hR]
  have hbox : ∀ q : E3, (∃ p : E3, (∀ k, |p k| ≤ R) ∧
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p 0 = q 0 ∧
      boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p 1 = q 1) →
      plateauCutMap !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 q =
        plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 q := by
    rintro q ⟨p, hpR, e0, e1⟩
    obtain ⟨b0, b1, -⟩ := abs_boxChart_sub_le !₂[x₀ 0, x₀ 1, z₀] h4w.le hη.le hpR
    have hR' : 4 * w' * R ≤ 12 * w' := by nlinarith
    rw [e0] at b0
    rw [e1] at b1
    exact plateauCutMap_one_of_mem _ hw η₀ (b0.trans hR') (b1.trans hR')
  ext x
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, p, hpR, hxp⟩
    have hxp' : boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p =
        liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ i (s, t))) := hxp
    have e : liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ i (s, t))) =
        plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 (liftPlane g (Ψ i (s, t))) := by
      rw [liftPlane_liftCutMap]
      refine hbox _ ⟨p, hpR, ?_, ?_⟩
      · rw [hxp', liftPlane_liftCutMap]
        rfl
      · rw [hxp', liftPlane_liftCutMap]
        rfl
    exact ⟨⟨i, s, t, ht, e.symm⟩, p, hpR, hxp⟩
  · rintro ⟨⟨i, s, t, ht, rfl⟩, p, hpR, hxp⟩
    have hxp' : boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p =
        plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 (liftPlane g (Ψ i (s, t))) := hxp
    have e : liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ i (s, t))) =
        plateauMap !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ 1 (liftPlane g (Ψ i (s, t))) := by
      rw [liftPlane_liftCutMap]
      refine hbox _ ⟨p, hpR, ?_, ?_⟩
      · rw [hxp']
        rfl
      · rw [hxp']
        rfl
    exact ⟨⟨i, s, t, ht, e⟩, p, hpR, hxp⟩

end plateau

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- **From a plateau to the standard crossing.**  Let `Ψ₁` be a gated family whose
cores project onto the plane diagram `D`, with a plateau at a crossing, seen through the lift of
the diffeomorphism `g` of the plane.  Then there is a gated family `Ψp` with the same window
data, the same isotopy class of the cut and the same projection of the cores, such that the
family `liftPlane g ∘ Ψp` is in standard position at the crossing for the chart
`boxChart (x₀, z₀) (4 w') η₀` and the diagram `D.mapDiffeo g`; both bands of the crossing have
their upper side up; inside the image of the standard ball the family is the standard crossing;
and the image of the standard ball is carried back by the lift into the arena, over the disc of
radius `5/8`.

The proof is that of `Skein.KauffmanSphere.exists_isStandardCrossing_of_plateau`, with the
vertical maps cut off and seen through the lift (`Skein.RelKauffmanCylinder.liftCutMap`).  For
every parameter in `[0, 1]` the moved bands are gated, by
`Skein.RelKauffmanCylinder.IsGated.of_eq_off` with the image of the column over the square of
half-side `16 w'` between the heights `z₀ - 3 η₀` and `z₀ + 3 η₀`: only the two flat strips lie
over the square, and their images stay between the heights `z₀ - η₀` and `z₀ + η₀`.  So the
class of the cut is kept, by `Skein.RelKauffmanCylinder.cutClass_eq_of_isGated_family`.  The
windows of the two strips are `t₁ = θ₁ / 2π`, `c₁ = 4 w' / (2π v₁)`, `e₁ = 1` and
`t₂ = θ₂ / 2π`, `c₂ = σ' * 4 w' / (2π v₂)`, `e₂ = -σ'`. -/
theorem exists_isStandardCrossing_of_isPlateauCrossing (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ₁ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg₁ : IsGated σ Ψ₁ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ₁ hg₁.band))
    {g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)}
    {i₁ i₂ : Fin k} {θ₁ θ₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {v₁ v₂ σ' ρ' w' z₀ η₀ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hσ' : |σ'| = 1)
    (hp : IsPlateauCrossing Ψ₁ g i₁ i₂ θ₁ θ₂ x₀ v₁ v₂ σ' ρ' w' z₀ η₀) :
    ∃ (Ψp : Fin k → ℝ × ℝ → E3) (hgp : IsGated σ Ψp iW tW cW eW)
      (hb : IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g (Ψp i p)),
      hg₁.cutClass hσ = hgp.cutClass hσ ∧ D.IsProjectionOf (coreLink Ψp hgp.band) ∧
      IsStandardCrossing (fun i p => liftPlane g (Ψp i p)) hb (D.mapDiffeo g)
        !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ ∧
      (∃ t₁ c₁ e₁ : ℝ, 0 < c₁ * e₁ ∧ |e₁| = 1 ∧
        ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          liftPlane g (Ψp i₁ (t₁ + c₁ * x, e₁ * s)) =
            boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (overStrip (x, s))) ∧
      (∃ t₂ c₂ e₂ : ℝ, c₂ * e₂ < 0 ∧ |e₂| = 1 ∧
        ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          liftPlane g (Ψp i₂ (t₂ + c₂ * y, e₂ * s)) =
            boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (underStrip (y, s))) ∧
      bandSet (fun i p => liftPlane g (Ψp i p)) ∩
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ '' standardBall =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ '' (crossingTangle ∩ standardBall) ∧
      ∀ p ∈ standardBall,
        liftPlane g.symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) ∈ arena ∧
          liftPlane g.symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) 0 ^ 2 +
            liftPlane g.symm (boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ p) 1 ^ 2 < (5 / 8) ^ 2 := by
  obtain ⟨hw, hη, -⟩ := hp.pos
  have h4w : (0 : ℝ) < 4 * w' := by linarith
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσn : |-σ'| = 1 := by rw [abs_neg, hσ']
  have hσ2 : σ' * σ' = 1 := by
    rw [← abs_mul_abs_self, hσ', mul_one]
  have hσ0 : σ' ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσ'
    exact zero_ne_one hσ'
  have hc₁ : 0 < 4 * w' / (2 * Real.pi * v₁) := div_pos h4w (mul_pos Real.two_pi_pos hv₁)
  have hc₂ : 0 < 4 * w' / (2 * Real.pi * v₂) := div_pos h4w (mul_pos Real.two_pi_pos hv₂)
  -- the family of gated bands
  have hgate : ∀ u ∈ Icc (0 : ℝ) 1,
      IsGated σ (fun i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ u (Ψ₁ i p)) iW tW cW eW :=
    fun u hu => hp.isGated_liftCutMap hσ hg₁ hσ' hu
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ q.1 (Ψ₁ i q.2) := fun i => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, Ψ₁ i q.2) : ℝ × E3) :=
      contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (hg₁.band.1 i)).comp contDiff_snd)
    have h2 := (contDiff_liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀).comp h1
    exact h2
  have hcut := cutClass_eq_of_isGated_family hσ
    (Φ := fun u i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ u (Ψ₁ i p)) hΦ hgate
  have h0 : (fun i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 0 (Ψ₁ i p)) = Ψ₁ :=
    funext fun i => funext fun p => liftCutMap_zero g _ w' η₀ _
  have hcut0 : hg₁.cutClass hσ = (hgate 0 ⟨le_rfl, zero_le_one⟩).cutClass hσ :=
    hg₁.cutClass_congr hσ _ (by rw [h0])
  have hproj : D.IsProjectionOf
      (coreLink (fun i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i p))
        (hgate 1 h01).band) :=
    isProjectionOf_liftCutMap g _ w' η₀ h01 hg₁.band hD _
  -- the two strips of the standard crossing
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i₁
        (θ₁ / (2 * Real.pi) + 4 * w' / (2 * Real.pi * v₁) * x, 1 * s))) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (overStrip (x, s)) := fun x hx s hs => by
    have hx' : |x| ≤ 3 := abs_le.2 hx
    have hs' : |s| ≤ 1 := abs_le.2 hs
    rw [liftPlane_liftCutMap, hp.lift_over hv₁ hx' hs', plateauCutMap_one_of_mem _ hw η₀
      (by simp [abs_mul, abs_of_pos hw]; nlinarith) (by simp [abs_mul, abs_of_pos hw]; nlinarith)]
    exact plateauMap_one_flat_over x₀ z₀ η₀ hw x hs'
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i₂
        (θ₂ / (2 * Real.pi) + σ' * (4 * w' / (2 * Real.pi * v₂)) * y, -σ' * s))) =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ (underStrip (y, s)) := fun y hy s hs => by
    have hy' : |y| ≤ 3 := abs_le.2 hy
    have hs' : |s| ≤ 1 := abs_le.2 hs
    rw [liftPlane_liftCutMap, hp.lift_under hv₂ hσ' hy' hs', plateauCutMap_one_of_mem _ hw η₀
      (by simp [abs_mul, abs_of_pos hw]; nlinarith) (by simp [abs_mul, abs_of_pos hw]; nlinarith)]
    exact plateauMap_one_flat_under x₀ z₀ η₀ hw y hs'
  have key : ∀ R : ℝ, R ≤ 3 →
      bandSet (fun i p => liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i p))) ∩
          boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ '' {p : E3 | ∀ k, |p k| ≤ R} =
        boxChart !₂[x₀ 0, x₀ 1, z₀] (4 * w') η₀ ''
          (crossingTangle ∩ {p : E3 | ∀ k, |p k| ≤ R}) :=
    fun R hR => hp.bandSet_inter_image hg₁.band hv₁ hv₂ hσ' hR
  refine ⟨fun i p => liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i p), hgate 1 h01,
    KauffmanSphere.isBandFamily_liftPlane (hgate 1 h01).band g, hcut0.trans hcut, hproj, ?_,
    ⟨θ₁ / (2 * Real.pi), 4 * w' / (2 * Real.pi * v₁), 1, by rw [mul_one]; exact hc₁, abs_one,
      hover⟩,
    ⟨θ₂ / (2 * Real.pi), σ' * (4 * w' / (2 * Real.pi * v₂)), -σ', ?_, hσn, hunder⟩,
    key 3 le_rfl, fun p hp3 => ?_⟩
  · exact
      { pos_fst := h4w
        pos_snd := hη
        cross_over := ⟨i₁, θ₁ / (2 * Real.pi), 4 * w' / (2 * Real.pi * v₁), 1, hc₁.ne', abs_one,
          hover⟩
        cross_under := ⟨i₂, θ₂ / (2 * Real.pi), σ' * (4 * w' / (2 * Real.pi * v₂)), -σ',
          mul_ne_zero hσ0 hc₂.ne', hσn, hunder⟩
        inter := key (5 / 2) (by norm_num)
        proj := KauffmanSphere.isProjectionOf_liftPlane (hgate 1 h01).band hproj g
        column := by
          intro i s h0 h1
          have e : liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i (s, 0))) =
              plateauCutMap !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (liftPlane g (Ψ₁ i (s, 0))) :=
            liftPlane_liftCutMap g _ w' η₀ 1 _
          have h0' : |liftPlane g (Ψ₁ i (s, 0)) 0 - x₀ 0| ≤ 5 / 2 * (4 * w') := by
            have h : |liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i (s, 0))) 0 -
                x₀ 0| ≤ 5 / 2 * (4 * w') := h0
            rw [e] at h
            exact h
          have h1' : |liftPlane g (Ψ₁ i (s, 0)) 1 - x₀ 1| ≤ 5 / 2 * (4 * w') := by
            have h : |liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i (s, 0))) 1 -
                x₀ 1| ≤ 5 / 2 * (4 * w') := h1
            rw [e] at h
            exact h
          obtain ⟨t', ht', hfl⟩ := hp.flat hg₁.band hσ' (t := 0) (by simp)
            (h0'.trans (by linarith)) (h1'.trans (by linarith))
          show liftPlane g (liftCutMap g !₂[x₀ 0, x₀ 1, z₀] w' η₀ 1 (Ψ₁ i (s, 0))) ∈ _
          rw [e, plateauCutMap_one_of_mem _ hw η₀ (h0'.trans (by linarith))
            (h1'.trans (by linarith))]
          exact KauffmanSphere.plateauMap_mem_image_box hw ht' (by norm_num) hfl h0' h1' }
  · have h3 : σ' * (4 * w' / (2 * Real.pi * v₂)) * -σ' =
        -(σ' * σ') * (4 * w' / (2 * Real.pi * v₂)) := by ring
    rw [h3, hσ2]
    linarith
  · obtain ⟨b0, b1, b2⟩ := abs_boxChart_sub_le !₂[x₀ 0, x₀ 1, z₀] h4w.le hη.le hp3
    exact hp.room _ (b0.trans (by linarith)) (b1.trans (by linarith)) (b2.trans (by linarith))

end RelKauffmanCylinder

end Skein
