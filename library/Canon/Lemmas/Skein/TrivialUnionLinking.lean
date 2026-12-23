/-
Adding a trivial framed knot does not change the total linking of a framed link in `ℝ³`.
-/
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.Stack

/-!
# The total linking integral and trivial components

A trivial framed knot is the image of the standard flat annulus under a coordinate ball.  If the
ball misses a framed link of Euclidean 3-space, adding the trivial knot to the link changes
neither the total linking integral of a family of bands, up to multiples of `16π`, nor the total
self-linking number modulo `4`: the two edges of the flat annulus are unlinked from each other
and from every curve outside the ball.

## Main results

* `Skein.exists_int_totalLinkingIntegral_trivialUnion`: the statement for families of bands.
* `Skein.FramedLink.selfLinking_trivialUnion`: the statement for framed links.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- A point of the coordinate cube stays in the cube when it is multiplied by a number between
`0` and `1`. -/
theorem smul_mem_cube {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ρ • p ∈ cube := by
  obtain ⟨h1, h2, h3⟩ := hp
  have key : ∀ x : ℝ, |x| ≤ 3 → |ρ * x| ≤ 3 := by
    intro x hx
    rw [abs_mul, abs_of_nonneg hρ.1]
    nlinarith [abs_nonneg x, hρ.1, hρ.2]
  exact ⟨key _ h1, key _ h2, key _ h3⟩

/-- The curves `s ↦ tiltedBand 0 (s, t)` of the standard flat annulus lie in the coordinate
cube. -/
theorem edgeCurve_tiltedBand_mem_cube {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) :
    edgeCurve (fun _ : Fin 1 => tiltedBand 0) 0 t s ∈ cube :=
  coords3_mem_cube.2 (tiltedBand_mem_standardBall 0 ht)

/-- The curves `s ↦ tiltedBand 0 (s, t)` of the standard flat annulus lie in the plane
`z = 0`. -/
theorem edgeCurve_tiltedBand_zero_thd (t s : ℝ) :
    (edgeCurve (fun _ : Fin 1 => tiltedBand 0) 0 t s).2.2 = 0 := by
  simp [edgeCurve, coords3_apply, tiltedBand]

/-- The curves of the image of the standard flat annulus under a map, in coordinates. -/
theorem edgeCurve_comp_tiltedBand (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    edgeCurve (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) 0 t =
      fun s => cubeMap φ (edgeCurve (fun _ : Fin 1 => tiltedBand 0) 0 t s) := by
  funext s
  rw [edgeCurve, edgeCurve, cubeMap_coords3]

/-- A closed curve outside the image of the standard ball under a map `φ` is not linked with the
image under `φ` of a curve `s ↦ tiltedBand 0 (s, t)` of the standard flat annulus. -/
theorem gaussLinking_comp_tiltedBand_eq_zero
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c) (hpc : Function.Periodic c 1)
    (hne : ∀ s, ∀ x ∈ standardBall, c s ≠ coords3 (φ x)) {t : ℝ} (ht : |t| ≤ 1) :
    gaussLinking 1 c (edgeCurve (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) 0 t) = 0 ∧
      gaussLinking 1 (edgeCurve (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) 0 t) c = 0 := by
  rw [edgeCurve_comp_tiltedBand]
  refine gaussLinking_eq_zero_of_contraction (contDiff_cubeMap (hφ.of_le ENat.LEInfty.out)) hc
    ((isBandFamily_tiltedBand 0).contDiff_edgeCurve_apply 0 t ENat.LEInfty.out) hpc
    (fun s => (isBandFamily_tiltedBand 0).edgeCurve_add_one 0 t s) fun ρ hρ s s' => ?_
  exact hne s _ (ofCoords3_mem_standardBall.2
    (smul_mem_cube (edgeCurve_tiltedBand_mem_cube ht s') hρ))

/-- The images of the two edges of the standard flat annulus under a map that is injective on
the standard ball are not linked. -/
theorem gaussLinking_comp_tiltedBand_edges
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) :
    gaussLinking 1 (edgeCurve (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) 0 1)
      (edgeCurve (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) 0 (-1)) = 0 := by
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  rw [edgeCurve_comp_tiltedBand, edgeCurve_comp_tiltedBand]
  refine gaussLinking_comp_eq_zero_of_above (contDiff_cubeMap (hφ.of_le ENat.LEInfty.out))
    (injOn_cubeMap hinj)
    ((isBandFamily_tiltedBand 0).contDiff_edgeCurve_apply 0 1 ENat.LEInfty.out)
    ((isBandFamily_tiltedBand 0).contDiff_edgeCurve_apply 0 (-1) ENat.LEInfty.out)
    (fun s => (isBandFamily_tiltedBand 0).edgeCurve_add_one 0 1 s)
    (fun s => (isBandFamily_tiltedBand 0).edgeCurve_add_one 0 (-1) s)
    (edgeCurve_tiltedBand_mem_cube h1) (edgeCurve_tiltedBand_mem_cube h2) fun s s' e1 e2 => ?_
  refine absurd (Prod.ext e1 (Prod.ext e2 ?_))
    ((isBandFamily_tiltedBand 0).edgeCurve_ne h1 h2 (Or.inr (by norm_num)) s s')
  rw [edgeCurve_tiltedBand_zero_thd, edgeCurve_tiltedBand_zero_thd]

/-- The curves of the first bands of a family with one more band. -/
theorem edgeCurve_append_castSucc {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ) :
    edgeCurve (Fin.append b a) i.castSucc t = edgeCurve b i t := by
  funext s
  rw [edgeCurve, edgeCurve, Fin.append_right_eq_snoc, Fin.snoc_castSucc]

/-- The curves of the last band of a family with one more band. -/
theorem edgeCurve_append_last {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    edgeCurve (Fin.append b a) (Fin.last n) t = edgeCurve a 0 t := by
  funext s
  rw [edgeCurve, edgeCurve, Fin.append_right_eq_snoc, Fin.snoc_last]

/-- **Adding a trivial framed knot.**  Let `b` be a family of bands in Euclidean 3-space and `φ`
a smooth map with injective differentials which is injective on the standard ball, whose image
of the standard ball misses the bands.  If a family of bands `b'` sweeps out the union of the
bands of `b` and the image of the standard flat annulus, then `b'` has one band more than `b`,
and the total linking integrals of `b'` and `b` differ by an integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_trivialUnion {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ x, Function.Injective (fderiv ℝ φ x)) (hinj : InjOn φ standardBall)
    (hdisj : Disjoint (φ '' standardBall) (bandSet b))
    (h : bandSet b' = bandSet b ∪ φ '' standardAnnulus) :
    n' = n + 1 ∧
      ∃ z : ℤ, totalLinkingIntegral b' = totalLinkingIntegral b + 16 * Real.pi * z := by
  set a : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ p => φ (tiltedBand 0 p) with ha
  have hsub : bandSet (fun _ : Fin 1 => tiltedBand 0) ⊆ standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact tiltedBand_mem_standardBall 0 ht
  have hasub : bandSet a = φ '' standardAnnulus := by
    rw [ha, bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hab : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a :=
    (isBandFamily_tiltedBand 0).comp_of_injOn hφ.contMDiff (hinj.mono hsub)
      (fun x _ => by rw [mfderiv_eq_fderiv]; exact hd x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hann : standardAnnulus ⊆ standardBall := by
    rw [← bandSet_tiltedBand_zero]
    exact hsub
  have hc : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Fin.append b a) :=
    hb.append hab (by
      rw [hasub]
      exact (hdisj.mono_left (image_mono hann)).symm)
  have hset : bandSet b' = bandSet (Fin.append b a) := by
    rw [h, bandSet_append, hasub]
  refine ⟨hc.card_eq_of_bandSet_eq hb' hset, ?_⟩
  have hout : ∀ (i : Fin n) (t : ℝ), |t| ≤ 1 → ∀ s, ∀ x ∈ standardBall,
      edgeCurve b i t s ≠ coords3 (φ x) := by
    intro i t ht s x hx heq
    exact disjoint_left.1 hdisj (mem_image_of_mem φ hx)
      (coords3_injective heq ▸ mem_bandSet b i ht)
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have key : totalLinkingIntegral (Fin.append b a) = totalLinkingIntegral b := by
    unfold totalLinkingIntegral
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc, edgeCurve_append_castSucc, edgeCurve_append_last]
    rw [gaussLinking_comp_tiltedBand_edges hφ hinj, add_zero,
      Finset.sum_eq_zero (fun j _ => (gaussLinking_comp_tiltedBand_eq_zero hφ
        (hb.contDiff_edgeCurve_apply j (-1) ENat.LEInfty.out)
        (fun s => hb.edgeCurve_add_one j (-1) s) (hout j (-1) h2) h1).2), add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(gaussLinking_comp_tiltedBand_eq_zero hφ
      (hb.contDiff_edgeCurve_apply i 1 ENat.LEInfty.out)
      (fun s => hb.edgeCurve_add_one i 1 s) (hout i 1 h1) h2).1, add_zero]
  rw [← key]
  exact hc.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset

/-- Adding a trivial framed knot to a framed link of Euclidean 3-space does not change its total
self-linking number modulo `4`. -/
theorem FramedLink.selfLinking_trivialUnion
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ x, Function.Injective (fderiv ℝ φ x)) (hinj : InjOn φ standardBall)
    (hdisj : Disjoint (φ '' standardBall) (L : Set (EuclideanSpace ℝ (Fin 3))))
    (h : (L' : Set (EuclideanSpace ℝ (Fin 3))) = (L : Set _) ∪ φ '' standardAnnulus) :
    L'.selfLinking = L.selfLinking := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
  have hL0 : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := hL
  have hL0' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b' := hL'
  obtain ⟨-, w, hw⟩ := exists_int_totalLinkingIntegral_trivialUnion hb hb' hφ hd hinj
    (hL0 ▸ hdisj) (by rw [← hL0', h, hL0])
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  have hz' : totalLinkingIntegral b' = 4 * Real.pi * ((z + 4 * w : ℤ) : ℝ) := by
    rw [hw, hz]
    push_cast
    ring
  rw [L.selfLinking_eq hb hL0 hz, L'.selfLinking_eq hb' hL0' hz']
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

end Skein
