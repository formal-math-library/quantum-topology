import Canon.Lemmas.Port.Analysis.SmallDisplacement
import Canon.Lemmas.Port.Manifold.Surgery.ExchangeCircles
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The slam-dunk

Inside a tube let a framed knot run along the core with the framing of the tube, and a second one
be a meridian circle of it, framed by the meridian disc. Surgery on the pair gives the manifold
back, by a gluing map which is the identity outside the tube.

The gluing is explicit: the exchange of circles carries the punctured tube to the solid torus
that replaces it, there the meridian circle runs parallel to the core, and a compactly supported
shift of the disc moves it onto the core, where surgery undoes the exchange.

## Main results

* `Port.SlamDunk.exists_isFramedSurgeryGluing`
-/

noncomputable section

open Topology Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Port.SlamDunk

open BorromeanTubes (squeeze)
open UnknotTube (V)

/-- The knot along the core, squeezed into the disc of radius `1/4`. -/
def coreTube (p : Circle × ℂ) : Circle × ℂ := (p.1, squeeze (1 / 4) p.2)

/-- The meridian circle of radius one, framed by its disc. -/
def meridianTube (p : Circle × ℂ) : Circle × ℂ :=
  exchangeCircles (p.1, 1 + squeeze (1 / 4) (conj p.2))

/-- The two tubes: the core and its meridian circle. -/
def pairTube : Bool → Circle × ℂ → Circle × ℂ
  | false => coreTube
  | true => meridianTube

/-- The solid tori glued in by the surgery on the pair. -/
def newTube : Bool → Circle × ℂ → Circle × ℂ
  | false => fun q => exchangeCircles (q.1, squeeze (1 / 4) q.2 - 1)
  | true => fun q => (q.1⁻¹, squeeze (1 / 4) q.2)

/-- The gluing map of the pair for a shift `g` of the disc. -/
def shiftMap (g : ℂ → ℂ) (p : Circle × ℂ) : Circle × ℂ :=
  exchangeCircles ((exchangeCircles p).1, g (exchangeCircles p).2)

/-- The local diffeomorphism `(z, w) ↦ (f z, h w)`. -/
theorem isLocalDiffeomorphAt_prod {f : Circle → Circle} {h : ℂ → ℂ} {p : Circle × ℂ}
    (hf : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ f p.1)
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h p.2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : Circle × ℂ => (f q.1, h q.2)) p :=
  hf.prodMap' hh

/-- The identity of the circle, as a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_circle_id (z : Circle) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (fun x : Circle => x) z :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z

/-- Translations of the plane. -/
def translation (c : ℂ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := Equiv.addLeft c
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {Φ : Circle × ℂ → M}

/-- A tube composed with an injective local diffeomorphism of the solid torus which in coordinates
has positive Jacobian at one point is an oriented tube about its core. -/
theorem isOrientedTube_comp (hΦ : IsOrientedTube o K Φ) {G : Circle × ℂ → Circle × ℂ}
    (hG : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ G)
    (hinj : Injective G) {L : V → V} {L' : V →L[ℝ] V}
    (hL : ∀ v, G (solidTorusCoord v) = solidTorusCoord (L v)) (hd : HasFDerivAt L L' 0)
    (hdet : 0 < LinearMap.det L'.toLinearMap) :
    IsOrientedTube o (coreCircle (Φ ∘ G)) (Φ ∘ G) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Φ ∘ G) := fun p =>
    (hG p).comp _ _ (hΦ.isLocalDiffeomorph _)
  refine ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph
    (hΦ.isOpenEmbedding.injective.comp hinj), hl, rfl,
    fun v => ⟨finrank_euclideanSpace_fin, ?_⟩⟩
  have hsplit : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ UnknotTube.splitEquiv :=
    (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).contDiff.contMDiff
  have e : ∀ f : Circle × ℂ → M,
      f ∘ solidTorusCoord = (f ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := fun _ => rfl
  have hsmooth : ∀ f : Circle × ℂ → M, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ solidTorusCoord) := fun f hf =>
    e f ▸ (hf.comp SolidTorus.contMDiff_cover).comp hsplit
  have hbij : ∀ w, Bijective (differential (𝓡 3) (𝓡 3) ((Φ ∘ G) ∘ solidTorusCoord) w) := by
    intro w
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
        (UnknotTube.splitEquiv w) := SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    have h2 := (hl (SolidTorus.cover (UnknotTube.splitEquiv w))).mdifferentiableAt (by simp)
    rw [e, differential_comp (h2.comp _ h1) (hsplit.mdifferentiableAt (by simp)),
      differential_comp h2 h1, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    refine ((bijective_differential (hl _) (by simp)).comp
      (SolidTorus.bijective_differential_cover _)).comp ?_
    have : differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv w =
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ) :=
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [this]
    exact UnknotTube.splitEquiv.bijective
  have h0 : PreservesOrientationAt (standardOrientation 3) o ((Φ ∘ G) ∘ solidTorusCoord) 0 := by
    rw [show (Φ ∘ G) ∘ solidTorusCoord = (Φ ∘ solidTorusCoord) ∘ L from
      funext fun w => congrArg Φ (hL w)]
    refine (hΦ.preservesOrientationAt_coord (L 0)).comp ?_
      (((hsmooth Φ hΦ.isLocalDiffeomorph.contMDiff) (L 0)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) L 0 = L' from hd.hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet
  obtain ⟨_, h⟩ := PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (hsmooth _ hl.contMDiff y).of_le (by simp)) (fun y _ => hbij y) (mem_univ (0 : V))
    h0 (mem_univ v)
  exact (h _).1 (UnknotTube.isPositiveFrame_standard_single v)

/-- The exchange in coordinates near the disc point `1`, after a reflection of the disc. -/
def exchangeLift (u : V) : V :=
  !₂[(Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).im,
    Real.exp (Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).re * Real.cos (u 0),
    Real.exp (Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).re * Real.sin (u 0)]

/-- The derivative of `exchangeLift` at the origin. -/
def exchangeDeriv : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 2, v 1, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

end Port.SlamDunk
