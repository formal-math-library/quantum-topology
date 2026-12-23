/-
The image of a pair of triangles under a map of a product, with its frame turned along the scaling.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.ScaledBound
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitAlgebra
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TriangleJoin
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TurnedFrame

/-!
# Split triangles

A map `Φ` of a product of two manifolds carries a pair of triangles to a triangle, and the family
along it is the product of a family `K` with the complex structure.  The derivative of `Φ` is
complex linear, or `K` is `i`.  Scaled towards `i` the family is no product where the derivative of
`Φ` is not complex linear, but a frame that turns with the scaling makes it one.

## Main definitions

* `RefinedNotions.SignedNecks.IsSplitTriangle`: representatives of such triangles.
* `RefinedNotions.SignedNecks.splitTurn`: the turned frame.

## Main results

* `RefinedNotions.SignedNecks.frameStructure_mul_splitTurn`: it makes the scaled family a product.
* `RefinedNotions.SignedNecks.IsSplitTriangle.isTurning`: it turns with the scaling.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Scaling (scaleToI mulI)
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip frameStructure cornerPoint scaleBy
  cornerCoordinate cornerDerivative)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d m : ℕ} {e : FibreSplitting d 1 m}

variable {X X₂ Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X₂]
  [ChartedSpace (Fin 1 → ℂ) X₂] [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]

variable (d m) in
/-- The derivative of the map `Φ` at the pair `q` is complex linear. -/
def IsComplexAt (Φ : X × X₂ → Y) (q : X × X₂) : Prop :=
  ∀ (v : Fin d → ℂ) (w : Fin 1 → ℂ),
    pairDeriv (m := m) Φ q (Complex.I • v, Complex.I • w) = Complex.I • pairDeriv Φ q (v, w)

/-- The derivative of `Φ` at the points of two representatives. -/
abbrev splitDeriv (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (Φ : X × X₂ → Y) (r : StripRep d X)
    (r₂ : StripRep 1 X₂) (p : ℝ × ℝ) : (Fin d → ℂ) × (Fin 1 → ℂ) →L[ℝ] (Fin m → ℂ) :=
  pairDeriv Φ (r.map p, r₂.map p)

/-- The representative `r'` on the triangle is the image under `Φ` of the pair of `r` and `r₂`, and
the family `K'` along it that of `K` and `i`.  At every point the derivative of `Φ` is complex
linear or `K` is `i`, and it is complex linear on the edges and near the three ends. -/
structure IsSplitTriangle (e : FibreSplitting d 1 m) (Φ : X × X₂ → Y) (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r₂ : StripRep 1 X₂) (r' : StripRep m Y)
    (K' : EndomorphismFamily 𝓘(ℝ, Fin m → ℂ) Y) : Prop where
  map : ∀ p ∈ triangleStrip, r'.map p = Φ (r.map p, r₂.map p)
  frame : ∀ p ∈ triangleStrip,
    r'.frame p = splitMap e (splitDeriv m Φ r r₂ p) (r.frame p) (r₂.frame p)
  potential : ∀ p ∈ triangleStrip, r'.potential p = blockMap e (r.potential p) (r₂.potential p)
  structure_eq : ∀ p ∈ triangleStrip, ∀ (v : Fin d → ℂ) (w : Fin 1 → ℂ),
    FloerAnalysis.Scaling.modelMap (K' (stripPoint p) (r'.map p))
        (splitDeriv m Φ r r₂ p (v, w)) =
      splitDeriv m Φ r r₂ p
        (FloerAnalysis.Scaling.modelMap (K (stripPoint p) (r.map p)) v, Complex.I • w)
  complex_or : ∀ p ∈ triangleStrip, IsComplexAt d m Φ (r.map p, r₂.map p) ∨
    FloerAnalysis.Scaling.modelMap (K (stripPoint p) (r.map p)) = mulI (Fin d → ℂ)
  edge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → IsComplexAt d m Φ (r.map p, r₂.map p)
  ends : ∃ T : ℝ, ∀ q ∈ strip, (T ≤ |q.2| → IsComplexAt d m Φ (r.map q, r₂.map q)) ∧
    (q.2 ≤ -T → IsComplexAt d m Φ (r.map (cornerPoint q), r₂.map (cornerPoint q)))

variable {Φ : X × X₂ → Y} {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r₂ : StripRep 1 X₂} {K₂ : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X₂} {r' : StripRep m Y}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin m → ℂ) Y} {t : ℝ} {p : ℝ × ℝ}

section Fields

variable (e r K r₂ K₂)

/-- The structures of `K` scaled by `t`, with those of `K₂`, in the frames. -/
def splitStructure (t : ℝ) (p : ℝ × ℝ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  blockMap e (frameStructure r (scaledFamily t K) p) (frameStructure r₂ K₂ p)

/-- The part of the identity that carries the scaled structures of the factors to those of the
family `K'` in the frame of `r'`. -/
def splitTurn (r' : StripRep m Y) (K' : EndomorphismFamily 𝓘(ℝ, Fin m → ℂ) Y) (t : ℝ) (p : ℝ × ℝ) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (1 / 2 : ℝ) • (1 - frameStructure r' (scaledFamily t K') p * splitStructure e r K r₂ K₂ t p)

/-- The potential of `r` moved with the scaling of `K`, with that of `r₂`. -/
def splitPotential (t : ℝ) (p : ℝ × ℝ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  blockMap e ((scaledTriangleRep r K t).potential p) (r₂.potential p)

end Fields

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X₂]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Y] {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {Tα₂ Tβ₂ Tγ₂ : Set X₂} {x₂ y₂ v₂ : X₂} {ψ₂ : TriangleClass Tα₂ Tβ₂ Tγ₂ x₂ y₂ v₂}
  {Tα' Tβ' Tγ' : Set Y} {x' y' v' : Y} {ψ' : TriangleClass Tα' Tβ' Tγ' x' y' v'}

/-- The structures of the factors square to minus one. -/
theorem splitStructure_mul_self [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hr : IsOverTriangle r K ψ)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hI : IsComplexFamily K₂)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip) :
    splitStructure e r K r₂ K₂ t p * splitStructure e r K r₂ K₂ t p = -1 := by
  have hsq : frameStructure r₂ K₂ p * frameStructure r₂ K₂ p = -1 :=
    frameStructure_sq (hr₂.2.1 p hp) fun w => by
      rw [hI p hp, hI p hp, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [splitStructure, blockMap_mul, (hK.scaled ht).frameStructure_mul_self hr hp, hsq]
  ext w : 1
  show e.inl (-e.fst w) + e.inr (-e.snd w) = -w
  rw [map_neg, map_neg, ← neg_add, e.inl_add_inr]

/-- **The turned frame intertwines the structures.** -/
theorem frameStructure_mul_splitTurn [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] (hr : IsOverTriangle r K ψ) (hr₂ : IsOverTriangle r₂ K₂ ψ₂)
    (hr' : IsOverTriangle r' K' ψ') (hI : IsComplexFamily K₂)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip) :
    frameStructure r' (scaledFamily t K') p * splitTurn e r K r₂ K₂ r' K' t p =
      splitTurn e r K r₂ K₂ r' K' t p * splitStructure e r K r₂ K₂ t p :=
  mul_half_one_sub_mul ((hK'.scaled ht).frameStructure_mul_self hr' hp)
    (splitStructure_mul_self hr hr₂ hI hK ht hp)

/-- The structures of the factors are smooth. -/
theorem contDiffOn_splitStructure [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hr : IsOverTriangle r K ψ)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hK₂ : IsTamedTriangleFamily Tα₂ Tβ₂ Tγ₂ K₂) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (splitStructure e r K r₂ K₂ t) triangleStrip := by
  have h := (contDiff_blockMap_pair e).comp_contDiffOn
    (((hK.scaled ht).contDiffOn_frameStructure hr).prodMk (hK₂.contDiffOn_frameStructure hr₂))
  exact h

/-- So are their potentials. -/
theorem contDiffOn_splitPotential [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hr : IsOverTriangle r K ψ)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (splitPotential e r K r₂ t) triangleStrip := by
  have h := (contDiff_blockMap_pair e).comp_contDiffOn
    ((hK.isOverTriangle_scaled hr ht).2.2.2.1.prodMk hr₂.2.2.2.1)
  exact h

/-- The structures and the potentials of the factors vary continuously with the scaling. -/
theorem continuousOn_split (hr : IsOverTriangle r K ψ) (hr₂ : IsOverTriangle r₂ K₂ ψ₂)
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK₂ : IsTamedTriangleFamily Tα₂ Tβ₂ Tγ₂ K₂) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => splitStructure e r K r₂ K₂ a.1 a.2)
        (Icc 0 1 ×ˢ triangleStrip) ∧
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => splitPotential e r K r₂ a.1 a.2)
        (Icc 0 1 ×ˢ triangleStrip) := by
  have hA := hK.continuousOn_frameStructure_scaled hr
  have hsnd : MapsTo (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) (Icc 0 1 ×ˢ triangleStrip) triangleStrip :=
    fun a ha => ha.2
  have hB := continuousOn_scaledTriangleRep_potential (r := fun _ : ℝ => r) (K := fun _ => K)
    (t := id) (S := Icc 0 1) (hr.2.2.2.1.continuousOn.comp continuousOn_snd hsnd)
    ((hK.contDiffOn_frameStructure hr).continuousOn.comp continuousOn_snd hsnd) hA
  have h₁ := (contDiff_blockMap_pair e).continuous.comp_continuousOn
    (hA.prodMk ((hK₂.contDiffOn_frameStructure hr₂).continuousOn.comp continuousOn_snd hsnd))
  have h₂ := (contDiff_blockMap_pair e).continuous.comp_continuousOn
    (hB.prodMk ((show ContDiffOn ℝ ∞ r₂.potential triangleStrip from
      hr₂.2.2.2.1).continuousOn.comp continuousOn_snd hsnd))
  exact ⟨h₁, h₂⟩

namespace IsSplitTriangle

variable (h : IsSplitTriangle e Φ r K r₂ r' K') (hr : IsOverTriangle r K ψ)
  (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ') (hI : IsComplexFamily K₂)
include h hr hr₂ hr' hI

/-- A structure that is a product along `Φ` is block diagonal in the frame of `r'`. -/
theorem conj_frame (hp : p ∈ triangleStrip) {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {J' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} (hJ : ∀ v w, J' (splitDeriv m Φ r r₂ p (v, w)) =
      splitDeriv m Φ r r₂ p (J v, Complex.I • w)) :
    (r'.coframe p).comp (J'.comp (r'.frame p)) =
      blockMap e ((r.coframe p).comp (J.comp (r.frame p))) (frameStructure r₂ K₂ p) := by
  have h' := (hr'.2.1 p hp).2
  rw [h.frame p hp] at h' ⊢
  refine conj_splitMap (J₂ := FloerAnalysis.Scaling.modelMap (K₂ (stripPoint p) (r₂.map p)))
    (hr.2.1 p hp).1 (hr₂.2.1 p hp).1 h' fun v w => ?_
  rw [hJ, show FloerAnalysis.Scaling.modelMap (K₂ (stripPoint p) (r₂.map p)) w = Complex.I • w from
    hI p hp _ w]

/-- The structure in the frame of `r'`. -/
theorem frameStructure_eq (hp : p ∈ triangleStrip) :
    frameStructure r' K' p = blockMap e (frameStructure r K p) (frameStructure r₂ K₂ p) :=
  h.conj_frame hr hr₂ hr' hI hp (h.structure_eq p hp)

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')

include hK in
/-- **Where the derivative of `Φ` is complex linear** the scaled structures are products. -/
theorem frameStructure_scaled_eq (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip)
    (hc : IsComplexAt d m Φ (r.map p, r₂.map p)) :
    frameStructure r' (scaledFamily t K') p = splitStructure e r K r₂ K₂ t p := by
  have hu := hK.isUnit hp (r.map p) ht
  have h' := hr'.2.1 p hp
  rw [h.frame p hp] at h'
  exact h.conj_frame hr hr₂ hr' hI hp (scaleToI_product (bijective_of_splitMap (hr.2.1 p hp).1
    (hr₂.2.1 p hp).1 h'.1 h'.2) hc (h.structure_eq p hp) hu.1 hu.2)

include hK

/-- There the moved potential is the one of the factors. -/
theorem scaledTriangleRep_eq (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip)
    (hc : IsComplexAt d m Φ (r.map p, r₂.map p)) :
    (scaledTriangleRep r' K' t).potential p = splitPotential e r K r₂ t p := by
  rcases le_or_gt (-1) (cornerCoordinate p).2 with hle | hlt
  · rw [scaledTriangleRep_potential_of_le hle, splitPotential,
      scaledTriangleRep_potential_of_le hle, h.potential p hp]
  · have hδ : starRingEnd ℂ (cornerDerivative (cornerCoordinate p)) ≠ 0 :=
      (map_ne_zero _).2 (cornerDerivative_ne_zero (show (cornerCoordinate p).2 < 0 by linarith))
    have hsq : frameStructure r₂ K₂ p * frameStructure r₂ K₂ p = -1 :=
      frameStructure_sq (hr₂.2.1 p hp) fun w => by
        rw [hI p hp, hI p hp, smul_smul, Complex.I_mul_I, neg_one_smul]
    have h₂ : ∀ z : ℂ, z ≠ 0 → scaleBy z⁻¹ (frameStructure r₂ K₂ p) *
        (scaleBy z (frameStructure r₂ K₂ p) * r₂.potential p) = r₂.potential p := fun z hz => by
      rw [← mul_assoc, scaleBy_mul_scaleBy hsq, inv_mul_cancel₀ hz, scaleBy_one, one_mul]
    show r'.potential p + Real.smoothTransition _ •
      (scaleBy _ (frameStructure r' (scaledFamily t K') p) *
        (scaleBy _ (frameStructure r' K' p) * r'.potential p) - r'.potential p) = blockMap e
          (r.potential p + Real.smoothTransition _ •
            (scaleBy _ (frameStructure r (scaledFamily t K) p) *
              (scaleBy _ (frameStructure r K p) * r.potential p) - r.potential p)) (r₂.potential p)
    rw [h.frameStructure_scaled_eq hr hr₂ hr' hI hK ht hp hc, h.frameStructure_eq hr hr₂ hr' hI hp,
      h.potential p hp, splitStructure, scaleBy_blockMap, scaleBy_blockMap, blockMap_mul,
      blockMap_mul, h₂ _ hδ]
    ext w : 1
    simp only [blockMap, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul, map_sub]
    module

/-- The structures of the factors are those of `K'` at the parameter one. -/
theorem splitStructure_one (hp : p ∈ triangleStrip) :
    splitStructure e r K r₂ K₂ 1 p = frameStructure r' K' p := by
  rw [splitStructure, hK.frameStructure_scaled_one r hp, h.frameStructure_eq hr hr₂ hr' hI hp]

include hK'
variable [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]

/-- Where the derivative of `Φ` is complex linear the frame is not turned. -/
theorem splitTurn_eq_one (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip)
    (hc : IsComplexAt d m Φ (r.map p, r₂.map p)) : splitTurn e r K r₂ K₂ r' K' t p = 1 := by
  rw [splitTurn, ← h.frameStructure_scaled_eq hr hr₂ hr' hI hK ht hp hc,
    (hK'.scaled ht).frameStructure_mul_self hr' hp]
  module

/-- The turned frame is one. -/
theorem isUnit_splitTurn (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ triangleStrip) :
    IsUnit (splitTurn e r K r₂ K₂ r' K' t p) := by
  rcases h.complex_or p hp with hc | hc
  · rw [h.splitTurn_eq_one hr hr₂ hr' hI hK hK' ht hp hc]
    exact isUnit_one
  · have hB : splitStructure e r K r₂ K₂ t p = frameStructure r' K' p := by
      rw [← h.splitStructure_one hr hr₂ hr' hI hK hp]
      refine congrArg (blockMap e · _) (congrArg (fun J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
        (r.coframe p).comp (J.comp (r.frame p))) ?_)
      show scaleToI t _ = scaleToI 1 _
      rw [hc, FloerAnalysis.Scaling.scaleToI_mulI, FloerAnalysis.Scaling.scaleToI_mulI]
    rw [splitTurn, hB]
    refine isUnit_half_one_sub_mul ((hK'.scaled ht).frameStructure_mul_self hr' hp) fun w hw => ?_
    obtain ⟨β, hβ, -⟩ := hK'.exists_form (r'.map p)
    have hb := hβ p hp
    have hcanc : ∀ a, r'.frame p (r'.coframe p a) = a := fun a =>
      DFunLike.congr_fun (hr'.2.1 p hp).1 a
    have e' := congrArg (r'.frame p) hw
    rw [map_neg] at e'
    have e₁ : scaleToI t (FloerAnalysis.GLUB.flatPath (fun _ => K' (stripPoint p)) 0 (r'.map p))
        (r'.frame p w) = -FloerAnalysis.GLUB.flatPath (fun _ => K' (stripPoint p)) 0 (r'.map p)
          (r'.frame p w) := (hcanc _).symm.trans (e'.trans (congrArg Neg.neg (hcanc _)))
    have hz : r'.frame p w = 0 := by
      by_contra h0
      have p₁ := (hb.scale ht).pos _ h0
      have p₂ := hb.pos _ h0
      rw [e₁, map_neg] at p₁
      linarith
    have h' := DFunLike.congr_fun (hr'.2.1 p hp).2 w
    rw [ContinuousLinearMap.comp_apply, hz, map_zero] at h'
    exact h'.symm

/-- **The turned frame turns with the scaling.** -/
theorem isTurning [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hK₂ : IsTamedTriangleFamily Tα₂ Tβ₂ Tγ₂ K₂) :
    IsTurning r' K' (splitTurn e r K r₂ K₂ r' K') (splitPotential e r K r₂) := by
  have keep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, IsComplexAt d m Φ (r.map p, r₂.map p) →
      KeepsRep (scaledTriangleRep r' K' t) (splitTurn e r K r₂ K₂ r' K' t)
        (splitPotential e r K r₂ t) p := fun t ht p hp hc =>
    ⟨h.splitTurn_eq_one hr hr₂ hr' hI hK hK' ht hp hc,
      (h.scaledTriangleRep_eq hr hr₂ hr' hI hK ht hp hc).symm⟩
  have hc := continuousOn_split (e := e) hr hr₂ hK hK₂
  have hA' := hK'.continuousOn_frameStructure_scaled hr'
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (splitTurn e r K r₂ K₂ r' K' t) triangleStrip :=
    fun t ht => by
      have h₁ : ContDiffOn ℝ ∞ (fun p => frameStructure r' (scaledFamily t K') p *
          splitStructure e r K r₂ K₂ t p) triangleStrip :=
        ((hK'.scaled ht).contDiffOn_frameStructure hr').clm_comp
          (contDiffOn_splitStructure hr hr₂ hK hK₂ ht)
      exact (contDiffOn_const.sub h₁).const_smul (1 / 2 : ℝ)
  have hQc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => splitTurn e r K r₂ K₂ r' K' a.1 a.2)
      (Icc 0 1 ×ˢ triangleStrip) :=
    (continuousOn_const.sub (hA'.clm_comp hc.1)).const_smul (1 / 2 : ℝ)
  refine ⟨fun t ht p hp => h.isUnit_splitTurn hr hr₂ hr' hI hK hK' ht hp,
    fun t ht => ⟨hQ t ht, contDiffOn_splitPotential hr hr₂ hK ht⟩, hQc.prodMk hc.2,
    fun t ht p hp he => h.splitTurn_eq_one hr hr₂ hr' hI hK hK' ht hp (h.edge p hp he), ?_,
    fun p hp => ⟨?_, ?_⟩⟩
  · obtain ⟨T, hT⟩ := h.ends
    refine ⟨max T 1, fun t ht q hq => ⟨fun hqT => keep t ht q ⟨hq, fun h0 => ?_⟩
      ((hT q hq).1 ((le_max_left _ _).trans hqT)), fun hqT => keep t ht _ (cornerPoint_mem hq ?_).1
        ((hT q hq).2 (hqT.trans (neg_le_neg (le_max_left _ _))))⟩⟩
    · rw [mem_singleton_iff.1 h0] at hqT
      simp at hqT
      linarith [hqT.2]
    · linarith [le_max_right T 1]
  · rw [splitTurn, h.splitStructure_one hr hr₂ hr' hI hK hp, hK'.frameStructure_scaled_one r' hp,
      hK'.frameStructure_mul_self hr' hp]
    module
  · rw [splitPotential, scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r hp)
      (hK.frameStructure_mul_self hr hp), h.potential p hp]

end IsSplitTriangle

end RefinedNotions.SignedNecks

end
