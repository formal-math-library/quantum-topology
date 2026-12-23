import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.LinkingEmbedding
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Framing

/-!
# Framings of the round circle in a vertical plane

Turned upright, the framings of the horizontal circle frame the Morse round circle with the same
framing numbers, so every integer is the framing number of a framed Morse round circle.
-/

noncomputable section

namespace Canon.Kontsevich

open Filter
open scoped Topology

/-- The rotation that takes the horizontal plane to the vertical plane `y = 0`. -/
def uprightRotation : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, -p 2, p 1]
      map_add' := fun p q => by ext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun c p => by ext j; fin_cases j <;> simp }

/-- The rotation in coordinates. -/
theorem uprightRotation_apply (p : EuclideanSpace ℝ (Fin 3)) : uprightRotation p =
    !₂[p 0, -p 2, p 1] :=
  rfl

/-- The round circle is the upright horizontal circle. -/
theorem roundKnot_curve_eq (t : ℝ) :
    roundKnot.curve t = uprightRotation (HopfPair.horizontalCircle t) := by
  ext j
  fin_cases j <;>
    simp [uprightRotation_apply, HopfPair.horizontalCircle, Knot.curve, roundKnot, Knot.ofCurve]

/-- A framing of the horizontal circle, turned upright, frames the round circle. -/
theorem isFraming_uprightRotation {v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : IsFraming HopfPair.horizontalCircle v) (i : Fin roundKnot.1.numComponents) :
    IsFraming (roundKnot.1.curve i) fun t => uprightRotation (v t) where
  smooth := uprightRotation.contDiff.comp hv.smooth
  periodic t := congrArg uprightRotation (hv.periodic t)
  ne_smul_deriv t c h := by
    have e : roundKnot.1.curve i = fun t => uprightRotation (HopfPair.horizontalCircle t) :=
      funext fun t => roundKnot_curve_eq t
    have hd : deriv (roundKnot.1.curve i) t =
        uprightRotation (deriv HopfPair.horizontalCircle t) := by
      rw [e]
      exact (uprightRotation.hasFDerivAt.comp_hasDerivAt t
        (HopfPair.contDiff_horizontalCircle.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [hd, ← map_smul] at h
    refine hv.ne_smul_deriv t c ?_
    ext j
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [uprightRotation_apply] at h0 h1 h2
    fin_cases j <;> simp <;> linarith

/-- Turning upright keeps framing numbers. -/
theorem framingNumber_uprightRotation {F G : SpatialFramedLink} (i : Fin F.numComponents)
    (j : Fin G.numComponents) (hc : ∀ t, F.curve i t = uprightRotation (G.curve j t))
    (hv : ∀ t, F.framing i t = uprightRotation (G.framing j t)) :
    F.framingNumber i = G.framingNumber j := by
  refine F.framingNumber_eq_of_hasPushOffLinking i ?_
  filter_upwards [G.eventually_areDisjointLoops_pushOff_framing j,
    G.hasPushOffLinking_framingNumber j] with ε hd hl
  have hdet : 0 < (Matrix.of fun k l => uprightRotation (EuclideanSpace.single l 1) k).det := by
    simp [Matrix.det_fin_three, uprightRotation_apply]
  rw [← hl, show F.curve i = fun t => uprightRotation (G.curve j t) from funext hc, ←
    gaussLinkingIntegral_comp_linear hd uprightRotation hdet]
  exact congrArg _ (funext fun t => by simp [hv])

/-- Every integer is the framing number of a framed round circle in a vertical plane. -/
theorem exists_round_framingNumber (f : ℤ) :
    ∃ U : SpatialFramedLink, U.toLink = roundKnot.1 ∧ ∀ i, U.framingNumber i = f := by
  obtain ⟨⟨L, v, hv⟩, i, hL, hf⟩ := CircleFraming.exists_framingNumber_unlink_one f
  obtain rfl : L = Link.unlink 1 := hL
  have hv' : IsFraming HopfPair.horizontalCircle (v i) := by
    simpa only [CircleFraming.curve_unlink_one] using hv i
  refine ⟨⟨roundKnot.1, fun _ t => uprightRotation (v i t), isFraming_uprightRotation hv'⟩,
    rfl, fun j => ?_⟩
  rw [← hf]
  refine framingNumber_uprightRotation j i (fun t => ?_) fun t => rfl
  exact (roundKnot_curve_eq t).trans
    (congrArg uprightRotation (congrFun (CircleFraming.curve_unlink_one i) t).symm)

end Canon.Kontsevich
