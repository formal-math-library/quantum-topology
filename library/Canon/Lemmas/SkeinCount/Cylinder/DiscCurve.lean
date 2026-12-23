/-
The disc on the flat brane: transversality and linking number.
-/
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.Shift.Number

/-!
# The disc on the flat brane

The disc of `DiscModel` is transverse to the flat brane and its linking number with it is `-1`.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

/-- The disc as a curve. -/
def curve : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := orientation
  orientation_eq _ := rfl
  toFun := discMap
  contMDiff_toFun := contMDiff_discMap
  nodes := ∅
  isNodeSet := isNodeSet_empty _

theorem partialDeriv_one {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    curve.partialDeriv p 1 = stretch p • Flat.real (tangentVector (val p)) :=
  mfderiv_discMap_along hp

theorem partialDeriv_zero {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    curve.partialDeriv p 0 = stretch p • Complex.I • Flat.real (tangentVector (val p)) :=
  mfderiv_discMap_into hp

theorem isHolomorphicAlongBoundary :
    curve.IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) := by
  intro p hp
  rw [partialDeriv_zero hp, partialDeriv_one hp]
  exact (smul_comm (stretch p) Complex.I _)

theorem isTransverse : curve.IsTransverse Flat.brane.toBraneFamily 0 := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ⟨_, (discMap_boundary hp).symm⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · have hp' : p ∈ (𝓡∂ 2).boundary Surface := hp.1
    rw [partialDeriv_zero hp', partialDeriv_one hp']
    have hs := stretch_pos p
    have h2 := sq_add_sq hp'
    refine ⟨?_, fun m _ => ?_⟩
    · show 0 < Flat.form ![_, _]
      rw [Flat.form_apply]
      simp [Fin.sum_univ_three, tangentVector, Flat.real_apply]
      nlinarith [mul_pos hs hs]
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      rw [show (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m
          (Flat.brane.vectorField 0 m)) = Flat.real Flat.field from by
        show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m Flat.field = _
        rw [mfderiv_eq_fderiv, Flat.real.fderiv]
        rfl] at hab
      have h0 := congrArg Complex.re (congrFun hab 0)
      have h1 := congrArg Complex.re (congrFun hab 1)
      have h3 := congrArg Complex.re (congrFun hab 2)
      simp [tangentVector, Flat.real_apply, Flat.field] at h0 h1 h3
      refine ⟨?_, h3⟩
      by_contra ha
      rcases h0 with h | h | h <;> rcases h1 with h' | h' | h' <;>
        first | exact ha h | exact ha h' | exact hs.ne' h | exact hs.ne' h' | nlinarith
  · have hp' : p ∈ (𝓡∂ 2).interior Surface := hp.1
    refine ⟨discMap_notMem hp', fun w hw => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_middle hp' hw
    exact crossing_bijective.2

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain : curve.LeavesChain Flat.brane.toBraneFamily 0 :=
  isTransverse.leavesChain ⟨Flat.isTamed, Flat.startsAlongRays⟩ isHolomorphicAlongBoundary

theorem linkingNumber : curve.linkingNumber Flat.brane 0 =
    Finsupp.single ((0 : EuclideanSpace ℝ (Fin 3)) : ConnectedComponents _) (-1) := by
  classical
  rw [leavesChain.linkingNumber_eq]
  unfold NodalMap.chainCount
  rw [finsum_eq_single (α := curve.carrier × Flat.brane.Chain) _
    ((middle, Sum.inl chainPoint) : Surface × Flat.Chain)]
  · refine (if_pos (show (middle : curve.carrier) ∈ (𝓡∂ 2).interior curve.carrier from
      middle_mem_interior)).trans (congrArg (Finsupp.single _) ?_)
    show (1 : ℤ) * _ = _
    rw [one_mul]
    exact sign_crossing
  · rintro ⟨p, w⟩ hne
    split_ifs with hp
    · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      exact fun h => hne (Prod.ext (eq_middle hp h).1 (eq_middle hp h).2)
    · rfl

end SkeinsOnBranes.Disc
