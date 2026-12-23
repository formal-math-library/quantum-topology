import Canon.Other.Proofs.Lemmas.CharacterVariety.Trefoil.Periphery
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Surgery on the trefoil with coefficient `13 / 2`

Let `c` be the central class of six meridians and one longitude. The slope `13 μ + 2 λ` is
`c ^ 2 * μ`, so after surgery the meridian is central and the group is abelian, as of a lens
space.

## Main results

* `Canon.KnotExample.commute_of_surgery_thirteen_halves`
-/

noncomputable section

open Topology

namespace Canon

/-- The curve `p μ + q λ` on the boundary torus has class `μ ^ p * λ ^ q`. -/
theorem IsTube.slopeLoopClass_eq {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsTube τ) (p q : ℤ) :
    hτ.slopeLoopClass p q = hτ.meridianClass ^ p * hτ.longitudeClass ^ q := by
  have hm : hτ.slopeLoopClass 1 0 = hτ.meridianClass :=
    mapOfEq_torusBaseClass _ hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]; rfl) rfl
  have hl : hτ.slopeLoopClass 0 1 = hτ.longitudeClass :=
    mapOfEq_torusBaseClass _ hτ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]; rfl) rfl
  rw [hτ.slopeLoopClass_zpow, hm, hl]
  rfl

namespace KnotExample

/-- The group of a surgery on the trefoil with coefficient `13 / 2` is abelian. -/
theorem commute_of_surgery_thirteen_halves {N : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyPathConnectedSpace N]
    (hN : IsRationalSurgery trefoilKnot.sphereImage (((13 : ℚ) / 2 : ℚ)) N) (x : N)
    (a b : FundamentalGroup N x) : a * b = b * a := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨τ, ho, hS, hK, hfam, j, h, hf⟩ := hN
  have hτ : IsTube τ := hfam.isTube ()
  obtain ⟨e, s, hs, hem, hel⟩ := exists_mulEquiv_peripheral isTube_trefoilTube hτ
    isOrientationPreservingTube_trefoilTube ho isSeifertFramed_trefoilTube hS
    (hK.trans tubeCore_trefoilTube.symm)
  have hslope : Slope.ofRat (((13 : ℚ) / 2 : ℚ)) =
      Slope.ofCoprime 13 2 ⟨1, -6, by norm_num⟩ :=
    (Slope.ofCoprime_eq_iff (Rat.isCoprime_num_den _) _).2 (Or.inl (by norm_num))
  obtain ⟨Φ, hΦ, hkill⟩ := hτ.exists_hom_surgery hf hslope
  have := hτ.pathConnectedSpace_knotExterior
  let Θ := Φ.comp e.toMonoidHom
  have hΘ : Function.Surjective Θ := hΦ.comp e.surjective
  let m := Θ isTube_trefoilTube.meridianClass
  let z := Θ (torusClass 6 1)
  have hz : ∀ g, Commute z g := fun g => by
    obtain ⟨g, rfl⟩ := hΘ g
    exact (show Commute _ g from torusClass_orbit_comm g).map Θ
  have hm : m = (z ^ 2)⁻¹ := by
    have hl : Θ isTube_trefoilTube.longitudeClass = z * (m ^ 6)⁻¹ := by
      erw [longitudeClass_eq, map_mul, map_inv, map_pow, torusClass_meridian]
    have h1 : (m ^ s) ^ (13 : ℤ) * ((z * (m ^ 6)⁻¹) ^ s) ^ (2 : ℤ) = 1 := by
      rw [hτ.slopeLoopClass_eq, ← hem, ← hel] at hkill
      rw [← hl]
      show (Φ (e isTube_trefoilTube.meridianClass) ^ s) ^ (13 : ℤ) *
        (Φ (e isTube_trefoilTube.longitudeClass) ^ s) ^ (2 : ℤ) = 1
      refine Eq.trans ?_ hkill
      erw [map_zpow e, map_zpow e, map_mul Φ, map_zpow Φ, map_zpow Φ, map_zpow Φ, map_zpow Φ]
    have e6 : (z * (m ^ 6)⁻¹) ^ s = z ^ s * m ^ (-6 * s) := by
      rw [(hz _).mul_zpow, ← zpow_natCast, ← zpow_neg, ← zpow_mul]
      rfl
    have hexp : z ^ (2 * s) * m ^ s = 1 := by
      refine Eq.trans ?_ h1
      rw [e6, ((hz _).zpow_left s).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← mul_assoc,
        ← ((hz (m ^ (s * 13))).zpow_left (s * 2)).eq, mul_assoc, ← zpow_add, mul_comm 2 s,
        show s * 13 + -6 * s * 2 = s by ring]
    rcases hs with rfl | rfl
    · exact eq_inv_of_mul_eq_one_right (by
        simpa only [mul_one, zpow_one, zpow_ofNat, pow_one] using hexp)
    · refine eq_inv_of_mul_eq_one_left ?_
      simpa only [show (2 : ℤ) * -1 = -2 by ring, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        ← _root_.mul_inv_rev, inv_eq_one] using hexp
  let C := Subgroup.center (FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))))
  have hψ := isTube_trefoilTube.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3))
    ((QuotientGroup.mk' C).comp Θ) ((QuotientGroup.eq_one_iff _).2 (by
      have hμ : isTube_trefoilTube.slopeLoopClass 1 0 = isTube_trefoilTube.meridianClass := by
        rw [IsTube.slopeLoopClass_eq, zpow_one, zpow_zero]
        exact mul_one _
      show Θ (isTube_trefoilTube.slopeLoopClass 1 0) ∈ C
      erw [hμ]
      show m ∈ C
      rw [hm]
      exact C.inv_mem (C.pow_mem (Subgroup.mem_center_iff.2 fun g => (hz g).eq.symm) 2)))
  have hcomm : ∀ u v : FundamentalGroup N (j (hτ.isTubeFamily.boundaryTorus () (1, 1))),
      u * v = v * u := fun u v => by
    obtain ⟨g, rfl⟩ := hΘ v
    exact Subgroup.mem_center_iff.1
      ((QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun hψ g)) u
  have := IsDehnFillingBy.pathConnectedSpace (e := hτ.isTubeFamily.boundaryTorus ())
    (s := Slope.ofRat (((13 : ℚ) / 2 : ℚ))) hf
  let p := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (j (hτ.isTubeFamily.boundaryTorus () (1, 1))) x
  obtain ⟨a, rfl⟩ := p.surjective a
  obtain ⟨b, rfl⟩ := p.surjective b
  rw [← map_mul, ← map_mul, hcomm]

end KnotExample

end Canon

end
