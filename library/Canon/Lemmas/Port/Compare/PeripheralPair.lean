/-
The meridian and the longitude of a tube, here and in the sense of `Port`.
-/
import Canon.Lemmas.Port.Notions.Knot.Sphere.Tame
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.Port.Notions.Knot.PeripheralSystem.TopologicalTube

/-!
# The peripheral pair of a topological tube in the sense of the library and of `Port`

`Knot.IsTube K ν` determines the core of `ν`, which is `K`.  When `ν` is an orientation-preserving
topological tube in the sense of `Port`, the meridian and the longitude of `Knot.IsTube` at a point
`p` of the torus form its peripheral pair at `p`: the meridian is the class of slope `(1, 0)`, and
the longitude is the class of slope `(n, 1)` for the one integer `n` that makes it vanish in the
abelianised knot group.

## Main results

* `Knot.IsTube.tubeCore_eq'`: the core of a tube of `K` is `K`.
* `Knot.IsTube.portPeripheralClass_eq'`: the class of slope `(a, b)` is
  `parallel ^ b * meridian ^ a`.
* `Knot.IsTube.existsUnique_longitude_exponent'`: exactly one twist of the parallel is
  null-homologous in the 3-sphere.
* `Knot.IsTube.isPeripheralPair_meridian_longitude'`: the meridian and the longitude form a
  peripheral pair.
-/

noncomputable section

open Metric Topology

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The core circle of a tube of `K` is `K`. -/
theorem tubeCore_eq' (h : IsTube K ν) : Port.tubeCore ν = K :=
  Eq.trans (by
    rw [Port.tubeCore, Set.range_comp]
    congr 1
    ext p
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (Subtype.ext hp.symm)⟩⟩) h.2.1

variable {τ : Port.SolidTorus → Port.SphereThree}

/-- The class of slope `(a, b)` on the boundary torus of a topological tube is the product of the
`b`-th power of the parallel and the `a`-th power of the meridian. -/
theorem portPeripheralClass_eq' (h : IsTube (Port.tubeCore τ) τ)
    (hτ : Port.IsTopologicalTube τ) (p : Circle × Circle) (a b : ℤ) :
    hτ.peripheralClass p a b = h.parallel p ^ b * h.meridian p ^ a := by
  have hzpow : ∀ (n : ℤ) (t : ℝ), Circle.exp t ^ n = Circle.exp (n * t) := fun n t => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  unfold Port.IsTopologicalTube.peripheralClass
  rw [FundamentalGroup.mapOfEq_apply]
  refine FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.boundaryTorus)
    h.boundaryTorus.continuous p.1 p.2 b a
    ((torusParallelLoop p).map h.boundaryTorus.continuous)
    ((torusMeridianLoop p).map h.boundaryTorus.continuous)
    ((Port.circlePath.map
      ((hτ.torusToCompl.comp (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp
        (Port.torusCurve a b)).continuous).cast _ _)
    (fun _ => rfl) (fun _ => rfl) (fun t => ?_)
  refine congrArg (fun q => (hτ.torusToCompl q)) ?_
  change p * ((Port.circlePath t) ^ b, (Port.circlePath t) ^ a) = _
  rw [show Port.circlePath t = Circle.exp (2 * Real.pi * t) from rfl, hzpow, hzpow]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_mul, Prod.snd_mul] <;> congr 2 <;> ring

/-- The meridian of a tube is the class of slope `(1, 0)`. -/
theorem portPeripheralClass_one_zero' (h : IsTube (Port.tubeCore τ) τ)
    (hτ : Port.IsTopologicalTube τ) (p : Circle × Circle) :
    hτ.peripheralClass p 1 0 = h.meridian p :=
  (h.portPeripheralClass_eq' hτ p 1 0).trans (by rw [zpow_zero, one_mul, zpow_one])

/-- For a tube in the 3-sphere exactly one integer `n` makes `parallel * meridian ^ n` trivial
in the abelianised knot group. -/
theorem existsUnique_longitude_exponent' {K : Set Port.SphereThree} (h : IsTube K τ)
    (p : Circle × Circle) :
    ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨n, hn⟩ := h.exists_abelianization_parallel_mul_meridian_zpow p
  refine ⟨n, hn, fun m hm => h.zpow_abelianization_meridian_injective p ?_⟩
  rw [map_mul, map_zpow] at hn hm
  exact mul_left_cancel (hm.trans hn.symm)

/-- In the 3-sphere the longitude of a tube is a twisted parallel and is null-homologous. -/
theorem exists_longitude_eq' {K : Set Port.SphereThree} (h : IsTube K τ)
    (p : Circle × Circle) :
    ∃ n : ℤ, h.longitude p = h.parallel p * h.meridian p ^ n ∧
      Abelianization.of (h.longitude p) = 1 := by
  have hn := h.existsUnique_longitude_exponent' p
  have hl : h.longitude p = h.parallel p * h.meridian p ^ Classical.choose hn.exists := by
    unfold IsTube.longitude
    rw [dif_pos hn]
  exact ⟨_, hl, hl ▸ Classical.choose_spec hn.exists⟩

/-- The meridian and the longitude of a tube form the peripheral pair of the topological
tube. -/
theorem isPeripheralPair_meridian_longitude' (h : IsTube (Port.tubeCore τ) τ)
    (hτ : Port.IsTopologicalTube τ) (p : Circle × Circle) :
    hτ.IsPeripheralPair p (h.meridian p) (h.longitude p) := by
  obtain ⟨n, hl, hnull⟩ := h.exists_longitude_eq' p
  refine ⟨(h.portPeripheralClass_one_zero' hτ p).symm, n, ?_, congrArg Additive.ofMul hnull⟩
  refine (hl.trans ?_).trans (h.portPeripheralClass_eq' hτ p n 1).symm
  rw [zpow_one]

end Knot.IsTube

end
