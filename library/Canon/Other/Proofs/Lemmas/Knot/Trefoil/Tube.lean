import Canon.Other.Proofs.Knot.Sphere.Tame
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Lemmas.Knot.Tube.TwoStrand
import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.NotUnknot

/-!
# The trefoil is a tame knot of the sphere, and not an unknot there

The trefoil is the image under the standard tube of the curve `z ↦ (z², 3/4 z³)`.
-/

noncomputable section

open Topology Real

namespace Canon.KnotExample

open SphereThree

theorem standardTubeMap_twoStrand (t : ℝ) :
    standardTubeMap (twoStrandTubeMap (3 / 4) 3 (Circle.exp (2 * π * t), 0)) = trefoilPoint t := by
  have h2 : Circle.exp (2 * π * t) ^ 2 = Circle.exp (2 * π * (2 * t)) := by
    rw [sq, ← Circle.exp_add]; ring_nf
  have h3 : ((Circle.exp (2 * π * t) : Circle) : ℂ) ^ 3 =
      ((Circle.exp (2 * π * (3 * t)) : Circle) : ℂ) := by
    rw [← Circle.coe_pow, pow_succ, pow_succ, pow_one, ← Circle.exp_add, ← Circle.exp_add]
    ring_nf
  have hs : Real.sqrt (1 + 3 / 4 * (3 / 4)) = 5 / 4 := by
    rw [show (1 : ℝ) + 3 / 4 * (3 / 4) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn : Complex.normSq (((3 / 4 : ℝ) : ℂ) * (Circle.exp (2 * π * (3 * t)) : ℂ)) =
      3 / 4 * (3 / 4) := by
    rw [map_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one]
  simp only [twoStrandTubeMap, OpenPartialHomeomorph.univBall_apply_zero, add_zero, h2, h3]
  refine Subtype.ext ?_
  ext i
  simp only [standardTubeMap, mk', hn, hs, trefoilPoint]
  fin_cases i <;>
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul] <;> ring

theorem isTameKnot_trefoil : IsTameKnot trefoilKnot.sphereImage := by
  let f : Circle × ℂ → SphereThree := standardTubeMap ∘ twoStrandTubeMap (3 / 4) 3
  have hf : IsOpenEmbedding f :=
    isOpenEmbedding_standardTubeMap.comp
      (isOpenEmbedding_twoStrandTubeMap (by norm_num) (by decide))
  refine ⟨fun q => f (q.1, q.2), ⟨f, hf, fun _ => rfl⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨trefoilCurve (a / (2 * π)), Set.mem_iUnion.2 ⟨⟨0, one_pos⟩, _, rfl⟩, ?_⟩
    rw [toSphereThree_trefoilCurve, ← standardTubeMap_twoStrand]
    simp [f, SolidTorus.core, mul_div_cancel₀ a (by positivity : (2 * π) ≠ 0)]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    exact (standardTubeMap_twoStrand t).trans (toSphereThree_trefoilCurve t).symm

theorem trefoil_not_isUnknotInSphere : ¬IsUnknotInSphere trefoilKnot.sphereImage := by
  rintro ⟨φ, -, hφ⟩
  have key : ∀ {x : ↥(trefoilKnot.sphereImage)ᶜ} (a b : Path x x),
      (a.trans b).Homotopic (b.trans a) := by
    intro x a b
    let e : ↥(trefoilKnot.sphereImage)ᶜ ≃ₜ ↥standardCircleᶜ :=
      φ.symm.subtype fun q => by
        rw [← hφ, ← Homeomorph.preimage_symm]
        simp
    obtain ⟨y, s, hs⟩ := exists_generator_standardCircle _ rfl
    have : PathConnectedSpace ↥standardCircleᶜ :=
      let e' := Homeomorph.setCongr (congrArg Compl.compl Knot.sphereImage_unknot)
      e'.surjective.pathConnectedSpace e'.continuous
    let ψ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (e x)
    let A : FundamentalGroup _ (e x) := FundamentalGroup.fromPath (.mk (a.map e.continuous))
    let B : FundamentalGroup _ (e x) := FundamentalGroup.fromPath (.mk (b.map e.continuous))
    have hAB : A * B = B * A := by
      obtain ⟨j, hj⟩ := hs (ψ.symm A)
      obtain ⟨k, hk⟩ := hs (ψ.symm B)
      apply ψ.symm.injective
      rw [map_mul, map_mul, ← hj, ← hk, ← zpow_add, ← zpow_add, add_comm]
    have hE : ((a.trans b).map e.continuous).Homotopic ((b.trans a).map e.continuous) := by
      rw [Path.map_trans, Path.map_trans]
      exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hAB.symm)
    obtain ⟨F⟩ := hE.map ⟨e.symm, e.symm.continuous⟩
    refine ⟨⟨⟨F.toHomotopy.toContinuousMap, fun t => ?_, fun t => ?_⟩, fun r t ht => ?_⟩⟩
    · exact (F.toHomotopy.map_zero_left t).trans (e.symm_apply_apply _)
    · exact (F.toHomotopy.map_one_left t).trans (e.symm_apply_apply _)
    · exact (F.prop' r t ht).trans (e.symm_apply_apply _)
  exact trefoil_loops_not_commute (key _ _)

end Canon.KnotExample

end
