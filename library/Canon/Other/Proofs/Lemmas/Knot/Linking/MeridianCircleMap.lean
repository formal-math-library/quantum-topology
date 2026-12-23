import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Order

/-!
# Maps to the circle of degree one on a meridian

The meridian of a tube in the 3-sphere freely generates the first homology of the complement of
the core, so some map of the complement to the circle winds once along it.

## Main results

* `Canon.IsTube.exists_circleMap_meridian`
-/

noncomputable section

open Set Topology
open scoped Real unitInterval

namespace Canon

/-- Off the core of a tube in the sphere some map to the circle winds once along the meridian. -/
theorem IsTube.exists_circleMap_meridian {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ (θ : C(↥(tubeCore τ)ᶜ, Circle)) (L : C(ℝ, ℝ)),
      (∀ t, Circle.exp (L t) = θ (hτ.torusToCompl (1, Circle.exp t))) ∧
        L (2 * π) - L 0 = 2 * π := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hopen : IsOpen (tubeCore τ)ᶜ := ((isCompact_range (hτ.isEmbedding.continuous.comp
    (by unfold SolidTorus.core; fun_prop))).isClosed).isOpen_compl
  have : PathConnectedSpace ↥(tubeCore τ)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  have := hopen.locallyPathConnectedSpace
  have := hopen.locallyCompactSpace
  let G := Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)))
  let g : Multiplicative ℤ →* G := zpowersHom G (Abelianization.of hτ.meridianClass)
  have hpow : ∀ k : ℤ,
      (torusBaseClass 1 0 : FundamentalGroup Torus 1) ^ k = torusBaseClass k 0 := fun k => by
    rw [torusBaseClass_zpow]; simp
  have hm : FundamentalGroup.mapOfEq hτ.torusToCompl (rfl : hτ.torusToCompl 1 = hτ.torusToCompl 1)
      (torusBaseClass 1 0) = hτ.meridianClass :=
    mapOfEq_torusBaseClass hτ.torusToCompl hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl
  have hne : ∀ k : ℤ, k ≠ 0 → (Abelianization.of hτ.meridianClass : G) ^ k ≠ 1 := fun k hk e => by
    refine hτ.not_isNullHomologousCurve_meridianPower hk ?_
    have hb : hτ.torusToCompl 1 = hτ.meridianPower k 1 :=
      congrArg hτ.torusToCompl (show (1 : Torus) = (1, (1 : Circle) ^ k) by simp [Prod.ext_iff])
    have e1 := mapOfEq_torusBaseClass hτ.torusToCompl (hτ.meridianPower k) k 0
      (fun z => by simp [IsTube.meridianPower, torusCurve]) hb
    have key : ∀ y (hy : hτ.torusToCompl 1 = y),
        abelianizedClass (FundamentalGroup.mapOfEq hτ.torusToCompl hy (torusBaseClass k 0)) = 0 :=
          by
      rintro y rfl
      rw [← hpow k, map_zpow]
      exact congrArg Additive.ofMul ((map_zpow _ _ _).trans
        ((congrArg (fun x => Abelianization.of x ^ k) hm).trans e))
    exact (congrArg abelianizedClass e1).symm.trans (key _ hb)
  have hbij : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_one g).2 fun k hk => ?_, fun a => ?_⟩
    · by_contra h
      exact hne k.toAdd (fun e => h (toAdd_eq_zero.1 e)) hk
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hτ.zpowers_meridianClass ▸ Subgroup.mem_top a)
      exact ⟨.ofAdd k, hk⟩
  let φ : AbelianizedFundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →+ ℤ :=
    (MulEquiv.ofBijective g hbij).symm.toMonoidHom.toAdditiveLeft
  have hφ : φ (abelianizedClass hτ.meridianClass) = 1 := by
    show ((MulEquiv.ofBijective g hbij).symm (Abelianization.of hτ.meridianClass)).toAdd = 1
    rw [show Abelianization.of hτ.meridianClass =
      MulEquiv.ofBijective g hbij (.ofAdd 1) from (zpow_one _).symm, MulEquiv.symm_apply_apply,
      toAdd_ofAdd]
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap
    (fun z => exists_simplyConnected_nhds_of_chart (chartAt (EuclideanSpace ℝ (Fin 3)) z.1) hopen z
      (mem_chart_source _ _)) _ φ
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((f.comp hτ.meridianLoop).comp Circle.exp) 0 a (by simp [IsTube.meridianLoop, ha])
  refine ⟨f, L, fun t => congrFun hL t, ?_⟩
  have hq := circleTurns_abelianizedClass f (hτ.torusToCompl (1, 1)) a ha
    (circlePath.map hτ.meridianLoop.continuous) ⟨fun t => L (2 * π * t), by fun_prop⟩
    (by simp [hL0]) fun t => by
      show Circle.exp (L (2 * π * t)) = f (hτ.meridianLoop (circlePath t))
      rw [show Circle.exp (L _) = _ from congrFun hL _]
      rfl
  have hval := hf (abelianizedClass hτ.meridianClass)
  rw [hφ, Int.cast_one, mul_one] at hval
  have h1 : L (2 * π * (1 : unitInterval)) - a = 2 * π := hq.symm.trans hval
  rw [Set.Icc.coe_one, mul_one] at h1
  rw [hL0]
  linarith

end Canon

end
