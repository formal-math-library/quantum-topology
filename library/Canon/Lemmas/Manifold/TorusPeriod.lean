/-
Winding numbers of circle-valued functions along the coordinate circles of the flat torus.
-/
import Canon.Manifold.Period
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Winding numbers along the coordinate circles of the flat torus

A function `F` of modulus one on the flat torus `ℝᵈ / ℤᵈ` has a class `α : H₁ → ℤ`
(`AlgebraicTopology.IsWindingHom`).  This file computes the value of `α` on the coordinate
circles and uses it to integrate the angular form of `F` against functions which do not depend
on one coordinate.

## Main results

* `Manifold.FlatTorus.coordSimplex j z`: the loop through the image of `z` in the direction of
  the `j`-th coordinate, as a singular one-simplex.
* `Manifold.FlatTorus.windingHom_coordSimplex`: the value of `α` on this loop is the integral of
  `(1 / 2π) Im (conj F · ∂ⱼ F)` along it.
* `Manifold.FlatTorus.windingHom_coordSimplex_eq`: this value does not depend on the base point.
* `Manifold.FlatTorus.integral_logDeriv_coord_mul`: the integral over the torus of
  `(1 / 2π) Im (conj F · ∂ⱼ F)` times a continuous function `g` which does not depend on the
  `j`-th coordinate is the winding number of `F` along the `j`-th coordinate loop times the
  integral of `g`.
* `Manifold.FlatTorus.exists_windingHom_torusPhase_single`: the character `exp (2 π i qⱼ)` has a
  class, which takes the value `1` on the `j`-th coordinate loop;
  `Manifold.FlatTorus.exists_hasPeriods_angularForm_torusPhase_single`: its angular form `dqⱼ`
  has integral periods.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory AlgebraicTopology CategoryTheory

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The loop in the flat torus through the image of `z` in the direction of the `j`-th
coordinate, as a singular one-simplex: a point `s` of the standard simplex is sent to the image
of `z + t • e j` for `t` the coordinate of `s` at the vertex `1`. -/
def coordSimplex (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    C(stdSimplex ℝ (Fin 2), FlatTorus d) :=
  ⟨fun s => proj (z + (s : Fin 2 → ℝ) 1 • EuclideanSpace.single j (1 : ℝ)),
    continuous_proj.comp (continuous_const.add
      (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const))⟩

/-- The coordinate loop starts and ends at the same point. -/
theorem coordSimplex_vertex (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordSimplex j z (stdSimplex.vertex 0) = coordSimplex j z (stdSimplex.vertex 1) := by
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  show proj (z + _ • EuclideanSpace.single j (1 : ℝ)) =
    proj (z + _ • EuclideanSpace.single j (1 : ℝ))
  rw [h6, h7, zero_smul, one_smul, add_zero, proj_add_single_one]

/-- The winding number of a circle-valued function along a coordinate loop of the torus is the
integral of its logarithmic derivative along the loop. -/
theorem windingHom_coordSimplex {F : FlatTorus d → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus d))) →+ ℤ}
    (hα : IsWindingHom F α) (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j z))) : ℝ) =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..1,
        (starRingEnd ℂ (F (proj (z + t • EuclideanSpace.single j (1 : ℝ)))) *
          fderiv ℝ (F ∘ proj) (z + t • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ))).im := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ,
      g = fun t => (F ∘ proj) (z + t • EuclideanSpace.single j (1 : ℝ)) := ⟨_, rfl⟩
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z
    simpa using h
  have hgc : ContDiff ℝ 1 g := by
    rw [hg]
    exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgd : ∀ t, deriv g t = fderiv ℝ (F ∘ proj) (z + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) := by
    intro t
    have h1 : HasFDerivAt (F ∘ proj) (fderiv ℝ (F ∘ proj)
        (z + t • EuclideanSpace.single j (1 : ℝ))) (z + t • EuclideanSpace.single j (1 : ℝ)) :=
      (hF.differentiable one_ne_zero _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt t (hline t)
    rw [hg]
    exact h2.deriv
  have hg1 : ∀ t, ‖g t‖ = 1 := by
    intro t
    rw [hg]
    exact hα.2.1 _
  obtain ⟨Θ, hΘc, hΘ, hΘi⟩ := exists_angle_of_norm_eq_one hgc hg1
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => Θ ((s : Fin 2 → ℝ) 1),
      hΘc.comp ((continuous_apply 1).comp continuous_subtype_val)⟩
  have h6 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by
    simp [stdSimplex.vertex]
  have h7 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by
    simp [stdSimplex.vertex]
  have h := hα.2.2 (coordSimplex j z) θ (coordSimplex_vertex j z) (fun s => by
    have h8 := hΘ ((s : Fin 2 → ℝ) 1)
    rw [hg] at h8
    exact h8)
  rw [h]
  show Θ _ - Θ _ = _
  rw [h6, h7, hΘi 0 1]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  show (starRingEnd ℂ (g t) * deriv g t).im = _
  rw [hgd t, hg]
  rfl


/-- The logarithmic derivative along the `j`-th coordinate of a function on the torus, read on
`ℝᵈ`, is continuous. -/
theorem continuous_logDeriv_coord {F : FlatTorus d → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    (j : Fin d) :
    Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      (starRingEnd ℂ (F (proj z)) * fderiv ℝ (F ∘ proj) z (EuclideanSpace.single j (1 : ℝ))).im :=
  Complex.continuous_im.comp ((Complex.continuous_conj.comp hF.continuous).mul
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- The winding number of a circle-valued function along the coordinate loops of one direction
does not depend on the base point of the loop: it is an integer depending continuously on the
base point. -/
theorem windingHom_coordSimplex_eq {F : FlatTorus d → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus d))) →+ ℤ}
    (hα : IsWindingHom F α) (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j z))) =
    α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      ((α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j z))) : ℤ) : ℝ) := by
    simp only [windingHom_coordSimplex hF hα j]
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
    exact (continuous_logDeriv_coord hF j).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))
  have hc' : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j z))) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  exact PreconnectedSpace.constant inferInstance hc'

/-- **Averaging along a coordinate circle.**  Let `F` be a continuously differentiable function
of modulus one on the flat torus, with class `α`, and `g` a continuous function which does not
depend on the `j`-th coordinate.  The integral over the torus of `g` times the component
`(1 / 2π) Im (conj F · ∂ⱼ F)` of the angular form of `F` is the integral of `g` times the
winding number of `F` along the `j`-th coordinate loop. -/
theorem integral_logDeriv_coord_mul {F : FlatTorus d → ℂ} (hF : ContDiff ℝ 1 (F ∘ proj))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus d))) →+ ℤ}
    (hα : IsWindingHom F α) (j : Fin d) {g : FlatTorus d → ℝ} (hg : Continuous g)
    (hgj : ∀ (z : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      g (proj (z + t • EuclideanSpace.single j (1 : ℝ))) = g (proj z)) :
    ∫ x in unitBox d, (2 * π)⁻¹ * (starRingEnd ℂ (F (proj x)) *
        fderiv ℝ (F ∘ proj) x (EuclideanSpace.single j (1 : ℝ))).im * g (proj x) =
      (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) : ℝ) * ∫ q, g q ∂haar d := by
  -- the logarithmic derivative as a function on the torus
  obtain ⟨w, hw⟩ : ∃ w : FlatTorus d → ℝ, w = fun q =>
      (starRingEnd ℂ (F q) * frameDeriv torusFrame j F q).im := ⟨_, rfl⟩
  have hwp : ∀ z : EuclideanSpace ℝ (Fin d), w (proj z) =
      (starRingEnd ℂ (F (proj z)) *
        fderiv ℝ (F ∘ proj) z (EuclideanSpace.single j (1 : ℝ))).im := by
    intro z
    rw [hw]
    show (starRingEnd ℂ (F (proj z)) * frameDeriv torusFrame j F (proj z)).im = _
    rw [frameDeriv_torusFrame_proj]
  have hwc : Continuous w := by
    refine isQuotientMap_proj.continuous_iff.2 ?_
    have h : w ∘ proj = fun z : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ (F (proj z)) *
        fderiv ℝ (F ∘ proj) z (EuclideanSpace.single j (1 : ℝ))).im := funext hwp
    rw [h]
    exact continuous_logDeriv_coord hF j
  obtain ⟨Cw, hCw⟩ := exists_norm_le_of_continuous hwc
  obtain ⟨Cg, hCg⟩ := exists_norm_le_of_continuous hg
  have hwg : Continuous fun q => w q * g q := hwc.mul hg
  -- the left-hand side as an integral over the torus
  have hL : ∫ x in unitBox d, (2 * π)⁻¹ * (starRingEnd ℂ (F (proj x)) *
        fderiv ℝ (F ∘ proj) x (EuclideanSpace.single j (1 : ℝ))).im * g (proj x) =
      (2 * π)⁻¹ * ∫ q, w q * g q ∂haar d := by
    rw [integral_haar_eq_integral_unitBox hwg.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = (2 * π)⁻¹ * (w (proj x) * g (proj x))
    rw [hwp x]
    ring
  -- translation along the coordinate
  have htr : ∀ t : ℝ, ∫ q, w (proj (t • EuclideanSpace.single j (1 : ℝ)) + q) * g q ∂haar d =
      ∫ q, w q * g q ∂haar d := by
    intro t
    rw [← integral_add_left_haar (fun q => w q * g q)
      (proj (t • EuclideanSpace.single j (1 : ℝ)))]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    obtain ⟨z, rfl⟩ := proj_surjective q
    show w (proj (t • EuclideanSpace.single j (1 : ℝ)) + proj z) * g (proj z) =
      w (proj (t • EuclideanSpace.single j (1 : ℝ)) + proj z) *
        g (proj (t • EuclideanSpace.single j (1 : ℝ)) + proj z)
    rw [← proj_add, add_comm (t • EuclideanSpace.single j (1 : ℝ)) z, hgj z t]
  -- Fubini
  have hcont : Continuous (Function.uncurry fun (t : ℝ) (q : FlatTorus d) =>
      w (proj (t • EuclideanSpace.single j (1 : ℝ)) + q) * g q) :=
    (hwc.comp ((continuous_proj.comp (continuous_fst.smul continuous_const)).add
      continuous_snd)).mul (hg.comp continuous_snd)
  have hint : Integrable (Function.uncurry fun (t : ℝ) (q : FlatTorus d) =>
      w (proj (t • EuclideanSpace.single j (1 : ℝ)) + q) * g q)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (haar d)) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (Cw * Cg) (ae_of_all _ fun p => ?_)
    show ‖w _ * g _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hCw _) (hCg _) (norm_nonneg _) ((norm_nonneg _).trans (hCw p.2))
  have hswap := integral_integral_swap hint
  have h1 : ∫ t in Ioc (0 : ℝ) 1, ∫ q, w (proj (t • EuclideanSpace.single j (1 : ℝ)) + q) * g q
      ∂haar d = ∫ q, w q * g q ∂haar d := by
    simp only [htr]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
  have h2 : ∀ q : FlatTorus d,
      ∫ t in Ioc (0 : ℝ) 1, w (proj (t • EuclideanSpace.single j (1 : ℝ)) + q) * g q =
      2 * π * (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) : ℝ) * g q := by
    intro q
    obtain ⟨z, rfl⟩ := proj_surjective q
    rw [integral_mul_const, ← windingHom_coordSimplex_eq hF hα j z,
      windingHom_coordSimplex hF hα j z, intervalIntegral.integral_of_le zero_le_one]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show w (proj (t • EuclideanSpace.single j (1 : ℝ)) + proj z) = _
    rw [← proj_add, add_comm (t • EuclideanSpace.single j (1 : ℝ)) z, hwp]
  rw [hL, ← h1, hswap]
  simp only [h2]
  rw [integral_const_mul]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The coordinate characters and the coordinate circles.**  The character
`exp (2 π i qⱼ)` of the flat torus has a class in `H¹`, and this class takes the value `1` on
the `j`-th coordinate loop through the origin: the loop is not a torsion class. -/
theorem exists_windingHom_torusPhase_single (j : Fin d) :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus d))) →+ ℤ,
      IsWindingHom (torusPhase (Pi.single j 1 : Fin d → ℤ)) α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) = 1 := by
  obtain ⟨αc, hαc, h1⟩ := exists_windingHom_circle_coe
  have hcont : Continuous (torusPhase (Pi.single j 1 : Fin d → ℤ)) :=
    isQuotientMap_proj.continuous_iff.2 (contDiff_torusPhase _).continuous
  let f : C(FlatTorus d, Circle) :=
    ⟨fun q => ⟨torusPhase (Pi.single j 1 : Fin d → ℤ) q,
      mem_sphere_zero_iff_norm.2 (norm_torusPhase _ q)⟩, hcont.subtype_mk _⟩
  refine ⟨αc.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom,
    ⟨hcont, norm_torusPhase _, fun σ θ hσ hθ => ?_⟩, ?_⟩
  · have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
    show ((αc ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
    rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
    exact hαc (f.comp σ) θ (congrArg f hσ) hθ
  · have hc := isCycle_ofSimplex_one ℤ (coordSimplex j (0 : EuclideanSpace ℝ (Fin d)))
      (coordSimplex_vertex j 0).symm
    show αc ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0)))) = 1
    rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
    have hloop : f.comp (coordSimplex j 0) = circleLoop := by
      ext s
      show torusPhase (Pi.single j 1 : Fin d → ℤ)
        (proj (0 + (s : Fin 2 → ℝ) 1 • EuclideanSpace.single j (1 : ℝ))) = _
      rw [circleLoop_apply, Circle.coe_exp, torusPhase_proj]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
        ring
      · intro i _ hij
        simp [hij]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [hloop]
    exact h1

/-- The closed one-form `dqⱼ` on the flat torus, the angular form of the character
`exp (2 π i qⱼ)`, has integral periods, and its period on the `j`-th coordinate loop through the
origin is one. -/
theorem exists_hasPeriods_angularForm_torusPhase_single (j : Fin d) :
    ∃ α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus d))) →+ ℤ,
      HasPeriods (𝓡 d) (angularForm (𝓡 d) (torusPhase (Pi.single j 1 : Fin d → ℤ))) α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus d)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) = 1 := by
  obtain ⟨α, hα, h1⟩ := exists_windingHom_torusPhase_single j
  exact ⟨α, ⟨_, (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _), hα, rfl⟩, h1⟩

end FlatTorus

end Manifold
