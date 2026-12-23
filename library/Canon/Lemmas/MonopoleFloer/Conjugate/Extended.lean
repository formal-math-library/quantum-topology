/-
The linearised monopole equations for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.CarriedSigns
import Canon.Lemmas.MonopoleFloer.Conjugate.Trajectory

/-!
# The linearised equations for conjugate data

Right multiplication of the spinors carries the operators that orient critical points and
trajectories to those for a conjugate field, and so it keeps the signs of trajectories.

## Main definitions

* `MonopoleFloer.conjugateExtended`: the action on triples of a function, a one-form and a spinor.
* `MonopoleFloer.AreConjugate.pathEquiv`: the action on paths of triples.

## Main results

* `MonopoleFloer.AreConjugate.extendedHessian`: the extended Hessian.
* `MonopoleFloer.AreConjugate.carriesPath`: **the equations along a path**.
-/

open FurtherTheory Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

/-- The conjugate of a triple: the spinor is multiplied by `g` on the right. -/
def conjugateExtended {Y : Type*} {g : Y → ℍ[ℝ]} (hg : ∀ y, normSq (g y) = 1) :
    Extended Y ≃ₗ[ℝ] Extended Y where
  toFun x := (x.1, conjugateVariation g x.2)
  map_add' x y := Prod.ext rfl (Prod.ext rfl (funext fun z => add_mul (x.2.2 z) (y.2.2 z) (g z)))
  map_smul' s x := Prod.ext rfl (Prod.ext rfl (funext fun y => smul_mul_assoc s (x.2.2 y) (g y)))
  invFun x := (x.1, conjugateVariation (fun y => star (g y)) x.2)
  left_inv x := Prod.ext rfl (conjugateVariation_star hg x.2)
  right_inv x := Prod.ext rfl (by
    simpa only [star_star] using conjugateVariation_star (g := fun y => star (g y))
      (fun y => (normSq_star (a := g y)).trans (hg y)) x.2)

private theorem norm_mul_eq {G : ℍ[ℝ]} (hG : normSq G = 1) (ψ : ℍ[ℝ]) : ‖ψ * G‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_mul_right_of_normSq_eq_one hG]

section Paths

variable {Y : Type*} {g : Y → ℍ[ℝ]} (hg1 : ∀ y, normSq (g y) = 1)

/-- The evaluations at a point of the conjugate path. -/
private theorem comp_mem_evalForms {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => l fun t => conjugateExtended hg1 (v t)) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨p, a, w, z * star (g p.2), funext fun v =>
    congrArg (a * (v p.1).1 p.2 + ∑ i, w i * (v p.1).2.1 p.2 i + ·) ?_⟩
  have h1 := inner_mul_right_of_normSq_eq_one (hg1 p.2) (z * star (g p.2)) ((v p.1).2.2 p.2)
  rwa [mul_assoc, star_mul_self, hg1, coe_one, mul_one] at h1

/-- The conjugates of paths which decay. -/
private theorem comp_mem_weightedPaths [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) :
    (fun t => conjugateExtended hg1 (v t)) ∈ weightedPaths Y := by
  have h1 (t : ℝ) (y : Y) : ‖(conjugateExtended hg1 (v t)).2.2 y‖ = ‖(v t).2.2 y‖ :=
    norm_mul_eq (hg1 y) _
  obtain ⟨h2, h3, ⟨δ, hδ, C, hC⟩, h4⟩ := hv
  refine ⟨h2, h3.conjugateVariation hg, ⟨δ, hδ, C, fun t ht y => ?_⟩, fun η hη => ?_⟩
  · rw [h1]
    exact hC t ht y
  · obtain ⟨C, hC⟩ := h4 η hη
    refine ⟨C, fun t ht y => ?_⟩
    rw [h1]
    exact hC t ht y

end Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {c : BlownUp Y}
  {γ : ℝ → BlownUp Y} {x : Extended Y}

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- The complex structures. -/
theorem extendedI (x : Extended Y) :
    MonopoleFloer.extendedI he u' (conjugateExtended h.normSq_eq_one x) =
      conjugateExtended h.normSq_eq_one (MonopoleFloer.extendedI he u x) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  change spinorSMul (direction he u' y) Complex.I (x.2.2 y * g y) =
    spinorSMul (direction he u y) Complex.I (x.2.2 y) * g y
  rw [direction_eq_conjVec h.imQ_direction, spinorSMul_conjVec_mul (h.normSq_eq_one y)]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The variations held by pairs. -/
theorem toTangent (c : BlownUp Y) (x : Field Y) :
    MonopoleFloer.toTangent e (conjugatePoint he g u c) (conjugateVariation g x) =
      conjugateTangent g (MonopoleFloer.toTangent e c x) := by
  have h1 : ∫ y, ⟪c.spinor y * g y, x.2 y * g y⟫ ∂frameVolume e =
      ∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e := integral_congr_ae (ae_of_all _ fun y =>
    inner_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ _)
  refine Prod.ext rfl (Prod.ext h1 (funext fun y => ?_))
  change x.2 y * g y - (∫ y, ⟪c.spinor y * g y, x.2 y * g y⟫ ∂frameVolume e) •
    (c.spinor y * g y) = (x.2 y - (∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e) • c.spinor y) * g y
  rw [h1, sub_mul, smul_mul_assoc]

/-- Gauge fixing. -/
theorem gaugeFixing (c : BlownUp Y) (x : Field Y) :
    MonopoleFloer.gaugeFixing he u' (conjugatePoint he g u c) (conjugateVariation g x) =
      MonopoleFloer.gaugeFixing he u c x := by
  have h1 (y : Y) : ⟪spinorSMul (direction he u' y) Complex.I (c.spinor y * g y), x.2 y * g y⟫ =
      ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), x.2 y⟫ := by
    rw [direction_eq_conjVec h.imQ_direction, spinorSMul_conjVec_mul (h.normSq_eq_one y),
      inner_mul_right_of_normSq_eq_one (h.normSq_eq_one y)]
  have h2 (y : Y) : ‖c.spinor y * g y‖ = ‖c.spinor y‖ := norm_mul_eq (h.normSq_eq_one y) _
  funext y
  change (1 / 2) * (∑ i, (frameDeriv e i (fun z => x.1 z i) y + frameDivergence he i y * x.1 y i)) +
      c.radius ^ 2 * ⟪spinorSMul (direction he u' y) Complex.I (c.spinor y * g y), x.2 y * g y⟫ +
        ‖c.spinor y * g y‖ ^ 2 * ∫ z, ⟪spinorSMul (direction he u' z) Complex.I
          (c.spinor z * g z), x.2 z * g z⟫ ∂frameVolume e = _
  simp only [h1, h2]
  rfl

/-- **The extended Hessian.** -/
theorem extendedHessian (hc : IsSmoothField (c.form, c.spinor)) (hx : IsSmoothField x.2) :
    MonopoleFloer.extendedHessian he u' q' (conjugatePoint he g u c)
        (conjugateExtended h.normSq_eq_one x) =
      conjugateExtended h.normSq_eq_one (MonopoleFloer.extendedHessian he u q c x) := by
  have h0 : IsSmoothField ((MonopoleFloer.toTangent e c x.2).1,
      (MonopoleFloer.toTangent e c x.2).2.2) :=
    ⟨hx.1, hx.2.sub (((MonopoleFloer.toTangent e c x.2).2.1 •
      ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2)⟩
  have h1 := h.toTangent c x.2
  have h2 := h.hessian hc h0
  have h3 : MonopoleFloer.hessian he u' q' (conjugatePoint he g u c)
        (MonopoleFloer.toTangent e (conjugatePoint he g u c) (conjugateVariation g x.2)) +
          MonopoleFloer.gaugeDirection (e := e) he u' (conjugatePoint he g u c) x.1 =
      conjugateTangent g (MonopoleFloer.hessian he u q c (MonopoleFloer.toTangent e c x.2) +
        MonopoleFloer.gaugeDirection (e := e) he u c x.1) := by
    rw [h1, h2, h.gaugeDirection, conjugateTangent_add]
  refine Prod.ext (h.gaugeFixing c x.2) (Prod.ext (congrArg Prod.fst h3 :) (funext fun y => ?_))
  have h4 : (MonopoleFloer.toTangent e (conjugatePoint he g u c)
      (conjugateVariation g x.2)).2.1 = (MonopoleFloer.toTangent e c x.2).2.1 :=
    (congrArg (fun v : Tangent Y => v.2.1) h1 :)
  have h5 := congrArg (fun v : Tangent Y => v.2.2 y) (h.blownGradient hc)
  have h6 := congrArg (fun v : Tangent Y => v.2.2 y) h3
  have h7 := congrArg (fun v : Tangent Y => v.2.1) h3
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h6 (congrArg₂ (· • ·) h7 rfl))
    (congrArg₂ (· • ·) h4 h5)).trans ?_
  have h8 (a b d : ℍ[ℝ]) (r s : ℝ) :
      a * g y + r • (b * g y) + s • (d * g y) = (a + r • b + s • d) * g y := by
    simp only [add_mul, smul_mul_assoc]
  exact h8 _ _ _ _ _

/-- The operators that lead to the complex linear part. -/
theorem deformedHessian (hc : IsSmoothField (c.form, c.spinor))
    (hx1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ x.1) (hx : IsSmoothField x.2) (s : ℝ) :
    MonopoleFloer.deformedHessian he u' q' s (conjugatePoint he g u c)
        (conjugateExtended h.normSq_eq_one x) =
      conjugateExtended h.normSq_eq_one (MonopoleFloer.deformedHessian he u q s c x) := by
  have h1 : IsSmoothField (MonopoleFloer.extendedI he u x).2 := by
    have h2 (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => x.2.1 y k :=
      contMDiff_pi_space.1 hx.1 k
    refine ⟨contMDiff_pi_space.2 fun k => ?_,
      contMDiff_spinorSMul h.contMDiff_direction contMDiff_const hx.2⟩
    fin_cases k
    exacts [contMDiff_const.mul hx1, h2 2, (h2 1).neg]
  rw [MonopoleFloer.deformedHessian, h.extendedHessian hc hx, h.extendedI, h.extendedHessian hc h1,
    h.extendedI]
  simp only [← map_smul, ← map_add, ← map_sub, MonopoleFloer.deformedHessian]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The action on paths of triples. -/
def pathEquiv : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y :=
  LinearEquiv.piCongrRight fun _ => conjugateExtended h.normSq_eq_one

/-- **The linearised equations along a path.** -/
theorem carriesPath (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) :
    CarriesPath he u q he u' q' h.pathEquiv γ (conjugatePoint he g u ∘ γ) where
  mem_weightedPaths v := by
    refine ⟨fun hv => ?_, comp_mem_weightedPaths h.normSq_eq_one h.contMDiff⟩
    have h1 := comp_mem_weightedPaths h.symm.normSq_eq_one h.symm.contMDiff hv
    have h2 : (fun t => conjugateExtended h.symm.normSq_eq_one
        (conjugateExtended h.normSq_eq_one (v t))) = v :=
      funext fun t => (conjugateExtended h.normSq_eq_one).symm_apply_apply (v t)
    exact h2 ▸ h1
  mem_evalForms l := by
    refine ⟨fun hl => ?_, comp_mem_evalForms h.symm.normSq_eq_one⟩
    have h1 := comp_mem_evalForms h.normSq_eq_one hl
    have h2 (v : ExtendedPath Y) : (fun t => conjugateExtended h.symm.normSq_eq_one
        (conjugateExtended h.normSq_eq_one (v t))) = v :=
      funext fun t => (conjugateExtended h.normSq_eq_one).symm_apply_apply (v t)
    exact (funext fun v => congrArg l (h2 v) : (fun v => l _) = l) ▸ h1
  map_shift c v := rfl
  map_extendedI v := funext fun t => (h.extendedI (v t)).symm
  map_pathOperator c s v hv := by
    funext t
    have ht : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
      contMDiff_const.prodMk contMDiff_id
    have h1 := h.deformedHessian (x := v t) (hγ (t + c)) (hv.1.comp ht)
      ⟨hv.2.1.1.comp ht, hv.2.1.2.comp ht⟩ (s t)
    refine (map_add (conjugateExtended h.normSq_eq_one) _ _).trans (congrArg₂ (· + ·) ?_ h1.symm)
    exact Prod.ext rfl (Prod.ext rfl (funext fun y =>
      (deriv_mul_right_of_normSq_eq_one (h.normSq_eq_one y) _ t).symm))

end AreConjugate

end MonopoleFloer
