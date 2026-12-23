import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surgery on a unit-framed knot is surgery with coefficient `±1`

A knot with framing `ε = ±1` has the curve `μ + ε λ` as longitude, up to direction, so the result
of surgery on it as a framed link is the result of surgery with coefficient `1 / ε` on the knot.

## Main results

* `Canon.IsFramedSurgery.isReciprocalSurgery`
* `Canon.IsReciprocalGluing.isFramedSurgeryGluing`
-/

noncomputable section

open Topology Module ComplexConjugate
open scoped Manifold ContDiff

namespace Canon

attribute [local instance] finrank_real_complex_fact'

/-- The product of the disc coordinate with the point of the circle is smooth. -/
theorem contMDiff_mul_circle {f : Circle × ℂ → ℂ}
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : Circle × ℂ => f p * (p.1 : ℂ) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    (hf.prodMk_space ((contMDiff_coe_sphere (n := 1)).comp contMDiff_fst))

/-- The coordinates of the new solid torus of a unit-framed knot in those of the surgery with
coefficient `±1`; both changes are involutions. -/
def unitChange (ε : ℤˣ) :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
  if ε = 1 then
    { toFun := fun p => (p.1⁻¹, p.2 * (p.1 : ℂ))
      invFun := fun p => (p.1⁻¹, p.2 * (p.1 : ℂ))
      left_inv := fun p => by simp [mul_assoc, ← Circle.coe_mul]
      right_inv := fun p => by simp [mul_assoc, ← Circle.coe_mul]
      contMDiff_toFun := contMDiff_fst.inv.prodMk (contMDiff_mul_circle contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.inv.prodMk (contMDiff_mul_circle contMDiff_snd) }
  else
    { toFun := fun p => (p.1, conj p.2 * (p.1 : ℂ))
      invFun := fun p => (p.1, conj p.2 * (p.1 : ℂ))
      left_inv := fun p => by simp [mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
      right_inv := fun p => by simp [mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_mul_circle (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk
        (contMDiff_mul_circle (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)) }

theorem unitChange_one_apply (p : Circle × ℂ) : unitChange 1 p = (p.1⁻¹, p.2 * (p.1 : ℂ)) := by
  simp [unitChange]
  rfl

theorem unitChange_neg_one_apply (p : Circle × ℂ) :
    unitChange (-1) p = (p.1, conj p.2 * (p.1 : ℂ)) := by
  simp [unitChange, show (-1 : ℤˣ) ≠ 1 by decide]
  rfl

/-- Off the core the change carries the twist with `ε` to the exchange of the circles of the
framed tube. -/
theorem unitChange_reciprocalTwist (ε : ℤˣ) (z : Circle) {x : ℂ} (hx : x ≠ 0) :
    unitChange ε (reciprocalTwist ε (z, x)) =
      exchangeCircles (z, x * ((z ^ (-(ε : ℤ)) : Circle) : ℂ)) := by
  have hexp : ∀ w : Circle, Circle.exp (x * (w : ℂ)).arg = Circle.exp x.arg * w := fun w => by
    apply Circle.ext
    have hxn : (‖x‖ : ℂ) ≠ 0 := by simpa using hx
    have h₁ := Complex.norm_mul_exp_arg_mul_I (x * (w : ℂ))
    have h₂ := Complex.norm_mul_exp_arg_mul_I x
    rw [norm_mul, Circle.norm_coe, mul_one] at h₁
    rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
    refine mul_left_cancel₀ hxn ?_
    rw [h₁, ← mul_assoc, h₂]
  have polar : (‖x‖ : ℂ) * (Circle.exp x.arg : ℂ) = x := by
    rw [Circle.coe_exp]; exact Complex.norm_mul_exp_arg_mul_I x
  have hne : (Circle.exp x.arg : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, zpow_neg, zpow_one, reciprocalTwist, unitChange_one_apply,
      exchangeCircles, hexp, norm_mul, Circle.norm_coe, mul_one]
    refine Prod.ext (by simp [mul_comm]) ?_
    simp only [Circle.coe_mul, Circle.coe_inv]
    field_simp
    linear_combination -polar
  · simp only [Units.val_neg, Units.val_one, neg_neg, zpow_one, reciprocalTwist,
      unitChange_neg_one_apply, exchangeCircles, hexp, norm_mul, Circle.norm_coe, mul_one]
    refine Prod.ext (mul_comm _ _) ?_
    have hc : conj x = (‖x‖ : ℂ) * ((Circle.exp x.arg)⁻¹ : Circle) := by
      conv_lhs => rw [← polar]
      rw [map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
    simp only [hc, Circle.coe_mul, Circle.coe_inv]
    field_simp

/-- The changes are involutions. -/
theorem unitChange_unitChange (ε : ℤˣ) (p : Circle × ℂ) : unitChange ε (unitChange ε p) = p := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [unitChange_one_apply, mul_assoc, ← Circle.coe_mul]
  · simp [unitChange_neg_one_apply, mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]

/-- The changes keep the core. -/
theorem range_unitChange_core (ε : ℤˣ) :
    (Set.range fun z : Circle => unitChange ε (z, 0)) =
      Set.range fun z : Circle => (z, (0 : ℂ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [unitChange_one_apply, zero_mul]
    exact (inv_surjective (G := Circle)).range_comp fun z => (z, (0 : ℂ))
  · simp [unitChange_neg_one_apply]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- Surgery on a single framed knot with framing `ε = ±1` is surgery with coefficient `1 / ε`. -/
theorem IsFramedSurgery.isReciprocalSurgery {ι : Type*} [Unique ι] {T : ι → Circle × ℂ → M}
    (h : IsFramedSurgery o o' T) {ε : ℤˣ}
    (hε : IsSeifertFramedTube o (coreCircle (T default))
      fun p => T default (p.1, p.2 * ((p.1 ^ (-(ε : ℤ)) : Circle) : ℂ))) :
    IsReciprocalSurgery o o' (coreCircle (T default)) ε := by
  obtain ⟨σ, ψ, h⟩ := h
  have hU : (⋃ i, coreCircle (T i)) = coreCircle (T default) := ciSup_unique
  have hU' : (⋃ i, coreCircle (σ i)) = coreCircle (σ default) := ciSup_unique
  refine ⟨_, σ default ∘ unitChange ε, ψ,
    { tube := hε
      newTube_isOpenEmbedding :=
        (h.newTube_isOpenEmbedding _).comp (unitChange ε).toHomeomorph.isOpenEmbedding
      newTube_isLocalDiffeomorph := fun q =>
        ((unitChange ε).isLocalDiffeomorph q).comp _ _ (h.newTube_isLocalDiffeomorph _ _)
      contMDiffOn := by simpa only [hU] using h.contMDiffOn
      injOn := by simpa only [hU] using h.injOn
      image_compl := ?_
      orientation := fun p hp => h.orientation p fun i => by rwa [Unique.eq_default i]
      gluing := fun z x hx => ?_ }⟩
  · have hcore := range_unitChange_core ε
    have e : (Set.range fun z : Circle => (σ default ∘ unitChange ε) (z, 0)) =
        coreCircle (σ default) := by
      rw [coreCircle, show (fun z : Circle => (σ default ∘ unitChange ε) (z, 0)) =
        σ default ∘ fun z => unitChange ε (z, 0) from rfl, Set.range_comp, hcore, ← Set.range_comp]
      rfl
    rw [e, ← hU, h.image_compl, hU']
  · have hy : x * ((z ^ (-(ε : ℤ)) : Circle) : ℂ) ≠ 0 := mul_ne_zero hx (Circle.coe_ne_zero _)
    show ψ (T default (z, _)) = σ default (unitChange ε (reciprocalTwist ε (z, x)))
    rw [h.gluing _ z _ hy, unitChange_reciprocalTwist ε z hx]

/-- Surgery with coefficient `1 / ε` on a knot with framing `ε = ±1` is surgery on the framed
knot. -/
theorem IsReciprocalGluing.isFramedSurgeryGluing {ι : Type*} [Unique ι] {T : ι → Circle × ℂ → M}
    (hl : IsFramedLinkTubes o T) {ε : ℤˣ} {S : Circle × ℂ → N} {ψ : M → N}
    (h : IsReciprocalGluing o o' (coreCircle (T default)) ε
      (fun p => T default (p.1, p.2 * ((p.1 ^ (-(ε : ℤ)) : Circle) : ℂ))) S ψ) :
    IsFramedSurgeryGluing o o' T (fun _ => S ∘ unitChange ε) ψ := by
  have hU : (⋃ i, coreCircle (T i)) = coreCircle (T default) := ciSup_unique
  have hS : coreCircle (S ∘ unitChange ε) = Set.range fun z : Circle => S (z, 0) := by
    rw [coreCircle, show (fun z : Circle => (S ∘ unitChange ε) (z, 0)) =
      S ∘ fun z => unitChange ε (z, 0) from rfl, Set.range_comp, range_unitChange_core,
      ← Set.range_comp]
    rfl
  refine ⟨hl, fun _ => h.newTube_isOpenEmbedding.comp
      (unitChange ε).toHomeomorph.isOpenEmbedding,
    fun _ q => ((unitChange ε).isLocalDiffeomorph q).comp _ _ (h.newTube_isLocalDiffeomorph _),
    fun i j hij => absurd (Subsingleton.elim i j) hij, by simpa only [hU] using h.contMDiffOn,
    by simpa only [hU] using h.injOn, ?_, fun p hp => h.orientation p (hp default),
    fun i z x hx => ?_, fun p _ hb => absurd hb (not_isBoundaryPoint p)⟩
  · rw [hU, Set.iUnion_const, hS, h.image_compl]
  · obtain rfl := Unique.eq_default i
    have hy : x * ((z ^ (ε : ℤ) : Circle) : ℂ) ≠ 0 := mul_ne_zero hx (Circle.coe_ne_zero _)
    have e : x * ((z ^ (ε : ℤ) : Circle) : ℂ) * ((z ^ (-(ε : ℤ)) : Circle) : ℂ) = x := by
      rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
        mul_one]
    have g := h.gluing z _ hy
    simp only [e] at g
    rw [g, ← unitChange_unitChange ε (reciprocalTwist ε (z, x * ((z ^ (ε : ℤ) : Circle) : ℂ))),
      unitChange_reciprocalTwist ε z hy, e]
    rfl

end Canon

end
