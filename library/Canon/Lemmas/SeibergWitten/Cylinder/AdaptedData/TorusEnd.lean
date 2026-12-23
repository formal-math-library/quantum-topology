/-
The ends of a manifold with torus ends in linear coordinates.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Coordinates
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes

/-!
# Torus ends in linear coordinates

An end read by the turns of two real coordinates and its own coordinate across is a collar of
every width, with the integral periods.  On it the angular forms of the two angles are the
differentials of the two coordinates.  After a linear change of the two coordinates a given
non-zero combination of these forms is the differential of the first coordinate, the collar is
positive for a given frame and the periods of the second coordinate are dense.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.endCollar`: the end in linear coordinates.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.isTorusCollar_endCollar`: it is a collar.
* `SeibergWitten.TorsionSide.TorusManifold.exists_endCoordinates`: the adapted coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold CircleLattice Module

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The universal cover of the thickened torus. -/
def torusCover (y : Fin 3 → ℝ) : Torus × ℝ :=
  ((Circle.exp (2 * Real.pi * y 0), Circle.exp (2 * Real.pi * y 1)), y 2)

/-- Its periods. -/
def torusPeriods : AddSubgroup (Fin 3 → ℝ) :=
  (AddMonoidHom.mk' (fun n : Fin 2 → ℤ => ![(n 0 : ℝ), (n 1 : ℝ), 0]) fun m n => by
    funext i
    fin_cases i <;> simp).range

theorem mem_torusPeriods {l : Fin 3 → ℝ} :
    l ∈ torusPeriods ↔ ∃ n : Fin 2 → ℤ,
      l = (n 0 : ℝ) • Pi.single 0 1 + (n 1 : ℝ) • Pi.single 1 1 := by
  refine exists_congr fun n => ⟨fun h => h.symm.trans ?_, fun h => (h.trans ?_).symm⟩ <;>
    (funext i; fin_cases i <;> simp)

theorem coe_torusCover_fst (y : Fin 3 → ℝ) :
    ((torusCover y).1.1 : ℂ) = turn (y 0) ∧ ((torusCover y).1.2 : ℂ) = turn (y 1) := by
  constructor <;> simp [torusCover, turn, Circle.coe_exp]

theorem contMDiff_torusCover : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) endModel ∞ torusCover :=
  ((contMDiff_circleExp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).contMDiff)).prodMk
    (contDiff_apply ℝ ℝ 2).contMDiff

/-- The first angle. -/
theorem contMDiff_angle_fst : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.1 : ℂ) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)

/-- The second angle. -/
theorem contMDiff_angle_snd : ContMDiff endModel 𝓘(ℝ, ℂ) ∞ fun q : Torus × ℝ => (q.1.2 : ℂ) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)

/-- The angular forms of the angles are the differentials of the coordinates. -/
theorem angularForm_torusCover (y v : Fin 3 → ℝ) :
    angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) (torusCover y)
        ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y v] = v 0 ∧
      angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) (torusCover y)
        ![mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y v] = v 1 := by
  have key : ∀ j : Fin 3, angularForm 𝓘(ℝ, Fin 3 → ℝ) (fun z : Fin 3 → ℝ => turn (z j)) y ![v] =
      v j := fun j => by
    refine (Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ)
      ((contDiff_apply ℝ ℝ (n := ∞) j).contMDiff.mdifferentiableAt (by simp)) _).trans ?_
    show mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun z : Fin 3 → ℝ => z j) y v = v j
    rw [mfderiv_eq_fderiv, (hasFDerivAt_apply j y).fderiv]
    rfl
  constructor
  · refine (angularForm_comp_mfderiv (contMDiff_angle_fst.mdifferentiableAt (by simp))
      (contMDiff_torusCover.mdifferentiableAt (by simp)) v).trans ?_
    rw [
      show (fun q : Torus × ℝ => (q.1.1 : ℂ)) ∘ torusCover = fun z => turn (z 0) from
        funext fun z => (coe_torusCover_fst z).1, key]
  · refine (angularForm_comp_mfderiv (contMDiff_angle_snd.mdifferentiableAt (by simp))
      (contMDiff_torusCover.mdifferentiableAt (by simp)) v).trans ?_
    rw [
      show (fun q : Torus × ℝ => (q.1.2 : ℂ)) ∘ torusCover = fun z => turn (z 1) from
        funext fun z => (coe_torusCover_fst z).2, key]

/-- The cover is an immersion. -/
theorem injective_mfderiv_torusCover (y : Fin 3 → ℝ) :
    Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun i => ?_
  obtain ⟨h0, h1⟩ := angularForm_torusCover y v
  have hz : ∀ η : TangentSpace endModel (torusCover y) [⋀^Fin 1]→L[ℝ] ℝ, η ![0] = 0 := fun η =>
    η.map_coord_zero 0 rfl
  rw [hv, hz] at h0 h1
  have h2 : v 2 = 0 := by
    have hc := mfderiv_comp y
      (mdifferentiableAt_snd (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓘(ℝ)) (x := torusCover y))
      (contMDiff_torusCover.mdifferentiableAt (by simp))
    rw [show Prod.snd ∘ torusCover = fun z => z 2 from rfl, mfderiv_eq_fderiv,
      (hasFDerivAt_apply 2 y).fderiv] at hc
    have h := DFunLike.congr_fun hc v
    refine h.trans ?_
    exact (congrArg (mfderiv endModel 𝓘(ℝ) Prod.snd (torusCover y)) hv).trans (map_zero _)
  fin_cases i
  exacts [h0.symm, h1.symm, h2]

namespace TorusManifold

variable (E : TorusManifold) (i : Fin E.numEnds)

/-- The end in linear coordinates. -/
def endCollar (y : Fin 3 → ℝ) : E.carrier :=
  E.torusEnd i (torusCover y)

theorem surjective_torusCover : Surjective torusCover := fun ⟨⟨a, b⟩, t⟩ => by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨r, rfl⟩ := Circle.exp_surjective b
  refine ⟨![s / (2 * Real.pi), r / (2 * Real.pi), t], ?_⟩
  simp [torusCover, mul_div_cancel₀, Real.pi_ne_zero]

theorem range_endCollar : range (E.endCollar i) = range (E.torusEnd i) :=
  Surjective.range_comp surjective_torusCover _

theorem image_endCollar (c : ℝ) :
    E.endCollar i '' {y | c ≤ y 2} = E.torusEnd i '' {p | c ≤ p.2} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨torusCover y, hy, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, rfl⟩ := surjective_torusCover p
    exact ⟨y, hp, rfl⟩

/-- **An end is a collar of every width.** -/
theorem isTorusCollar_endCollar (ℓ : ℝ) :
    IsTorusCollar (𝓡 3) (E.endCollar i) torusPeriods ℓ := by
  have hs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (E.endCollar i) :=
    (E.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover
  refine ⟨hs.contMDiffOn, fun y _ => ?_, ?_, fun y _ z _ => ?_, ?_⟩
  · have hd := (E.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp) (torusCover y)
    have hinj : Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endCollar i) y) := by
      rw [show E.endCollar i = E.torusEnd i ∘ torusCover from rfl,
        mfderiv_comp y hd (contMDiff_torusCover.mdifferentiableAt (by simp))]
      exact (((E.isLocalDiffeomorph_torusEnd i) (torusCover y)).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp (injective_mfderiv_torusCover y)
    have hgen : ∀ T : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3), Injective T → Bijective T :=
      fun T hT => ⟨hT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (T : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hT⟩
    exact hgen _ hinj
  · rintro l hl
    obtain ⟨n, rfl⟩ := mem_torusPeriods.1 hl
    simp
  · show E.torusEnd i (torusCover y) = E.torusEnd i (torusCover z) ↔ _
    rw [(E.isOpenEmbedding_torusEnd i).injective.eq_iff, mem_torusPeriods]
    simp only [torusCover, Prod.mk.injEq, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨k, hk⟩⟩, h2⟩
      refine ⟨![-m, -k], funext fun j => ?_⟩
      fin_cases j <;> simp <;> nlinarith [Real.pi_pos, hm, hk, h2]
    · rintro ⟨n, hn⟩
      have h : ∀ j, z j - y j = ((n 0 : ℝ) • Pi.single 0 1 + (n 1 : ℝ) • Pi.single 1 1 :
        Fin 3 → ℝ) j := fun j => congrFun hn j
      have e0 := h 0
      have e1 := h 1
      have e2 := h 2
      simp at e0 e1 e2
      exact ⟨⟨⟨-n 0, by push_cast; linear_combination -(2 * Real.pi) * e0⟩,
        ⟨-n 1, by push_cast; linear_combination -(2 * Real.pi) * e1⟩⟩, by linarith⟩
  · exact ⟨![Pi.single 0 1, Pi.single 1 1], by simp, fun l => mem_torusPeriods⟩

/-- **Coordinates of an end adapted to a combination of the angular forms.** -/
theorem exists_endCoordinates {e : Fin 3 → (x : E.carrier) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, C y 2 = y 2) ∧
      C (Pi.single 2 1) = Pi.single 2 1 ∧
      (∀ ℓ, IsTorusCollar (𝓡 3) (E.endCollar i ∘ C)
        (torusPeriods.map (C.symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) ℓ) ∧
      range (E.endCollar i ∘ C) = range (E.torusEnd i) ∧
      (∀ c, (E.endCollar i ∘ C) '' {y | c ≤ y 2} = E.torusEnd i '' {p | c ≤ p.2}) ∧
      (∀ y ∈ slab 1, 0 < (collarMatrix he (E.endCollar i ∘ C) y).det) ∧
      Dense (range fun k : ℤ × ℤ => C.symm ![(k.1 : ℝ), k.2, 0] 1) ∧
      ∀ y v : Fin 3 → ℝ, ∃ v' : TangentSpace endModel (torusCover (C y)),
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endCollar i ∘ C) y v =
            mfderiv endModel (𝓡 3) (E.torusEnd i) (torusCover (C y)) v' ∧
          a * angularForm endModel (fun q : Torus × ℝ => (q.1.1 : ℂ)) (torusCover (C y)) ![v'] +
            b * angularForm endModel (fun q : Torus × ℝ => (q.1.2 : ℂ)) (torusCover (C y)) ![v'] =
              v 0 := by
  have h1 := E.isTorusCollar_endCollar i 1
  obtain ⟨A, hA2, hAe, hA0, hA1, hcol, hdet, hdense⟩ := h1.exists_irrationalCoordinates
    (b := ![Pi.single 0 1, Pi.single 1 1]) (by simp) (fun l => mem_torusPeriods) hab one_pos he
  have hs : ∀ y, A.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← A.apply_symm_apply y]
    exact (hA2 _).symm
  refine ⟨A.symm, hs, A.symm_apply_eq.2 hAe.symm,
    fun ℓ => (E.isTorusCollar_endCollar i ℓ).comp_linear A hA2 hcol.exists_basis, ?_, fun c => ?_,
    hdet, hdense.mono ?_, fun y v =>
      ⟨mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (A.symm y) (A.symm v), ?_, ?_⟩⟩
  · rw [A.symm.surjective.range_comp, E.range_endCollar i]
  · rw [image_comp, ← E.image_endCollar i c]
    congr 1
    ext z
    refine ⟨?_, fun hz => ⟨A z, ?_, A.symm_apply_apply z⟩⟩
    · rintro ⟨y, hy, rfl⟩
      show c ≤ A.symm y 2
      rwa [hs]
    · show c ≤ A z 2
      rwa [hA2]
  · rintro _ ⟨l, ⟨⟨m, hm, rfl⟩, -⟩, rfl⟩
    obtain ⟨n, rfl⟩ := mem_torusPeriods.1 hm
    refine ⟨(n 0, n 1), congrArg (fun z : Fin 3 → ℝ => A z 1) ?_⟩
    funext j
    fin_cases j <;> simp
  · have hd1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) A.symm y
        (A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 A.symm.hasFDerivAt
    have hd2 := (contMDiff_torusCover.mdifferentiableAt (x := A.symm y) (by simp)).hasMFDerivAt
    have hd3 := ((E.isLocalDiffeomorph_torusEnd i).mdifferentiable (by simp)
      (torusCover (A.symm y))).hasMFDerivAt
    rw [((hd3.comp _ hd2).comp y hd1).mfderiv (f := E.endCollar i ∘ A.symm)]
    rfl
  · obtain ⟨h0, h1'⟩ := angularForm_torusCover (A.symm y) (A.symm v)
    rw [h0, h1']
    have hv : A (A.symm v) 0 = A.symm v 0 * a + A.symm v 1 * b := by
      conv_lhs => rw [pi_eq_sum_univ' (A.symm v)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hA1
      simp [map_smul, Fin.sum_univ_three, hA0, hA1, hAe]
    rw [A.apply_symm_apply] at hv
    linarith

end TorusManifold

end SeibergWitten.TorsionSide
