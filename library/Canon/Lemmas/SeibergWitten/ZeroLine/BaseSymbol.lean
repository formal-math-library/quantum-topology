/-
The symbol of the linearised equations near a line of zeros in dimension four.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseTerms
import Canon.Lemmas.SeibergWitten.ZeroLine.Region
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSymbol

/-!
# The symbol of the linearised equations in dimension four

Near a line of zeros the linearised equations on a product of two planes are a system of Dirac type.
In the second direction of the first plane and in those of the second plane the derivatives enter as
in the static equations.

## Main definition

* `SeibergWitten.ZeroLine.pairHessian`: the linearised equations, for a pair.

## Main results

* `SeibergWitten.ZeroLine.pairHessian_eq`: the linearised equations in these letters.
* `SeibergWitten.ZeroLine.norm_pairHessian_smul_sub_le`: the product rule.
* `SeibergWitten.ZeroLine.pairHessian_halfTurn`: the half turn.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {g : ℂ → ℂ → ℝ} {p : ℂ × ℂ}
  {V W : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

/-- The linearised equations on the product of two planes, for a pair. -/
abbrev pairHessian (κ : ℝ) (m : ℂ) (g : ℂ → ℂ → ℝ)
    (V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (p : ℂ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  baseHessian κ m g (fun b z => (V (b, z)).fst) (fun b z => (V (b, z)).snd) p.1 p.2

/-- **The linearised equations** as a system of Dirac type. -/
theorem pairHessian_eq (g : ℂ → ℂ → ℝ) (hV : DifferentiableAt ℝ V p) : pairHessian κ m g V p =
    fderiv ℝ V p (1, 0) + staticSymbol 0 (fderiv ℝ V p (I, 0)) +
      staticSymbol 1 (fderiv ℝ V p (0, 1)) + staticSymbol 2 (fderiv ℝ V p (0, I)) +
        staticMass κ m (g p.1) p.2 (V p) := by
  have h1 : HasFDerivAt (fun b => V (b, p.2)) _ p.1 :=
    HasFDerivAt.comp (f := fun b => (b, p.2)) p.1 hV.hasFDerivAt (hasFDerivAt_prodMk_left p.1 p.2)
  have h2 : HasFDerivAt (fun z => V (p.1, z)) _ p.2 :=
    HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hV.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] F) (v : ℂ) :
      fderiv ℝ (fun b => L (V (b, p.2))) p.1 v = L (fderiv ℝ V p (v, 0)) ∧
        fderiv ℝ (fun z => L (V (p.1, z))) p.2 v = L (fderiv ℝ V p (0, v)) :=
    ⟨congrArg (· v) (L.hasFDerivAt.comp p.1 h1).fderiv,
      congrArg (· v) (L.hasFDerivAt.comp p.2 h2).fderiv⟩
  have hf1 (v : ℂ) : fderiv ℝ (fun b => (V (b, p.2)).fst) p.1 v = (fderiv ℝ V p (v, 0)).fst :=
    (hL (WithLp.fstL 2 ℝ _ _) v).1
  have hs1 (v : ℂ) : fderiv ℝ (fun b => (V (b, p.2)).snd) p.1 v = (fderiv ℝ V p (v, 0)).snd :=
    (hL (WithLp.sndL 2 ℝ _ _) v).1
  have hf (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (V (p.1, z)).fst i) p.2 v = (fderiv ℝ V p (0, v)).fst i :=
    (hL (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _)) v).2
  have hs (i : Fin 2) (v : ℂ) :
      fderiv ℝ (fun z => (V (p.1, z)).snd i) p.2 v = (fderiv ℝ V p (0, v)).snd i :=
    (hL (((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)) v).2
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;>
    simp [pairHessian, baseHessian, staticMass, staticSymbol, hessian, hessianFirst, hessianSecond,
      adjointLinearised, linearised, bracketFirst, dbar, del, wirtinger, wirtingerBar, hf, hs, hf1,
        hs1] <;> ring

theorem pairHessian_add (g : ℂ → ℂ → ℝ) (hV : DifferentiableAt ℝ V p)
    (hW : DifferentiableAt ℝ W p) :
    pairHessian κ m g (fun p => V p + W p) p = pairHessian κ m g V p + pairHessian κ m g W p := by
  rw [pairHessian_eq g (hV.fun_add hW), pairHessian_eq g hV, pairHessian_eq g hW,
    fderiv_fun_add hV hW]
  simp only [_root_.add_apply, map_add]
  abel

/-- **The product rule** for the linearised equations. -/
theorem norm_pairHessian_smul_sub_le (g : ℂ → ℂ → ℝ) {φ : ℂ × ℂ → ℝ}
    (hφ : DifferentiableAt ℝ φ p) (hV : DifferentiableAt ℝ V p) :
    ‖pairHessian κ m g (fun q => φ q • V q) p - φ p • pairHessian κ m g V p‖ ≤
      4 * ‖fderiv ℝ φ p‖ * ‖V p‖ := by
  have h1 (v : ℂ × ℂ) : fderiv ℝ (fun q => φ q • V q) p v =
      φ p • fderiv ℝ V p v + fderiv ℝ φ p v • V p := by
    rw [fderiv_fun_smul hφ hV]
    simp
  have h2 : pairHessian κ m g (fun q => φ q • V q) p - φ p • pairHessian κ m g V p =
      fderiv ℝ φ p (1, 0) • V p + fderiv ℝ φ p (I, 0) • staticSymbol 0 (V p) +
        fderiv ℝ φ p (0, 1) • staticSymbol 1 (V p) +
          fderiv ℝ φ p (0, I) • staticSymbol 2 (V p) := by
    rw [pairHessian_eq g (hφ.fun_smul hV), pairHessian_eq g hV]
    simp only [h1, map_add, map_smul, smul_add]
    abel
  have h3 (v : ℂ × ℂ) (hv : ‖v‖ ≤ 1)
      {a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} (ha : ‖a‖ = ‖V p‖) :
      ‖fderiv ℝ φ p v • a‖ ≤ ‖fderiv ℝ φ p‖ * ‖V p‖ := by
    rw [norm_smul, ha]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ φ p).le_of_opNorm_le_of_le le_rfl hv).trans_eq
      (mul_one _)) (norm_nonneg _)
  rw [h2]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (h3 (1, 0) (by simp) rfl)
    (h3 (I, 0) (by simp) (norm_staticSymbol _ 0))) (h3 (0, 1) (by simp) (norm_staticSymbol _ 1)))
      (h3 (0, I) (by simp) (norm_staticSymbol _ 2))).trans_eq ?_
  ring

theorem norm_halfTurn (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖halfTurn a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [halfTurn]

theorem halfTurn_halfTurn (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    halfTurn (halfTurn a) = a :=
  ext_parts (fun i => by simp [halfTurn]) fun i => by simp [halfTurn]

/-- The linearised equations do not change under **the half turn** of the second plane. -/
theorem pairHessian_halfTurn (hg : ∀ b z, g b (-z) = g b z)
    (hV : DifferentiableAt ℝ V (p.1, -p.2)) :
    pairHessian κ m g (fun q => halfTurn (V (q.1, -q.2))) p =
      halfTurn (pairHessian κ m g V (p.1, -p.2)) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => (q.1, -q.2)) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (-ContinuousLinearMap.snd ℝ ℂ ℂ)) p := hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => halfTurn (V (q.1, -q.2))) _ p :=
    halfTurn.hasFDerivAt.comp p (HasFDerivAt.comp (f := fun q : ℂ × ℂ => (q.1, -q.2)) p
      hV.hasFDerivAt h1)
  have h3 (b z : ℂ) : fderiv ℝ (fun q : ℂ × ℂ => halfTurn (V (q.1, -q.2))) p (b, z) =
      halfTurn (fderiv ℝ V (p.1, -p.2) (b, -z)) := congrArg (· (b, z)) h2.fderiv
  have h4 (z : ℂ) : fderiv ℝ (fun q : ℂ × ℂ => halfTurn (V (q.1, -q.2))) p (0, z) =
      -halfTurn (fderiv ℝ V (p.1, -p.2) (0, z)) := by
    rw [h3, ← map_neg, ← map_neg, Prod.neg_mk, neg_zero]
  have h5 := staticMass_halfTurn (κ := κ) (m := m) (V (p.1, -p.2)) (hg p.1) (-p.2)
  rw [neg_neg] at h5
  rw [pairHessian_eq g h2.differentiableAt, pairHessian_eq g hV, h4, h4, h3, h3, neg_zero, h5]
  simp [staticSymbol_halfTurn]

/-- The two parts of a smooth pair. -/
theorem contDiff_parts (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => (V (p.1, p.2)).fst) ∧
      ContDiff ℝ ∞ fun p : ℂ × ℂ => (V (p.1, p.2)).snd :=
  ⟨(WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV,
    (WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).contDiff.comp hV⟩

theorem contDiff_pairHessian (hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2)
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (pairHessian κ m g V) := by
  obtain ⟨hx, hy⟩ := contDiff_parts hV
  have h1 := fun v : ℂ => contDiff_baseDeriv (x := fun b z => (V (b, z)).fst) hx v
  have h2 := fun v : ℂ => contDiff_baseDeriv (x := fun b z => (V (b, z)).snd) hy v
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.contDiff.comp (((h1 1).add ((h1 I).const_smul I)).prodMk
      ((h2 1).sub ((h2 I).const_smul I)))).add
        (contDiff_hessian_family (x := fun b z => (V (b, z)).fst)
          (y := fun b z => (V (b, z)).snd) hg hx hy)

theorem pairHessian_eq_zero (g : ℂ → ℂ → ℝ) (hp : p ∉ tsupport V) :
    pairHessian κ m g V p = 0 := by
  rw [pairHessian_eq g ((differentiableAt_const 0).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.1 hp)), fderiv_of_notMem_tsupport ℝ hp,
    image_eq_zero_of_notMem_tsupport hp]
  simp

theorem hasCompactSupport_pairHessian (g : ℂ → ℂ → ℝ) (hV : HasCompactSupport V) :
    HasCompactSupport (pairHessian κ m g V) :=
  .of_support_subset_isCompact hV fun _ hp => by_contra fun h => hp (pairHessian_eq_zero g h)

end SeibergWitten.ZeroLine
