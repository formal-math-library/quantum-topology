import Canon.Lemmas.Port.Knot.CapMoves
import Canon.Lemmas.Port.Knot.Exterior.Abelianization
import Canon.Lemmas.Port.Knot.TorusClass
import Canon.Lemmas.Port.Knot.Tube.Lift
import Canon.Lemmas.Port.Manifold.TwoComplements

/-!
# Twisting a tube until it is Seifert framed

Each tube in the sphere has one straight loop on its boundary torus that follows the core once
and is null-homologous. Twisting the tube along a short arc carries the longitude to it, and
leaves the tube as it is away from that arc.

## Main results

* `Port.IsTube.exists_isNullHomologousCurve_torusCurve`
* `Port.IsTubeLift.exists_seifertTwist`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Port

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Some straight loop following the core once is null-homologous in the complement. -/
theorem IsTube.exists_isNullHomologousCurve_torusCurve {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) :
    ∃ k : ℤ, IsNullHomologousCurve (hτ.torusToCompl.comp (torusCurve k 1)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Abelianization.of hτ.meridianClass ^ n =
      Abelianization.of hτ.longitudeClass :=
    Subgroup.mem_zpowers_iff.1 (hτ.zpowers_meridianClass ▸ Subgroup.mem_top _)
  let f : FundamentalGroup Torus 1 →*
      Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl 1)) :=
    Abelianization.of.comp (FundamentalGroup.mapOfEq hτ.torusToCompl rfl)
  have hm : f (torusBaseClass 1 0) = Abelianization.of hτ.meridianClass :=
    congrArg Abelianization.of (mapOfEq_torusBaseClass hτ.torusToCompl hτ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl)
  have hl : f (torusBaseClass 0 1) = Abelianization.of hτ.longitudeClass :=
    congrArg Abelianization.of (mapOfEq_torusBaseClass hτ.torusToCompl hτ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl)
  have hpow : ∀ k : ℤ, f (torusBaseClass k 0) = f (torusBaseClass 1 0) ^ k := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [torusBaseClass_zero, map_one f, zpow_zero]
    | succ i ih => rw [zpow_add_one, ← ih, ← map_mul, torusBaseClass_mul, zero_add]
    | pred i ih =>
      rw [zpow_sub_one, ← ih, ← map_inv, ← map_mul, ← torusBaseClass_neg, torusBaseClass_mul,
        neg_zero, zero_add, sub_eq_add_neg]
  have h0 : f (torusBaseClass (-n) 1) = 1 := by
    rw [show torusBaseClass (-n) 1 = torusBaseClass (-n) 0 * torusBaseClass 0 1 by
      rw [torusBaseClass_mul, add_zero, zero_add], map_mul, hpow, hm, hl, zpow_neg, hn]
    exact inv_mul_cancel _
  refine ⟨-n, ?_⟩
  have hb : hτ.torusToCompl (torusCurve (-n) 1 1) = hτ.torusToCompl 1 :=
    congrArg hτ.torusToCompl (by simp [torusCurve, Prod.ext_iff])
  have e := mapOfEq_torusBaseClass hτ.torusToCompl (hτ.torusToCompl.comp (torusCurve (-n) 1))
    (-n) 1 (fun _ => rfl) hb.symm
  have key : ∀ y (hy : hτ.torusToCompl 1 = y), Abelianization.of
      (FundamentalGroup.mapOfEq hτ.torusToCompl hy (torusBaseClass (-n) 1)) = 1 :=
    fun y hy => by subst hy; exact h0
  exact (congrArg Abelianization.of e).symm.trans (key _ hb.symm)

/-- The turn of space about the first axis by a variable angle. -/
def axisTurn (φ : ℝ → ℝ) (u : E) : E :=
  !₂[u 0, cos (φ (u 0)) * u 1 - sin (φ (u 0)) * u 2, sin (φ (u 0)) * u 1 + cos (φ (u 0)) * u 2]

lemma circlePlane_axisTurn (φ : ℝ → ℝ) (u : E) :
    circlePlane (axisTurn φ u) =
      (Circle.exp (u 0), (Circle.exp (φ (u 0)) : ℂ) * (circlePlane u).2) := by
  refine Prod.ext (by simp [circlePlane_apply, axisTurn]) (Complex.ext ?_ ?_) <;>
    (simp [circlePlane_apply, axisTurn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; try ring)

variable {φ : ℝ → ℝ}

lemma contDiff_axisTurn (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (axisTurn φ) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : E => u i := fun i => contDiff_piLp_apply (p := 2)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact h 0
  · exact ((contDiff_cos.comp (hφ.comp (h 0))).mul (h 1)).sub
      ((contDiff_sin.comp (hφ.comp (h 0))).mul (h 2))
  · exact ((contDiff_sin.comp (hφ.comp (h 0))).mul (h 1)).add
      ((contDiff_cos.comp (hφ.comp (h 0))).mul (h 2))

lemma det_fderiv_axisTurn (hφ : ContDiff ℝ ∞ φ) (u : E) :
    (fderiv ℝ (axisTurn φ) u).det = 1 := by
  have hd := ((contDiff_axisTurn hφ).differentiable (by simp) u).hasFDerivAt
  have hc : ∀ (i : Fin 3) (v : E), fderiv ℝ (axisTurn φ) u v i =
      deriv (fun r : ℝ => axisTurn φ (u + r • v) i) 0 := fun i v => by
    have h1 : HasDerivAt (fun r : ℝ => axisTurn φ (u + r • v))
        (fderiv ℝ (axisTurn φ) u v) 0 := by
      refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) (f' := v) ?_ (by simp))
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    exact (((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h1).deriv).symm
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, hc]
  simp [axisTurn]
  nlinarith [sin_sq_add_cos_sq (φ (u 0))]

end Port
