import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Knot.Tube.Lift
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# Twisting a tube until it is Seifert framed

Each tube in the sphere has one straight loop on its boundary torus that follows the core once
and is null-homologous. Twisting the tube along a short arc carries the longitude to it, and
leaves the tube as it is away from that arc.

## Main results

* `Canon.IsTube.exists_isNullHomologousCurve_torusCurve`
* `Canon.IsTubeLift.exists_seifertTwist`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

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

lemma axisTurn_axis (φ : ℝ → ℝ) (t : ℝ) : axisTurn φ !₂[t, 0, 0] = !₂[t, 0, 0] := by
  ext j
  fin_cases j <;> simp [axisTurn]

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

lemma IsTubeLift.comp_axisTurn {ψ : E → E} (h : IsTubeLift ψ) (hφ : ContDiff ℝ ∞ φ) {k : ℤ}
    (hp : ∀ θ, φ (θ + 2 * π) = φ θ + k * (2 * π)) : IsTubeLift (ψ ∘ axisTurn φ) := by
  refine ⟨h.contDiff.comp (contDiff_axisTurn hφ), fun u u' => (h.eq_iff _ _).trans ?_, fun u => ?_⟩
  · rw [circlePlane_axisTurn, circlePlane_axisTurn]
    simp only [Prod.ext_iff]
    refine and_congr_right fun e => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hφm : ∀ (m : ℤ) θ, Circle.exp (φ (θ + m * (2 * π))) = Circle.exp (φ θ) := by
      intro m θ
      induction m using Int.induction_on with
      | zero => simp
      | succ i ih =>
        rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * π) = θ + (i : ℤ) * (2 * π) + 2 * π by push_cast; ring,
          hp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ih]
      | pred i ih =>
        rw [← ih, show θ + ((-i : ℤ) : ℝ) * (2 * π) =
          θ + ((-i - 1 : ℤ) : ℝ) * (2 * π) + 2 * π by push_cast; ring, hp, Circle.exp_add,
          Circle.exp_int_mul_two_pi, mul_one]
    rw [hm, hφm m]
    exact mul_right_inj' (Circle.coe_ne_zero _)
  · rw [fderiv_comp u (h.contDiff.differentiable (by simp) _)
      ((contDiff_axisTurn hφ).differentiable (by simp) u)]
    show 0 < LinearMap.det ((fderiv ℝ ψ (axisTurn φ u) : E →ₗ[ℝ] E) ∘ₗ
      (fderiv ℝ (axisTurn φ) u : E →ₗ[ℝ] E))
    rw [LinearMap.det_comp]
    exact mul_pos (h.det_pos _) (by
      rw [← ContinuousLinearMap.det, det_fderiv_axisTurn hφ]; exact one_pos)

open CapMoves in
/-- A lift can be twisted outside the angles `|θ| ≤ 4π/5` so that its tube is Seifert framed. -/
theorem IsTubeLift.exists_seifertTwist {ψ : E → E} (h : IsTubeLift ψ) :
    ∃ k : ℤ, IsTubeLift (ψ ∘ axisTurn fun θ => k * (2 * π) * stair (θ / (2 * π))) ∧
      IsSeifertFramed fun p : SolidTorus =>
        tubeMap (ψ ∘ axisTurn fun θ => k * (2 * π) * stair (θ / (2 * π))) (p.1, p.2) := by
  obtain ⟨k, hk⟩ := h.isTube.exists_isNullHomologousCurve_torusCurve
  set φ : ℝ → ℝ := fun θ => k * (2 * π) * stair (θ / (2 * π))
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_stair.comp (by fun_prop))
  have hp : ∀ θ, φ (θ + 2 * π) = φ θ + k * (2 * π) := fun θ => by
    simp only [φ]
    rw [show (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 by field_simp, stair_add_one]
    ring
  have h' := h.comp_axisTurn hφ hp
  refine ⟨k, h', h'.isTube, ?_⟩
  set τ : SolidTorus → SphereThree := fun p => tubeMap ψ (p.1, p.2)
  set τ' : SolidTorus → SphereThree := fun p => tubeMap (ψ ∘ axisTurn φ) (p.1, p.2)
  have hτ' : ∀ (u : E), tubeMap (ψ ∘ axisTurn φ) (circlePlane u) =
      tubeMap ψ (Circle.exp (u 0), (Circle.exp (φ (u 0)) : ℂ) * (circlePlane u).2) := fun u => by
    rw [h'.tubeMap_circlePlane, Function.comp_apply, ← h.tubeMap_circlePlane, circlePlane_axisTurn]
  have hcore : tubeCore τ = tubeCore τ' := by
    simp only [τ, τ', h.tubeCore_eq, h'.tubeCore_eq, Function.comp_apply, axisTurn_axis]
  let congr : C(↥(tubeCore τ)ᶜ, ↥(tubeCore τ')ᶜ) := tubeComplCongr hcore
  -- the excess of the angle over that of the straight loop is periodic
  let P : Circle → ℝ := fun z => φ (Complex.arg (z : ℂ)) - k * Complex.arg (z : ℂ)
  have hper : Function.Periodic (fun θ => φ θ - k * θ) (2 * π) := fun θ => by
    simp only [hp]; ring
  have hP : ∀ θ, P (Circle.exp θ) = φ θ - k * θ := fun θ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    show φ _ - k * _ = _
    rw [hm]
    exact hper.int_mul m θ
  have hPc : Continuous P := by
    have hq : IsOpenQuotientMap Circle.exp :=
      ⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    rw [hq.isQuotientMap.continuous_iff, show P ∘ Circle.exp = fun θ => φ θ - k * θ from funext hP]
    exact hφ.continuous.sub (by fun_prop)
  let H : C(unitInterval × Circle, Torus) :=
    ⟨fun x => (x.2, Circle.exp ((x.1 : ℝ) * P x.2) * x.2 ^ k), by fun_prop⟩
  have hom : (torusCurve k 1).Homotopic
      ⟨fun z => (z, Circle.exp (P z) * z ^ k), by fun_prop⟩ :=
    ⟨⟨H, fun z => by simp [H, torusCurve], fun z => by simp [H]⟩⟩
  have hnull := (hk.of_homotopic
    ((ContinuousMap.Homotopic.refl h.isTube.torusToCompl).comp hom)).comp congr
  convert hnull using 1
  ext z : 2
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
  show tubeMap (ψ ∘ axisTurn φ) (Circle.exp θ, ((1 : Circle) : ℂ)) = tubeMap ψ (_, _)
  have e := hτ' !₂[θ, 1, 0]
  rw [show circlePlane !₂[θ, 1, 0] = (Circle.exp θ, ((1 : Circle) : ℂ)) from
    Prod.ext (by simp [circlePlane_apply]) (Complex.ext (by simp [circlePlane_apply])
      (by simp [circlePlane_apply]))] at e
  refine e.trans (congrArg _ (Prod.ext (by simp [SolidTorus.boundaryMap]) ?_))
  show _ = ((Circle.exp (P (Circle.exp θ)) * Circle.exp θ ^ k : Circle) : ℂ)
  rw [hP, ← Circle.exp_intCast_mul, ← Circle.exp_add, sub_add_cancel]
  simp

end Canon
