import Canon.Other.Proofs.Lemmas.Knot.Tube.Capped
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image

/-!
# The glued tube

The tube of a capped knot and the half turn of another one agree over the plane `x = 0`, where
both are standard. The first over `Re z ≤ 0` and the second over `Re z ≥ 0` make one tube.

## Main results

* `Canon.IsTubeLift.turn`
* `Canon.exists_gluedLift`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open SphereThree in
/-- The half turn of the sphere in the plane of the first two coordinates. -/
def sphereHalfTurn : SphereThree ≃ₜ SphereThree where
  toFun q := mk' !₂[-q.1 0, -q.1 1, q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  invFun q := mk' !₂[-q.1 0, -q.1 1, q.1 2, q.1 3] (by simpa using sq_sum_eq_one q)
  left_inv q := by ext i; fin_cases i <;> simp [mk']
  right_inv q := by ext i; fin_cases i <;> simp [mk']
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

lemma sphereHalfTurn_val (q : SphereThree) :
    (sphereHalfTurn q).1 = !₂[-q.1 0, -q.1 1, q.1 2, q.1 3] := rfl

lemma sphereHalfTurn_sphereHalfTurn (q : SphereThree) :
    sphereHalfTurn (sphereHalfTurn q) = q :=
  sphereHalfTurn.left_inv q

/-- The half turn of space about the third axis. -/
def spaceHalfTurn : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun p => !₂[-p 0, -p 1, p 2]
    map_add' := fun p q => by ext j; fin_cases j <;> simp [add_comm]
    map_smul' := fun c p => by ext j; fin_cases j <;> simp }

lemma spaceHalfTurn_apply (p : E) : spaceHalfTurn p = !₂[-p 0, -p 1, p 2] := rfl

lemma det_spaceHalfTurn : spaceHalfTurn.det = 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceHalfTurn]

lemma injective_spaceHalfTurn : Function.Injective spaceHalfTurn := fun p q h => by
  have h' := congrArg spaceHalfTurn h
  simpa [spaceHalfTurn_apply, PiLp.ext_iff, Fin.forall_fin_succ] using h'

lemma toSphereThree_spaceHalfTurn (p : E) :
    toSphereThree (spaceHalfTurn p) = sphereHalfTurn (toSphereThree p) := by
  have h : sqLength (spaceHalfTurn p) = sqLength p := by simp [sqLength, spaceHalfTurn_apply]
  ext i
  fin_cases i <;> simp [toSphereThree, SphereThree.mk', sphereHalfTurn_val, h] <;>
    simp [spaceHalfTurn_apply, neg_div]

/-- The point opposite to `z` on the circle. -/
lemma exp_pi_mul_coe (z : Circle) : ((Circle.exp π * z : Circle) : ℂ) = -(z : ℂ) := by
  simp [Circle.coe_exp]

/-- The parameter shifted by half a turn. -/
def halfShift (u : E) : E := u + !₂[π, 0, 0]

lemma circlePlane_halfShift (u : E) :
    circlePlane (halfShift u) = (Circle.exp π * Circle.exp (u 0), (circlePlane u).2) := by
  simp [circlePlane_apply, halfShift, ← Circle.exp_add, add_comm]

/-- A lift turned half a turn, with the parameter shifted to follow. -/
def turnLift (ψ : E → E) : E → E := fun u => spaceHalfTurn (ψ (halfShift u))

theorem IsTubeLift.turn {ψ : E → E} (h : IsTubeLift ψ) : IsTubeLift (turnLift ψ) := by
  refine ⟨spaceHalfTurn.contDiff.comp (h.contDiff.comp (contDiff_id.add contDiff_const)),
    fun u u' => ?_, fun u => ?_⟩
  · rw [turnLift, turnLift, injective_spaceHalfTurn.eq_iff, h.eq_iff, circlePlane_halfShift,
      circlePlane_halfShift]
    simp [Prod.ext_iff, circlePlane_apply]
  · have hd : HasFDerivAt (turnLift ψ) (spaceHalfTurn.comp (fderiv ℝ ψ (halfShift u))) u := by
      have h1 : HasFDerivAt halfShift (ContinuousLinearMap.id ℝ E) u :=
        (hasFDerivAt_id u).add_const _
      refine spaceHalfTurn.hasFDerivAt.comp u ?_
      simpa [Function.comp_def] using
        (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp u h1
    rw [hd.fderiv]
    show 0 < LinearMap.det ((spaceHalfTurn : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ ψ (halfShift u) : E →ₗ[ℝ] E))
    rw [LinearMap.det_comp]
    exact mul_pos (by rw [← ContinuousLinearMap.det, det_spaceHalfTurn]; exact one_pos)
      (h.det_pos _)

lemma IsTubeLift.tubeMap_turn {ψ : E → E} (h : IsTubeLift ψ) (z : Circle) (w : ℂ) :
    tubeMap (turnLift ψ) (z, w) = sphereHalfTurn (tubeMap ψ (Circle.exp π * z, w)) := by
  obtain ⟨u, hu⟩ := surjective_circlePlane (z, w)
  obtain ⟨hz, hw⟩ : (circlePlane u).1 = z ∧ (circlePlane u).2 = w :=
    ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  rw [← hu, h.turn.tubeMap_circlePlane, turnLift, toSphereThree_spaceHalfTurn,
    ← h.tubeMap_circlePlane, circlePlane_halfShift]
  rw [← hw, show z = Circle.exp (u 0) from hz.symm]

/-- Where a tube map is standard, so is its lift in the chart. -/
lemma IsTubeLift.eq_standardTubeChart {ψ : E → E} (h : IsTubeLift ψ) {η : ℝ}
    (hs : ∀ (z : Circle) w, -(1 / 4) ≤ (z : ℂ).re →
      tubeMap ψ (z, w) = standardTubeMap (z, discShrink η w))
    {u : E} (hu : -(1 / 4) ≤ cos (u 0)) : ψ u = standardTubeChart (axisShrink η u) := by
  have e := h.tubeMap_circlePlane u
  rw [circlePlane_apply, hs _ _ (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hu)]
    at e
  rw [← ofSphereThree_toSphereThree (ψ u), ← e, standardTubeChart]
  refine congrArg _ (congrArg _ ?_)
  simp [axisShrink]

/-- The tube of a capped knot over `Re z ≤ 0` and the half turn of that of another over
`Re z ≥ 0` form a tube. -/
theorem exists_gluedLift {ψA ψC : E → E} (hA : IsTubeLift ψA) (hC : IsTubeLift ψC) {η c : ℝ}
    (hc : 0 < c)
    (hsA : ∀ (z : Circle) w, -(1 / 4) ≤ (z : ℂ).re →
      tubeMap ψA (z, w) = standardTubeMap (z, discShrink η w))
    (hsC : ∀ (z : Circle) w, -(1 / 4) ≤ (z : ℂ).re →
      tubeMap ψC (z, w) = standardTubeMap (z, discShrink η w))
    (hnA : ∀ (z : Circle) w, (z : ℂ).re < -(1 / 4) → (tubeMap ψA (z, w)).1 0 ≤ -c)
    (hnC : ∀ (z : Circle) w, (z : ℂ).re < -(1 / 4) → (tubeMap ψC (z, w)).1 0 ≤ -c) :
    ∃ ψ : E → E, IsTubeLift ψ ∧
      (∀ (z : Circle) w, (z : ℂ).re ≤ 0 → tubeMap ψ (z, w) = tubeMap ψA (z, w) ∧
        (tubeMap ψ (z, w)).1 0 ≤ 0) ∧
      ∀ (z : Circle) w, 0 ≤ (z : ℂ).re → tubeMap ψ (z, w) = tubeMap (turnLift ψC) (z, w) ∧
        0 ≤ (tubeMap ψ (z, w)).1 0 ∧ (0 < (z : ℂ).re → 0 < (tubeMap ψ (z, w)).1 0) := by
  classical
  set ψB := turnLift ψC
  have hB : IsTubeLift ψB := hC.turn
  let ψ : E → E := fun u => if cos (u 0) ≤ 0 then ψA u else ψB u
  have hagree : ∀ u : E, -(1 / 4) ≤ cos (u 0) → cos (u 0) ≤ 1 / 4 → ψA u = ψB u := by
    intro u h1 h2
    have h3 : -(1 / 4) ≤ cos (halfShift u 0) := by
      simp [halfShift, cos_add_pi]; linarith
    rw [hA.eq_standardTubeChart hsA h1, show ψB u = spaceHalfTurn (ψC (halfShift u)) from rfl,
      hC.eq_standardTubeChart hsC h3, standardTubeChart_eq, standardTubeChart_eq,
      spaceHalfTurn_apply]
    ext j
    fin_cases j <;> simp [axisShrink, halfShift, cos_add_pi, sin_add_pi, neg_div]
  have hevA : ∀ u : E, cos (u 0) < 1 / 4 → ψ =ᶠ[𝓝 u] ψA := fun u hu => by
    have hc' : Continuous fun u : E => cos (u 0) := by fun_prop
    filter_upwards [(hc'.tendsto u).eventually_lt_const hu] with v hv
    by_cases h : cos (v 0) ≤ 0
    · exact if_pos h
    · rw [show ψ v = ψB v from if_neg h, hagree v (by linarith) hv.le]
  have hevB : ∀ u : E, 0 < cos (u 0) → ψ =ᶠ[𝓝 u] ψB := fun u hu => by
    have hc' : Continuous fun u : E => cos (u 0) := by fun_prop
    filter_upwards [(hc'.tendsto u).eventually_const_lt hu] with v hv
    exact if_neg hv.not_ge
  have hor : ∀ u : E, ψ =ᶠ[𝓝 u] ψA ∨ ψ =ᶠ[𝓝 u] ψB := fun u => by
    by_cases h : cos (u 0) ≤ 0
    exacts [.inl (hevA u (by linarith)), .inr (hevB u (not_le.1 h))]
  have hcoord : ∀ {φ : E → E}, IsTubeLift φ → ∀ u : E,
      tubeMap φ (circlePlane u) = toSphereThree (φ u) := fun hφ u => hφ.tubeMap_circlePlane u
  have hneg : ∀ u : E, cos (u 0) ≤ 0 → (toSphereThree (ψA u)).1 0 ≤ 0 := fun u hu => by
    have hre : ((Circle.exp (u 0) : Circle) : ℂ).re = cos (u 0) := by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [← hcoord hA, circlePlane_apply]
    rcases lt_or_ge (cos (u 0)) (-(1 / 4)) with h | h
    · linarith [hnA _ (⟨u 1, u 2⟩ : ℂ) (hre ▸ h)]
    · rw [hsA _ _ (hre ▸ h)]
      simpa [standardTubeMap, SphereThree.mk', hre] using
        div_nonpos_of_nonpos_of_nonneg hu (sqrt_nonneg _)
  have hpos : ∀ u : E, 0 ≤ cos (u 0) → 0 ≤ (toSphereThree (ψB u)).1 0 ∧
      (0 < cos (u 0) → 0 < (toSphereThree (ψB u)).1 0) := fun u hu => by
    have hre : ((Circle.exp π * Circle.exp (u 0) : Circle) : ℂ).re = -cos (u 0) := by
      rw [exp_pi_mul_coe]
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [← hcoord hB, circlePlane_apply, hC.tubeMap_turn, sphereHalfTurn_val]
    simp only [Matrix.cons_val_zero, Left.nonneg_neg_iff, Left.neg_pos_iff]
    rcases lt_or_ge (-cos (u 0)) (-(1 / 4)) with h | h
    · have := hnC _ (⟨u 1, u 2⟩ : ℂ) (hre ▸ h)
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [hsC _ _ (hre ▸ h)]
      simp only [standardTubeMap, SphereThree.mk', PiLp.toLp_apply, Matrix.cons_val_zero, hre]
      exact ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _),
        fun h' => div_neg_of_neg_of_pos (by linarith) (sqrt_pos.2 (one_add_normSq_pos _))⟩
  have hlift : IsTubeLift ψ := by
    refine ⟨contDiff_iff_contDiffAt.2 fun u => ?_, fun u u' => ?_, fun u => ?_⟩
    · rcases hor u with h | h
      exacts [hA.contDiff.contDiffAt.congr_of_eventuallyEq h,
        hB.contDiff.contDiffAt.congr_of_eventuallyEq h]
    · constructor
      · intro e
        by_cases h : cos (u 0) ≤ 0 <;> by_cases h' : cos (u' 0) ≤ 0
        · exact (hA.eq_iff u u').1 (by simpa [ψ, h, h'] using e)
        · have e' : ψA u = ψB u' := by simpa [ψ, h, h'] using e
          have := hneg u h
          rw [e'] at this
          exact absurd this ((hpos u' (not_le.1 h').le).2 (not_le.1 h')).not_ge
        · have e' : ψB u = ψA u' := by simpa [ψ, h, h'] using e
          have := hneg u' h'
          rw [← e'] at this
          exact absurd this ((hpos u (not_le.1 h).le).2 (not_le.1 h)).not_ge
        · exact (hB.eq_iff u u').1 (by simpa [ψ, h, h'] using e)
      · intro e
        have hu : cos (u 0) = cos (u' 0) := by
          have := congrArg (fun p : Circle × ℂ => (p.1 : ℂ).re) e
          simpa [circlePlane_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
        by_cases h : cos (u 0) ≤ 0
        · simpa [ψ, h, hu ▸ h] using (hA.eq_iff u u').2 e
        · simpa [ψ, h, hu ▸ h] using (hB.eq_iff u u').2 e
    · rcases hor u with h | h <;> rw [h.fderiv_eq]
      exacts [hA.det_pos u, hB.det_pos u]
  refine ⟨ψ, hlift, fun z w hz => ?_, fun z w hz => ?_⟩ <;>
    obtain ⟨u, hu⟩ := surjective_circlePlane (z, w) <;>
    have hre : (z : ℂ).re = cos (u 0) := by
      rw [← show (circlePlane u).1 = z from congrArg Prod.fst hu]
      simp [circlePlane_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · rw [← hu, hcoord hlift, hcoord hA, show ψ u = ψA u from if_pos (hre ▸ hz)]
    exact ⟨rfl, hneg u (hre ▸ hz)⟩
  · have e : ψ u = ψB u := by
      by_cases h : cos (u 0) ≤ 0
      · rw [show ψ u = ψA u from if_pos h]
        exact hagree u (by linarith) (by linarith)
      · exact if_neg h
    rw [← hu, hcoord hlift, hcoord hB, e, hre]
    exact ⟨rfl, (hpos u (hre ▸ hz)).1, (hpos u (hre ▸ hz)).2⟩

/-- Starting a Seifert-framed tube at another point keeps it Seifert framed. -/
theorem IsSeifertFramed.shift {X : Type} [TopologicalSpace X] {τ : SolidTorus → X}
    (hs : IsSeifertFramed τ) (θ : ℝ) :
    IsSeifertFramed fun p : SolidTorus => τ (Circle.exp θ * p.1, p.2) := by
  obtain ⟨hτ, hnull⟩ := hs
  set τ' : SolidTorus → X := fun p => τ (Circle.exp θ * p.1, p.2)
  have hτ' : IsTube τ' := by
    obtain ⟨f, hf, hfτ⟩ := hτ
    refine ⟨f ∘ Prod.map (Circle.exp θ * ·) id, hf.comp ?_, fun p => ?_⟩
    · exact ((Homeomorph.mulLeft (Circle.exp θ)).prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding
    · exact hfτ _
  have hcore : tubeCore τ = tubeCore τ' :=
    ((mul_left_surjective (Circle.exp θ)).range_comp fun z => τ (SolidTorus.core z)).symm
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun x => Circle.exp ((x.1 : ℝ) * θ) * x.2, by fun_prop⟩
  let g : C(Circle, Circle) := ⟨fun z => Circle.exp θ * z, by fun_prop⟩
  have hom : (ContinuousMap.id Circle).Homotopic g :=
    ⟨⟨H, fun z => by simp [H], fun z => by simp [H, g]⟩⟩
  have hn := (hnull.of_homotopic ((ContinuousMap.Homotopic.refl hτ.longitudeLoop).comp hom)).comp
    (tubeComplCongr hcore)
  exact ⟨hτ', hn⟩

/-- Turning a Seifert-framed tube keeps it Seifert framed. -/
theorem IsTubeLift.isSeifertFramed_turn {ψ : E → E} (h : IsTubeLift ψ)
    (hs : IsSeifertFramed fun p : SolidTorus => tubeMap ψ (p.1, p.2)) :
    IsSeifertFramed fun p : SolidTorus => tubeMap (turnLift ψ) (p.1, p.2) := by
  have e : (fun p : SolidTorus => tubeMap (turnLift ψ) (p.1, p.2)) =
      fun p : SolidTorus => (sphereHalfTurn ∘ fun q : SolidTorus => tubeMap ψ (q.1, q.2))
        (Circle.exp π * p.1, p.2) :=
    funext fun p => h.tubeMap_turn p.1 p.2
  rw [e]
  exact (hs.homeomorph_comp sphereHalfTurn).shift π

end Canon
