/-
Surgery on the mirror image of a framed link in the cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial

/-!
# Surgery on mirror images

If surgery on a framed link in the cube gives the cube back, so does surgery on its mirror image.

## Main results

* `StatementNotions.isSurgeryOn_mirror`.
-/

open FiniteTypeFoundations Metric Set Topology
open scoped ContDiff

noncomputable section

namespace StatementNotions

/-- The reflection of three-space that exchanges the front and the back. -/
def depthMirror : Space →ₗ[ℝ] Space where
  toFun q := !₂[q 0, -q 1, q 2]
  map_add' p q := PiLp.ext fun k => by fin_cases k <;> simp; ring
  map_smul' c q := PiLp.ext fun k => by fin_cases k <;> simp

theorem depthMirror_depthMirror (q : Space) : depthMirror (depthMirror q) = q :=
  PiLp.ext fun k => by fin_cases k <;> simp [depthMirror]

theorem depthMirror_mem_cube {q : Space} : depthMirror q ∈ standardCube ↔ q ∈ standardCube := by
  simp [standardCube, depthMirror]

/-- **The mirror image of a link on which surgery gives the cube back** is such a link. -/
theorem isSurgeryOn_mirror {k : ℕ} {S S' : FramedTangleB (0 + 0) k} (hw : S'.width = S.width)
    (hh : S'.height = S.height)
    (hc : ∀ j t, S'.circle j t = ((S.circle j t).1, -(S.circle j t).2.1, (S.circle j t).2.2))
    (hf : ∀ j t, S'.circleFrame j t =
      (-(S.circleFrame j t).1, (S.circleFrame j t).2.1, -(S.circleFrame j t).2.2))
    (h : IsSurgeryOn S emptyTangle) : IsSurgeryOn S' emptyTangle := by
  obtain ⟨K, J, ⟨-, hJ, -, -, hbox, -, hinj, -⟩, u, ν, hu, hν, hcov, hmeet, hpar, -, hglue⟩ := h
  let ρ : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap depthMirror
  have hρ q : ρ (ρ q) = q := depthMirror_depthMirror q
  have hρi : Function.Injective ρ := fun p q e => by rw [← hρ p, e, hρ]
  let J' (j : Fin k) (p : ℝ × ℂ) : Space := ρ (J j (p.1, -p.2))
  have hcore j t : boxToCube S'.toTangleB (S'.circle j t) =
      ρ (boxToCube S.toTangleB (S.circle j t)) := by
    rw [hc]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCube, ρ, depthMirror, hw, hh]
  have hframe j t : boxToCubeLinear S'.toTangleB (S'.circleFrame j t) =
      -ρ (boxToCubeLinear S.toTangleB (S.circleFrame j t)) := by
    rw [hf]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [boxToCubeLinear, ρ, depthMirror, hw, hh, neg_div]
  have hdiff j : Differentiable ℝ fun t => boxToCube S.toTangleB (S.circle j t) := by
    have := fun t => ((hJ j).2 t trivial).1
    rw [← funext this]
    exact ((hJ j).1.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const 0))
  have hderiv j t : deriv (fun t => boxToCube S'.toTangleB (S'.circle j t)) t =
      ρ (deriv (fun t => boxToCube S.toTangleB (S.circle j t)) t) := by
    rw [funext (hcore j)]
    exact (ρ.hasFDerivAt.comp_hasDerivAt t (hdiff j t).hasDerivAt).deriv
  let c : C(↥standardCube, ↥standardCube) := ⟨fun q => ⟨ρ q, depthMirror_mem_cube.2 q.2⟩,
    (ρ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcc q : c (c q) = q := Subtype.ext (hρ q)
  have hci : Function.Injective c := fun p q e => by rw [← hcc p, e, hcc]
  have hext q (hq : q ∈ cubeExterior J') : ρ q ∈ cubeExterior J := by
    refine ⟨depthMirror_mem_cube.2 hq.1, fun h => hq.2 ?_⟩
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, (p.1, -p.2), by simpa using hp, by simp [J', e, hρ]⟩
  have hext' q (hq : q ∈ cubeExterior J) : ρ q ∈ cubeExterior J' := by
    refine ⟨depthMirror_mem_cube.2 hq.1, fun h => hq.2 ?_⟩
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, (p.1, -p.2), by simpa using hp, hρi e⟩
  let m : C(cubeExterior J', cubeExterior J) := ⟨fun q => ⟨ρ q, hext q q.2⟩,
    (ρ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let τ : C(Circle × closedBall (0 : ℂ) 1, Circle × closedBall (0 : ℂ) 1) :=
    ⟨fun p => (Circle.exp Real.pi * p.1, p.2), by fun_prop⟩
  have hτ p : τ (τ p) = p := Prod.ext (by
    show Circle.exp Real.pi * (Circle.exp Real.pi * p.1) = p.1
    rw [← mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_mul]) rfl
  refine ⟨fun a => isEmptyElim a, J', ⟨fun a => isEmptyElim a, fun j => ⟨?_, fun t _ => ⟨?_, ?_⟩⟩,
    fun a => isEmptyElim a, fun a => isEmptyElim a, fun j t w hw => ⟨?_, ?_⟩,
    fun p => isEmptyElim p.1, ?_, fun a => isEmptyElim a⟩, c.comp (u.comp m),
    fun j => c.comp ((ν j).comp τ), ?_, ?_, ?_, ?_, ?_, fun q a => isEmptyElim a, ?_⟩
  · exact ρ.contDiff.comp ((hJ j).1.comp (contDiff_fst.prodMk contDiff_snd.neg))
  · show ρ (J j (t, -0)) = _
    rw [neg_zero, ((hJ j).2 t trivial).1]
    exact (hcore j t).symm
  · obtain ⟨-, a, b, ha, e⟩ := (hJ j).2 t trivial
    refine ⟨a, -b, ha, ?_⟩
    let n : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (-ContinuousLinearMap.snd ℝ ℝ ℂ)
    have h0 : n (t, 0) = (t, 0) := Prod.ext rfl neg_zero
    have hd : HasFDerivAt (J j) (fderiv ℝ (J j) (t, 0)) (n (t, 0)) := by
      rw [h0]
      exact ((hJ j).1.differentiable (by norm_num) _).hasFDerivAt
    have h1 : HasFDerivAt (J' j) (ρ.comp ((fderiv ℝ (J j) (t, 0)).comp n)) (t, 0) :=
      ρ.hasFDerivAt.comp _ (hd.comp _ n.hasFDerivAt)
    rw [h1.fderiv]
    refine Eq.trans ?_ (congrArg₂ (fun v w => a • v + -b • w) (hframe j t) (hderiv j t)).symm
    show ρ (fderiv ℝ (J j) (t, 0) (0, -1)) = _
    rw [show ((0 : ℝ), (-1 : ℂ)) = -(0, 1) from Prod.ext neg_zero.symm rfl, map_neg, e]
    simp only [map_neg, map_add, map_smul]
    module
  · obtain ⟨h0, h1, h2⟩ := (hbox j t (-w) (by rwa [norm_neg])).1
    exact ⟨h0, by rwa [← abs_neg] at h1, h2⟩
  · exact congrArg ρ (hbox j t (-w) (by rwa [norm_neg])).2
  · rintro ⟨j, t, w⟩ ⟨ht, hw⟩ ⟨j', t', w'⟩ ⟨ht', hw'⟩ e
    have := hinj (x₁ := (j, t, -w)) (x₂ := (j', t', -w')) ⟨ht, by rwa [norm_neg]⟩
      ⟨ht', by rwa [norm_neg]⟩ (hρi e)
    simpa using this
  · exact hci.comp (hu.comp fun p q e => Subtype.ext (hρi (congrArg Subtype.val e)))
  · intro p p' e
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hν (a₁ := (p.1, τ p.2)) (a₂ := (p'.1, τ p'.2)) (hci e))
    exact Prod.ext h1 ((hτ p.2).symm.trans ((congrArg τ h2).trans (hτ p'.2)))
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨q, hq⟩ | hx := eq_univ_iff_forall.1 hcov (c x)
    · refine Or.inl ⟨⟨ρ q, hext' q q.2⟩, ?_⟩
      show c (u ⟨ρ (ρ q), _⟩) = x
      simp only [hρ, Subtype.coe_eta]
      exact (congrArg c hq).trans (hcc x)
    · obtain ⟨j, p, hp⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨j, τ p, ?_⟩)
      show c (ν j (τ (τ p))) = x
      rw [hτ]
      exact (congrArg c hp).trans (hcc x)
  · exact fun q j p e => hmeet (m q) j (τ p) (hci e)
  · intro q q' e
    have h' : ρ q' ∈ modelSurface 0 0 := by
      obtain ⟨h1, h2⟩ := mem_modelSurface_zero.1 q'.2
      refine mem_modelSurface_zero.2 ⟨depthMirror_mem_cube.2 h1, fun h => h2 ?_⟩
      obtain ⟨h0, h1, h2⟩ := h
      exact ⟨h0, by rwa [← abs_neg], h2⟩
    have h := hpar (m q) ⟨ρ q', h'⟩ (congrArg ρ e)
    show c (u (m q)) = _
    rw [h]
    exact Subtype.ext (hρ q')
  · intro q j t θ e
    have h := hglue (m q) j t (θ + Real.pi) (by
      show ρ q = _
      rw [e]
      show ρ (ρ _) = _
      rw [hρ, Circle.exp_add]
      simp)
    show c (u (m q)) = c (ν j (τ _))
    rw [h]
    refine congrArg (fun z => c (ν j z)) (Prod.ext ?_ rfl)
    show Circle.exp (θ + Real.pi) = Circle.exp Real.pi * Circle.exp θ
    rw [← Circle.exp_add, add_comm]

end StatementNotions

end
