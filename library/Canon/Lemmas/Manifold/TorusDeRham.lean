/-
Closed one-forms on the flat torus.
-/
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# Closed one-forms on the flat torus

The first de Rham cohomology of the flat torus of dimension `d`, with coefficients in a complete
normed space `V`, is the space of one-forms with constant coefficients: every smooth closed
one-form is the sum of a form with constant coefficients and of the derivative of a smooth
function, and a form with constant coefficients is the derivative of a function only if it is
zero.

## Main definitions

* `Manifold.FlatTorus.constForm c`: the one-form `∑ i, c i dxᵢ` with constant coefficients.

## Main results

* `ContDiff.exists_fderiv_eq_of_symmetric`: the Poincaré lemma for smooth closed one-forms on a
  normed space.
* `Manifold.FlatTorus.exists_eq_const_add_extDeriv`: the decomposition of a closed one-form.
* `Manifold.FlatTorus.eq_zero_of_forall_eq_extDeriv`: a form with constant coefficients that is
  the derivative of a function is zero.
* `Manifold.FlatTorus.isSmoothForm_constForm`, `Manifold.FlatTorus.extDeriv_constForm`: the
  forms with constant coefficients are smooth and closed.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-- A smooth closed one-form on a normed space, given as a map `σ` into continuous linear maps
whose derivative is symmetric, has a smooth primitive. -/
theorem ContDiff.exists_fderiv_eq_of_symmetric {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {σ : E → E →L[ℝ] V} (hσ : ContDiff ℝ ∞ σ)
    (hsymm : ∀ a x y, fderiv ℝ σ a x y = fderiv ℝ σ a y x) :
    ∃ F : E → V, ContDiff ℝ ∞ F ∧ ∀ a, fderiv ℝ F a = σ a := by
  obtain ⟨F, hF⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hσ.differentiable (by simp)).differentiableOn (fun a _ x y => hsymm a x y)
  have hfd : fderiv ℝ F = σ := funext fun a => (hF a (mem_univ a)).fderiv
  exact ⟨F, contDiff_infty_iff_fderiv.mpr
    ⟨fun a => (hF a (mem_univ a)).differentiableAt, hfd ▸ hσ⟩, fun a => congrFun hfd a⟩

/-- If the derivative of `F` takes the same value at `x + n` and at `x`, for every `x`, the
difference `F (x + n) - F x` does not depend on `x`. -/
theorem Differentiable.apply_add_sub_eq_of_fderiv_eq {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V}
    (hF : Differentiable ℝ F) {n : E} (hn : ∀ x, fderiv ℝ F (x + n) = fderiv ℝ F x) (x : E) :
    F (x + n) - F x = F n - F 0 := by
  have hG : Differentiable ℝ fun x => F (x + n) - F x :=
    (hF.comp (differentiable_id.add_const n)).sub hF
  have hG0 : ∀ x, fderiv ℝ (fun x => F (x + n) - F x) x = 0 := by
    intro x
    have h1 : DifferentiableAt ℝ (fun x => F (x + n)) x :=
      (hF (x + n)).comp x (differentiableAt_id.add_const n)
    rw [fderiv_fun_sub h1 (hF x), fderiv_comp_add_right, hn, sub_self]
  have := is_const_of_fderiv_eq_zero hG hG0 x 0
  simpa using this

namespace Manifold.FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function on `ℝᵈ` that is periodic of period one in each coordinate takes the same value
at two points with the same image in the torus. -/
theorem eq_of_proj_eq_of_forall_add_single {α : Type*} {g : EuclideanSpace ℝ (Fin d) → α}
    (hg : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      g (x + EuclideanSpace.single i (1 : ℝ)) = g x)
    {x y : EuclideanSpace ℝ (Fin d)} (h : proj x = proj y) : g x = g y := by
  let P : AddSubgroup (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {v | ∀ x, g (x + v) = g x}
      add_mem' := fun {a b} ha hb x => by rw [← add_assoc, hb, ha]
      zero_mem' := fun x => by rw [add_zero]
      neg_mem' := fun {a} ha x => by
        have := ha (x + -a)
        rw [add_assoc, neg_add_cancel, add_zero] at this
        exact this.symm }
  have hmem : y - x ∈ P := by
    choose n hn using proj_eq_proj_iff.mp h
    have hsum : y - x = ∑ i, n i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp only [PiLp.sub_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
      simp [hn j]
    rw [hsum]
    exact P.sum_mem fun i _ => P.zsmul_mem (hg i) (n i)
  have := hmem x
  rw [add_sub_cancel] at this
  exact this.symm

/-- Every smooth closed one-form on the flat torus, with values in a complete space, is the sum
of a form with constant coefficients and of the derivative of a smooth function. -/
theorem exists_eq_const_add_extDeriv [CompleteSpace V]
    {η : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin 1]→L[ℝ] V}
    (hη : IsSmoothForm (𝓡 d) η) (hd : Manifold.extDeriv (𝓡 d) η = 0) :
    ∃ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] V) (f : FlatTorus d → V),
      ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f ∧
      ∀ (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)), η q ![v] = L v +
        Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q)) q
          ![v] := by
  have hsm : ContDiff ℝ ∞ (pullback η) := (isSmoothForm_iff η).mp hη
  have hcl : _root_.extDeriv (pullback η) = 0 := by
    rw [← pullback_extDeriv, hd]
    rfl
  -- the form as a map into continuous linear maps
  set Λ : (EuclideanSpace ℝ (Fin d) →L[ℝ] V) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] V) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) with hΛ
  set σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] V :=
    fun z => Λ.symm (pullback η z) with hσ
  have hσsm : ContDiff ℝ ∞ σ := Λ.symm.contDiff.comp hsm
  have hΛσ : ∀ z, Λ (σ z) = pullback η z := fun z => Λ.apply_symm_apply _
  have hsymm : ∀ z x y, fderiv ℝ σ z x y = fderiv ℝ σ z y x := by
    intro z x y
    have h0 : _root_.extDeriv (pullback η) z ![x, y] = 0 := by
      rw [hcl]
      rfl
    rw [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two] at h0
    have e : ∀ u w, fderiv ℝ σ z u w = fderiv ℝ (pullback η) z u ![w] := by
      intro u w
      have h1 : fderiv ℝ σ z = (Λ.symm : (EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] V) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] V)).comp (fderiv ℝ (pullback η) z) :=
        Λ.symm.comp_fderiv
      rw [h1]
      change fderiv ℝ (pullback η) z u (fun _ => w) = fderiv ℝ (pullback η) z u ![w]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [e, e]
    have r0 : Fin.removeNth (0 : Fin 2) ![x, y] = ![y] := by
      funext i
      fin_cases i
      rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by
      funext i
      fin_cases i
      rfl
    rw [r0, r1] at h0
    have h2 : fderiv ℝ (pullback η) z x ![y] + -(fderiv ℝ (pullback η) z y ![x]) = 0 := by
      simpa using h0
    exact add_neg_eq_zero.mp h2
  obtain ⟨F, hFsm, hFd⟩ := hσsm.exists_fderiv_eq_of_symmetric hsymm
  have hFdiff : Differentiable ℝ F := hFsm.differentiable (by simp)
  have hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ F (x + EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ F x := by
    intro i x
    rw [hFd, hFd, hσ]
    change Λ.symm (pullback η (x + EuclideanSpace.single i (1 : ℝ))) = Λ.symm (pullback η x)
    rw [pullback_eq_of_proj_eq η (proj_add_single_one x i)]
  set c : Fin d → V := fun i => F (EuclideanSpace.single i (1 : ℝ)) - F 0 with hc
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] V :=
    ∑ i, (EuclideanSpace.proj i).smulRight (c i) with hL
  have hLe : ∀ i, L (EuclideanSpace.single i (1 : ℝ)) = c i := by
    intro i
    rw [hL, sum_apply, Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
    simp
  set g : EuclideanSpace ℝ (Fin d) → V := fun x => F x - L x with hg
  have hgper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      g (x + EuclideanSpace.single i (1 : ℝ)) = g x := by
    intro i x
    have h1 := hFdiff.apply_add_sub_eq_of_fderiv_eq (hper i) x
    change F (x + EuclideanSpace.single i (1 : ℝ)) - L (x + EuclideanSpace.single i (1 : ℝ)) =
      F x - L x
    have hci : c i = F (EuclideanSpace.single i (1 : ℝ)) - F 0 := rfl
    rw [map_add, hLe, eq_add_of_sub_eq h1, hci]
    abel
  have hgsm : ContDiff ℝ ∞ g := hFsm.sub L.contDiff
  set f : FlatTorus d → V := fun q => g (lift q) with hf
  have hfg : ∀ z, f (proj z) = g z := fun z =>
    eq_of_proj_eq_of_forall_add_single hgper (proj_lift (proj z))
  have hpbf : pullback (fun q : FlatTorus d => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 d) q) (Fin 0) (f q)) = fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0) (g z) := by
    funext z
    change ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0)
      (f (proj z)) = _
    rw [hfg]
  have hfsm : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f := by
    rw [← Manifold.isSmoothForm_constOfIsEmpty_iff, isSmoothForm_iff, hpbf]
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin d)) V
      (Fin 0)).contDiff.comp hgsm
  refine ⟨L, f, hfsm, fun q v => ?_⟩
  obtain ⟨z, rfl⟩ := proj_surjective q
  have hgd : fderiv ℝ g z = σ z - L := by
    rw [hg, fderiv_fun_sub (hFdiff z) L.differentiableAt, hFd, L.fderiv]
  have h1 : Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q)) (proj z) =
      Λ (fderiv ℝ g z) := by
    have h2 := congrFun (pullback_extDeriv (fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q))) z
    rw [hpbf, _root_.extDeriv_constOfIsEmpty] at h2
    exact h2
  rw [h1, hgd]
  have h3 : η (proj z) = Λ (σ z) := (hΛσ z).symm
  rw [h3]
  change σ z (![v] 0) = L v + (σ z - L) (![v] 0)
  simp

/-- A one-form with constant coefficients on the flat torus is the derivative of a smooth
function only if it is zero. -/
theorem eq_zero_of_forall_eq_extDeriv {L : EuclideanSpace ℝ (Fin d) →L[ℝ] V}
    {f : FlatTorus d → V} (hf : ContMDiff (𝓡 d) 𝓘(ℝ, V) ∞ f)
    (h : ∀ (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)), L v =
      Manifold.extDeriv (𝓡 d) (fun q : FlatTorus d =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q)) q
        ![v]) : L = 0 := by
  have hsm : ContDiff ℝ ∞ (f ∘ proj) := contMDiff_iff_contDiff.mp (hf.comp (contMDiff_proj ∞))
  have hdiff : Differentiable ℝ (f ∘ proj) := hsm.differentiable (by simp)
  have hfd : ∀ z, fderiv ℝ (f ∘ proj) z = L := by
    intro z
    ext v
    have h2 := congrFun (pullback_extDeriv (fun q : FlatTorus d =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 d) q) (Fin 0) (f q))) z
    have hpb : pullback (fun q : FlatTorus d => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡 d) q) (Fin 0) (f q)) = fun z =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0)
          ((f ∘ proj) z) := rfl
    rw [hpb, _root_.extDeriv_constOfIsEmpty] at h2
    have h3 := congrArg (fun a : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] V => a ![v]) h2
    exact (h3.symm.trans (h (proj z) v).symm)
  have hconst : ∀ x, (f ∘ proj) x - L x = (f ∘ proj) 0 - L 0 := by
    intro x
    refine is_const_of_fderiv_eq_zero (f := fun x => (f ∘ proj) x - L x)
      (hdiff.sub L.differentiable) (fun z => ?_) x 0
    rw [fderiv_fun_sub (hdiff z) L.differentiableAt, hfd, L.fderiv, sub_self]
  have hLe : ∀ i, L (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro i
    have h1 := hconst (EuclideanSpace.single i (1 : ℝ))
    have h2 : (f ∘ proj) (EuclideanSpace.single i (1 : ℝ)) = (f ∘ proj) 0 := by
      have := proj_add_single_one (0 : EuclideanSpace ℝ (Fin d)) i
      rw [zero_add] at this
      exact congrArg f this
    rw [h2, map_zero, sub_zero] at h1
    exact sub_eq_self.mp h1
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
  simpa using hLe i

/-! ### Forms with constant coefficients -/

/-- The one-form `∑ i, c i dxᵢ` on the flat torus, with constant coefficients `c i` in `V`. -/
def constForm (c : Fin d → V) : (q : FlatTorus d) → TangentSpace (𝓡 d) q [⋀^Fin 1]→L[ℝ] V :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) V (0 : Fin 1)
    (∑ i, (EuclideanSpace.proj i).smulRight (c i))

/-- The value of the form `∑ i, c i dxᵢ` on a tangent vector `v` is `∑ i, v i • c i`. -/
theorem constForm_apply (c : Fin d → V) (q : FlatTorus d) (v : EuclideanSpace ℝ (Fin d)) :
    constForm c q ![v] = ∑ i, v i • c i := by
  change (∑ i, (EuclideanSpace.proj i).smulRight (c i)) v = _
  rw [sum_apply]
  rfl

/-- The form with constant coefficients depends additively on the coefficients. -/
theorem constForm_add (c c' : Fin d → V) : constForm (c + c') = constForm c + constForm c' := by
  funext q
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw]
  refine (constForm_apply (c + c') q (w 0)).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (constForm_apply c q (w 0)).symm (constForm_apply c' q (w 0)).symm))
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The form with constant coefficients depends homogeneously on the coefficients. -/
theorem constForm_smul (a : ℝ) (c : Fin d → V) : constForm (a • c) = a • constForm c := by
  funext q
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw]
  refine (constForm_apply (a • c) q (w 0)).trans (Eq.trans ?_
    (congrArg (fun X : V => a • X) (constForm_apply c q (w 0)).symm))
  simp only [Pi.smul_apply, Finset.smul_sum, smul_comm a]

/-- A form with constant coefficients is smooth. -/
theorem isSmoothForm_constForm (c : Fin d → V) : IsSmoothForm (𝓡 d) (constForm c) :=
  (isSmoothForm_iff (constForm c)).mpr contDiff_const

/-- A form with constant coefficients is closed. -/
theorem extDeriv_constForm (c : Fin d → V) : Manifold.extDeriv (𝓡 d) (constForm c) = 0 := by
  apply pullback_injective
  rw [pullback_extDeriv]
  funext z
  have hc : pullback (constForm c) = fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) V (0 : Fin 1)
        (∑ i, (EuclideanSpace.proj i).smulRight (c i)) :=
    rfl
  have h0 : _root_.extDeriv (fun _ : EuclideanSpace ℝ (Fin d) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) V (0 : Fin 1)
        (∑ i, (EuclideanSpace.proj i).smulRight (c i))) z = 0 := by
    rw [_root_.extDeriv, fderiv_fun_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [hc, h0]
  rfl

/-- A continuous linear map on `ℝᵈ` is the form with constant coefficients its values on the
standard basis. -/
theorem clm_apply_eq_sum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] V)
    (v : EuclideanSpace ℝ (Fin d)) :
    L v = ∑ i, v i • L (EuclideanSpace.single i (1 : ℝ)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  simp

end Manifold.FlatTorus

end
