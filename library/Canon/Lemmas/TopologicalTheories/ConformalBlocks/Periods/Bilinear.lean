/-
Holomorphic forms and the periods of the first cohomology of a complex curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearHermitian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearAlgebra
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsSpan
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsAvoid
import Canon.Lemmas.Bordism.ComponentOrthogonal

/-!
# Periods of holomorphic forms along a Lagrangian subgroup

The holomorphic representatives of the classes span the holomorphic forms over the reals, turn the
cup pairing into `-4` times the imaginary part of the Hermitian product, and carry the periods.
So along a Lagrangian subgroup a holomorphic form without periods is zero and conjugation is an
isometry of the holomorphic forms.

## Main results

* `FarTopology.ConformalBlocks.exists_holomorphicPeriods`: the map `Θ`.
* `FarTopology.ConformalBlocks.exists_reflection_hasZeroPeriods`: the isometry.
* `FarTopology.ConformalBlocks.eq_zero_of_hasZeroPeriods_compl`: uniqueness.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- An equality of closed forms gives one of their periods. -/
theorem periodMap_congr {θ θ' : CovectorField S.carrier} (e : θ = θ') (h : IsClosedField θ)
    (h' : IsClosedField θ') : h.periodMap = h'.periodMap := by
  subst e
  rfl

/-- A finite sum of exact forms is exact. -/
theorem exists_isPrimitiveOn_sum {ι : Type*} (s : Finset ι) {θ : ι → CovectorField S.carrier}
    {F : ι → S.carrier → ℂ} (h : ∀ k, IsPrimitiveOn (θ k) univ (F k)) :
    ∃ G, IsPrimitiveOn (∑ k ∈ s, θ k) univ G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, isOpen_univ, contMDiffOn_const, fun _ _ => mfderiv_const.symm⟩
  | insert k s hk ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨F k + G, by simpa only [Finset.sum_insert hk] using (h k).add hG⟩

/-- Two forms of one class differ by an exact form. -/
theorem IsClassForm.exists_isPrimitiveOn_sub {a : singularCohomologyB ℤ S.carrier ℤ 1}
    {η η' : CovectorField S.carrier} (h : IsClassForm a η) (h' : IsClassForm a η') :
    ∃ F, IsPrimitiveOn (η - η') univ F := by
  obtain ⟨α, hα⟩ := singularCohomologyB.exists_mk_eq a
  have e : η - η' = η + (-1 : ℂ) • η' := funext fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    show η x v - η' x v = η x v + (-1 : ℂ) * η' x v
    ring
  rw [e]
  refine (h.closed.add (h'.closed.smul (-1 : ℂ))).exists_isPrimitiveOn_univ fun x γ => ?_
  rw [h.closed.toAdd_periods_add (h'.closed.smul (-1 : ℂ)), h'.closed.toAdd_periods_smul, h.toAdd_periods_loop hα,
    h'.toAdd_periods_loop hα]
  ring

variable (C : ComplexStructure S)

/-- **The periods of the holomorphic forms**: the map `Θ` of the classes to the holomorphic forms
spans over the reals, vanishes only at zero, turns the cup pairing into `-4` times the imaginary
part of the Hermitian product, and gives the periods. -/
theorem exists_holomorphicPeriods :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∃ Θ : singularCohomologyB ℤ S.carrier ℤ 1 →+ RiemannSurface.holomorphicOneForms S.carrier,
      Submodule.span ℝ (range Θ) = ⊤ ∧ (∀ a, Θ a = 0 → a = 0) ∧
      (∀ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
        S.IsCupPairing (p := 1) (q := 1) ℤ β → ∀ a c, (β a c : ℝ) =
          -4 * (formPairing (fun e z => conj ((Θ a).1 e z)) (Θ c).1).im) ∧
      ∀ a, ∀ h ∈ RiemannSurface.holomorphicOneForms S.carrier,
        ∀ hc : IsClosedField (covectorOfForm h),
          hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj ((Θ a).1 e z)) h := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  obtain ⟨Θ, hΘ, hper⟩ := exists_holomorphic_classRepresentatives C
  have hzero : ∀ {θ : atlas ℂ S.carrier → ℂ → ℂ},
      θ ∈ RiemannSurface.holomorphicOneForms S.carrier → ∀ {F : S.carrier → ℂ},
      IsPrimitiveOn (realField θ) univ F → θ = 0 := fun hθ F hF => by
    refine eq_zero_of_isPrimitiveOn_realField hC C.contMDiffOn_chart hθ hF
      (contMDiffOn_univ.1 (C.contMDiffOn_real isOpen_univ ?_))
    exact Complex.reCLM.contMDiff.comp_contMDiffOn hF.smooth
  refine ⟨Θ, eq_top_iff.2 fun v _ => ?_, fun a ha => ?_, fun β hβ a c => ?_, hper⟩
  · obtain ⟨hr, -⟩ := isClosedField_realField hC C.contMDiffOn_chart v.2
    obtain ⟨m, r, a, η, F, hη, hF⟩ := exists_sum_isClassForm hr fun x w => by
      rw [realField_apply, Complex.ofReal_im]
    choose η' F' hη' hF' using hΘ
    have hexact : ∀ k, ∃ G, IsPrimitiveOn (η k - realField (Θ (a k)).1) univ G := fun k => by
      obtain ⟨G, hG⟩ := ((hη k).exists_isPrimitiveOn_sub (hη' (a k)))
      exact ⟨G + F' (a k), by simpa only [sub_add_sub_cancel] using hG.add (hF' (a k))⟩
    choose G hG using hexact
    obtain ⟨G', hG'⟩ := exists_isPrimitiveOn_sum Finset.univ fun k => (hG k).smul (r k : ℂ)
    set w : RiemannSurface.holomorphicOneForms S.carrier := v - ∑ k, r k • Θ (a k)
    have hw : realField w.1 = (realField v.1 - ∑ k, (r k : ℂ) • η k) +
        ∑ k, (r k : ℂ) • (η k - realField (Θ (a k)).1) := by
      simp only [w, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
        Submodule.coe_smul_of_tower, map_sub, map_sum, map_smul, smul_sub,
        Finset.sum_sub_distrib]
      abel
    have hw0 : w = 0 := Subtype.ext (hzero w.2 (hw ▸ hF.add hG'))
    rw [sub_eq_zero.1 hw0]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  · obtain ⟨η, F, hη, hF⟩ := hΘ a
    rw [ha, ZeroMemClass.coe_zero, map_zero, sub_zero] at hF
    exact hη.eq_zero_of_isPrimitiveOn hF
  · obtain ⟨η, F, hη, hF⟩ := hΘ a
    obtain ⟨hr, hrp⟩ := isClosedField_realField hC C.contMDiffOn_chart (Θ a).2
    have e : (β a c : ℂ) = hr.periodMap c := by
      rw [← hη.periodMap_eq hβ c,
        periodMap_congr (sub_add_cancel η (realField (Θ a).1)).symm hη.closed
          (hF.isClosedField.add hr), hF.isClosedField.periodMap_add hr, hF.periodMap_eq_zero,
        zero_add]
    rw [hrp c, hper c _ (Θ a).2, ← conj_formPairing_conj] at e
    have e' := congrArg Complex.re e
    simp only [Complex.intCast_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im] at e'
    rw [e']
    ring

/-- The field `h - k̄` of two holomorphic families has on a class the period
`-2 i (⟪Θ a, h⟫ + conj ⟪Θ a, k⟫)`. -/
theorem periodMap_covectorOfForm_sub :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ {θ h k : atlas ℂ S.carrier → ℂ → ℂ} {a : singularCohomologyB ℤ S.carrier ℤ 1},
    h ∈ RiemannSurface.holomorphicOneForms S.carrier →
    k ∈ RiemannSurface.holomorphicOneForms S.carrier →
    (∀ f ∈ RiemannSurface.holomorphicOneForms S.carrier,
      ∀ hc : IsClosedField (covectorOfForm f),
        hc.periodMap a = -2 * Complex.I * formPairing (fun e z => conj (θ e z)) f) →
    ∃ hd : IsClosedField (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)),
      hd.periodMap a = -2 * Complex.I * (formPairing (fun e z => conj (θ e z)) h +
        conj (formPairing (fun e z => conj (θ e z)) k)) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro θ h k a hh hk hθ
  have hC := C.hasRegularCharts
  have hd := isClosedField_covectorOfForm_sub hC C.contMDiffOn_chart hh hk
  have hch := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart (covectorOfForm_mem hC hh)
  have hck := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart (covectorOfForm_mem hC hk)
  refine ⟨hd, ?_⟩
  have e : (covectorOfForm h - covectorOfConjForm fun e z => conj (k e z)) = covectorOfForm h +
      (-1 : ℂ) • fun y => Complex.conjCLE.toContinuousLinearMap.comp (covectorOfForm k y) := by
    rw [covectorOfConjForm_conj]
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    show covectorOfForm h x v - conj (covectorOfForm k x v) =
      covectorOfForm h x v + (-1 : ℂ) * conj (covectorOfForm k x v)
    ring
  rw [periodMap_congr e hd (hch.add (hck.conj.smul (-1 : ℂ))),
    hch.periodMap_add (hck.conj.smul (-1 : ℂ)), hck.conj.periodMap_smul, hck.periodMap_conj,
    hθ h hh hch, hθ k hk hck, map_mul]
  simp only [map_neg, map_mul, map_ofNat, Complex.conj_I]
  ring

/-- **Conjugation along a Lagrangian subgroup**: an isometry `N` of the holomorphic forms such
that `h = N k` exactly when `h - k̄` has no periods along the subgroup. -/
theorem exists_reflection_hasZeroPeriods {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∃ N : RiemannSurface.holomorphicOneForms S.carrier →ₗ[ℝ]
        RiemannSurface.holomorphicOneForms S.carrier,
      (∀ k, formEnergy (N k).1 = formEnergy k.1) ∧ ∀ h k, h = N k ↔ HasZeroPeriods S
        (covectorOfForm h.1 - covectorOfConjForm fun e z => conj (k.1 e z)) univ L := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  obtain ⟨Θ, hspan, -, hβ, hper⟩ := exists_holomorphicPeriods C
  have hL' := hL
  obtain ⟨β, hβc, hsup, -⟩ := hL
  have hmax : ∀ x : V, (∀ w ∈ Submodule.span ℝ (Θ '' (L : Set _)),
      (inner ℂ w x).im = 0) → x ∈ Submodule.span ℝ (Θ '' (L : Set _)) := fun x hx =>
    mem_span_image_of_forall_im_inner_eq_zero (hβ β hβc) hspan
      (fun y hy => hL'.mem_of_forall_apply_eq_zero hβc fun b hb =>
        (ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S) hβc y b).trans
          (neg_eq_zero.2 (hy b hb))) hx
  obtain ⟨N, hN, hNiff⟩ := exists_reflection_of_isotropic
    (im_inner_eq_zero_of_apply_eq_zero (c := -4) (by norm_num) (hβ β hβc)
      (hL'.apply_eq_zero hβc)) hmax
  refine ⟨-N, fun k => ?_, fun h k => ?_⟩
  · have e : formEnergy ((-N) k).1 = formEnergy k.1 := by
      have h1 := congrArg (fun t : ℝ => t ^ 2) ((norm_neg (N k)).trans (hN k))
      simp only [@norm_sq_eq_re_inner ℂ] at h1
      rwa [← re_formPairing_conj_self, ← re_formPairing_conj_self]
    exact e
  · rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero, add_eq_zero_iff_neg_eq, hNiff (-h) k]
    obtain ⟨hd, -⟩ := periodMap_covectorOfForm_sub C h.2 k.2 (hper 0)
    rw [hd.hasZeroPeriods_iff hsup]
    refine ⟨fun hw a ha => ?_, fun hz w hw => ?_⟩
    · obtain ⟨hd', hp⟩ := periodMap_covectorOfForm_sub C h.2 k.2 (hper a)
      rw [show hd.periodMap a = hd'.periodMap a from rfl, hp]
      have h1 := hw _ (Submodule.subset_span (mem_image_of_mem Θ ha))
      rw [inner_neg_right] at h1
      rw [show formPairing (fun e z => conj ((Θ a).1 e z)) h.1 = inner ℂ (Θ a) h from rfl,
        show formPairing (fun e z => conj ((Θ a).1 e z)) k.1 = inner ℂ (Θ a) k from rfl,
        ← h1]
      ring
    · induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨hd', hp⟩ := periodMap_covectorOfForm_sub C h.2 k.2 (hper a)
        have h1 := hp.symm.trans ((show hd'.periodMap a = hd.periodMap a from rfl).trans (hz a ha))
        rw [inner_neg_right]
        exact neg_eq_of_add_eq_zero_right
          ((mul_eq_zero.1 h1).resolve_left (by simp))
      | zero => simp
      | add x y _ _ hx hy => simp only [inner_add_left, map_add, hx, hy]
      | smul r x _ hx =>
        rw [← Complex.coe_smul, inner_smul_left, inner_smul_left, hx, map_mul,
          Complex.conj_ofReal, Complex.conj_ofReal]

/-- **A holomorphic form without periods along a Lagrangian subgroup is zero**, also when only
loops avoiding finitely many points are used. -/
theorem eq_zero_of_hasZeroPeriods_compl {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) {Q : Set S.carrier} (hQ : Q.Finite) {η : CovectorField S.carrier}
    (hη : letI := C.chartedSpace; η ∈ holomorphicForms S.carrier)
    (h : HasZeroPeriods S η Qᶜ L) : η = 0 := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  obtain ⟨θ, hθ, rfl⟩ := exists_covectorOfForm_eq hC hη
  obtain ⟨N, -, hiff⟩ := exists_reflection_hasZeroPeriods C hL
  have hsup := hL.choose_spec.2.1
  have e : covectorOfForm θ - covectorOfConjForm (fun e z => conj
      ((0 : RiemannSurface.holomorphicOneForms S.carrier).1 e z)) = covectorOfForm θ := by
    rw [show (fun e z => conj ((0 : RiemannSurface.holomorphicOneForms S.carrier).1 e z)) =
      (0 : atlas ℂ S.carrier → ℂ → ℂ) from funext fun _ => funext fun _ => map_zero conj,
      map_zero, sub_zero]
  have hc := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart (covectorOfForm_mem hC hθ)
  have h0 := (hiff ⟨θ, hθ⟩ 0).2 (e.symm ▸ (hc.hasZeroPeriods_iff hsup).2
    ((hc.hasZeroPeriods_compl_iff hQ hsup).1 h))
  rw [map_zero] at h0
  rw [show θ = 0 from congrArg Subtype.val h0, map_zero]

end FarTopology.ConformalBlocks

end
