/-
Connections that descend along an equivariant covering of the total space.
-/
import Canon.Lemmas.Gauge.HyperplaneFlat
import Canon.Lemmas.Gauge.TrivializationForm
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Descent of connections

Let `φ` be a surjective local diffeomorphism between the total spaces of two smooth principal
`G`-bundles that commutes with the action of `G`.  A family of linear maps on the tangent spaces of
the second that pulls back to a connection is a connection, and it is flat if its pullback is.

## Main results

* `StatementNotions.Berger.exists_isConnection_of_cover`: descent of a connection.
* `StatementNotions.Berger.curvatureForm_eq_zero_of_cover`: descent of flatness.
-/

open Bundle MulOpposite Set PrincipalBundle
open scoped Manifold ContDiff Topology

universe u u'

namespace StatementNotions.Berger

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {EQ' : Type*} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type*}
  [TopologicalSpace HQ'] {IQ' : ModelWithCorners ℝ EQ' HQ'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] {Q' : PrincipalBundle.{u'} G B'}
  [ChartedSpace HQ' Q'.E] [IsManifold IQ' ∞ Q'.E]
  {φ : Q'.E → Q.E} {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}

/-- **A family that pulls back to a connection is a connection.** -/
theorem isConnection_of_cover (hQ : Q.IsSmooth IB I IQ) {hQ' : Q'.IsSmooth IB' I IQ'}
    (hφ : IsLocalDiffeomorph IQ' IQ ∞ φ) (hs : Function.Surjective φ)
    (hφg : ∀ (g : G) (x : Q'.E), φ (op g • x) = op g • φ x)
    (h : Q'.IsConnection I IQ' hQ' fun x => Θ (φ x) ∘L mfderiv IQ' IQ φ x) :
    Q.IsConnection I IQ hQ Θ := by
  have hd : MDifferentiable IQ' IQ φ := hφ.mdifferentiable (by simp)
  have hsurj : ∀ (x : Q'.E) (v : TangentSpace IQ (φ x)), ∃ w, mfderiv IQ' IQ φ x w = v := fun x =>
    ((hφ x).mfderivToContinuousLinearEquiv (by simp)).surjective
  refine ⟨fun v₀ => ?_, fun g p v => ?_, fun p ξ => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hs v₀.1
    let ψ := (hφ x₀).localInverse
    have hψ : ContMDiffOn IQ IQ' ∞ ψ ψ.source := (hφ x₀).localInverse_contMDiffOn
    have ht := h.contMDiff.comp_contMDiffOn
      (hψ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl ψ.open_source.uniqueMDiffOn)
    have hmem : v₀.1 ∈ ψ.source := hx₀ ▸ (hφ x₀).localInverse_mem_source
    have hopen : IsOpen (TotalSpace.proj (F := EQ) (E := (TangentSpace IQ : Q.E → Type _)) ⁻¹'
        ψ.source) := ψ.open_source.preimage (FiberBundle.continuous_proj EQ _)
    refine (ht.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with v hv
    have hv' : v.1 ∈ ψ.source := hv
    have hr : φ (ψ v.1) = v.1 := (hφ x₀).localInverse_right_inv hv'
    have hψd : MDifferentiableAt IQ IQ' ψ v.1 :=
      (hψ.contMDiffAt (ψ.open_source.mem_nhds hv')).mdifferentiableAt (by simp)
    have e1 := mfderiv_comp_apply (g := φ) (f := ψ) v.1 (hd _) hψd v.2
    have e2 : (φ ∘ ψ : Q.E → Q.E) =ᶠ[𝓝 v.1] id := by
      filter_upwards [ψ.open_source.mem_nhds hv'] with y hy
      exact (hφ x₀).localInverse_right_inv hy
    rw [e2.mfderiv_eq, mfderiv_id] at e1
    have e3 : mfderivWithin IQ IQ' ψ ψ.source v.1 = mfderiv IQ IQ' ψ v.1 :=
      mfderivWithin_of_isOpen ψ.open_source hv'
    show @id E (Θ v.1 v.2) = @id E (Θ (φ (ψ v.1)) (mfderiv IQ' IQ φ (ψ v.1)
      (mfderivWithin IQ IQ' ψ ψ.source v.1 v.2)))
    rw [e3]
    exact (form_apply_congr Θ hr.symm v.2).trans
      (congrArg (fun c : EQ => Θ (φ (ψ v.1)) c) e1)
  · obtain ⟨x, rfl⟩ := hs p
    obtain ⟨w, rfl⟩ := hsurj x v
    have e1 := mfderiv_comp_apply (g := φ) (f := fun q : Q'.E => op g • q) x (hd (op g • x))
      ((hQ'.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) w
    have e2 := mfderiv_comp_apply (g := fun q : Q.E => op g • q) (f := φ) x
      ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) (hd x) w
    rw [show (φ ∘ fun q : Q'.E => op g • q) = (fun q : Q.E => op g • q) ∘ φ from
      funext fun q => hφg g q] at e1
    exact ((form_apply_congr Θ (hφg g x).symm _).trans
      (congrArg (fun c : EQ => Θ (φ (op g • x)) c) (e2.symm.trans e1))).trans (h.equivariant g x w)
  · obtain ⟨x, rfl⟩ := hs p
    have e1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun a : G => op a • x) 1 (hd x)
      ((hQ'.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (by simp) ξ
    rw [show (φ ∘ fun a : G => op a • x) = fun a : G => op a • φ x from
      funext fun a => hφg a x] at e1
    exact (congrArg (fun c : EQ => Θ (φ x) c) e1).trans (h.vertical x ξ)

/-- **The curvature vanishes if that of the pullback does.** -/
theorem curvatureForm_eq_zero_of_cover {hQ : Q.IsSmooth IB I IQ}
    (hφ : IsLocalDiffeomorph IQ' IQ ∞ φ) (hs : Function.Surjective φ)
    (hΘ : Q.IsConnection I IQ hQ Θ)
    (h : ∀ x v w, LieGroup.curvatureForm I IQ' (fun x => Θ (φ x) ∘L mfderiv IQ' IQ φ x) x v w = 0)
    (p : Q.E) (v w : TangentSpace IQ p) : LieGroup.curvatureForm I IQ Θ p v w = 0 := by
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨v, rfl⟩ := ((hφ x).mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨w, rfl⟩ := ((hφ x).mfderivToContinuousLinearEquiv (by simp)).surjective w
  exact (LieGroup.curvatureForm_comp_mfderiv hφ.contMDiff
    (LieGroup.differentiableWithinAt_formInChart hΘ.contMDiff) x v w).symm.trans (h x v w)

/-- **Descent of a connection**: a connection upstairs whose values depend only on the image of the
vector is the pullback of a connection downstairs. -/
theorem exists_isConnection_of_cover (hQ : Q.IsSmooth IB I IQ) {hQ' : Q'.IsSmooth IB' I IQ'}
    (hφ : IsLocalDiffeomorph IQ' IQ ∞ φ) (hs : Function.Surjective φ)
    (hφg : ∀ (g : G) (x : Q'.E), φ (op g • x) = op g • φ x)
    {Θ' : ∀ x : Q'.E, TangentSpace IQ' x →L[ℝ] GroupLieAlgebra I G}
    (hΘ' : Q'.IsConnection I IQ' hQ' Θ')
    (h : ∀ x y (v w : EQ'), φ x = φ y →
      (mfderiv IQ' IQ φ x v : EQ) = (mfderiv IQ' IQ φ y w : EQ) → Θ' x v = Θ' y w) :
    ∃ Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G, Q.IsConnection I IQ hQ Θ ∧
      ∀ x, Θ (φ x) ∘L mfderiv IQ' IQ φ x = Θ' x := by
  let e : ∀ x : Q'.E, EQ' ≃L[ℝ] EQ := fun x => (hφ x).mfderivToContinuousLinearEquiv (by simp)
  let Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G := fun p =>
    (show EQ' →L[ℝ] GroupLieAlgebra I G from Θ' (Function.surjInv hs p)) ∘L
      ((e (Function.surjInv hs p)).symm : EQ →L[ℝ] EQ')
  have hΘ : ∀ x, Θ (φ x) ∘L mfderiv IQ' IQ φ x = Θ' x := fun x =>
    ContinuousLinearMap.ext fun v => h _ _ _ _ (Function.surjInv_eq hs _)
      ((e (Function.surjInv hs (φ x))).apply_symm_apply _)
  exact ⟨Θ, isConnection_of_cover hQ hφ hs hφg (by rwa [funext hΘ]), hΘ⟩

end StatementNotions.Berger
