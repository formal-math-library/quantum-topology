import Canon.Manifold.TensorDolbeault
import Canon.Manifold.AtiyahClass.Sanity
import Canon.Lemmas.Manifold.Dolbeault.RankZero
import Canon.Lemmas.Manifold.Dolbeault.Ring

/-!
# Tests for Dolbeault cohomology with values in the tensor powers of the cotangent bundle

Classes exist for exactly the smooth closed forms of type `(0, q)`, every class has a form, two
forms have one class exactly when they differ by a `∂̄ψ`, and in degree zero only the zero form
has the class zero.  In rank zero the groups are those of scalar forms.  On the Riemann sphere the
form `dz̄ ⊗ dz / (1 + |z|²)²` has a class in `H^{0,1}(X, T*)` that is not zero: half of minus the
Atiyah class.
-/

namespace Manifold.TensorDolbeaultSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Complex (I)
open TensorDolbeaultCohomology

set_option maxSynthPendingDepth 6

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {q r : ℕ}

/-- A form has a class exactly when it is smooth, of type `(0, q)` and killed by `∂̄`. -/
theorem exists_class_iff (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r) :
    (∃ c : TensorDolbeaultCohomology E X r q, IsClassOf Φ c) ↔
      ∃ h : IsSmoothTensorForm Φ, tensorDolbeault Φ h = 0 :=
  ⟨fun ⟨_, h, h', _⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨_, h, h', rfl⟩⟩

/-- Every class is the class of a form. -/
theorem exists_form (c : TensorDolbeaultCohomology E X r q) : ∃ Φ, IsClassOf Φ c := by
  obtain ⟨⟨⟨Φ, h⟩, h'⟩, rfl⟩ := Submodule.mkQ_surjective _ c
  exact ⟨Φ, h, LinearMap.mem_ker.1 h', rfl⟩

/-- The class of a form is unique. -/
theorem isClassOf_unique {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}
    {a b : TensorDolbeaultCohomology E X r q} (ha : IsClassOf Φ a) (hb : IsClassOf Φ b) : a = b := by
  obtain ⟨h, h', rfl⟩ := ha
  obtain ⟨_, _, rfl⟩ := hb
  rfl

/-- In positive degree two forms have one class exactly when they differ by a `∂̄ψ`. -/
theorem isClassOf_eq_iff
    {Φ Ψ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] CovariantTensor E r}
    {a b : TensorDolbeaultCohomology E X r (q + 1)} (ha : IsClassOf Φ a) (hb : IsClassOf Ψ b) :
    a = b ↔ ∃ ψ, ∃ hψ : IsSmoothTensorForm ψ, tensorDolbeault ψ hψ = Φ - Ψ := by
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, rfl⟩ := hb
  exact (Submodule.Quotient.eq _).trans
    ⟨fun ⟨⟨ψ, hψ⟩, he⟩ => ⟨ψ, hψ, he⟩, fun ⟨ψ, hψ, he⟩ => ⟨⟨ψ, hψ⟩, he⟩⟩

/-- In degree zero nothing is divided out. -/
theorem isClassOf_zero_degree_zero
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] CovariantTensor E r)
    (h : IsClassOf Φ (0 : TensorDolbeaultCohomology E X r 0)) : Φ = 0 := by
  obtain ⟨_, _, hmk⟩ := h
  exact (Submodule.mem_bot ℂ).1 ((Submodule.Quotient.mk_eq_zero _).1 hmk :)

/-- Equal forms have equal `∂̄`. -/
theorem tensorDolbeault_congr
    {Φ Ψ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}
    (h : IsSmoothTensorForm Φ) (h' : IsSmoothTensorForm Ψ) (e : Φ = Ψ) :
    tensorDolbeault Φ h = tensorDolbeault Ψ h' := by
  subst e
  rfl

/-- In rank zero the classes are those of scalar forms: a linear equivalence sends the class of a
form to the class of that form. -/
theorem exists_rankZero_equiv :
    ∃ e : DolbeaultCohomology E X q ≃ₗ[ℂ] TensorDolbeaultCohomology E X 0 q,
      ∀ η c, DolbeaultCohomology.IsClassOf η c ↔ IsClassOf (rankZeroForm η) (e c) := by
  have hker : ∀ η (h : η ∈ antilinearForms E X q),
      dolbeault η = 0 → ∃ hΦ, tensorDolbeault (rankZeroForm η) hΦ = 0 := fun η h h0 => by
    obtain ⟨hΦ, he⟩ := exists_tensorDolbeault_rankZeroForm h
    refine ⟨hΦ, he.trans ?_⟩
    rw [h0]
    exact funext fun x => ContinuousAlternatingMap.ext (M := E) fun v =>
      ContinuousMultilinearMap.ext fun w => rfl
  have hback : ∀ Φ (h : IsSmoothTensorForm (X := X) (E := E) (q := q) (r := 0) Φ),
      tensorDolbeault Φ h = 0 → dolbeault (scalarForm Φ) = 0 := fun Φ h h0 => by
    obtain ⟨hΦ, he⟩ := exists_tensorDolbeault_rankZeroForm (scalarForm_mem h)
    rw [tensorDolbeault_congr hΦ h (rankZeroForm_scalarForm Φ)] at he
    rw [← scalarForm_rankZeroForm (dolbeault (scalarForm Φ)), ← he, h0]
    exact funext fun x => ContinuousAlternatingMap.ext (M := E) fun v => rfl
  let K : LinearMap.ker (dolbeaultLinear E X q) ≃ₗ[ℂ]
      LinearMap.ker (tensorDolbeaultLinear E X 0 q) :=
    { toFun := fun η => ⟨⟨rankZeroForm η.1.1, (hker _ η.1.2 (LinearMap.mem_ker.1 η.2)).1⟩,
        LinearMap.mem_ker.2 (hker _ η.1.2 (LinearMap.mem_ker.1 η.2)).2⟩
      invFun := fun Φ => ⟨⟨scalarForm Φ.1.1, scalarForm_mem Φ.1.2⟩,
        LinearMap.mem_ker.2 (hback _ Φ.1.2 (LinearMap.mem_ker.1 Φ.2))⟩
      left_inv := fun η => Subtype.ext (Subtype.ext (scalarForm_rankZeroForm η.1.1))
      right_inv := fun Φ => Subtype.ext (Subtype.ext (rankZeroForm_scalarForm Φ.1.1))
      map_add' := fun η θ => Subtype.ext (Subtype.ext (funext fun x =>
        ContinuousAlternatingMap.ext (M := E) fun v => ContinuousMultilinearMap.ext fun w => rfl))
      map_smul' := fun c η => Subtype.ext (Subtype.ext (funext fun x =>
        ContinuousAlternatingMap.ext (M := E) fun v => ContinuousMultilinearMap.ext fun w => rfl)) }
  have hex : ∀ η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ,
      η ∈ dolbeaultExactForms E X q ↔ rankZeroForm η ∈ tensorExactForms E X 0 q := by
    rcases q with _ | p
    · intro η
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [(Submodule.mem_bot ℂ).1 h]
        exact (Submodule.mem_bot ℂ).2 (funext fun x => ContinuousAlternatingMap.ext (M := E)
          fun v => ContinuousMultilinearMap.ext fun w => rfl)
      · refine (Submodule.mem_bot ℂ).2 ?_
        rw [← scalarForm_rankZeroForm η, (Submodule.mem_bot ℂ).1 h]
        exact funext fun x => ContinuousAlternatingMap.ext (M := E) fun v => rfl
    · intro η
      refine ⟨fun ⟨ζ, hζ⟩ => ?_, fun ⟨ψ, hψ⟩ => ?_⟩
      · obtain ⟨hΦ, he⟩ := exists_tensorDolbeault_rankZeroForm ζ.2
        exact ⟨⟨_, hΦ⟩, he.trans (congrArg rankZeroForm hζ)⟩
      · refine ⟨⟨scalarForm ψ.1, scalarForm_mem ψ.2⟩, ?_⟩
        obtain ⟨hΦ, he⟩ := exists_tensorDolbeault_rankZeroForm (scalarForm_mem ψ.2)
        rw [tensorDolbeault_congr hΦ ψ.2 (rankZeroForm_scalarForm _)] at he
        exact (scalarForm_rankZeroForm _).symm.trans
          ((congrArg scalarForm (he.symm.trans hψ)).trans (scalarForm_rankZeroForm η))
  let e : DolbeaultCohomology E X q ≃ₗ[ℂ] TensorDolbeaultCohomology E X 0 q :=
    Submodule.Quotient.equiv _ _ K (Submodule.ext fun Φ => by
      constructor
      · rintro ⟨η, hη, rfl⟩
        exact (hex _).1 hη
      · intro hΦ
        refine ⟨K.symm Φ, (hex _).2 ?_, K.apply_symm_apply Φ⟩
        show rankZeroForm (scalarForm Φ.1.1) ∈ tensorExactForms E X 0 q
        rw [rankZeroForm_scalarForm]
        exact hΦ)
  refine ⟨e, fun η c => ⟨?_, ?_⟩⟩
  · rintro ⟨h, h', rfl⟩
    exact ⟨(hker η h h').1, (hker η h h').2, rfl⟩
  · rintro ⟨h, h', he⟩
    have hm := scalarForm_mem h
    have hc := hback _ h h'
    simp only [scalarForm_rankZeroForm] at hm hc
    exact ⟨hm, hc, e.injective he⟩

end General

section Plane

open AtiyahClassSanity

/-- On the plane the form `dz̄ ⊗ S = ∂̄ (z̄ S)` is not zero for `S ≠ 0`, and its class is zero. -/
theorem isClassOf_plane (S : CovariantTensor ℂ 3) (hS : S ≠ 0) :
    ∃ Φ : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 3,
      (∀ z u : ℂ, Φ z (fun _ => u) = conj u • S) ∧ Φ ≠ 0 ∧
        IsClassOf Φ (0 : TensorDolbeaultCohomology ℂ ℂ 3 1) := by
  obtain ⟨h, -⟩ := (tensorDolbeault_values S 0 0).1
  refine ⟨_, fun z u => (tensorDolbeault_values S z u).1.2, fun hne => ?_,
    isSmoothTensorForm_tensorDolbeault h, tensorDolbeault_tensorDolbeault h,
    (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨_, h⟩, rfl⟩⟩
  have h1 := (tensorDolbeault_values S 0 1).1.2.symm.trans
    (DFunLike.congr_fun (congrFun hne 0) fun _ => (1 : ℂ))
  simp at h1
  exact hS h1

end Plane

section Sphere

open Canon.Models.RiemannSphereOnePoint AtiyahClassSanity

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- `dz̄ ⊗ dz / (1 + |z|²)²` on the sphere has a class in `H^{0,1}(X, T*)` and it is not zero: else
a connection would have curvature zero. -/
theorem exists_class_sphere :
    ∃ c : TensorDolbeaultCohomology ℂ (OnePoint ℂ) 1 1,
      IsClassOf (sphereForm (fun z => ((1 + z * conj z) ^ 2)⁻¹) 1) c ∧ c ≠ 0 := by
  set c₀ : ℂ → ℂ := fun z => ((1 + z * conj z) ^ 2)⁻¹
  have hs : IsSmoothTensorForm (sphereForm c₀ 1) := isSmoothTensorForm_sphere.1
  have hclosed : tensorDolbeault (sphereForm c₀ 1) hs = 0 := funext fun x => by
    have ha := (isSmoothTensorForm_tensorDolbeault hs).1 x
    refine ContinuousAlternatingMap.ext (M := ℂ) fun v => ContinuousMultilinearMap.ext fun w => ?_
    let ev : CovariantTensor ℂ 1 →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 => ℂ) ℂ w
    have hz : (ev.restrictScalars ℝ).compContinuousAlternatingMap
        (show ℂ [⋀^Fin 2]→L[ℝ] CovariantTensor ℂ 1 from
          tensorDolbeault (sphereForm c₀ 1) hs x) = 0 :=
      IsAntilinearForm.eq_zero_of_finrank_lt (fun v j => by
        exact ((congrArg ev (ha v j)).trans (map_neg ev _)).trans
          (congrArg _ (map_smul ev I _))) (by rw [Module.finrank_self]; omega)
    exact DFunLike.congr_fun hz v
  refine ⟨_, ⟨hs, hclosed, rfl⟩, fun h0 => ?_⟩
  obtain ⟨⟨ψ, hψ⟩, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  change tensorDolbeault ψ hψ = sphereForm c₀ 1 at he
  let f : OnePoint ℂ → CovariantTensor ℂ 1 := fun x =>
    (show ℂ [⋀^Fin 0]→L[ℝ] CovariantTensor ℂ 1 from ψ x) 0
  let g : OnePoint ℂ → ℂ := fun x => f x fun _ => 1
  let Δ : OnePoint ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ := fun x => roundConnection x + ((2 : ℂ) * g x) • mu
  have hψf : ψ = zeroTensorForm f := funext fun x => ContinuousAlternatingMap.ext (M := ℂ)
    fun v => congrArg _ (funext fun i => i.elim0)
  have hread : ∀ (a : OnePoint ℂ) (z : ℂ), z ∈ (extChartAt 𝓘(ℂ, ℂ) a).target →
      christoffelInChart Δ a z =
        christoffelInChart roundConnection a z +
          ((2 : ℂ) * tensorFieldInChart a f z (fun _ => 1)) • mu := by
    intro a z hz
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    set x := (extChartAt 𝓘(ℂ, ℂ) a).symm z
    set J := chartChangeDeriv a x z with hJ
    set K := tangentCoordChange 𝓘(ℂ, ℂ) x a x
    have hf : tensorFieldInChart a f z (fun _ => 1) = J 1 * g x := by
      rw [tensorFieldInChart_apply]
      show f x (fun _ => J 1) = J 1 * g x
      have h := (f x).map_smul_univ (fun _ => J 1) fun _ => (1 : ℂ)
      simpa [g] using h
    have hK : K (J 1) = 1 := by
      have := chartDeriv_inv (mem_chartOverlap_self hz) (1 : ℂ)
      rw [chartChangeDeriv, symm_chartChange (mem_chartOverlap_self hz)] at this
      exact this
    have hd := AtiyahClassSanity.christoffelInChart_difference roundConnection Δ a z 1 1
    rw [← hJ] at hd
    simp only [add_apply, smul_apply, hf]
    rw [eq_add_of_sub_eq' hd]
    have hd' : (Δ x - roundConnection x) (J 1) (J 1) = (2 * g x * J 1) • J 1 := by
      simp [Δ, mu]
      ring
    rw [hd', map_smul, hK]
    simp [mu]
    ring
  have hsm : ∀ a : OnePoint ℂ, ContDiffOn ℝ ∞ (fun z => tensorFieldInChart a f z (fun _ => 1))
      (extChartAt 𝓘(ℂ, ℂ) a).target := fun a => by
    refine (((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 => ℂ) ℂ fun _ => 1).restrictScalars
      ℝ).contDiff.comp_contDiffOn ((ContinuousAlternatingMap.apply ℝ ℂ (CovariantTensor ℂ 1)
        (0 : Fin 0 → ℂ)).contDiff.comp_contDiffOn (hψ.2 a))).congr fun z _ => ?_
    show _ = (tensorFormInChart a ψ z 0) fun _ => 1
    rw [hψf, tensorFormInChart_zeroTensorForm]
    rfl
  have hΔ : IsConnectionOneZero Δ := fun a =>
    ((isConnectionOneZero_round a).add
      ((contDiffOn_const.mul (hsm a)).smul contDiffOn_const)).congr fun z hz => hread a z hz
  obtain ⟨z, hz⟩ := atiyahForm_sphere_ne_zero Δ hΔ
  refine hz (ContinuousAlternatingMap.ext (M := ℂ) fun v => ?_)
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
  set a : OnePoint ℂ := (z : OnePoint ℂ)
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) a).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℂ, ℂ)) a)
  refine (AtiyahClassSanity.atiyahForm_apply Δ a v).trans ?_
  show dbarAt (christoffelInChart Δ a) _ (v 0) = 0
  have hev : christoffelInChart Δ a =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) a a)] fun y =>
      christoffelInChart roundConnection a y + ((2 : ℂ) * tensorFieldInChart a f y fun _ => 1) • mu :=
    Filter.eventually_of_mem hn (hread a)
  rw [hev.dbarAt_eq]
  have hdr := ((isConnectionOneZero_round a).contDiffAt hn).differentiableAt (by simp)
  have hdt := ((hsm a).contDiffAt hn).differentiableAt (by simp)
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight mu
  have hdt2 : DifferentiableAt ℝ
      (fun y => (2 : ℂ) * tensorFieldInChart a f y (fun _ => 1)) (extChartAt 𝓘(ℂ, ℂ) a a) :=
    (differentiableAt_const _).mul hdt
  have h2 : ∀ u, dbarAt (fun y => (2 : ℂ) * tensorFieldInChart a f y (fun _ => 1))
      (extChartAt 𝓘(ℂ, ℂ) a a) u = 2 * (c₀ z * conj u) := fun u => by
    refine (dbarAt_clm (ContinuousLinearMap.mul ℂ ℂ 2) hdt u).trans ?_
    rw [ContinuousLinearMap.mul_apply']
    congr 1
    have h := congrFun he a
    have hz0 : IsSmoothTensorForm (zeroTensorForm f) := by rw [← hψf]; exact hψ
    rw [tensorDolbeault_congr hψ hz0 hψf, tensorDolbeault_zeroTensorForm] at h
    have h' := DFunLike.congr_fun (DFunLike.congr_fun h fun _ => u) fun _ => (1 : ℂ)
    let ev : CovariantTensor ℂ 1 →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 => ℂ) ℂ fun _ => 1
    have hfd : DifferentiableAt ℝ (tensorFieldInChart a f) (extChartAt 𝓘(ℂ, ℂ) a a) := by
      refine (((ContinuousAlternatingMap.apply ℝ ℂ (CovariantTensor ℂ 1)
        (0 : Fin 0 → ℂ)).contDiff.comp_contDiffOn (hψ.2 a)).congr fun y _ => ?_).contDiffAt hn
        |>.differentiableAt (by simp)
      show _ = tensorFormInChart a ψ y 0
      rw [hψf, tensorFormInChart_zeroTensorForm]
      rfl
    refine (dbarAt_clm ev hfd u).trans (h'.trans ?_)
    show (conj u • (c₀ z • ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ)) (fun _ => 1) = _
    simp [mul_comm]
  refine (congrArg (fun T : ℂ →L[ℝ] ℂ →L[ℂ] ℂ →L[ℂ] ℂ => T (v 0)) (dbarAt_add hdr
    ((L.restrictScalars ℝ).differentiableAt.comp _ hdt2))).trans ?_
  rw [add_apply]
  have hr : dbarAt (christoffelInChart roundConnection a) (extChartAt 𝓘(ℂ, ℂ) a a) (v 0) =
      (-2 / (1 + z * conj z) ^ 2 * conj (v 0)) • mu := by
    rw [← atiyahForm_round z (v 0), AtiyahClassSanity.atiyahForm_apply]
  have hl : dbarAt (fun y => L ((2 : ℂ) * tensorFieldInChart a f y (fun _ => 1)))
      (extChartAt 𝓘(ℂ, ℂ) a a) (v 0) = (2 * (c₀ z * conj (v 0))) • mu :=
    (dbarAt_clm L hdt2 (v 0)).trans (by rw [h2]; rfl)
  refine (congrArg₂ (· + ·) hr hl).trans ?_
  rw [← add_smul]
  convert zero_smul ℂ mu using 2
  simp [c₀]
  ring

end Sphere

end

end Manifold.TensorDolbeaultSanity
