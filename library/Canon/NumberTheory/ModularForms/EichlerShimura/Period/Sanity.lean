import Canon.NumberTheory.ModularForms.EichlerShimura.Period
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Manifold TopologicalSpace CategoryTheory Limits Opposite AlgebraicTopology Matrix
open UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

noncomputable section

namespace EllipticFamily

/-- Non-instance: the identity `ℂ → ℂ` (fibres are points, not tori) is not an elliptic family. -/
theorem not_exists_ellipticFamily_proj_eq_id :
    ¬ ∃ F : EllipticFamily 𝓘(ℂ) ℂ 𝓘(ℂ) ℂ, F.proj = id := by
  rintro ⟨F, hF⟩
  obtain ⟨L, φ, -, -, hrange, hφ⟩ := F.exists_uniformization 0
  have h : ∀ a, φ a = 0 := fun a => by
    have : φ a ∈ Set.range φ := ⟨a, rfl⟩
    rw [hrange, hF] at this
    simpa using this
  exact L.ω₁_div_two_notMem_lattice (by simpa using (hφ (L.ω₁ / 2) 0).1 (by rw [h, h]))

variable {FS : Type} [NormedAddCommGroup FS] [NormedSpace ℂ FS] {HS : Type} [TopologicalSpace HS]
  {IS : ModelWithCorners ℂ FS HS} [IS.Boundaryless] {S : Type} [TopologicalSpace S]
  [ChartedSpace HS S] [IsManifold IS ⊤ S]
  {FE : Type} [NormedAddCommGroup FE] [NormedSpace ℂ FE] {HE : Type} [TopologicalSpace HE]
  {IE : ModelWithCorners ℂ FE HE} [IE.Boundaryless] {E : Type} [TopologicalSpace E]
  [ChartedSpace HE E] [IsManifold IE ⊤ E] [T2Space E] [FiniteDimensional ℂ FS]
  [FiniteDimensional ℂ FE] (F : EllipticFamily IS S IE E)

/-- Every fibre `E_s` is compact (it is a complex torus). -/
theorem isCompact_fiber (s : S) : IsCompact (F.proj ⁻¹' {s}) :=
  F.isProperMap_proj.isCompact_preimage isCompact_singleton

/-- `Lie(E)_s` is vertical: `d proj` kills it. -/
theorem mfderiv_proj_eq_zero_of_mem_lieAlgebra (s : S) (v : TangentSpace IE (F.zero s))
    (hv : v ∈ F.lieAlgebra s) : mfderiv IE IS F.proj (F.zero s) v = 0 :=
  LinearMap.mem_ker.mp hv

/-- `Lie(E)_s` meets the tangent directions of the section `e` only in `0`. -/
theorem lieAlgebra_inf_range_mfderiv_zero (s : S) :
    F.lieAlgebra s ⊓ LinearMap.range (mfderiv IS IE F.zero s :
      TangentSpace IS s →ₗ[ℂ] TangentSpace IE (F.zero s)) = ⊥ := by
  have hc : ∀ w, mfderiv IE IS F.proj (F.zero s) (mfderiv IS IE F.zero s w) = w := by
    intro w
    have h := mfderiv_comp s (F.mdifferentiable_proj (F.zero s)) (F.mdifferentiable_zero s)
    rw [show F.proj ∘ F.zero = id from funext F.proj_zero, mfderiv_id] at h
    exact (congrArg (fun L => L w) h).symm
  rw [eq_bot_iff]
  rintro v ⟨hv, w, rfl⟩
  have hw : w = 0 := by rw [← hc w]; exact hv
  simp [hw]

/-- `T_{e(s)} E = Lie(E)_s + d e (T_s S)`. -/
theorem lieAlgebra_sup_range_mfderiv_zero (s : S) :
    F.lieAlgebra s ⊔ LinearMap.range (mfderiv IS IE F.zero s :
      TangentSpace IS s →ₗ[ℂ] TangentSpace IE (F.zero s)) = ⊤ := by
  have hc : ∀ w, mfderiv IE IS F.proj (F.zero s) (mfderiv IS IE F.zero s w) = w := by
    intro w
    have h := mfderiv_comp s (F.mdifferentiable_proj (F.zero s)) (F.mdifferentiable_zero s)
    rw [show F.proj ∘ F.zero = id from funext F.proj_zero, mfderiv_id] at h
    exact (congrArg (fun L => L w) h).symm
  rw [eq_top_iff]
  intro v _
  refine Submodule.mem_sup.mpr ⟨v - mfderiv IS IE F.zero s (mfderiv IE IS F.proj (F.zero s) v), ?_,
    _, ⟨_, rfl⟩, sub_add_cancel _ _⟩
  show mfderiv IE IS F.proj (F.zero s)
    (v - mfderiv IS IE F.zero s (mfderiv IE IS F.proj (F.zero s) v)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (hc _).symm

/-- Covectors pulled back from `S` vanish in `ω_s = e*Ω¹_{E/S}`. -/
theorem mk_comp_mfderiv_eq_zero (s : S)
    (η : Module.Dual ℂ (TangentSpace IS (F.proj (F.zero s)))) :
    (Submodule.Quotient.mk (η ∘ₗ (mfderiv IE IS F.proj (F.zero s) :
      TangentSpace IE (F.zero s) →ₗ[ℂ] TangentSpace IS (F.proj (F.zero s)))) :
        F.invariantDifferentials s) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨η, rfl⟩

/-- A covector vanishing on `Lie(E)_s` vanishes in `ω_s` (so `ω_s` is the dual of `Lie(E)_s`). -/
theorem mk_eq_zero_of_forall_lieAlgebra (s : S) (ξ : Module.Dual ℂ (TangentSpace IE (F.zero s)))
    (hξ : ∀ v ∈ F.lieAlgebra s, ξ v = 0) :
    (Submodule.Quotient.mk ξ : F.invariantDifferentials s) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  exact (Submodule.mem_dualAnnihilator ξ).mpr hξ

/-- Duality: `ω_s ≅ Lie(E)_s^∨`, i.e. `Lie(E) ⊗ ω ≅ O_S` fibrewise. -/
theorem nonempty_invariantDifferentials_linearEquiv_dual (s : S) :
    Nonempty (F.invariantDifferentials s ≃ₗ[ℂ] Module.Dual ℂ (F.lieAlgebra s)) := by
  dsimp only [invariantDifferentials]
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  exact ⟨Subspace.quotAnnihilatorEquiv _⟩

/-- Degenerate case: over a base of dimension `0`, `Lie(E)_s` is the whole of `T_{e(s)} E`. -/
theorem lieAlgebra_eq_top [Subsingleton FS] (s : S) : F.lieAlgebra s = ⊤ := by
  rw [lieAlgebra, LinearMap.ker_eq_top]
  ext v
  exact Subsingleton.elim (α := FS) _ _

/-- Degree check: `H¹` of a totally disconnected space vanishes, so the presheaf of a map with
totally disconnected source is zero (it would not be in degree `0`). -/
theorem isZero_cohomologyPresheaf_of_totallyDisconnected (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace X] (f : C(X, Y))
    (U : Opens Y) : IsZero ((f.cohomologyPresheaf R).obj (op U)) := by
  have : TotallyDisconnectedSpace
      ((Opens.toTopCat (TopCat.of X)).obj ((Opens.map (TopCat.ofHom f)).obj U)) :=
    Subtype.totallyDisconnectedSpace
  have h := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} R) 1
    (ModuleCat.of R R) ((Opens.toTopCat (TopCat.of X)).obj ((Opens.map (TopCat.ofHom f)).obj U))
    one_ne_zero
  exact @ModuleCat.isZero_of_subsingleton R _ _
    ⟨fun a b => h.eq_of_src (Y := ModuleCat.of R R) a b⟩

/-- Sheaf-level degree check: `R¹f_*R` vanishes for a map with totally disconnected
source, because sheafification preserves the zero object. -/
theorem isZero_cohomologySheaf_of_totallyDisconnected (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace X] (f : C(X, Y)) :
    IsZero (f.cohomologySheaf R) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{0} R)).map_isZero <|
    Functor.isZero _ fun U =>
    isZero_cohomologyPresheaf_of_totallyDisconnected R f U.unop

/-- Degree check for `T_ℤ = R¹f_*ℤ`: the sheaf through which `homologyLocalSystem` is defined
vanishes for a map with totally disconnected source (it would not in degree `0`). -/
theorem isZero_cohomologySheaf_int_of_totallyDisconnected {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace X] (f : C(X, Y)) :
    IsZero (f.cohomologySheaf ℤ) :=
  isZero_cohomologySheaf_of_totallyDisconnected ℤ f

/-- Degree check for `T_ℚ = R¹f_*ℚ`: the sheaf through which `rationalHomologyLocalSystem` is
defined vanishes for a map with totally disconnected source (it would not in degree `0`). -/
theorem isZero_cohomologySheaf_rat_of_totallyDisconnected {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace X] (f : C(X, Y)) :
    IsZero (f.cohomologySheaf ℚ) :=
  isZero_cohomologySheaf_of_totallyDisconnected ℚ f

/-- Homotopy invariance (the mechanism that makes `R¹f_*` locally constant): if the inclusion
`f⁻¹U ↪ f⁻¹V` is a homotopy equivalence, the restriction map `H¹(f⁻¹V) → H¹(f⁻¹U)` of the
presheaf is an isomorphism. -/
theorem isIso_cohomologyPresheaf_map_of_homotopic (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {U V : Opens Y} (hUV : U ≤ V)
    (r : C(f ⁻¹' (V : Set Y), f ⁻¹' (U : Set Y)))
    (h₁ : (r.comp (ContinuousMap.inclusion (Set.preimage_mono hUV))).Homotopic
      (ContinuousMap.id _))
    (h₂ : ((ContinuousMap.inclusion (Set.preimage_mono hUV)).comp r).Homotopic
      (ContinuousMap.id _)) :
    IsIso ((f.cohomologyPresheaf R).map (homOfLE hUV).op) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)
  let A := (Opens.toTopCat (TopCat.of X)).obj ((Opens.map (TopCat.ofHom f)).obj U)
  let B := (Opens.toTopCat (TopCat.of X)).obj ((Opens.map (TopCat.ofHom f)).obj V)
  let i : A ⟶ B := (Opens.toTopCat (TopCat.of X)).map ((Opens.map (TopCat.ofHom f)).map
    (homOfLE hUV))
  let r' : B ⟶ A := TopCat.ofHom r
  have e₁ : H.map (i ≫ r') = H.map (𝟙 A) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h₁.some _ 1
  have e₂ : H.map (r' ≫ i) = H.map (𝟙 B) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h₂.some _ 1
  have : IsIso (H.map i) :=
    ⟨H.map r', by rw [← H.map_comp, e₁, H.map_id], by rw [← H.map_comp, e₂, H.map_id]⟩
  change IsIso (((linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map (H.map i).op)
  infer_instance

/-- The standard orientation form `(x, y) ↦ x₀ y₁ - x₁ y₀` on `ℤ²`. -/
def stdForm : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The coordinate swap of `ℤ²`. -/
def swapEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap 0 1)

/-- Non-instance: the identity of `ℤ²` induces `+1` on `⋀²`, so it is not permitted. -/
theorem not_isPermittedIso_refl :
    ¬ LinearEquiv.IsPermittedIso stdForm (LinearEquiv.refl ℤ (Fin 2 → ℤ)) := by
  intro h
  have := h (Pi.single 0 1) (Pi.single 1 1)
  norm_num [stdForm] at this

/-- The swap `e₁ ↔ e₂` induces `-1` on `⋀²`, so it is permitted. -/
theorem isPermittedIso_swap : swapEquiv.IsPermittedIso stdForm := by
  intro x y
  simp [stdForm, swapEquiv, LinearEquiv.funCongrLeft_apply]
  try ring

/-- `E⁰ = S`: the empty fibre power is the whole base. -/
theorem fiberPower_zero : F.fiberPower 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ i => Fin.elim0 i

/-- `E¹ = E`: the first fibre power projects bijectively onto `E`. -/
theorem bijective_fiberPower_one : Function.Bijective (fun p : F.fiberPower 1 => p.1.2 0) := by
  refine ⟨fun p q h => ?_, fun x => ⟨⟨(F.proj x, fun _ => x), fun _ => rfl⟩, rfl⟩⟩
  have h2 : p.1.2 = q.1.2 := funext fun i => by rw [Subsingleton.elim i 0]; exact h
  have h1 : p.1.1 = q.1.1 := by rw [← p.2 0, ← q.2 0, h2]
  exact Subtype.ext (Prod.ext h1 h2)

end EllipticFamily

namespace UpperHalfPlane

/-- The point `(τ, 1)` of `h^±(2)` (the periods of `Λ_τ`). -/
def periodPoint (τ : ℍ) : periodDomain :=
  ⟨((τ : ℂ), 1), by show (τ : ℂ).re * (1 : ℂ).im - (τ : ℂ).im * (1 : ℂ).re < 0; simp [τ.im_pos]⟩

/-- `(τ, 1) ∈ h^±(2)` for every `τ ∈ ℍ`: `e₁ ↦ τ, e₂ ↦ 1` reverses orientation. -/
theorem mk_mem_periodDomain (τ : ℍ) : ((τ : ℂ), (1 : ℂ)) ∈ periodDomain := by
  show (τ : ℂ).re * (1 : ℂ).im - (τ : ℂ).im * (1 : ℂ).re < 0
  simp [τ.im_pos]

/-- Non-instance: `e₁ ↦ 1, e₂ ↦ i` preserves orientation, so it is not in `h^±(2)`. -/
theorem one_I_not_mem_periodDomain : ((1 : ℂ), Complex.I) ∉ periodDomain := by
  show ¬ ((1 : ℂ).re * Complex.I.im - (1 : ℂ).im * Complex.I.re < 0)
  simp

/-- Points of `h^±(2)` are `ℝ`-isomorphisms: `φ e₁, φ e₂` are `ℝ`-independent. -/
theorem linearIndependent_of_mem_periodDomain (ω : periodDomain) :
    LinearIndependent ℝ ![ω.1.1, ω.1.2] := by
  have h : ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re < 0 := ω.2
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  simp at hre him
  constructor
  · have : s * (ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re) = 0 := by
      linear_combination ω.1.2.im * hre - ω.1.2.re * him
    exact (mul_eq_zero.mp this).resolve_right h.ne
  · have : t * (ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re) = 0 := by
      linear_combination ω.1.1.re * him - ω.1.1.im * hre
    exact (mul_eq_zero.mp this).resolve_right h.ne

/-- In the standard basis the coordinate of `(τ, 1)` is `τ`. -/
theorem coordinate_one_periodPoint (τ : ℍ) : coordinate 1 (by simp) (periodPoint τ) = τ := by
  ext; simp [coordinate, periodPoint]

/-- In the basis `x₁ = e₂, x₂ = -e₁` the coordinate of `(τ, 1)` is `S • τ = -1/τ`. -/
theorem coordinate_S_periodPoint (τ : ℍ) :
    coordinate !![0, 1; -1, 0] (by simp [Matrix.det_fin_two_of]) (periodPoint τ) =
      ModularGroup.S • τ := by
  ext
  rw [modular_S_smul]
  simp [coordinate, periodPoint]

/-- The coordinate is invariant under `ℂ^×`, so it is a function on `X = h^±(2)/ℂ^×`. -/
theorem coordinate_eq_of_eq_smul (x : Matrix (Fin 2) (Fin 2) ℝ) (hx : 0 < x.det) (c : ℂ)
    (ω ω' : periodDomain) (h : (ω' : ℂ × ℂ) = c • (ω : ℂ × ℂ)) :
    coordinate x hx ω' = coordinate x hx ω := by
  have hc : c ≠ 0 := by
    rintro rfl
    have h2 : ω'.1.1.re * ω'.1.2.im - ω'.1.1.im * ω'.1.2.re < 0 := ω'.2
    rw [h] at h2
    simp at h2
  ext
  simp only [coordinate, coe_mk]
  rw [show ω'.1.1 = c * ω.1.1 from congrArg Prod.fst h,
    show ω'.1.2 = c * ω.1.2 from congrArg Prod.snd h,
    show (x 0 0 : ℂ) * (c * ω.1.1) + x 0 1 * (c * ω.1.2) = c * (x 0 0 * ω.1.1 + x 0 1 * ω.1.2)
      by ring,
    show (x 1 0 : ℂ) * (c * ω.1.1) + x 1 1 * (c * ω.1.2) = c * (x 1 0 * ω.1.1 + x 1 1 * ω.1.2)
      by ring,
    mul_div_mul_left _ _ hc]

/-- `T = (1 1; 0 1)` in `SL(2, ℝ)`. -/
def T₁ : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Precomposition with `T` sends the periods `(τ, 1)` to `(τ, τ + 1)`. -/
theorem coe_op_T_smul_periodPoint (τ : ℍ) :
    ((MulOpposite.op T₁ • periodPoint τ : periodDomain) : ℂ × ℂ) = ((τ : ℂ), (τ : ℂ) + 1) := by
  change ((τ : ℂ) * ((1 : ℝ) : ℂ) + 1 * ((0 : ℝ) : ℂ),
    (τ : ℂ) * ((1 : ℝ) : ℂ) + 1 * ((1 : ℝ) : ℂ)) = _
  simp

/-- On `ℍ`, `τ · T = Tᵀ • τ = τ / (τ + 1)`. -/
theorem coe_op_T_smul (τ : ℍ) : ((MulOpposite.op T₁ • τ : ℍ) : ℂ) = τ / (τ + 1) := by
  change ((SpecialLinearGroup.transpose T₁ • τ : ℍ) : ℂ) = _
  rw [coe_specialLinearGroup_apply]
  change (((1 : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ)) / (((1 : ℝ) : ℂ) * τ + ((1 : ℝ) : ℂ)) = _
  simp

/-- Comparison: the coordinate carries the precomposition action on `h^±(2)` to the action on
`ℍ`, i.e. `z(φ ∘ γ) = γᵀ • z(φ)`. -/
theorem coordinate_op_smul (γ : SL(2, ℝ)) (ω : periodDomain) :
    coordinate 1 (by simp) (MulOpposite.op γ • ω) =
      MulOpposite.op γ • coordinate 1 (by simp) ω := by
  have hω2 : ω.1.2 ≠ 0 := by
    intro h0
    have h : ω.1.1.re * ω.1.2.im - ω.1.1.im * ω.1.2.re < 0 := ω.2
    simp [h0] at h
  have e1 : ((coordinate 1 (by simp) (MulOpposite.op γ • ω) : ℍ) : ℂ) =
      (ω.1.1 * γ.1 0 0 + ω.1.2 * γ.1 1 0) / (ω.1.1 * γ.1 0 1 + ω.1.2 * γ.1 1 1) := by
    simp [coordinate]
  have e2 : ((coordinate 1 (by simp) ω : ℍ) : ℂ) = ω.1.1 / ω.1.2 := by simp [coordinate]
  have e3 : ((MulOpposite.op γ • coordinate 1 (by simp) ω : ℍ) : ℂ) =
      (γ.1 0 0 * (ω.1.1 / ω.1.2) + γ.1 1 0) / (γ.1 0 1 * (ω.1.1 / ω.1.2) + γ.1 1 1) := by
    change ((SpecialLinearGroup.transpose γ • coordinate 1 _ ω : ℍ) : ℂ) = _
    rw [coe_specialLinearGroup_apply, e2]
    simp [SpecialLinearGroup.coe_transpose]
  ext
  rw [e1, e3, mul_div_assoc', mul_div_assoc', div_add' _ _ _ hω2, div_add' _ _ _ hω2,
    div_div_div_cancel_right₀ hω2]
  congr 1 <;> ring

/-- `F¹` is a line. -/
theorem finrank_hodgeFiltration (τ : ℍ) : Module.finrank ℂ (hodgeFiltration τ) = 1 :=
  finrank_span_singleton fun h => by simpa using congrFun h 1

/-- The periods `(τ, 1)` of `dz` lie in `F¹`. -/
theorem periods_mem_hodgeFiltration (τ : ℍ) : ![(τ : ℂ), 1] ∈ hodgeFiltration τ :=
  Submodule.mem_span_singleton_self _

/-- Non-instance: the periods `(τ̄, 1)` of `dz̄` are not in `F¹` (`H^{0,1} ∩ F¹ = 0`). -/
theorem conj_periods_not_mem_hodgeFiltration (τ : ℍ) :
    ![conj (τ : ℂ), 1] ∉ hodgeFiltration τ := by
  rw [hodgeFiltration, Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h1 := congrFun ha 1
  have h0 := congrFun ha 0
  simp at h1 h0
  rw [h1, one_mul] at h0
  have := congrArg Complex.im h0
  simp at this
  linarith [τ.im_pos]

end UpperHalfPlane

namespace Given_69169ec7

namespace GivenExample

def target : Prop :=
    ∃ (FS : Type)
      (inst1 : NormedAddCommGroup.{0} FS)
      (inst2 : NormedSpace.{0, 0} Complex FS)
      (HS : Type)
      (inst4 : TopologicalSpace.{0} HS)
      (IS : ModelWithCorners.{0, 0, 0} Complex FS HS)
      (S : Type)
      (inst7 : TopologicalSpace.{0} S)
      (inst8 : ChartedSpace.{0, 0} HS S)
      (FE : Type)
      (inst10 : NormedAddCommGroup.{0} FE)
      (inst11 : NormedSpace.{0, 0} Complex FE)
      (HE : Type)
      (inst13 : TopologicalSpace.{0} HE)
      (IE : ModelWithCorners.{0, 0, 0} Complex FE HE)
      (E : Type)
      (inst16 : TopologicalSpace.{0} E)
      (inst17 : ChartedSpace.{0, 0} HE E)
      (inst18 : ModelWithCorners.Boundaryless.{0, 0, 0} IS)
      (inst19 : IsManifold.{0, 0, 0, 0} IS Top.top.{0} S)
      (inst20 : ModelWithCorners.Boundaryless.{0, 0, 0} IE)
      (inst21 : IsManifold.{0, 0, 0, 0} IE Top.top.{0} E)
      (inst22 : T2Space.{0} E)
      (inst23 : FiniteDimensional.{0, 0} Complex FS)
      (inst24 : FiniteDimensional.{0, 0} Complex FE),
      Nontrivial.{0} FS ∧
      Nontrivial.{0} HS ∧
      Nontrivial.{0} S ∧
      Nontrivial.{0} FE ∧
      Nontrivial.{0} HE ∧
      Nontrivial.{0} E ∧
      ∃ (s : EllipticFamily IS S IE E),
      ∃ (s₁ : S), ∀ (U : Set S), U ∈ nhds s₁ → ∃ (s₂ : S), s₂ ∈ U ∧
        ∃ (L₁ L₂ : PeriodPair) (φ₁ φ₂ : Complex → E),
          (MDifferentiable (modelWithCornersSelf Complex Complex) IE φ₁ ∧ φ₁ 0 = s.zero s₁ ∧
            Set.range φ₁ = Set.preimage s.proj {s₁} ∧ ∀ (a b : Complex), φ₁ a = φ₁ b ↔ a - b ∈ L₁.lattice) ∧
          (MDifferentiable (modelWithCornersSelf Complex Complex) IE φ₂ ∧ φ₂ 0 = s.zero s₂ ∧
            Set.range φ₂ = Set.preimage s.proj {s₂} ∧ ∀ (a b : Complex), φ₂ a = φ₂ b ↔ a - b ∈ L₂.lattice) ∧
          ¬ ∃ (c : Complex), c ≠ 0 ∧ ∀ (z : Complex), z ∈ L₂.lattice ↔ ∃ (w : Complex), w ∈ L₁.lattice ∧ z = c * w

end GivenExample

noncomputable section

namespace EF

open Complex Set Filter Topology
open scoped Manifold

/-- The second real coordinate of `u` in the real basis `(1, w)` of `ℂ` (for `Im w ≠ 0`). -/
def Y (w u : ℂ) : ℝ := u.im / w.im

/-- The first real coordinate of `u` in the real basis `(1, w)` of `ℂ` (for `Im w ≠ 0`). -/
def X (w u : ℂ) : ℝ := u.re - u.im / w.im * w.re

lemma X_add_Y_mul {w : ℂ} (hw : w.im ≠ 0) (u : ℂ) : (X w u : ℂ) + (Y w u : ℂ) * w = u := by
  apply Complex.ext
  · simp [X, Y]
  · simp [X, Y]
    field_simp

lemma Y_comb {w : ℂ} (hw : w.im ≠ 0) (x y : ℝ) : Y w ((x : ℂ) + (y : ℂ) * w) = y := by
  simp [Y, hw]

lemma X_comb {w : ℂ} (hw : w.im ≠ 0) (x y : ℝ) : X w ((x : ℂ) + (y : ℂ) * w) = x := by
  simp [X, hw]

lemma X_add (w u v : ℂ) : X w (u + v) = X w u + X w v := by
  simp [X]
  ring

lemma Y_add (w u v : ℂ) : Y w (u + v) = Y w u + Y w v := by
  simp [Y]
  ring

lemma isOpen_im_pos : IsOpen {q : ℂ × ℂ | 0 < q.1.im} :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)

lemma continuousOn_Y : ContinuousOn (fun q : ℂ × ℂ => Y q.1 q.2) {q | 0 < q.1.im} := by
  unfold Y
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro q hq
  exact ne_of_gt hq

lemma continuousOn_X : ContinuousOn (fun q : ℂ × ℂ => X q.1 q.2) {q | 0 < q.1.im} := by
  unfold X
  refine ContinuousOn.sub (by fun_prop)
    (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (by fun_prop))
  intro q hq
  exact ne_of_gt hq

/-- The homeomorphism `(w, x, y) ↦ (w, x + y w)` between `{0 < Im w} × ℝ × ℝ` and
`{0 < Im w} × ℂ`, as an open partial homeomorphism from `ℂ × ℝ × ℝ` to `ℂ × ℂ`. -/
def Psi : OpenPartialHomeomorph (ℂ × ℝ × ℝ) (ℂ × ℂ) where
  toFun p := (p.1, (p.2.1 : ℂ) + (p.2.2 : ℂ) * p.1)
  invFun q := (q.1, X q.1 q.2, Y q.1 q.2)
  source := {p | 0 < p.1.im}
  target := {q | 0 < q.1.im}
  map_source' := fun p hp => hp
  map_target' := fun q hq => hq
  left_inv' := fun p hp => by
    have h : p.1.im ≠ 0 := ne_of_gt hp
    simp only [X_comb h, Y_comb h]
  right_inv' := fun q hq => by
    have h : q.1.im ≠ 0 := ne_of_gt hq
    simp only [X_add_Y_mul h]
  open_source := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  open_target := isOpen_im_pos
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    refine ContinuousOn.prodMk continuousOn_fst ?_
    exact ContinuousOn.prodMk continuousOn_X continuousOn_Y

/-- The circle `ℝ / ℤ`. -/
abbrev T : Type := AddCircle (1 : ℝ)

/-- The chart of the circle which is inverse to the quotient map `ℝ → ℝ / ℤ` on `(a, a + 1)`;
it is defined on the complement of the class of `a`. -/
def circ (a : ℝ) : OpenPartialHomeomorph T ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

lemma continuous_coeT : Continuous (fun x : ℝ => (x : T)) := AddCircle.continuous_mk' (1 : ℝ)

lemma coe_intCast (m : ℤ) : (((m : ℝ)) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩

lemma coeT_eq_iff (x y : ℝ) : ((x : ℝ) : T) = (y : T) ↔ ∃ m : ℤ, x - y = m := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩

/-- Near a real number `x₀` whose class is in the domain of `circ a`, the chart `circ a` composed
with the quotient map is a translation by an integer. -/
lemma circ_coe_eventually (a x₀ : ℝ) (h : (x₀ : T) ≠ (a : T)) :
    ∃ m : ℤ, ∀ᶠ x : ℝ in 𝓝 x₀, circ a (x : T) = x + (m : ℝ) := by
  have hs : (x₀ : T) ∈ (circ a).source := h
  have ht : circ a (x₀ : T) ∈ Ioo a (a + 1) := (circ a).map_source hs
  have hl : ((circ a (x₀ : T) : ℝ) : T) = (x₀ : T) := (circ a).left_inv hs
  have h0 : (((circ a (x₀ : T) - x₀ : ℝ)) : T) = 0 := by
    rw [AddCircle.coe_sub, hl, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  refine ⟨m, ?_⟩
  have hm' : circ a (x₀ : T) = x₀ + m := by
    simp at hm
    linarith
  have hopen : ∀ᶠ x in 𝓝 x₀, x + (m : ℝ) ∈ Ioo a (a + 1) := by
    have hc : ContinuousAt (fun x : ℝ => x + (m : ℝ)) x₀ := by fun_prop
    refine hc.eventually (isOpen_Ioo.mem_nhds ?_)
    show x₀ + (m : ℝ) ∈ Ioo a (a + 1)
    rw [← hm']
    exact ht
  filter_upwards [hopen] with x hx
  have e1 : (x : T) = ((x + (m : ℝ) : ℝ) : T) := by
    rw [AddCircle.coe_add, coe_intCast, add_zero]
  rw [e1]
  exact (circ a).right_inv hx

/-- A real number whose class in `ℝ / ℤ` differs from `θ`. -/
def pick (θ : T) : ℝ := if θ = ((0 : ℝ) : T) then 1 / 2 else 0

lemma half_ne_zero : (((1 / 2 : ℝ)) : T) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  have h2 : (2 * n : ℝ) = 1 := by
    simp at hn
    linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma ne_pick (θ : T) : θ ≠ ((pick θ : ℝ) : T) := by
  unfold pick
  by_cases h : θ = ((0 : ℝ) : T)
  · rw [if_pos h, h]
    exact fun h' => half_ne_zero h'.symm
  · rw [if_neg h]
    exact h

/-- The total space, as a topological space: `(τ, [x], [y])` stands for the class of `x + y τ`
in `ℂ / (ℤ + ℤ τ)`. -/
def E : Type := UpperHalfPlane × T × T

instance : TopologicalSpace E := inferInstanceAs (TopologicalSpace (UpperHalfPlane × T × T))

instance : T2Space E := inferInstanceAs (T2Space (UpperHalfPlane × T × T))

instance : Nontrivial E := inferInstanceAs (Nontrivial (UpperHalfPlane × T × T))

/-- The charts of the total space: `(τ, [x], [y]) ↦ (τ, x + y τ)`, where `x ∈ (a.1, a.1 + 1)` and
`y ∈ (a.2, a.2 + 1)`. -/
def chart (a : ℝ × ℝ) : OpenPartialHomeomorph E (ℂ × ℂ) :=
  ((UpperHalfPlane.ofComplex.symm).prod ((circ a.1).prod (circ a.2))).trans Psi

lemma chart_apply (a : ℝ × ℝ) (p : E) :
    chart a p =
      ((p.1 : ℂ), ((circ a.1 p.2.1 : ℝ) : ℂ) + ((circ a.2 p.2.2 : ℝ) : ℂ) * (p.1 : ℂ)) := rfl

/-- The map `(w, u) ↦ (w, [X w u], [Y w u])`, which is the inverse of every chart. -/
def cov (q : ℂ × ℂ) : E :=
  (UpperHalfPlane.ofComplex q.1, ((X q.1 q.2 : ℝ) : T), ((Y q.1 q.2 : ℝ) : T))

lemma chart_symm_eq (a : ℝ × ℝ) (q : ℂ × ℂ) : (chart a).symm q = cov q := rfl

lemma ofComplex_target : UpperHalfPlane.ofComplex.target = univ := by
  simp [UpperHalfPlane.ofComplex]

lemma coe_ofComplex {w : ℂ} (hw : 0 < w.im) :
    ((UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ) = w := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

lemma mem_chart_source_iff (a : ℝ × ℝ) (p : E) :
    p ∈ (chart a).source ↔ p.2.1 ≠ ((a.1 : ℝ) : T) ∧ p.2.2 ≠ ((a.2 : ℝ) : T) := by
  constructor
  · rintro ⟨⟨-, h1, h2⟩, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h1, h2⟩, p.1.im_pos⟩
    show p.1 ∈ UpperHalfPlane.ofComplex.target
    rw [ofComplex_target]
    exact mem_univ _

lemma chart_target_subset (a : ℝ × ℝ) : (chart a).target ⊆ {q | 0 < q.1.im} := by
  intro q hq
  exact hq.1

/-- The key local computation: near a point `q₀` such that `cov q₀` is in the domain of `chart b`,
the map `chart b ∘ cov` is `(w, u) ↦ (w, u + m + n w)` for some integers `m` and `n`. -/
lemma chart_cov_eventually (b : ℝ × ℝ) (q₀ : ℂ × ℂ) (h0 : 0 < q₀.1.im)
    (hq : cov q₀ ∈ (chart b).source) :
    ∃ m n : ℤ, ∀ᶠ q : ℂ × ℂ in 𝓝 q₀,
      chart b (cov q) = (q.1, q.2 + (m : ℂ) + (n : ℂ) * q.1) := by
  have hnhds : {q : ℂ × ℂ | 0 < q.1.im} ∈ 𝓝 q₀ := isOpen_im_pos.mem_nhds h0
  have hX : ContinuousAt (fun q : ℂ × ℂ => X q.1 q.2) q₀ := continuousOn_X.continuousAt hnhds
  have hY : ContinuousAt (fun q : ℂ × ℂ => Y q.1 q.2) q₀ := continuousOn_Y.continuousAt hnhds
  obtain ⟨h1, h2⟩ := (mem_chart_source_iff b (cov q₀)).mp hq
  obtain ⟨m, hm⟩ := circ_coe_eventually b.1 (X q₀.1 q₀.2) h1
  obtain ⟨n, hn⟩ := circ_coe_eventually b.2 (Y q₀.1 q₀.2) h2
  refine ⟨m, n, ?_⟩
  filter_upwards [hnhds, hX.eventually hm, hY.eventually hn] with q hq0 hqm hqn
  have hq0' : 0 < q.1.im := hq0
  rw [chart_apply]
  show (((UpperHalfPlane.ofComplex q.1 : UpperHalfPlane) : ℂ),
    ((circ b.1 ((X q.1 q.2 : ℝ) : T) : ℝ) : ℂ) + ((circ b.2 ((Y q.1 q.2 : ℝ) : T) : ℝ) : ℂ) *
      ((UpperHalfPlane.ofComplex q.1 : UpperHalfPlane) : ℂ)) = _
  rw [hqm, hqn, coe_ofComplex hq0']
  have key := X_add_Y_mul (ne_of_gt hq0') q.2
  ext
  · rfl
  · push_cast
    linear_combination key

/-- The atlas of `E` consists of all the charts `chart a`. -/
instance instChartedSpaceE : ChartedSpace (ℂ × ℂ) E where
  atlas := Set.range chart
  chartAt p := chart (pick p.2.1, pick p.2.2)
  mem_chart_source p := (mem_chart_source_iff _ p).mpr ⟨ne_pick _, ne_pick _⟩
  chart_mem_atlas _ := Set.mem_range_self _

/-- The changes of charts are holomorphic: `E` is a complex manifold of dimension two. -/
instance instIsManifoldE : IsManifold 𝓘(ℂ, ℂ × ℂ) ⊤ E := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  intro q hq
  have hq1 : q ∈ (chart a).target := hq.1.1
  have hq2 : (chart a).symm q ∈ (chart b).source := hq.1.2
  obtain ⟨m, n, hmn⟩ := chart_cov_eventually b q (chart_target_subset a hq1) hq2
  apply ContDiffAt.contDiffWithinAt
  have hc : ContDiffAt ℂ ⊤ (fun q : ℂ × ℂ => (q.1, q.2 + (m : ℂ) + (n : ℂ) * q.1)) q := by
    fun_prop
  exact hc.congr_of_eventuallyEq hmn

/-- The complex structure of the upper half plane: one chart, the inclusion into `ℂ`. -/
instance instChartedSpaceH : ChartedSpace ℂ UpperHalfPlane :=
  UpperHalfPlane.isOpenEmbedding_coe.singletonChartedSpace

instance instIsManifoldH : IsManifold 𝓘(ℂ) ⊤ UpperHalfPlane :=
  UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton

/-- The structure map `(τ, [x], [y]) ↦ τ`. -/
def proj (p : E) : UpperHalfPlane := p.1

/-- The zero section `τ ↦ (τ, 0, 0)`. -/
def zeroSec (τ : UpperHalfPlane) : E := (τ, ((0 : ℝ) : T), ((0 : ℝ) : T))

lemma continuous_proj : Continuous proj := continuous_fst

lemma isProperMap_proj : IsProperMap proj :=
  isProperMap_fst_of_compactSpace (X := UpperHalfPlane) (Y := T × T)

/-- In the charts, the projection is `(w, u) ↦ w` (on the upper half plane). -/
lemma written_proj (p : E) (q : ℂ × ℂ) :
    writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) p proj q =
      ((UpperHalfPlane.ofComplex q.1 : UpperHalfPlane) : ℂ) := rfl

lemma hasMFDerivAt_proj (p : E) :
    HasMFDerivAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) proj p (ContinuousLinearMap.fst ℂ ℂ ℂ) := by
  refine ⟨continuous_proj.continuousAt, ?_⟩
  have hpos : 0 < (extChartAt 𝓘(ℂ, ℂ × ℂ) p p).1.im := p.1.im_pos
  have hnhds : {q : ℂ × ℂ | 0 < q.1.im} ∈ 𝓝 (extChartAt 𝓘(ℂ, ℂ × ℂ) p p) :=
    isOpen_im_pos.mem_nhds hpos
  have hev : writtenInExtChartAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) p proj
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ × ℂ) p p)] Prod.fst := by
    filter_upwards [hnhds] with q hq
    rw [written_proj]
    exact coe_ofComplex hq
  exact (hasFDerivAt_fst.congr_of_eventuallyEq hev).hasFDerivWithinAt

lemma mdifferentiable_proj : MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) proj :=
  fun p => (hasMFDerivAt_proj p).mdifferentiableAt

lemma surjective_mfderiv_proj (p : E) :
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) proj p) := by
  rw [(hasMFDerivAt_proj p).mfderiv]
  exact Prod.fst_surjective

lemma continuous_zeroSec : Continuous zeroSec := by
  show Continuous
    (fun τ : UpperHalfPlane => ((τ, ((0 : ℝ) : T), ((0 : ℝ) : T)) : UpperHalfPlane × T × T))
  fun_prop

/-- In the charts, the zero section is the restriction of a map `ℂ → ℂ × ℂ`. -/
lemma written_zeroSec (τ : UpperHalfPlane) (w : ℂ) :
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) τ zeroSec w =
      chart (pick (zeroSec τ).2.1, pick (zeroSec τ).2.2)
        (zeroSec (UpperHalfPlane.ofComplex w)) := rfl

lemma mdifferentiable_zeroSec : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) zeroSec := by
  intro τ
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_zeroSec.continuousAt, ?_⟩
  apply DifferentiableAt.differentiableWithinAt
  have hnhds : {w : ℂ | 0 < w.im} ∈ 𝓝 (extChartAt 𝓘(ℂ) τ τ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos
  have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) τ zeroSec =ᶠ[𝓝 (extChartAt 𝓘(ℂ) τ τ)]
      fun w : ℂ => (w, ((circ (pick (zeroSec τ).2.1) ((0 : ℝ) : T) : ℝ) : ℂ) +
        ((circ (pick (zeroSec τ).2.2) ((0 : ℝ) : T) : ℝ) : ℂ) * w) := by
    filter_upwards [hnhds] with w hw
    rw [written_zeroSec, chart_apply]
    show (((UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ),
      _ + _ * ((UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) = _
    rw [coe_ofComplex hw]
    rfl
  exact DifferentiableAt.congr_of_eventuallyEq (by fun_prop) hev

/-- The period pair `(1, τ)`, spanning the lattice `ℤ + ℤ τ`. -/
def per (τ : UpperHalfPlane) : PeriodPair where
  ω₁ := 1
  ω₂ := (τ : ℂ)
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him : t * (τ : ℂ).im = 0 := by
      have := congrArg Complex.im h
      simpa using this
    have ht : t = 0 := by
      rcases mul_eq_zero.mp him with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt τ.im_pos)
    subst ht
    have hre : s = 0 := by
      have := congrArg Complex.re h
      simpa using this
    exact ⟨hre, rfl⟩

/-- The uniformization `z = x + y τ ↦ (τ, [x], [y])` of the fibre over `τ`. -/
def phi (τ : UpperHalfPlane) (z : ℂ) : E :=
  (τ, ((X (τ : ℂ) z : ℝ) : T), ((Y (τ : ℂ) z : ℝ) : T))

lemma phi_eq_cov (τ : UpperHalfPlane) (z : ℂ) : phi τ z = cov ((τ : ℂ), z) := by
  unfold phi cov
  rw [UpperHalfPlane.ofComplex_apply]

lemma continuous_phi (τ : UpperHalfPlane) : Continuous (phi τ) := by
  have hX : Continuous (fun z : ℂ => X (τ : ℂ) z) := by
    unfold X
    fun_prop
  have hY : Continuous (fun z : ℂ => Y (τ : ℂ) z) := by
    unfold Y
    fun_prop
  exact continuous_const.prodMk ((continuous_coeT.comp hX).prodMk (continuous_coeT.comp hY))

/-- In the chart of `E` at `phi τ z₀`, the map `phi τ` is `chart _ ∘ phi τ`. -/
lemma written_phi (τ : UpperHalfPlane) (z₀ w : ℂ) :
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) z₀ (phi τ) w =
      chart (pick (phi τ z₀).2.1, pick (phi τ z₀).2.2) (phi τ w) := rfl

lemma mdifferentiable_phi (τ : UpperHalfPlane) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (phi τ) := by
  intro z₀
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_phi τ).continuousAt, ?_⟩
  apply DifferentiableAt.differentiableWithinAt
  have hsrc : cov ((τ : ℂ), z₀) ∈ (chart (pick (phi τ z₀).2.1, pick (phi τ z₀).2.2)).source := by
    rw [← phi_eq_cov]
    exact (mem_chart_source_iff _ _).mpr ⟨ne_pick _, ne_pick _⟩
  obtain ⟨m, n, hmn⟩ := chart_cov_eventually _ ((τ : ℂ), z₀) τ.im_pos hsrc
  have hc : ContinuousAt (fun w : ℂ => ((τ : ℂ), w)) z₀ := by fun_prop
  have hev : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) z₀ (phi τ) =ᶠ[𝓝 (extChartAt 𝓘(ℂ) z₀ z₀)]
      fun w : ℂ => ((τ : ℂ), w + (m : ℂ) + (n : ℂ) * (τ : ℂ)) := by
    have hmn' := hc.eventually hmn
    filter_upwards [hmn'] with w hw
    rw [written_phi, phi_eq_cov τ w]
    exact hw
  exact DifferentiableAt.congr_of_eventuallyEq (by fun_prop) hev

lemma phi_zero (τ : UpperHalfPlane) : phi τ 0 = zeroSec τ := by
  have hX : X (τ : ℂ) 0 = 0 := by simp [X]
  have hY : Y (τ : ℂ) 0 = 0 := by simp [Y]
  unfold phi zeroSec
  rw [hX, hY]

lemma range_phi (τ : UpperHalfPlane) : Set.range (phi τ) = proj ⁻¹' {τ} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    obtain ⟨σ, θ₁, θ₂⟩ := p
    have hσ : σ = τ := hp
    subst hσ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective θ₂
    refine ⟨(x : ℂ) + (y : ℂ) * (σ : ℂ), ?_⟩
    unfold phi
    rw [X_comb σ.im_ne_zero, Y_comb σ.im_ne_zero]

lemma phi_eq_iff (τ : UpperHalfPlane) (a b : ℂ) :
    phi τ a = phi τ b ↔ a - b ∈ (per τ).lattice := by
  rw [PeriodPair.mem_lattice]
  have hτ : (τ : ℂ).im ≠ 0 := τ.im_ne_zero
  constructor
  · intro h
    have h1 : ((X (τ : ℂ) a : ℝ) : T) = ((X (τ : ℂ) b : ℝ) : T) :=
      congrArg (fun p : E => p.2.1) h
    have h2 : ((Y (τ : ℂ) a : ℝ) : T) = ((Y (τ : ℂ) b : ℝ) : T) :=
      congrArg (fun p : E => p.2.2) h
    obtain ⟨m, hm⟩ := (coeT_eq_iff _ _).mp h1
    obtain ⟨n, hn⟩ := (coeT_eq_iff _ _).mp h2
    refine ⟨m, n, ?_⟩
    have ha := X_add_Y_mul hτ a
    have hb := X_add_Y_mul hτ b
    show (m : ℂ) * 1 + (n : ℂ) * (τ : ℂ) = a - b
    have hm' : (X (τ : ℂ) a : ℂ) - (X (τ : ℂ) b : ℂ) = (m : ℂ) := by exact_mod_cast hm
    have hn' : (Y (τ : ℂ) a : ℂ) - (Y (τ : ℂ) b : ℂ) = (n : ℂ) := by exact_mod_cast hn
    linear_combination ha - hb - hm' - (τ : ℂ) * hn'
  · rintro ⟨m, n, hmn⟩
    have hmn' : (m : ℂ) * 1 + (n : ℂ) * (τ : ℂ) = a - b := hmn
    have ha : a = b + (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (τ : ℂ)) := by
      push_cast
      linear_combination -hmn'
    have hX : X (τ : ℂ) a = X (τ : ℂ) b + m := by rw [ha, X_add, X_comb hτ]
    have hY : Y (τ : ℂ) a = Y (τ : ℂ) b + n := by rw [ha, Y_add, Y_comb hτ]
    unfold phi
    rw [hX, hY, AddCircle.coe_add, AddCircle.coe_add, coe_intCast, coe_intCast, add_zero,
      add_zero]

/-- The family of elliptic curves `ℂ / (ℤ + ℤ τ)` over the upper half plane. -/
def family : EllipticFamily 𝓘(ℂ) UpperHalfPlane 𝓘(ℂ, ℂ × ℂ) E where
  proj := proj
  zero := zeroSec
  mdifferentiable_proj := mdifferentiable_proj
  mdifferentiable_zero := mdifferentiable_zeroSec
  proj_zero := fun _ => rfl
  isProperMap_proj := isProperMap_proj
  surjective_mfderiv_proj := surjective_mfderiv_proj
  exists_uniformization := fun τ =>
    ⟨per τ, phi τ, mdifferentiable_phi τ, phi_zero τ, range_phi τ, phi_eq_iff τ⟩

/-- If `1 < Im τ₂`, no homothety carries the lattice `ℤ + ℤ i` onto `ℤ + ℤ τ₂`: otherwise the
latter would be stable under multiplication by `i`, so `i = k + l τ₂` with `k l : ℤ`, and then
`1 = l * Im τ₂`. -/
lemma not_homothetic (τ₂ : UpperHalfPlane) (h2 : 1 < τ₂.im) :
    ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, z ∈ (per τ₂).lattice ↔
      ∃ w : ℂ, w ∈ (per UpperHalfPlane.I).lattice ∧ z = c * w := by
  rintro ⟨c, -, h⟩
  obtain ⟨w, hw, h1⟩ := (h 1).mp (per τ₂).ω₁_mem_lattice
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hw
  have hmn' : (m : ℂ) * 1 + (n : ℂ) * Complex.I = w := hmn
  have hIw : Complex.I * w ∈ (per UpperHalfPlane.I).lattice := by
    rw [PeriodPair.mem_lattice]
    refine ⟨-n, m, ?_⟩
    show ((-n : ℤ) : ℂ) * 1 + (m : ℂ) * Complex.I = Complex.I * w
    rw [← hmn']
    push_cast
    linear_combination (-(n : ℂ)) * Complex.I_mul_I
  have hI : Complex.I ∈ (per τ₂).lattice := by
    have h3 := (h (c * (Complex.I * w))).mpr ⟨_, hIw, rfl⟩
    have e : c * (Complex.I * w) = Complex.I := by rw [mul_left_comm, ← h1, mul_one]
    rwa [e] at h3
  obtain ⟨k, l, hkl⟩ := PeriodPair.mem_lattice.mp hI
  have hkl' : (k : ℂ) * 1 + (l : ℂ) * (τ₂ : ℂ) = Complex.I := hkl
  have him : (l : ℝ) * (τ₂ : ℂ).im = 1 := by
    have := congrArg Complex.im hkl'
    simpa using this
  have hpos : 0 < (τ₂ : ℂ).im := τ₂.im_pos
  have h2' : 1 < (τ₂ : ℂ).im := h2
  rcases le_or_gt l 0 with hl | hl
  · have hl' : (l : ℝ) ≤ 0 := by exact_mod_cast hl
    nlinarith
  · have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith

/-- Every neighbourhood of `i` in the upper half plane contains a point of imaginary part `> 1`,
namely `i * (1 + t ^ 2)` for a small `t ≠ 0`. -/
lemma exists_near_I (U : Set UpperHalfPlane) (hU : U ∈ 𝓝 UpperHalfPlane.I) :
    ∃ τ₂ ∈ U, 1 < τ₂.im := by
  have key : ∀ r : ℝ, (Complex.I * (r : ℂ)).im = r := fun r => by simp
  have hpos : ∀ t : ℝ, 0 < (Complex.I * ((1 + t ^ 2 : ℝ) : ℂ)).im := by
    intro t
    rw [key]
    positivity
  let γ : ℝ → UpperHalfPlane := fun t => ⟨Complex.I * ((1 + t ^ 2 : ℝ) : ℂ), hpos t⟩
  have hγ : Continuous γ := Continuous.upperHalfPlaneMk (by fun_prop) hpos
  have h0 : γ 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    simp [γ]
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  refine ⟨γ (ε / 2), hball hmem, ?_⟩
  show 1 < (Complex.I * ((1 + (ε / 2) ^ 2 : ℝ) : ℂ)).im
  have hsq : 0 < (ε / 2) ^ 2 := by positivity
  rw [key]
  linarith

end EF

open scoped Manifold in
/-- The family `EF.family` of the tori `ℂ / (ℤ + ℤ τ)` over the upper half plane is an
`EllipticFamily`, and near `τ = i` its fibres are not all homothetic to the fibre over `i`. -/
theorem GivenExample.solution : GivenExample.target := by
  refine ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, 𝓘(ℂ),
    UpperHalfPlane, inferInstance, EF.instChartedSpaceH,
    ℂ × ℂ, inferInstance, inferInstance, ℂ × ℂ, inferInstance, 𝓘(ℂ, ℂ × ℂ),
    EF.E, inferInstance, EF.instChartedSpaceE,
    inferInstance, EF.instIsManifoldH, inferInstance, EF.instIsManifoldE, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    EF.family, UpperHalfPlane.I, ?_⟩
  intro U hU
  obtain ⟨τ₂, hτ₂, h2⟩ := EF.exists_near_I U hU
  exact ⟨τ₂, hτ₂, EF.per UpperHalfPlane.I, EF.per τ₂, EF.phi UpperHalfPlane.I, EF.phi τ₂,
    ⟨EF.mdifferentiable_phi _, EF.phi_zero _, EF.range_phi _, EF.phi_eq_iff _⟩,
    ⟨EF.mdifferentiable_phi _, EF.phi_zero _, EF.range_phi _, EF.phi_eq_iff _⟩,
    EF.not_homothetic τ₂ h2⟩

end

end Given_69169ec7

