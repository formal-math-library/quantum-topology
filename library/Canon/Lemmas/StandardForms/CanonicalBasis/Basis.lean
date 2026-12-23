/-
The canonical basis in an integrable highest weight module of any lattice datum.
-/
import Canon.Lemmas.StandardForms.CanonicalBasis.HighestWeightModule
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Lemmas.Crystal.IntegralGlobalBasis
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.ModuleCanonical
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output

/-!
# The canonical basis of `V(λ)` over the quantum group of a lattice datum

The properties of the canonical basis of Lusztig's quotient of `f` are carried along the
isomorphism with an integrable highest weight module.

## Main results

* `StandardForms.CanonicalBasis.exists_linearEquiv`: the isomorphism.
* `StandardForms.CanonicalBasis.existsUnique_bar`: the bar involution of the module.
* `StandardForms.CanonicalBasis.canonicalBasis_eq_integralGlobalBasis`: Lusztig's basis is
  Kashiwara's.
-/

namespace StandardForms.CanonicalBasis

open QuantumGroup QuantumGroup.IntegrableModule

variable {I : Type*} {C : CartanDatum I}

variable (C) in
/-- Lusztig's canonical basis of `f` is Kashiwara's global basis of the integral form. -/
theorem canonicalBasis_eq_integralGlobalBasis :
    LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.integralGlobalBasis C := by
  rw [LusztigAlgebraB.integralGlobalBasis_eq_globalBasis,
    LusztigAlgebraB.canonicalBasis_eq_globalBasis (RootForm.loopOutput C)
      (LusztigAlgebraB.globalInv C)]

/-- The facts on the canonical basis of Lusztig's quotient of `f` by the left ideal of the
`θ_i ^ (n_i + 1)`. -/
theorem carrier_canonical_basis (n : I → ℕ) :
    LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • RootForm.vector C n) ∧
      Submodule.span (RatFunc ℚ)
          {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
            b • RootForm.vector C n ≠ 0 ∧ x = b • RootForm.vector C n} = ⊤ ∧
      LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
          (b : LusztigAlgebraB C) • RootForm.vector C n) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ)
          {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
            b • RootForm.vector C n ≠ 0 ∧ x = b • RootForm.vector C n} =
        RootForm.integralForm C n ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C, b • RootForm.vector C n ≠ 0 →
        RootForm.bar C n (b • RootForm.vector C n) = b • RootForm.vector C n) ∧
      LinearIndependent (RatFunc ℚ)
        (fun b : {b : LusztigAlgebraB C //
            b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n = 0} =>
          (b : LusztigAlgebraB C)) ∧
      ∀ u : LusztigAlgebraB C, u • RootForm.vector C n = 0 ↔
        u ∈ Submodule.span (RatFunc ℚ)
          {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n = 0} := by
  have hR := global_basis_existence_of_globalInv (RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (RootForm.globalInv C)
  exact RootForm.canonical_basis_of C n hR.2.1
    hR.2.2.2.2.1 hR.2.2.2.2.2.1 (hR.2.2.2.2.2.2 n).1
    (hR.2.2.2.2.2.2 n).2.2.2.2.1
    (hR.2.2.2.2.2.2 n).2.2.2.2.2
    (LusztigAlgebraB.canonicalBasis_eq_globalBasis (RootForm.loopOutput C)
      (LusztigAlgebraB.globalInv C))
    (LusztigAlgebraB.span_int_globalBasis (RootForm.loopOutput C) (LusztigAlgebraB.globalInv C))

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) R) V]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R) V]
  {n : I → ℕ} {wt : Λ →+ ℤ} {v : V}
  (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
  (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
  (hφ : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
  (hv : IsHighestWeightVector (genericParameter ℚ) R V wt v)
  (hF : ∀ i, Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (n i + 1) • v = 0)
  (hspan : Submodule.span (Uq (RatFunc ℚ) (genericParameter ℚ) R) {v} = ⊤)

include hwt hφ hv hF hspan

/-- An integrable highest weight module is Lusztig's quotient of `f`, with `P • v_λ` going to
`φ P • v`. -/
theorem exists_linearEquiv :
    ∃ e : Carrier C n ≃ₗ[RatFunc ℚ] V,
      (∀ P : LusztigAlgebraB C, e (P • Carrier.vector C n) = φ P • v) ∧
      ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) x, e (rep C n R hwt u x) = u • e x := by
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_hom hwt φ hφ hv.2.1 hv.2.2 hF
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).mpr fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨P, rfl⟩ := exists_smul_vector C n x
      rw [hΦ] at hx
      exact (negHom_smul_eq_zero_iff hwt φ hφ hv hF P).mp hx
    · obtain ⟨P, rfl⟩ := exists_negHom_smul_eq hwt φ hφ hv.2.1 hv.2.2 hF hspan y
      exact ⟨_, hΦ P⟩
  exact ⟨LinearEquiv.ofBijective Φ hbij, hΦ, hΦu⟩

/-- There is exactly one additive map `ψ` with `ψ (u • v) = ū • v` for `u` in `U⁻`, the bar
involution of the module. -/
theorem existsUnique_bar :
    ∃! ψ : V →+ V, ∀ u ∈ Uq.negPart (RatFunc ℚ) (genericParameter ℚ) R,
      ψ (u • v) =
        (show Uq (RatFunc ℚ) (genericParameter ℚ) R from Uq.barInvolution R u) • v := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv hwt φ hφ hv hF hspan
  refine ⟨e.toAddMonoidHom.comp ((RootForm.bar C n).comp e.symm.toAddMonoidHom), ?_, ?_⟩
  · intro u hu
    rw [← range_negHom φ hφ] at hu
    obtain ⟨P, rfl⟩ := hu
    show e (RootForm.bar C n (e.symm (φ P • v))) =
      (show Uq (RatFunc ℚ) (genericParameter ℚ) R from Uq.barInvolution R (φ P)) • v
    rw [← he, e.symm_apply_apply]
    exact (congrArg e (RootForm.bar_smul_vector C n P)).trans
      ((he _).trans (congrArg (fun u : Uq (RatFunc ℚ) (genericParameter ℚ) R => u • v)
        (negHom_bar φ hφ P)))
  · intro ψ hψ
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨P, rfl⟩ := exists_negHom_smul_eq hwt φ hφ hv.2.1 hv.2.2 hF hspan x
    have hP : φ P ∈ Uq.negPart (RatFunc ℚ) (genericParameter ℚ) R := by
      rw [← range_negHom φ hφ]
      exact ⟨P, rfl⟩
    rw [hψ _ hP]
    show _ = e (RootForm.bar C n (e.symm (φ P • v)))
    rw [← he, e.symm_apply_apply]
    exact (((congrArg e (RootForm.bar_smul_vector C n P)).trans (he _)).trans
      (congrArg (fun u : Uq (RatFunc ℚ) (genericParameter ℚ) R => u • v)
        (negHom_bar φ hφ P))).symm

/-- The vectors `b • v` that are nonzero, `b` in the image of the canonical basis in `U⁻`, are
linearly independent over `ℚ(q)` and span the module. -/
theorem basis_over_field :
    LinearIndependent (RatFunc ℚ)
        (fun b : {b : Uq (RatFunc ℚ) (genericParameter ℚ) R //
            b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v ≠ 0} =>
          (b : Uq (RatFunc ℚ) (genericParameter ℚ) R) • v) ∧
      Submodule.span (RatFunc ℚ)
        {x | ∃ b ∈ φ '' LusztigAlgebraB.canonicalBasis C, b • v ≠ 0 ∧ x = b • v} = ⊤ := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv hwt φ hφ hv hF hspan
  have hc := carrier_canonical_basis (C := C) n
  have hne : ∀ P, φ P • v ≠ 0 ↔ P • RootForm.vector C n ≠ 0 := fun P =>
    not_congr (negHom_smul_eq_zero_iff hwt φ hφ hv hF P)
  constructor
  · have h1 := hc.1.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    refine (linearIndependent_equiv' (Equiv.ofBijective
      (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n ≠ 0} =>
        (⟨φ b.1, ⟨b.1, b.2.1, rfl⟩, (hne b.1).mpr b.2.2⟩ :
          {b : Uq (RatFunc ℚ) (genericParameter ℚ) R //
            b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v ≠ 0})) ⟨?_, ?_⟩) ?_).mp h1
    · intro a b hab
      exact Subtype.ext (negHom_injective φ hφ (congrArg Subtype.val hab))
    · rintro ⟨_, ⟨P, hP, rfl⟩, hP0⟩
      exact ⟨⟨P, hP, (hne P).mp hP0⟩, rfl⟩
    · funext b
      exact (he b.1).symm
  · have h2 := congrArg (Submodule.map e.toLinearMap) hc.2.1
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h2
    refine eq_top_iff.mpr (h2.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨_, ⟨P, hP, hP0, rfl⟩, rfl⟩
    exact ⟨φ P, ⟨P, hP, rfl⟩, (hne P).mpr hP0, he P⟩

/-- The vectors `b • v` that are nonzero are linearly independent over `ℤ[q, q⁻¹]` and their
span is the form `U⁻_A • v`. -/
theorem basis_over_laurent :
    LinearIndependent (laurentSubalgebra ℤ ℚ)
        (fun b : {b : Uq (RatFunc ℚ) (genericParameter ℚ) R //
            b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v ≠ 0} =>
          (b : Uq (RatFunc ℚ) (genericParameter ℚ) R) • v) ∧
      (Submodule.span (laurentSubalgebra ℤ ℚ)
        {x | ∃ b ∈ φ '' LusztigAlgebraB.canonicalBasis C, b • v ≠ 0 ∧ x = b • v} : Set V) =
        {x | ∃ u ∈ Uq.lusztigFormNeg ℤ ℚ R, x = u • v} := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv hwt φ hφ hv hF hspan
  refine ⟨(basis_over_field hwt φ hφ hv hF hspan).1.restrict_scalars'
    (laurentSubalgebra ℤ ℚ), ?_⟩
  have hc := carrier_canonical_basis (C := C) n
  have himg : {x | ∃ b ∈ φ '' LusztigAlgebraB.canonicalBasis C, b • v ≠ 0 ∧ x = b • v} =
      e '' {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
        b • RootForm.vector C n ≠ 0 ∧ x = b • RootForm.vector C n} := by
    ext x
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, hP0, rfl⟩
      exact ⟨_, ⟨P, hP, fun h => hP0 ((negHom_smul_eq_zero_iff hwt φ hφ hv hF P).mpr h), rfl⟩,
        he P⟩
    · rintro ⟨_, ⟨P, hP, hP0, rfl⟩, rfl⟩
      exact ⟨φ P, ⟨P, hP, rfl⟩,
        fun h => hP0 ((negHom_smul_eq_zero_iff hwt φ hφ hv hF P).mp h), he P⟩
  rw [himg]
  have hmap := Submodule.map_span (e.toLinearMap.restrictScalars (laurentSubalgebra ℤ ℚ))
    {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
      b • RootForm.vector C n ≠ 0 ∧ x = b • RootForm.vector C n}
  rw [hc.2.2.2.1] at hmap
  refine (congrArg SetLike.coe hmap).symm.trans ((Submodule.map_coe _ _).trans ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, RootForm.integralForm_eq_dividedPowerSpan] at hy
    obtain ⟨P, hP, rfl⟩ := RootForm.exists_smul_vector_of_mem_dividedPowerSpan C n _ hy
    refine ⟨φ P, ?_, he P⟩
    rw [← map_integralForm φ hφ]
    exact ⟨P, hP, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [← map_integralForm φ hφ] at hu
    obtain ⟨P, hP, rfl⟩ := hu
    exact ⟨P • RootForm.vector C n, Submodule.subset_span ⟨P, hP, rfl⟩, he P⟩

omit hspan in
/-- The members `b` with `b • v = 0` are linearly independent and span the kernel of
`U⁻ → V`, `u ↦ u • v`. -/
theorem basis_of_kernel :
    LinearIndependent (RatFunc ℚ)
        (fun b : {b : Uq (RatFunc ℚ) (genericParameter ℚ) R //
            b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v = 0} =>
          (b : Uq (RatFunc ℚ) (genericParameter ℚ) R)) ∧
      ∀ u : Uq (RatFunc ℚ) (genericParameter ℚ) R,
        u ∈ Submodule.span (RatFunc ℚ)
            {b | b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v = 0} ↔
          u ∈ Uq.negPart (RatFunc ℚ) (genericParameter ℚ) R ∧ u • v = 0 := by
  have hc := carrier_canonical_basis (C := C) n
  have hz : ∀ P, φ P • v = 0 ↔ P • RootForm.vector C n = 0 :=
    negHom_smul_eq_zero_iff hwt φ hφ hv hF
  have himg : {b | b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v = 0} =
      φ '' {b | b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n = 0} := by
    ext x
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, hP0⟩
      exact ⟨P, ⟨hP, (hz P).mp hP0⟩, rfl⟩
    · rintro ⟨P, ⟨hP, hP0⟩, rfl⟩
      exact ⟨⟨P, hP, rfl⟩, (hz P).mpr hP0⟩
  constructor
  · have h1 := hc.2.2.2.2.2.1.map' φ.toLinearMap
      (LinearMap.ker_eq_bot.mpr (negHom_injective φ hφ))
    refine (linearIndependent_equiv' (Equiv.ofBijective
      (fun b : {b : LusztigAlgebraB C //
          b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • RootForm.vector C n = 0} =>
        (⟨φ b.1, ⟨b.1, b.2.1, rfl⟩, (hz b.1).mpr b.2.2⟩ :
          {b : Uq (RatFunc ℚ) (genericParameter ℚ) R //
            b ∈ φ '' LusztigAlgebraB.canonicalBasis C ∧ b • v = 0})) ⟨?_, ?_⟩) ?_).mp h1
    · intro a b hab
      exact Subtype.ext (negHom_injective φ hφ (congrArg Subtype.val hab))
    · rintro ⟨_, ⟨P, hP, rfl⟩, hP0⟩
      exact ⟨⟨P, hP, (hz P).mp hP0⟩, rfl⟩
    · funext b
      rfl
  · intro u
    rw [himg, ← range_negHom φ hφ, ← SetLike.mem_coe, ← image_span φ]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨⟨P, rfl⟩, (hz P).mpr ((hc.2.2.2.2.2.2 P).mpr hP)⟩
    · rintro ⟨⟨P, rfl⟩, hu⟩
      exact ⟨P, (hc.2.2.2.2.2.2 P).mp ((hz P).mp hu), rfl⟩

omit hwt hv hF hspan in
/-- The members of the image of the canonical basis are fixed by the bar involution of `U`. -/
theorem bar_eq_of_mem {b : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hb : b ∈ φ '' LusztigAlgebraB.canonicalBasis C) : Uq.barInvolution R b = b := by
  obtain ⟨P, hP, rfl⟩ := hb
  rw [canonicalBasis_eq_integralGlobalBasis] at hP
  exact (negHom_bar φ hφ P).symm.trans (congrArg φ hP.2.2.1)

end StandardForms.CanonicalBasis
