import Canon.NumberTheory.GaloisRepresentation.LocalSystem

universe u

open CategoryTheory DirectSum AlgebraicGeometry Scheme

namespace GaloisLocalSystemSanity

section OfGalois

variable {X : Scheme.{u}} {F : Type u} [Field F] (η : Spec (.of F) ⟶ X) (x : X.GeometricPoint)
  [Algebra F x.field] (hx : Spec.map (CommRingCat.ofHom (algebraMap F x.field)) ≫ η = x.hom)

/-- `σ ∈ Gal(Ω/F)` acts on a point `y : x̄ → Y` of the fibre of a finite étale cover by
precomposition with `Spec(σ)`.
Catalogue: rt-con-local-system-attached-galois-representation. -/
theorem ofGalois_hom_app_left (σ : x.field ≃ₐ[F] x.field) (Y : X.FiniteEtale)
    (y : (FiniteEtale.fiberFunctor x).obj Y) :
    ((EtaleFundamentalGroup.ofGalois η x hx σ).hom.app Y y).left =
      Spec.map (CommRingCat.ofHom (σ : x.field →+* x.field)) ≫ y.left :=
  rfl

/-- `σ ∈ Gal(Ω/F)` maps to `1` in `π₁(X, x̄)` iff `Spec(σ)` fixes every point of every fibre.
Catalogue: rt-con-local-system-attached-galois-representation. -/
theorem ofGalois_eq_one_iff (σ : x.field ≃ₐ[F] x.field) :
    EtaleFundamentalGroup.ofGalois η x hx σ = 1 ↔
      ∀ (Y : X.FiniteEtale) (y : (FiniteEtale.fiberFunctor x).obj Y),
        Spec.map (CommRingCat.ofHom (σ : x.field →+* x.field)) ≫ y.left = y.left := by
  constructor
  · intro h Y y
    have h' := congrArg
      (fun τ : EtaleFundamentalGroup X x => (τ.hom.app Y y).left) h
    exact h'
  · intro h
    apply Iso.ext
    ext Y y
    apply Over.OverMorphism.ext
    exact h Y y

end OfGalois

section LocalSystem

variable {X : Scheme.{u}} {F : Type u} [Field F] {η : Spec (.of F) ⟶ X} {x : X.GeometricPoint}
  [Algebra F x.field] {hx : Spec.map (CommRingCat.ofHom (algebraMap F x.field)) ≫ η = x.hom}
  {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The local system attached to `σ` restricts to `σ` along `Gal(Ω/F) → π₁(X, x̄)`.
Catalogue: rt-con-local-system-attached-galois-representation. -/
theorem localSystem_apply_ofGalois (σ : Representation k (x.field ≃ₐ[F] x.field) V)
    (hsurj : Function.Surjective (EtaleFundamentalGroup.ofGalois η x hx))
    (hσ : (EtaleFundamentalGroup.ofGalois η x hx).ker ≤ σ.ker) (g : x.field ≃ₐ[F] x.field) :
    σ.localSystem hsurj hσ (EtaleFundamentalGroup.ofGalois η x hx g) = σ g := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).symm
      (EtaleFundamentalGroup.ofGalois η x hx g) = (g : _ ⧸ _) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp only [Representation.localSystem, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    QuotientGroup.lift_mk]

/-- Uniqueness: a representation of `π₁(X, x̄)` restricting to `σ` is the local system of `σ`.
Catalogue: rt-con-local-system-attached-galois-representation. -/
theorem localSystem_unique (σ : Representation k (x.field ≃ₐ[F] x.field) V)
    (hsurj : Function.Surjective (EtaleFundamentalGroup.ofGalois η x hx))
    (hσ : (EtaleFundamentalGroup.ofGalois η x hx).ker ≤ σ.ker)
    (E : Representation k (EtaleFundamentalGroup X x) V)
    (hE : ∀ g, E (EtaleFundamentalGroup.ofGalois η x hx g) = σ g) :
    E = σ.localSystem hsurj hσ := by
  ext1 t
  obtain ⟨g, rfl⟩ := hsurj t
  rw [hE, localSystem_apply_ofGalois]

/-- The trivial Galois representation gives the constant local system.
Catalogue: rt-con-local-system-attached-galois-representation. -/
theorem localSystem_trivial
    (hsurj : Function.Surjective (EtaleFundamentalGroup.ofGalois η x hx))
    (hσ : (EtaleFundamentalGroup.ofGalois η x hx).ker ≤
      (Representation.trivial k (x.field ≃ₐ[F] x.field) V).ker) :
    (Representation.trivial k _ V).localSystem hsurj hσ =
      Representation.trivial k (EtaleFundamentalGroup X x) V :=
  (localSystem_unique _ hsurj hσ _ fun _ => rfl).symm

end LocalSystem

section Steinberg

variable {K W U : Type*} [Field K] [Group W] [AddCommGroup U] [Module K U]
  (ρ : Representation K W U)

/-- The degree-`0` invariant functions on `U` are the constants.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem homogeneousInvariants_zero : ρ.homogeneousInvariants 0 = 1 := by
  rw [Representation.homogeneousInvariants, pow_zero, inf_eq_left]
  intro f hf
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
  exact (Submodule.mem_iInf _).2 fun w => LinearMap.mem_eqLocus.2 (AlgHom.commutes _ r)

/-- If some `w` acts by `-1` and `2 ≠ 0` in `K`, no nonzero linear form is invariant.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem homogeneousInvariants_one_eq_bot_of_neg (w : W) (hw : ρ w = -1) (h2 : (2 : K) ≠ 0) :
    ρ.homogeneousInvariants 1 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
  rw [pow_one] at hf1
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.1 hf1
  have hinv : ρ w⁻¹ = -1 := by
    have h := map_mul ρ w⁻¹ w
    rw [inv_mul_cancel, map_one, hw, mul_neg_one] at h
    rw [← neg_neg (ρ w⁻¹), ← h]
  have hfix : SymmetricAlgebra.ι K _ (ρ.dual w φ) = SymmetricAlgebra.ι K _ φ := by
    have h := LinearMap.mem_eqLocus.1 ((Submodule.mem_iInf _).1 hf2 w)
    simpa only [AlgHom.toLinearMap_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using h
  have hd : ρ.dual w φ = -φ := by
    ext u
    simp [hinv, Module.Dual.transpose_apply]
  rw [hd, map_neg] at hfix
  have h2ι : (2 : K) • SymmetricAlgebra.ι K _ φ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← hfix]
    exact neg_add_cancel _
  exact (Submodule.mem_bot K).2 ((smul_eq_zero.1 h2ι).resolve_left h2)

/-- If some `w` acts by `-1` and `2 ≠ 0` in `K`, there are no degree-`1` indecomposable
invariants (for `SL₂`, `c = ť*/{±1}` has its generator in degree `2`).
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem subsingleton_indecomposableInvariants_one_of_neg (w : W) (hw : ρ w = -1)
    (h2 : (2 : K) ≠ 0) : Subsingleton (ρ.indecomposableInvariants 1) := by
  have : Subsingleton (ρ.homogeneousInvariants 1) := by
    rw [homogeneousInvariants_one_eq_bot_of_neg ρ w hw h2]
    infer_instance
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- For `W` acting trivially on `U = K` (`G = G_m`, `c = ť*`) the degree-`1` piece of `m/m²`,
hence of `T₀c`, is nonzero.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem nontrivial_indecomposableInvariants_one_trivial :
    Nontrivial ((Representation.trivial K W K).indecomposableInvariants 1) := by
  have hmem : SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id ∈
      (Representation.trivial K W K).homogeneousInvariants 1 := by
    refine Submodule.mem_inf.2 ⟨?_, (Submodule.mem_iInf _).2 fun w => LinearMap.mem_eqLocus.2 ?_⟩
    · rw [pow_one]
      exact LinearMap.mem_range_self _ _
    · simp [Module.Dual.transpose_apply]
  have hne : SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id ≠ 0 := by
    intro h
    have h' := congrArg (SymmetricAlgebra.lift (Module.Dual.eval K K (1 : K))) h
    simp at h'
  have hD : (⨆ (a : ℕ) (_ : 0 < a) (_ : a < 1),
      (Representation.trivial K W K).homogeneousInvariants a *
        (Representation.trivial K W K).homogeneousInvariants (1 - a)) = ⊥ := by
    simp only [iSup_eq_bot]
    intro a h0 h1
    exact absurd h1 (by omega)
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h => hne ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hD] at h
  exact (Submodule.mem_bot K).1 h

/-- For `W` acting trivially on `U = K` (`G = G_m`, `c = ť*`) the degree-`2` piece of `m/m²` is
zero: `t² = t · t` is a product of two degree-`1` invariants, so it is decomposable. This
exercises the quotient by `m²`: without it the degree-`2` piece would be the nonzero `J_2`.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem subsingleton_indecomposableInvariants_two_trivial :
    Subsingleton ((Representation.trivial K W K).indecomposableInvariants 2) := by
  have hι : LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K K)) ≤
      (Representation.trivial K W K).homogeneousInvariants 1 := by
    rintro _ ⟨φ, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, (Submodule.mem_iInf _).2 fun w => LinearMap.mem_eqLocus.2 ?_⟩
    · rw [pow_one]
      exact LinearMap.mem_range_self _ _
    · simp [Module.Dual.transpose_apply]
  have hle : (Representation.trivial K W K).homogeneousInvariants 2 ≤
      ⨆ (a : ℕ) (_ : 0 < a) (_ : a < 2),
        (Representation.trivial K W K).homogeneousInvariants a *
          (Representation.trivial K W K).homogeneousInvariants (2 - a) := by
    refine le_trans inf_le_left (le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le one_pos
      (le_iSup_of_le one_lt_two le_rfl))))
    rw [pow_two]
    exact mul_le_mul' hι hι
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  induction b using Submodule.Quotient.induction_on with | H b => ?_
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_comap.2 (hle (a - b).2)

/-- For `W` acting on `U = K` by a sign, some `w` acting by `-1`, and `2 ≠ 0` (`W = {±1}` on
`ť* = K`, the case of `SL₂`), the degree-`2` piece of `m/m²` is nonzero: there are no degree-`1`
invariants, so `t²` is indecomposable (the fundamental degree of `SL₂` is `2`).
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem nontrivial_indecomposableInvariants_two_of_sign (ρ : Representation K W K)
    (hsign : ∀ w, ρ w = 1 ∨ ρ w = -1) (w : W) (hw : ρ w = -1) (h2 : (2 : K) ≠ 0) :
    Nontrivial (ρ.indecomposableInvariants 2) := by
  have hmem : SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id *
      SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id ∈ ρ.homogeneousInvariants 2 := by
    refine Submodule.mem_inf.2 ⟨?_, (Submodule.mem_iInf _).2 fun w' => LinearMap.mem_eqLocus.2 ?_⟩
    · rw [pow_two]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    · have hd : ρ.dual w' LinearMap.id = ρ w'⁻¹ := by
        ext
        simp [Module.Dual.transpose_apply]
      simp only [AlgHom.toLinearMap_apply, map_mul, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, hd, LinearMap.id_apply]
      rcases hsign w'⁻¹ with h | h
      · rw [h, Module.End.one_eq_id]
      · rw [h, map_neg, neg_mul_neg, Module.End.one_eq_id]
  have hne : SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id *
      SymmetricAlgebra.ι K (Module.Dual K K) LinearMap.id ≠ 0 := by
    intro h
    have h' := congrArg (SymmetricAlgebra.lift (Module.Dual.eval K K (1 : K))) h
    simp at h'
  have hD : (⨆ (a : ℕ) (_ : 0 < a) (_ : a < 2),
      ρ.homogeneousInvariants a * ρ.homogeneousInvariants (2 - a)) = ⊥ := by
    simp only [iSup_eq_bot]
    intro a h0 h1
    obtain rfl : a = 1 := by omega
    rw [homogeneousInvariants_one_eq_bot_of_neg ρ w hw h2, Submodule.bot_mul]
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h => hne ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hD] at h
  exact (Submodule.mem_bot K).1 h

/-- A geometric Frobenius `σ` (`χ_ℓ(σ) = q⁻¹`) acts on the degree-`i` piece `(T₀c)_i(i)` by
`q^{-i}`.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem steinbergGaloisRep_geometricFrobenius (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type*) [Field Ω]
    [Algebra ℤ_[ℓ] K] (σ : Ω ≃+* Ω) (q : ℕ)
    (hσ : algebraMap ℤ_[ℓ] K (cyclotomicCharacter Ω ℓ σ) * q = 1) (i : ℕ+)
    (v : Module.Dual K (ρ.indecomposableInvariants i)) :
    ρ.steinbergGaloisRep ℓ Ω σ
        (DirectSum.of (fun j : ℕ+ => Module.Dual K (ρ.indecomposableInvariants j)) i v) =
      DirectSum.of (fun j : ℕ+ => Module.Dual K (ρ.indecomposableInvariants j)) i
        (((q : K)⁻¹) ^ (i : ℕ) • v) := by
  have hc : algebraMap ℤ_[ℓ] K (cyclotomicCharacter Ω ℓ σ) = (q : K)⁻¹ :=
    eq_inv_of_mul_eq_one_left hσ
  change (Representation.directSum
    (V := fun j : ℕ+ => Module.Dual K (ρ.indecomposableInvariants j)) _ σ) (DirectSum.of _ i v) = _
  simp [hc]

/-- For `U = 0` (a torus of rank zero) the representation space is zero.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem subsingleton_steinbergGaloisRep_space [Subsingleton U] :
    Subsingleton (⨁ i : ℕ+, Module.Dual K (ρ.indecomposableInvariants i)) := by
  have hdual : ∀ φ : Module.Dual K U, φ = 0 := fun φ =>
    LinearMap.ext fun u => by rw [Subsingleton.elim u 0, map_zero, LinearMap.zero_apply]
  have hι : LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K U)) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact LinearMap.ext fun φ => by rw [hdual φ, map_zero, LinearMap.zero_apply]
  have hJ : ∀ i : ℕ+, ρ.homogeneousInvariants i = ⊥ := fun i => by
    refine le_bot_iff.1 (le_trans
      (b := LinearMap.range (SymmetricAlgebra.ι K (Module.Dual K U)) ^ (i : ℕ)) inf_le_left ?_)
    rw [hι, Submodule.bot_pow i.ne_zero]
  have : ∀ i : ℕ+, Subsingleton (Module.Dual K (ρ.indecomposableInvariants i)) := fun i => by
    have : Subsingleton (ρ.homogeneousInvariants i) := by
      rw [hJ i]
      infer_instance
    have : Subsingleton (ρ.indecomposableInvariants i) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact ⟨fun f g => LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
  exact inferInstanceAs (Subsingleton (Π₀ i : ℕ+, Module.Dual K (ρ.indecomposableInvariants i)))

/-- For `U = 0` (a torus of rank zero) `det(1 − g | V) = 1` for every `g`, in particular
`det(1 − Fr | V) = 1` in Steinberg's formula (`#T(F_q) = 1` for the trivial torus).
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem det_one_sub_steinbergGaloisRep_of_subsingleton [Subsingleton U] (ℓ : ℕ) [Fact ℓ.Prime]
    (Ω : Type*) [Field Ω] [Algebra ℤ_[ℓ] K] (g : Ω ≃+* Ω) :
    LinearMap.det (1 - ρ.steinbergGaloisRep ℓ Ω g) = 1 := by
  have : Subsingleton ρ.steinbergSpace := subsingleton_steinbergGaloisRep_space ρ
  exact LinearMap.det_eq_one_of_subsingleton _

/-- For the trivial action of `W` on `U = 0` (a concrete representation),
`det(1 − g | V) = 1` for every `g`.
Catalogue: rt-con-graded-galois-representation-built-invariant-theory-quotient. -/
theorem det_one_sub_steinbergGaloisRep_trivial_punit (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type*)
    [Field Ω] [Algebra ℤ_[ℓ] K] (g : Ω ≃+* Ω) :
    LinearMap.det (1 - (Representation.trivial K W PUnit).steinbergGaloisRep ℓ Ω g) = 1 :=
  det_one_sub_steinbergGaloisRep_of_subsingleton _ ℓ Ω g

end Steinberg

end GaloisLocalSystemSanity
