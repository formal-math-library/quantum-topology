import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusForm
import Mathlib.Algebra.Homology.LocalCohomology

/-!
# Quotients by powers of a prime number after an extension of scalars

The extension of scalars to an algebra `O` takes the quotients of `A` by the powers of `ℓ` to those
of `O`.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.adicQuotients ℓ R`: the projective system of the quotients.
* `StatementNotions.WebsterWilliamson.nonempty_adicQuotients_iso`
-/

open CategoryTheory ModuleCat TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- The projective system of the quotients of a ring by the powers of `ℓ`. -/
abbrev adicQuotients (ℓ : ℕ) (R : Type) [CommRing R] : ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : R)}))

variable (ℓ : ℕ) (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

variable {ℓ A} in
theorem algebraMap_mem_span_pow {n : ℕ} {a : A} (ha : a ∈ Ideal.span {(ℓ : A)} ^ n) :
    algebraMap A O a ∈ Ideal.span {(ℓ : O)} ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
  simpa using map_dvd (algebraMap A O) ha

/-- The map from a quotient of `A` to the quotient of `O`. -/
def adicQuotientsMap (n : ℕᵒᵖ) : (adicQuotients ℓ A).obj n ⟶
    (restrictScalars.{0} (algebraMap A O)).obj ((adicQuotients ℓ O).obj n) :=
  ModuleCat.ofHom (X := A ⧸ Ideal.span {(ℓ : A)} ^ n.unop)
    (Y := (restrictScalars.{0} (algebraMap A O)).obj ((adicQuotients ℓ O).obj n))
    (Submodule.liftQ _ (LinearMap.toSpanSingleton A _
      (Ideal.Quotient.mk (Ideal.span {(ℓ : O)} ^ n.unop) 1)) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(ℓ : O)} ^ n.unop)
          (a := algebraMap A O a * 1)).2
            ((mul_one (algebraMap A O a)).symm ▸ algebraMap_mem_span_pow O ha))

/-- The map from the extension of scalars of the quotients of `A` to the quotients of `O`. -/
def adicQuotientsHom :
    adicQuotients ℓ A ⋙ extendScalars (algebraMap A O) ⟶ adicQuotients ℓ O where
  app n := ((extendRestrictScalarsAdj (algebraMap A O)).homEquiv _ _).symm
    (adicQuotientsMap ℓ A O n)
  naturality m n f := by
    let adj := extendRestrictScalarsAdj (algebraMap A O)
    refine (adj.homEquiv_naturality_left_symm _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (adj.homEquiv_naturality_right_symm _ _))
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable (n : ℕ)

/-- An element of `O`, as an element of the extension of scalars of a quotient of `A`. -/
abbrev tmulOne (x : O) : scalarModule A O ⊗[A] (adicQuotients ℓ A).obj (.op n) :=
  x ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {(ℓ : A)} ^ n) 1

theorem adicQuotientsHom_app_tmulOne (x : O) :
    (adicQuotientsHom ℓ A O).app (.op n) (tmulOne ℓ A O n x) =
      Ideal.Quotient.mk (Ideal.span {(ℓ : O)} ^ n) x := by
  change Ideal.Quotient.mk (Ideal.span {(ℓ : O)} ^ n) (x * (algebraMap A O 1 * 1)) = _
  rw [map_one, mul_one, mul_one]

theorem smul_tmulOne (a : A) (x : O) : (x ⊗ₜ[A] Ideal.Quotient.mk (Ideal.span {(ℓ : A)} ^ n) a :
    scalarModule A O ⊗[A] (adicQuotients ℓ A).obj (.op n)) =
      tmulOne ℓ A O n (algebraMap A O a * x) := by
  let x' : scalarModule A O := x
  refine (congrArg (x' ⊗ₜ[A] ·) ?_).trans (TensorProduct.smul_tmul a x' _).symm
  exact (congrArg (Ideal.Quotient.mk (Ideal.span {(ℓ : A)} ^ n)) (mul_one a)).symm

theorem tmulOne_surjective : Function.Surjective (tmulOne ℓ A O n) := fun z ↦ by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.zero_tmul _ _⟩
  | add z z' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', TensorProduct.add_tmul (R := A) (M := scalarModule A O) x x' _⟩
  | tmul y a =>
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨_, (smul_tmulOne ℓ A O n a y).symm⟩

instance : IsIso (adicQuotientsHom ℓ A O) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero ((adicQuotientsHom ℓ A O).app n).hom).2 fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := tmulOne_surjective ℓ A O n.unop z
    have h : Ideal.Quotient.mk (Ideal.span {(ℓ : O)} ^ n.unop) x = 0 :=
      (adicQuotientsHom_app_tmulOne ℓ A O n.unop x).symm.trans hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨y, rfl⟩ := h
    have h' : Ideal.Quotient.mk (Ideal.span {(ℓ : A)} ^ n.unop) ((ℓ : A) ^ n.unop) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    have e : algebraMap A O ((ℓ : A) ^ n.unop) = (ℓ : O) ^ n.unop := by rw [map_pow, map_natCast]
    let y' : scalarModule A O := y
    exact (congrArg (fun c ↦ tmulOne ℓ A O n.unop (c * y)) e.symm).trans
      ((smul_tmulOne ℓ A O n.unop _ y).symm.trans
        ((congrArg (fun z : (adicQuotients ℓ A).obj (.op n.unop) ↦ y' ⊗ₜ[A] z) h').trans
          (TensorProduct.tmul_zero _ y')))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨tmulOne ℓ A O n.unop y, adicQuotientsHom_app_tmulOne ℓ A O n.unop y⟩

variable [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- The extension of scalars takes the quotients of `A` to those of `O`. -/
theorem nonempty_adicQuotients_iso : Nonempty
    (adicQuotients ℓ A ⋙ coextendScalars.{0, 0, 0} (algebraMap A O) ≅ adicQuotients ℓ O) := by
  obtain ⟨e⟩ := nonempty_extendScalars_iso A O
  exact ⟨Functor.isoWhiskerLeft _ e.symm ≪≫ asIso (adicQuotientsHom ℓ A O)⟩

end StatementNotions.WebsterWilliamson
