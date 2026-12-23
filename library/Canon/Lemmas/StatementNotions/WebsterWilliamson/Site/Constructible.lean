import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Germs
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Sheaves of locally constant functions are constructible

Let `Z` be a closed subset of a quotient stack, and `M` a projective system of finite modules with
surjective maps, whose kernels are the multiples of the powers of `ℓ`. The locally constant
functions on `Z` with values in `M` form a constructible `ℓ`-adic sheaf. An example is the system of
the quotients of a finite algebra over the `ℓ`-adic integers by the powers of `ℓ`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

theorem isConstructible_locallyConstantSheaf {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)
    (Z : Set (SemiInvariant S)) {ℓ : ℕ} [∀ n, Finite (M.obj (.op n))]
    (hM : ∀ {m n : ℕ} (h : m ≤ n), Function.Surjective (M.map (homOfLE h).op) ∧
      ∀ x, M.map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x) :
    IsConstructible ℓ (locallyConstantSheaf F M θ Z) := by
  let E := locallyConstantSheaf F M θ Z
  refine isConstructible_levelSystem ⟨fun p Y _ hY ↦ ?_, fun f T ↦ ⟨exists_map_eq θ Z hM f T,
    exists_map_eq_zero_iff_exists_smul θ Z hM f T⟩⟩
  by_cases h : Y ⊆ p.locus Z
  · let c : M.obj (.op p.level) →ₗ[R] LocallyConstant (p.locus Z) (M.obj (.op p.level)) :=
      LocallyConstant.constₗ R
    refine ⟨Set.univ, isOpen_univ, by simpa using hY.1, fun P _ ↦ ⟨p, 𝟙 p, .id, ⟨P, rfl⟩,
      LinearMap.range c, .of_surjective _ c.surjective_rangeRestrict, fun r g hg t T hT ↦ ?_⟩⟩
    have hT : T ∈ r.locus Z := (Chart.comap_mem_locus Z).1 (h hT.1)
    let t' : LocallyConstant (r.locus Z) (M.obj (.op r.level)) := t
    obtain ⟨v, hv⟩ := (hg.bijective_valueMap M θ).2 (t' ⟨T, hT⟩)
    refine ⟨⟨c v, v, rfl⟩, (exists_map_eq_zero_iff M θ Z _ T).2 fun _ ↦ sub_eq_zero.2 hv.symm, ?_⟩
    rintro ⟨_, u, rfl⟩ hu
    have hu : t' ⟨T, hT⟩ = valueMap M θ g u :=
      sub_eq_zero.1 ((exists_map_eq_zero_iff M θ Z _ T).1 hu hT)
    exact Subtype.ext (congrArg c ((hg.bijective_valueMap M θ).1 (hu.symm.trans hv.symm)))
  · refine ⟨(p.locus Z)ᶜ, (Chart.isClosed_locus Z p).isOpen_compl, Set.not_subset.1 h,
      fun P hP ↦ ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, ⊥, inferInstance, fun r g hg t T hT ↦
        ⟨0, (exists_map_eq_zero_iff M θ Z _ T).2 fun h ↦ ?_, fun v _ ↦ Subsingleton.elim v 0⟩⟩⟩
    exact (hT.2 ((Chart.comap_mem_locus Z).2 h)).elim

/-- The quotients of a finite algebra over the `ℓ`-adic integers by the powers of `ℓ` are finite. -/
theorem finite_quotient_span_pow (ℓ : ℕ) [Fact ℓ.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (n : ℕ) : Finite (O ⧸ Ideal.span {(ℓ : O)} ^ n) := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' ℤ_[ℓ] O
  refine .of_surjective (α := Fin r → Fin (ℓ ^ n)) (fun c ↦ Ideal.Quotient.mk _
    (f fun i ↦ ((c i : ℕ) : ℤ_[ℓ]))) fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := hf y
  refine ⟨fun i ↦ ⟨(x i).appr n, PadicInt.appr_lt _ _⟩, ?_⟩
  rw [eq_comm, Ideal.Quotient.eq, ← map_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  choose z hz using fun i ↦ Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (x i))
  refine ⟨f z, ?_⟩
  have : (x - fun i ↦ (((x i).appr n : ℕ) : ℤ_[ℓ])) = (ℓ : ℤ_[ℓ]) ^ n • z := funext hz
  rw [this, map_smul, Algebra.smul_def, map_pow, map_natCast]

theorem isConstructible_quotients (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R]
    (θ : Aut (localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : R)})))) (Z : Set (SemiInvariant S)) :
    IsConstructible ℓ (locallyConstantSheaf F _ θ Z) := by
  have (n : ℕ) : Finite ((localCohomology.ringModIdeals
      (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : R)}))).obj (.op n)) :=
    finite_quotient_span_pow ℓ R n
  exact isConstructible_locallyConstantSheaf θ Z (surjective_quotients ℓ)

end WebsterWilliamson.QuotientStack

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

instance : (constructibleComplex S F R ℓ).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms

theorem Charts.IsConstructible.constructibleComplex {E : WeilSheaf S F R}
    (hE : IsConstructible ℓ E) :
    constructibleComplex S F R ℓ ((DerivedCategory.Plus.singleFunctor _ 0).obj E) :=
  ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hE)

end WebsterWilliamson
