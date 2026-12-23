/-
Points of rings of invariant functions come from representations.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.ConjugationInvariance
import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.InvariantLattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Every complex point of the character ring is realised by a representation

Let `B` be a subalgebra of conjugation invariant elements of the representation algebra of a
finitely generated group that contains every trace element. Every algebra homomorphism `B → ℂ` is
evaluation at a representation in `SL(2, ℂ)`. The proof chooses a valuation subring over the point
in an algebraically closed field containing a quotient of the representation algebra, conjugates
the tautological representation into it, and applies the Nullstellensatz to the special fibre.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G] {n : ℕ}

/-- A proper ideal of a finitely generated algebra over an algebraically closed field is contained
in the kernel of a point with values in the field. -/
lemma exists_algHom_le_ker {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ ψ : A →ₐ[k] k, ∀ x ∈ I, ψ x = 0 := by
  obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal I hI
  let : Field (A ⧸ N) := Ideal.Quotient.field N
  have : Algebra.FiniteType k (A ⧸ N) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k N) Ideal.Quotient.mk_surjective
  have : Module.Finite k (A ⧸ N) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ N)
  have : Algebra.IsIntegral k (A ⧸ N) := Algebra.IsIntegral.of_finite k (A ⧸ N)
  let e : k ≃ₐ[k] A ⧸ N := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ N))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k N), fun x hx => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)]

/-- Every point of an algebra of invariant functions that contains the traces is evaluation at a
representation. -/
theorem exists_evalRepresentation_eq {a : Fin n → G} (ha : Subgroup.closure (Set.range a) = ⊤)
    {B : Subalgebra ℂ (representationRing G)} (hinv : B ≤ characterRing G)
    (htr : ∀ g, (universalMatrix G g).trace ∈ B) (φ : B →ₐ[ℂ] ℂ) :
    ∃ ρ : G →* SL(2, ℂ), ∀ x : B, evalRepresentation ρ (x : representationRing G) = φ x := by
  -- a prime of the representation algebra over the point
  set m : Ideal B := RingHom.ker φ
  have hm : m.IsPrime := RingHom.ker_isPrime φ
  have hdisj : Disjoint ((⊥ : Ideal (representationRing G)) : Set (representationRing G))
      (m.primeCompl.map B.val : Submonoid (representationRing G)) := by
    refine Set.disjoint_left.mpr fun x hx => ?_
    rintro ⟨y, hy, rfl⟩
    have : y = 0 := Subtype.ext (by simpa using hx)
    exact hy (this ▸ zero_mem m)
  obtain ⟨P, hP, -, hPdisj⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  let j : (representationRing G ⧸ P) →ₐ[ℂ] FractionRing (representationRing G ⧸ P) :=
    IsScalarTower.toAlgHom ℂ (representationRing G ⧸ P) (FractionRing (representationRing G ⧸ P))
  let ι : representationRing G →ₐ[ℂ]
      AlgebraicClosure (FractionRing (representationRing G ⧸ P)) :=
    (IsScalarTower.toAlgHom ℂ (FractionRing (representationRing G ⧸ P)) _).comp
      (j.comp (Ideal.Quotient.mkₐ ℂ P))
  set K := AlgebraicClosure (FractionRing (representationRing G ⧸ P))
  have hker : ∀ x : B, ι x = 0 → x ∈ m := by
    intro x hx
    have hinj : Function.Injective fun z => algebraMap (FractionRing (representationRing G ⧸ P)) K
        (algebraMap (representationRing G ⧸ P) (FractionRing (representationRing G ⧸ P)) z) :=
      (algebraMap (FractionRing (representationRing G ⧸ P)) K).injective.comp
        (IsFractionRing.injective _ _)
    by_contra hxm
    refine Set.disjoint_left.mp hPdisj ?_ ⟨x, hxm, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj (hx.trans (by simp)))
  -- a valuation subring of that field lying over the point
  set f : B →+* K := (ι : representationRing G →+* K).comp (B.val : B →+* representationRing G)
  set J : Ideal f.range := m.map f.rangeRestrict
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : f.range) ∈ J := by rw [htop]; exact Submodule.mem_top
    obtain ⟨y, hy, hy1⟩ :=
      (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).mp h1
    refine hm.ne_top ((Ideal.eq_top_iff_one m).mpr ?_)
    rw [← sub_sub_cancel y 1]
    exact sub_mem hy (hker _ (by
      have := congrArg Subtype.val hy1
      simp [f] at this
      simp [this]))
  obtain ⟨V, hle, hnon⟩ := J.image_subset_nonunits_valuationSubring hJ
  -- conjugate the tautological representation into the valuation subring
  set ρK : G →* SL(2, K) := representationEquiv ι
  have hρK : evalRepresentation ρK = ι := representationEquiv.symm_apply_apply ι
  have htrV : ∀ g, (ρK g).1.trace ∈ V := fun g => by
    rw [← evalRepresentation_trace, hρK]
    exact hle ⟨⟨_, htr g⟩, rfl⟩
  obtain ⟨h, hh⟩ := exists_conj_mem_valuationSubring ha ρK V htrV
  set ι' := evalRepresentation ((MulAut.conj h).toMonoidHom.comp ρK)
  have hval : ∀ x : B, ι' x = f x := fun x => by
    rw [evalRepresentation_conj_eq (hinv x.2), hρK]
    rfl
  let V' : Subalgebra ℂ K :=
    { V.toSubring with
      algebraMap_mem' := fun c => hle ⟨algebraMap ℂ B c, ι.commutes c⟩ }
  have hrange : ∀ x, ι' x ∈ V' := by
    intro x
    have hx : x ∈ Algebra.adjoin ℂ (Set.range fun y : Fin n × Fin 2 × Fin 2 =>
        universalMatrix G (a y.1) y.2.1 y.2.2) :=
      adjoin_universalMatrix_eq_top ha ▸ Algebra.mem_top
    refine Algebra.adjoin_le (S := V'.comap ι') ?_ hx
    rintro _ ⟨y, rfl⟩
    show ι' _ ∈ V'
    rw [evalRepresentation_universalMatrix]
    exact hh _ _ _
  -- the special fibre has a complex point
  set N : Ideal (representationRing G) :=
    (IsLocalRing.maximalIdeal V).comap ((ι' : representationRing G →+* K).codRestrict V hrange)
  have hN : N ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
  have := finiteType_representationRing ha
  obtain ⟨ψ, hψ⟩ := exists_algHom_le_ker (k := ℂ) hN
  refine ⟨representationEquiv ψ, fun x => ?_⟩
  rw [show evalRepresentation (representationEquiv ψ) = ψ from
    representationEquiv.symm_apply_apply ψ]
  set y : B := x - algebraMap ℂ B (φ x)
  have hym : y ∈ m := by simp [m, y]
  have hyN : (y : representationRing G) ∈ N := by
    have hyV : f y ∈ V.nonunits :=
      hnon ⟨f.rangeRestrict y, Ideal.mem_map_of_mem _ hym, rfl⟩
    rw [← hval] at hyV
    obtain ⟨_, hmax⟩ := (V.mem_nonunits_iff_exists_mem_maximalIdeal).mp hyV
    exact hmax
  have := hψ _ hyN
  simpa [y, sub_eq_zero] using this

end Canon.CharacterVariety
