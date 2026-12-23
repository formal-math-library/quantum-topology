import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous
import Canon.Lemmas.MainEquivalence.Quotients.InvariantPoints
import Mathlib.RingTheory.Invariant.Galois

/-!
# Finite sections of dominant morphisms

A morphism of finite type to a smooth variety whose image contains the generic point has a section
over a finite cover of an open part. The cover can be taken to be the integral closure in a finite
Galois extension. So a finite group acts on it, and the geometric points over one point are an
orbit.

## Main results

* `MainEquivalence.exists_galois_point`: points over finite Galois extensions.
* `MainEquivalence.exists_finite_section`: sections over finite covers.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace MainEquivalence

/-- An algebra of finite type whose spectrum has a point over the generic point has a point in a
finite Galois extension of the field of fractions. -/
theorem exists_galois_point {B A : Type u} [CommRing B] [IsDomain B] [CharZero B] [CommRing A]
    [Algebra B A] [Algebra.FiniteType B A]
    (h : ⊥ ∈ Set.range (PrimeSpectrum.comap (algebraMap B A))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (FractionRing B) L),
      FiniteDimensional (FractionRing B) L ∧ IsGalois (FractionRing B) L ∧ ∃ s : A →+* L,
        ∀ b, s (algebraMap B A b) = algebraMap (FractionRing B) L (algebraMap B _ b) := by
  obtain ⟨q, hq⟩ := h
  let T := FractionRing B ⊗[B] A
  have hinj : Function.Injective (Algebra.ofId B (FractionRing (A ⧸ q.asIdeal))) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h₁ : Ideal.Quotient.mk q.asIdeal (algebraMap B A b) = 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (A ⧸ q.asIdeal))).1 hb
    have h₂ : b ∈ (PrimeSpectrum.comap (algebraMap B A) q).asIdeal :=
      (Ideal.Quotient.eq_zero_iff_mem (I := q.asIdeal)).1 h₁
    rwa [hq] at h₂
  have : Nontrivial T := (Algebra.TensorProduct.lift (IsFractionRing.liftAlgHom
    (K := FractionRing B) hinj) (IsScalarTower.toAlgHom B A (FractionRing (A ⧸ q.asIdeal)))
      fun _ _ => Commute.all _ _).toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field m
  have : Module.Finite (FractionRing B) (T ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing B) (T ⧸ m)
  let L := IntermediateField.normalClosure (FractionRing B) (T ⧸ m) (AlgebraicClosure (T ⧸ m))
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, (algebraMap (T ⧸ m) L).comp
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom), fun b => ?_⟩
  have h₃ : (1 : FractionRing B) ⊗ₜ[B] algebraMap B A b =
      algebraMap (FractionRing B) T (algebraMap B _ b) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul b).symm
  exact (congrArg (fun t => algebraMap (T ⧸ m) L (Ideal.Quotient.mk m t)) h₃).trans
    (IsScalarTower.algebraMap_apply (FractionRing B) (T ⧸ m) L _).symm

variable {k : Type u} [Field k] [CharZero k]

/-- **A morphism of finite type has a section over a finite cover** of an open part of a smooth
variety, if its image contains the generic point. A finite group acts on the cover, and the
geometric points over each point are an orbit. -/
theorem exists_finite_section {B A : CommAlgCat.{u} k} [IsDomain B] [Algebra.Smooth k B] {f : B ⟶ A}
    (hf : f.hom.toRingHom.FiniteType)
    (h₀ : ⊥ ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom)) :
    ∃ (g : B) (_ : g ≠ 0) (C : CommAlgCat.{u} k) (j : .of k (Localization.Away g) ⟶ C) (s : A ⟶ C)
      (G : Type u) (_ : Group G) (_ : Finite G) (a : G → (C ⟶ C)),
      f ≫ s = CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away g)) ≫ j ∧
      j.hom.toRingHom.Finite ∧ (∀ v w, a v ≫ a w = a (w * v)) ∧ (∀ w, j ≫ a w = j) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (y : .of k (Localization.Away g) ⟶ CommAlgCat.of k K),
          ∃ x : C ⟶ .of k K, j ≫ x = y ∧ ∀ x', j ≫ x' = y → ∃ w, a w ≫ x = x' := by
  classical
  let := f.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType B A := hf
  have : CharZero B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k B)
  have := FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_of_smooth k B
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨L, _, _, _, _, s₀, hs₀⟩ := exists_galois_point h₀
  let : Algebra B L := ((algebraMap (FractionRing B) L).comp (algebraMap B _)).toAlgebra
  have : IsScalarTower B (FractionRing B) L := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic B L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  -- the images of generators are integral over an open part
  obtain ⟨S, hS⟩ : ∃ S : Finset A, Algebra.adjoin B (S : Set A) = ⊤ := Algebra.FiniteType.out
  obtain ⟨g, hg, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples B (S.image s₀)
  let R := Localization.Away g
  have hu : IsUnit (algebraMap B (FractionRing B) g) := by
    rw [isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hg
  let : Algebra R (FractionRing B) := (IsLocalization.Away.lift g hu).toAlgebra
  have : IsScalarTower B R (FractionRing B) :=
    .of_algebraMap_eq fun b => (IsLocalization.Away.lift_eq g hu b).symm
  have hM : Submonoid.powers g ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have : IsDomain R := IsLocalization.isDomain_localization hM
  have : IsFractionRing R (FractionRing B) :=
    .isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers g) R (FractionRing B)
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R (Submonoid.powers g) hM
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers g) R inferInstance
  let : Algebra R L := ((algebraMap (FractionRing B) L).comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R (FractionRing B) L := .of_algebraMap_eq' rfl
  have : IsScalarTower B R L := .of_algebraMap_eq fun b => by
    rw [IsScalarTower.algebraMap_apply B (FractionRing B) L,
      IsScalarTower.algebraMap_apply B R (FractionRing B)]
    rfl
  let : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R L := .of_algebraMap_eq' rfl
  -- the cover
  let C := integralClosure R L
  have hC : Module.Finite R C := IsIntegralClosure.finite R (FractionRing B) L C
  have : IsFractionRing C L :=
    integralClosure.isFractionRing_of_finite_extension (FractionRing B) L
  have := Algebra.isInvariant_of_isGalois' R (FractionRing B) L C
  have : Finite (C ≃ₐ[R] C) := .of_equiv _ (galRestrict R (FractionRing B) L C).toEquiv
  -- the section
  let s₁ : A →ₐ[B] L := { s₀ with commutes' := hs₀ }
  have hs₁ (a : A) : s₀ a ∈ C := by
    have h : Algebra.adjoin B (S : Set A) ≤ (C.restrictScalars B).comap s₁ := by
      refine Algebra.adjoin_le fun a ha => ?_
      have h₁ : IsIntegral R (g • s₀ a) := (hint _ (Finset.mem_image_of_mem _ ha)).tower_top
      have h₂ : s₀ a = IsLocalization.Away.invSelf (S := R) g • g • s₀ a := by
        rw [← algebraMap_smul R g (s₀ a), smul_smul, mul_comm, IsLocalization.Away.mul_invSelf,
          one_smul]
      change IsIntegral R (s₀ a)
      exact h₂ ▸ h₁.smul _
    exact h (hS ▸ trivial : a ∈ Algebra.adjoin B (S : Set A))
  let s : A →ₐ[k] C :=
    { toRingHom := s₀.codRestrict C hs₁
      commutes' := fun c => Subtype.ext <| by
        refine (congrArg s₀ (f.hom.commutes c).symm).trans ((hs₀ _).trans ?_)
        exact (IsScalarTower.algebraMap_apply B R L _).trans
          (congrArg (algebraMap R L) (IsScalarTower.algebraMap_apply k B R c).symm) }
  refine ⟨g, hg, .of k C, CommAlgCat.ofHom (IsScalarTower.toAlgHom k R C), CommAlgCat.ofHom s,
    C ≃ₐ[R] C, inferInstance, inferInstance,
    fun w => CommAlgCat.ofHom (w.restrictScalars k).toAlgHom, ?_, RingHom.finite_algebraMap.2 hC,
    fun v w => rfl, fun w => CommAlgCat.hom_ext (AlgHom.ext fun r => w.commutes r), ?_⟩
  · exact CommAlgCat.hom_ext (AlgHom.ext fun b => Subtype.ext
      ((hs₀ b).trans (IsScalarTower.algebraMap_apply B R L b)))
  · intro K _ _ _ y
    have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).2 fun a b h =>
      ((algebraMap (FractionRing B) L).injective.comp (IsFractionRing.injective R (FractionRing B)))
        (congrArg Subtype.val h)
    let : Algebra R K := y.hom.toRingHom.toAlgebra
    have : IsScalarTower k R K := .of_algebraMap_eq fun c => (y.hom.commutes c).symm
    obtain ⟨x, hx⟩ := exists_algHom_forall_exists_smul (B := R) (C := C) (K := K) (C ≃ₐ[R] C)
    refine ⟨CommAlgCat.ofHom (x.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext x.commutes),
      fun x' hx' => ?_⟩
    obtain ⟨w, hw⟩ := hx { x'.hom with commutes' := fun r => congr($(hx').hom r) }
    exact ⟨w, CommAlgCat.hom_ext (AlgHom.ext hw)⟩

end MainEquivalence

end
