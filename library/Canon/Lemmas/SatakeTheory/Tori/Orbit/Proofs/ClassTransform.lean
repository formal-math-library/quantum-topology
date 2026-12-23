import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Twist

/-!
# Transforms with a class of kernels

Let `W` be a perfect stack. A class of sheaves on `W × C` and a map `W × C ⟶ E` give a transform
from sheaves on `E` to sheaves on `C`: pullback to `W × C`, tensor product with a sheaf of the
class and pushforward to `C`. The transform is determined by the class, pullback along a map into
`C` pulls the class back, and tensoring first with a sheaf on `E` multiplies the class by that of
its pullback.

## Main definitions

* `SatakeTheory.Tori.IsTransform`: the transform of a class.

## Main results

* `SatakeTheory.Tori.exists_isTransform`: transforms exist.
* `SatakeTheory.Tori.IsTransform.areNaturallyEquivalent`: the class determines the transform.
* `SatakeTheory.Tori.IsTransform.restrict`, `SatakeTheory.Tori.IsTransform.twist`,
  `SatakeTheory.Tori.IsTransform.comp_pullback`: changes of the target and of the source.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsSpectral.RK1

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W C E : Prestack k}

/-- A functor from sheaves on `E` to sheaves on `C` is pullback along `q : W × C ⟶ E`, tensor
product with a sheaf of class `c` and pushforward to `C`. -/
def IsTransform (q : prod W C ⟶ E) (c : SheafClasses (prod W C))
    (Φ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})) : Prop :=
  ∃ (S : underlyingQCat (qcohMonoidal hq (prod W C)) ⟶ underlyingQCat (qcohMonoidal hq C))
    (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq C)
      (D := qcohMonoidal hq (prod W C)) (isSymMonFunctor_pullback hq (prod.snd W C))) S)
    (T : (QCoh (prod W C) : SSet.{u + 1}) ⊗ (QCoh (prod W C) : SSet.{u + 1}) ⟶
      (QCoh (prod W C) : SSet.{u + 1}))
    (_ : (qcohMonoidal hq (prod W C)).IsTensorProduct T)
    (K : (QCoh (prod W C) : SSet.{u + 1}) _⦋0⦌), sheafClass K = c ∧
      AreNaturallyEquivalent Φ (underlyingPullback q ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)

variable {hq}

/-- **Transforms exist** for every class. -/
theorem exists_isTransform (hW : IsPerfectArtinStack W) (q : prod W C ⟶ E)
    (c : SheafClasses (prod W C)) : ∃ Φ, IsTransform hq q c Φ := by
  obtain ⟨S, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW C
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W C))
  obtain ⟨K, hK⟩ := exists_sheafClass_eq c
  exact ⟨_, S, adj, T, hT, K, hK, areNaturallyEquivalent_refl _⟩

namespace IsTransform

variable {q : prod W C ⟶ E} {c : SheafClasses (prod W C)}
  {Φ Ψ : (QCoh E : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})}

/-- The transform of a class is computed by any choice of the pushforward, the tensor product and
the kernel. -/
theorem areNaturallyEquivalent_kernel (h : IsTransform hq q c Φ)
    {S : underlyingQCat (qcohMonoidal hq (prod W C)) ⟶ underlyingQCat (qcohMonoidal hq C)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq C)
      (D := qcohMonoidal hq (prod W C)) (isSymMonFunctor_pullback hq (prod.snd W C))) S)
    {T : (QCoh (prod W C) : SSet.{u + 1}) ⊗ (QCoh (prod W C) : SSet.{u + 1}) ⟶
      (QCoh (prod W C) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod W C)).IsTensorProduct T)
    {K : (QCoh (prod W C) : SSet.{u + 1}) _⦋0⦌} (hK : sheafClass K = c) :
    AreNaturallyEquivalent Φ
      (underlyingPullback q ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ C
  have := hQ (prod W C)
  obtain ⟨S', adj', T', hT', K', hK', e⟩ := h
  have h₁ := areNaturallyEquivalent_tensor_of_sheafClass_eq hq (T := T') (hK'.trans hK.symm)
  have h₂ := (FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT' hT).comp_left
    (lift (𝟙 _) (SSet.const K))
  have h₃ : AreNaturallyEquivalent S'.hom S.hom :=
    adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _)
  exact e.trans ((((h₁.trans h₂).comp_right S'.hom).trans
    (h₃.comp_left _)).comp_left (underlyingPullback q))

/-- **The transform is determined by the class.** -/
theorem areNaturallyEquivalent (h : IsTransform hq q c Φ) (h' : IsTransform hq q c Ψ) :
    AreNaturallyEquivalent Φ Ψ := by
  have : Quasicategory (QCoh C : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq C)).property
  obtain ⟨S, adj, T, hT, K, hK, e⟩ := h'
  exact (h.areNaturallyEquivalent_kernel adj hT hK).trans e.symm

/-- A functor naturally equivalent to a transform is one. -/
theorem of_areNaturallyEquivalent (h : IsTransform hq q c Φ) (e : AreNaturallyEquivalent Ψ Φ) :
    IsTransform hq q c Ψ := by
  have : Quasicategory (QCoh C : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq C)).property
  obtain ⟨S, adj, T, hT, K, hK, e'⟩ := h
  exact ⟨S, adj, T, hT, K, hK, e.trans e'⟩

/-- Pullback followed by a transform. -/
theorem comp_pullback {E' : Prestack k} (h : IsTransform hq q c Φ) (g : E ⟶ E') :
    IsTransform hq (q ≫ g) c (underlyingPullback g ≫ Φ) := by
  have : Quasicategory (QCoh C : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq C)).property
  obtain ⟨S, adj, T, hT, K, hK, e⟩ := h
  refine ⟨S, adj, T, hT, K, hK, ?_⟩
  rw [underlyingPullback_comp, Category.assoc]
  exact e.comp_left (underlyingPullback g)

/-- **Tensoring before a transform** multiplies the class by that of the pullback. -/
theorem twist (h : IsTransform hq q c Φ)
    {T₀ : (QCoh E : SSet.{u + 1}) ⊗ (QCoh E : SSet.{u + 1}) ⟶ (QCoh E : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq E).IsTensorProduct T₀) (N : (QCoh E : SSet.{u + 1}) _⦋0⦌) :
    IsTransform hq q (pullbackClass q (sheafClass N) * c)
      ((lift (𝟙 _) (SSet.const N) ≫ T₀) ≫ Φ) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ C
  have := hQ (prod W C)
  obtain ⟨S, adj, T, hT, K, rfl, e⟩ := h
  obtain ⟨K', hK'⟩ := exists_sheafClass_eq (pullbackClass q (sheafClass N) * sheafClass K)
  refine ⟨S, adj, T, hT, K', hK', ?_⟩
  rw [pullbackClass_sheafClass] at hK'
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hK'
  have h₁ := areNaturallyEquivalent_tensor_const_mul (C := qcohMonoidal hq (prod W C)) hT
    (x := (underlyingPullback q).app _ N) (y := K) (z := K') i.symm
  have h₂ := areNaturallyEquivalent_pullback_tensor_const hq q N hT₀ hT
  have h₃ := e.comp_left (lift (𝟙 _) (SSet.const N) ≫ T₀)
  have h₄ := h₂.comp_right ((lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)
  have h₅ := (h₁.comp_right S.hom).comp_left (underlyingPullback q)
  simp only [Category.assoc] at h₃ h₄ h₅ ⊢
  exact h₃.trans (h₄.symm.trans h₅)

/-- **Restriction of a transform** along a map into the target is the transform of the class
pulled back. -/
theorem restrict {A : Prestack k} (hW : IsPerfectArtinStack W) (h : IsTransform hq q c Φ)
    (f : A ⟶ C) :
    IsTransform hq (prod.map (𝟙 W) f ≫ q) (pullbackClass (prod.map (𝟙 W) f) c)
      (Φ ≫ underlyingPullback f) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ A
  have := hQ (prod W A)
  obtain ⟨S, adj, T, hT, K, rfl, e⟩ := h
  obtain ⟨S', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW A
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W A))
  refine ⟨S', adj', T', hT', _, (pullbackClass_sheafClass (prod.map (𝟙 W) f) K).symm, ?_⟩
  have h₁ := e.comp_right (underlyingPullback f)
  have h₂ := (areNaturallyEquivalent_pullback_prodSnd hq hW f adj adj').comp_left
    (underlyingPullback q ≫ lift (𝟙 _) (SSet.const K) ≫ T)
  have h₃ := ((areNaturallyEquivalent_pullback_tensor_const hq (prod.map (𝟙 W) f) K hT
    hT').comp_left (underlyingPullback q)).comp_right S'.hom
  rw [underlyingPullback_comp]
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃.symm)

/-- **Tensoring after a transform** with a dualisable sheaf multiplies the class by that of its
pullback. -/
theorem tensor (h : IsTransform hq q c Φ)
    {T₀ : (QCoh C : SSet.{u + 1}) ⊗ (QCoh C : SSet.{u + 1}) ⟶ (QCoh C : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq C).IsTensorProduct T₀) {N : (QCoh C : SSet.{u + 1}) _⦋0⦌}
    (hN : IsDualisable (qcohProj C) N) :
    IsTransform hq q (c * pullbackClass (prod.snd W C) (sheafClass N))
      (Φ ≫ lift (𝟙 _) (SSet.const N) ≫ T₀) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ C
  have := hQ (prod W C)
  obtain ⟨S, adj, T, hT, K, rfl, e⟩ := h
  obtain ⟨K', hK'⟩ := exists_sheafClass_eq
    (sheafClass K * pullbackClass (prod.snd W C) (sheafClass N))
  refine ⟨S, adj, T, hT, K', hK', ?_⟩
  rw [pullbackClass_sheafClass] at hK'
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hK'
  have h₁ := areNaturallyEquivalent_tensor_const_mul (C := qcohMonoidal hq (prod W C)) hT
    (x := K) (y := (underlyingPullback (prod.snd W C)).app _ N) (z := K') i.symm
  have h₂ := areNaturallyEquivalent_push_tensor (C := qcohMonoidal hq C)
    (D := qcohMonoidal hq (prod W C)) (isSymMonFunctor_pullback hq (prod.snd W C)) adj hT₀ hT hN
  have h₃ := e.comp_right (lift (𝟙 _) (SSet.const N) ≫ T₀)
  have h₄ := h₂.comp_left (underlyingPullback q ≫ lift (𝟙 _) (SSet.const K) ≫ T)
  have h₅ := (h₁.comp_right S.hom).comp_left (underlyingPullback q)
  simp only [Category.assoc] at h₃ h₄ h₅ ⊢
  exact h₃.trans (h₄.symm.trans h₅)

end IsTransform

end SatakeTheory.Tori

end
