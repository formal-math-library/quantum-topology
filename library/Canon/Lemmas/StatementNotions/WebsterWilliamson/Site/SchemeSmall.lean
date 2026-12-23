import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.StatementNotions.WebsterWilliamson.LisseEtale

/-!
# The lisse-étale site is essentially small

The objects of the lisse-étale site are of finite type, so there is only a set of them up to
isomorphism.
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- An object does not depend on the model of its algebra of functions. -/
theorem exists_iso (p : LisseEtale S F) {A : Type} [CommRing A] [Algebra k A]
    (e : p.ring ≃ₐ[k] A) : ∃ q : LisseEtale S F, q.1.1 = .of k A ∧ Nonempty (q ≅ p) := by
  let a : p.ring →ₐ[k] A := e.toAlgHom
  let b : A →ₐ[k] p.ring := e.symm.toAlgHom
  have h : b.comp a = AlgHom.id k _ := AlgHom.ext e.symm_apply_apply
  let q : LisseEtale S F := ⟨⟨.of k A, a.comp p.structureMap, mapPoint a p.point⟩,
    .comp (.of_surjective _ e.surjective) p.finiteType,
    p.isSmooth.mapPoint a (RingHom.Etale.of_bijective e.bijective).formallyEtale⟩
  have h₁ : b.comp q.structureMap = p.structureMap := by
    change b.comp (a.comp _) = _
    rw [← AlgHom.comp_assoc, h]
    rfl
  have h₂ : mapPoint b q.point = p.point := (mapPoint_comp b a p.point).symm.trans (by
    rw [h, mapPoint_id])
  let f : q ⟶ p := .mk (p := q) a rfl 1 (one_smul _ _)
  let g : p ⟶ q := .mk (q := q) b h₁ 1 ((one_smul _ _).trans h₂.symm)
  exact ⟨q, rfl, ⟨⟨f, g,
    Hom.ext (AlgHom.ext e.apply_symm_apply) ((mul_one _).trans (map_one (mapGroup a))),
    Hom.ext h ((mul_one _).trans (map_one (mapGroup b)))⟩⟩⟩

instance : EssentiallySmall.{0} (LisseEtale S F) := by
  let D := Σ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) F)),
    {p : (F →ₐ[k] MvPolynomial (Fin n) F ⧸ I) × S.Points (MvPolynomial (Fin n) F ⧸ I) //
      p.1.toRingHom.FiniteType ∧ IsSmooth p.2}
  let f (d : D) : Skeleton (LisseEtale S F) := toSkeleton
    ⟨⟨.of k (MvPolynomial (Fin d.1) F ⧸ d.2.1), d.2.2.1⟩, d.2.2.2⟩
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective (f := f) fun X ↦ ?_, inferInstance⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep X
  let := p.structureMap.toRingHom.toAlgebra
  have : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  have : Algebra.FiniteType F p.ring := p.finiteType
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  obtain ⟨⟨⟨A, x⟩, hx⟩, (rfl : A = _), h⟩ := exists_iso p
    ((Ideal.quotientKerAlgEquivOfSurjective hg).symm.restrictScalars k)
  exact ⟨⟨n, RingHom.ker g, x, hx⟩, h.elim fun e ↦ congr_toSkeleton_of_iso e⟩

end WebsterWilliamson.QuotientStack.LisseEtale
