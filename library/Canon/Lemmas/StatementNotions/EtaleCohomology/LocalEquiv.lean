/-
Equivalences of torsion cohomology from strict localisations.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex

/-!
# Equivalences are local

A homomorphism `A → A'` is an equivalence of torsion cohomology if its base changes to the strict
localisations of étale `A`-algebras are.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace StatementNotions.EtaleCohomology

open FunctorComplex

namespace FunctorComplex

variable {k : Type u} [CommRing k] {G : FunctorComplex.{v} (CommAlgCat.{u} k)}

/-- Mapping cones along an extension of scalars are flasque. -/
lemma isFlasque_cone (hG : ∀ n, IsFlasque (G.X n)) (A : CommAlgCat.{u} k) (n : ℤ) :
    IsFlasque ((G.cone (toTensorRight A)).X n) :=
  (hG (n + 1)).prod ((hG n).tensorRight A)

end FunctorComplex

namespace FlasqueComplex

variable {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ}

lemma torsionComplex_eq_zero {n : ℤ} (hn : n < 0) (E : CommAlgCat.{u} k)
    (x : (J.torsionComplex N).obj n E) : x = 0 := by
  match n, hn with
  | .negSucc _, _ => rfl

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A A']
  [IsScalarTower k A A']

/-- A homomorphism `A → A'` is an equivalence if its base changes to the strict localisations of
étale `A`-algebras at maximal ideals are. -/
theorem isTorsionEquiv_of_isStrictLocalization
    (h : ∀ (E C : Type u) [CommRing E] [CommRing C] [Algebra A E] [Algebra.Etale A E] [Algebra E C]
      [Algebra A C] [IsScalarTower A E C] [Algebra k C] [IsScalarTower k A C],
      IsStrictLocalization E C → ∀ m : Ideal E, m.IsMaximal →
      (∀ r, IsUnit (algebraMap E C r) ↔ r ∉ m) →
      J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[A] A')) :
    J.IsTorsionEquiv N (IsScalarTower.toAlgHom k A A') := by
  refine isTorsionEquiv_iff.2 fun n ↦ ?_
  let G := (J.torsionComplex N).restrictScalars A
  have key : (G.cone (toTensorRight (.of A A'))).IsExactAt n (.of A A) := by
    refine isExactAt_of_isStrictLocalization (G := G.cone (toTensorRight (.of A A')))
      (isFlasque_cone (G := G) (fun n ↦ (J.isFlasque_torsionComplex N n).restrictScalars A) _)
      (n₀ := -2) (fun n hn E x ↦ Prod.ext (torsionComplex_eq_zero (by omega) _ x.1)
        (torsionComplex_eq_zero (by omega) _ x.2)) ?_
    rintro E C _ _ i i' t _ _ _ _ hC m hm hCm j -
    obtain rfl : i = i' := Algebra.algebra_ext _ _
      (@IsScalarTower.algebraMap_apply A A E _ _ _ _ i' i t)
    refine (isExactAt_cone_iff _).2 ?_
    let := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A C := .of_algebraMap_eq' rfl
    refine (isTorsionEquiv_iff.1 (h E C hC m hm hCm) j).of_iso (restrictScalarsIso A C).symm
      (restrictScalarsIso A (C ⊗[A] A')).symm rfl
  have key' : (J.torsionComplex N).IsEquivAt n ((EtaleCohomology.restrictScalars k A).map
    (toObj (toTensorRight (.of A A')) (.of A A))) := (isExactAt_cone_iff _).1 key
  refine key'.of_iso (restrictScalarsIso A A) (restrictScalarsIso A (A ⊗[A] A') ≪≫
    CommAlgCat.isoMk ((Algebra.TensorProduct.lid A A').restrictScalars k))
    (CommAlgCat.hom_ext (AlgHom.ext fun (x : A) ↦ ?_))
  change algebraMap A A' x = x • (1 : A')
  exact Algebra.algebraMap_eq_smul_one x

end FlasqueComplex

end StatementNotions.EtaleCohomology
