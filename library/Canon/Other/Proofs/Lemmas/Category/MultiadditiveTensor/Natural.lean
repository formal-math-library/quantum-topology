import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.OneFactor
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Substitution

/-!
# The isomorphisms between tensor products of complexes are natural

The isomorphisms of tensor products along isomorphic functors, along evaluation and along a
composite commute with the tensor products of chain maps.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Functor

universe v v' v'' u u' u''

section NatIso

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E] {F G : (∀ i, C i) ⥤ E}
  [F.IsMultiadditive] [G.IsMultiadditive] {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ}
  [∀ i, Finite (Σ s, ((K i).X s).ι)] [∀ i, Finite (Σ s, ((L i).X s).ι)]

/-- The isomorphism along isomorphic functors is natural in chain maps. -/
theorem tensorMap_comp_isoOfNatIso (α : F ≅ G) (f : ∀ i, K i ⟶ L i) :
    F.tensorMap f ≫ (tensorComplexIsoOfNatIso (K := L) α).hom =
      (tensorComplexIsoOfNatIso (K := K) α).hom ≫ G.tensorMap f := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x z => ?_
  refine (Mat_.comp_diagonal _ _ x z).trans (Eq.trans ?_ (Mat_.diagonal_comp _ _ x z).symm)
  exact α.hom.naturality _

end NatIso

section OneFactor

variable {C : Fin 1 → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {K L : ∀ i, CochainComplex (Mat_ (C i)) ℤ} [∀ i, Finite (Σ s, ((K i).X s).ι)]
  [∀ i, Finite (Σ s, ((L i).X s).ι)]

/-- The isomorphism along evaluation is natural in chain maps. -/
theorem tensorMap_comp_evalIso (f : ∀ i, K i ⟶ L i) :
    (Pi.eval C 0).tensorMap f ≫ (tensorComplexEvalIso L).hom =
      (tensorComplexEvalIso K).hom ≫ f 0 := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun t x => ?_
  obtain ⟨u, rfl⟩ := (oneFactorEquiv L r).surjective x
  refine (Mat_.reindex_comp_apply _ _ _ t _).trans (Eq.trans ?_
    (Mat_.comp_reindex_apply _ _ _ t u).symm)
  refine (Category.id_comp (X := ((K 0).X r).X t) (Y := ((L 0).X r).X u) _).trans
    (Eq.trans ?_ (Category.comp_id _).symm)
  show HomologicalComplex.homEntry (f 0) ⟨r, t⟩ ⟨r, u⟩ = (f 0).f r t u
  exact congrFun (congrFun (HomologicalComplex.degreeMatrix_self (f 0) r) t) u

end OneFactor

section Substitution

variable {d : ℕ} {d' : Fin d → ℕ} {C : ∀ i, Fin (d' i) → Type u}
  [∀ i j, Category.{v} (C i j)] [∀ i j, Preadditive (C i j)] {C' : Fin d → Type u'}
  [∀ i, Category.{v'} (C' i)] [∀ i, Preadditive (C' i)] {E : Type u''} [Category.{v''} E]
  [Preadditive E]
  {H : (∀ p, C (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ⥤ E} [H.IsMultiadditive]
  {F : (∀ i, C' i) ⥤ E} [F.IsMultiadditive]
  {G : ∀ i, (∀ j, C i j) ⥤ C' i} [∀ i, (G i).IsMultiadditive]
  {K L : ∀ i j, CochainComplex (Mat_ (C i j)) ℤ} [∀ i j, Finite (Σ s, ((K i j).X s).ι)]
  [∀ i j, Finite (Σ s, ((L i j).X s).ι)]

/-- An entry of a tensor product of chain maps between summands of any degrees. -/
theorem homEntry_tensorMap (i : Fin d) (f : ∀ j, K i j ⟶ L i j)
    (a : Σ s, ((innerComplexes G K i).X s).ι) (b : Σ s, ((innerComplexes G L i).X s).ι) :
    HomologicalComplex.homEntry ((G i).tensorMap f) a b =
      (G i).mapEntry (K i) (L i) f a.2.1 b.2.1 := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  rw [HomologicalComplex.homEntry]
  by_cases h : s = t
  · subst h
    rw [HomologicalComplex.degreeMatrix_self]
    exact (G i).tensorMap_f_apply f s x y
  · rw [HomologicalComplex.degreeMatrix_of_ne _ h]
    refine (((G i).eq_or_mapEntry_eq_zero f x.1 y.1).resolve_left fun e => h ?_).symm
    exact x.2.symm.trans ((Finset.sum_congr rfl fun j _ => (e j).symm).trans y.2)

/-- Tensoring chain maps along a composite is tensoring in two stages. -/
theorem tensorMap_comp_substitution (α : flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F)
    (f : ∀ i j, K i j ⟶ L i j) :
    H.tensorMap (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≫
        (tensorComplexSubstitution L α).hom =
      (tensorComplexSubstitution K α).hom ≫ F.tensorMap fun i => (G i).tensorMap (f i) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun z x => ?_
  obtain ⟨z', rfl⟩ := (H.flattenEquiv F G L r).surjective x
  refine (Mat_.reindex_comp_apply _ _ _ z _).trans (Eq.trans ?_
    (Mat_.comp_reindex_apply _ _ _ z z').symm)
  let fam : nestSummand z.1 ⟶ nestSummand z'.1 := fun i j =>
    HomologicalComplex.homEntry (f i j) ((z.1 i).2.1 j) ((z'.1 i).2.1 j)
  have hF : F.mapEntry (innerComplexes G K) (innerComplexes G L)
      (fun i => (G i).tensorMap (f i)) z.1 z'.1 = (Functor.pi G ⋙ F).map fam :=
    congrArg F.map (funext fun i => homEntry_tensorMap i (f i) _ _)
  exact (α.inv.naturality fam).symm.trans (congrArg (· ≫ α.inv.app (nestSummand z'.1)) hF.symm)

end Substitution

end CategoryTheory.Functor

end
