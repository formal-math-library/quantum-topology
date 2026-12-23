import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FullyFaithful
import Canon.Other.Proofs.LinkHomology.BarNatan.Discs
import Canon.Other.Proofs.LinkHomology.BarNatan.TautologicalFunctor

/-!
# The tautological functor of the empty smoothing is the TQFT

Sending a labelling to the discs that it names is a linear equivalence from the state space onto
the morphisms out of the empty smoothing, natural in the target.
-/

namespace Canon.BarNatan

open Cobordism LinkHomology CategoryTheory Sum

universe u

variable {k : Type u} [CommRing k]

/-- The discs of a labelling have the degree of the labels. -/
theorem degree_labelledDiscs {T : Smoothing 0} (l : T.Circle → KhovanovLabel) :
    (Cobordism.labelledDiscs T l).degree = ∑ c, (l c).degree := by
  simp only [Cobordism.labelledDiscs, Cobordism.discs, Cobordism.degree, Multiset.map_map,
    Function.comp_def]
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  push_cast
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases l c <;> simp [KhovanovLabel.degree]

lemma dottedHomMap_discMap (T : DottedCob k 0) (v : (T.smoothing.Circle → KhovanovLabel) → k) :
    dottedHomMap k Smoothing.empty T.smoothing (discMap k T v) (Pi.single Fin.elim0 1) = v := by
  funext y
  have h : discMap k T v = discCombination k Smoothing.empty T.smoothing fun p => v p.2 := by
    rw [discMap, Fintype.linearCombination_apply, discCombination,
      Fintype.linearCombination_apply, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun l _ => congrArg (v l • ·) (congrArg (localClass _) ?_)
    rw [labelledDiscs]
    congr 1
    funext c
    rcases c with c | c
    · exact c.elim0
    · rfl
  rw [h]
  exact dottedHomMap_discCombination _ _ _

lemma linearMap_ext_empty {M : Type*} [AddCommGroup M] [Module k M]
    {f g : ((Smoothing.empty.Circle → KhovanovLabel) → k) →ₗ[k] M}
    (h : f (Pi.single Fin.elim0 1) = g (Pi.single Fin.elim0 1)) : f = g :=
  (Pi.basisFun k _).ext fun x => by rw [Pi.basisFun_apply, Subsingleton.elim x Fin.elim0, h]

lemma discMap_eq_iff (T : DottedCob k 0) (v : (T.smoothing.Circle → KhovanovLabel) → k)
    (x : LocalCob.mk Smoothing.empty ⟶ T) :
    discMap k T v = x ↔
      dottedHomMap k Smoothing.empty T.smoothing x (Pi.single Fin.elim0 1) = v := by
  refine ⟨fun h => h ▸ dottedHomMap_discMap T v, fun h => dottedHomMap_injective ?_⟩
  exact linearMap_ext_empty ((dottedHomMap_discMap T v).trans h.symm)

/-- Composition with a morphism is the TQFT on labellings. -/
theorem discMap_naturality {S T : DottedCob k 0} (φ : S ⟶ T)
    (v : (S.smoothing.Circle → KhovanovLabel) → k) :
    discMap k S v ≫ φ = discMap k T (dottedHomMap k S.smoothing T.smoothing φ v) := by
  refine ((discMap_eq_iff T _ _).2 ?_).symm
  show dottedHomMap k _ _ (localComp (discMap k S v) φ) _ = _
  rw [dottedHomMap_comp, LinearMap.comp_apply, dottedHomMap_discMap]

variable (k) in
/-- The discs as a linear equivalence. -/
noncomputable def discEquiv (T : DottedCob k 0) :
    ((T.smoothing.Circle → KhovanovLabel) → k) ≃ₗ[k] (LocalCob.mk Smoothing.empty ⟶ T) :=
  LinearEquiv.ofBijective (discMap k T)
    ⟨fun v w h => by rw [← dottedHomMap_discMap T v, h, dottedHomMap_discMap],
      fun x => ⟨_, (discMap_eq_iff T _ x).2 rfl⟩⟩

@[simp] lemma discEquiv_apply (T : DottedCob k 0) (v : (T.smoothing.Circle → KhovanovLabel) → k) :
    discEquiv k T v = discMap k T v := rfl

variable (k) in
/-- The TQFT is naturally isomorphic to the tautological functor of the empty smoothing. -/
noncomputable def khovanovTQFTIso : khovanovTQFT k ≅
    LocalCob.tautologicalFunctor (LocalCob.mk (R := dottedRelations k) Smoothing.empty) :=
  NatIso.ofComponents (fun T => (discEquiv k T).toModuleIso) fun φ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => (discMap_naturality φ v).symm)

end Canon.BarNatan
