/-
The automorphisms of equivalences of invertible bimodule categories are scalars.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.KongZheng.Identity.Evaluation
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Automorphisms of equivalences of invertible bimodule categories

Let the endomorphisms of the unit object of `C` be the scalars, as they are when it is simple and
`k` is algebraically closed.  A bimodule
transformation of the identity of `C` is then a scalar.  If `M ⊠ N` and `N ⊠ M` are `C`, then
`m ↦ m ⊠ -` is faithful, so a transformation of the identity of `M` is the scalar that it induces
on `M ⊠ N`.

* `TensorCat.FinBimodCat.IsInvertible.exists_eq_smul_id`: bimodule endotransformations of the
  identity of an invertible bimodule category are scalars.
* `TensorCat.FinBimodCat.IsInvertible.exists_eq_smul_of_isEquivalence`: so are those of an
  equivalence out of it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace FinBimodCat

/-- Over an algebraically closed field a simple unit has only scalar endomorphisms. -/
instance [IsAlgClosed k] [Simple (𝟙_ C.carrier)] :
    Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier)))) :=
  ⟨(IsLocallyFinite.bijective_algebraMap_end k (𝟙_ C.carrier)).2⟩

/-- If `M ⊠ N` and `N ⊠ M` are `C`, a morphism of `M` killed by `- ⊠ n` for all `n` is zero. -/
theorem eq_zero_of_composite {M N : FinBimodCat k C C} (c : Composite M N (regular C))
    (c' : Composite N M (regular C)) {m m' : M.carrier} (f : m ⟶ m')
    (h : ∀ n, (c.functor.functor.map f).app n = 0) : f = 0 := by
  obtain ⟨a, -, ⟨-, -, -, -, e, he, -, -, -, -⟩, -, -⟩ :=
    Composite.exists_isAssociator c (Composite.leftUnit M) c' (Composite.rightUnit M)
  obtain ⟨ha, -, -⟩ := a.isRightExactLinear
  obtain ⟨n, x, π₀, hπ₀⟩ := c'.isRelativeDeligneProduct.exists_epi C.rigid
    N.rightAction_bilinear M.leftAction_bilinear (𝟙_ C.carrier)
  let q : C.carrier := (c'.functor.functor.obj n).obj x
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have hπ : Epi π := hπ₀
  have hq : f ⊵ᵣ q = 0 := by
    have h' := he f (𝟙 n) (𝟙 x)
    simp only [h n, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h'
    have hz : ((Composite.leftUnit M).functor.functor.map
        (0 : (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m').obj n)).app x = 0 := by
      obtain ⟨hx, -, -⟩ := (Composite.leftUnit M).functor.isRightExactBilinear.2 x
      exact ((Composite.leftUnit M).functor.functor.flip.obj x).map_zero _ _
    rw [hz, a.toFunctor.map_zero, zero_comp] at h'
    exact ((cancel_epi (e m n x).hom).1 (h'.symm.trans comp_zero.symm))
  obtain ⟨-, -, hm⟩ := M.rightAction_bilinear.2 m
  have : Epi (m ⊴ᵣ π) :=
    (inferInstance :
      Epi (((MonoidalRightAction.curriedAction C.carrier M.carrier).flip.obj m).map π))
  have hu : f ⊵ᵣ 𝟙_ C.carrier = 0 := by
    refine (cancel_epi (m ⊴ᵣ π)).1 ?_
    rw [MonoidalRightAction.action_exchange, hq, zero_comp, comp_zero]
  rw [← cancel_epi (ρᵣ[C.carrier] m).hom, MonoidalRightAction.actionUnitIso_hom_naturality, hu,
    zero_comp, comp_zero]

/-- A bimodule endotransformation of the identity of `C` is a scalar, when the endomorphisms of the
unit are. -/
theorem exists_eq_smul_id_regular
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    (γ : 𝟙 (regular C) ⟶ 𝟙 (regular C)) :
    ∃ a : k, ∀ U : C.carrier, γ.1.app U = a • 𝟙 U := by
  obtain ⟨a, ha⟩ := (Fact.out : Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))
    (γ.1.app (𝟙_ C.carrier))
  refine ⟨a, fun U => ?_⟩
  let I : BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
    BimoduleFunctor.id k C.carrier C.carrier C.carrier
  let γ' : I ⟶ I := γ
  have h : γ'.1.app U ≫ (RegularEnd.rightIso I U).hom =
      (RegularEnd.rightIso I U).hom ≫ (a • 𝟙 (I.toFunctor.obj (𝟙_ C.carrier))) ▷ U := by
    refine (RegularEnd.app_comp_rightIso γ' U).trans ?_
    rw [show γ'.1.app (𝟙_ C.carrier) = a • 𝟙 _ from ha.symm]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul, Category.comp_id]
    at h
  change γ'.1.app U = a • 𝟙 (I.toFunctor.obj U)
  rw [← cancel_mono (RegularEnd.rightIso I U).hom, h, Linear.smul_comp, Category.id_comp]

/-- An invertible bimodule category over a category with simple unit is not zero. -/
theorem IsInvertible.exists_not_isZero [Simple (𝟙_ C.carrier)] {M : FinBimodCat k C C}
    (hM : M.IsInvertible) : ∃ m : M.carrier, ¬ IsZero m := by
  obtain ⟨N, ⟨c⟩, -⟩ := hM
  obtain ⟨m, n, π₀, hπ₀⟩ := c.isRelativeDeligneProduct.exists_epi C.rigid M.rightAction_bilinear
    N.leftAction_bilinear (𝟙_ C.carrier)
  let q : C.carrier := (c.functor.functor.obj m).obj n
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have hπ : Epi π := hπ₀
  refine ⟨m, fun hm => Simple.not_isZero (𝟙_ C.carrier) ?_⟩
  obtain ⟨hn, -, -⟩ := c.functor.isRightExactBilinear.2 n
  exact IsZero.of_epi π ((c.functor.functor.flip.obj n).map_isZero hm)

/-- Bimodule endotransformations of the identity of an invertible bimodule category are
scalars. -/
theorem IsInvertible.exists_eq_smul_id
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    {M : FinBimodCat k C C} (hM : M.IsInvertible) (η : 𝟙 M ⟶ 𝟙 M) :
    ∃ a : k, ∀ m, η.1.app m = a • 𝟙 m := by
  obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := hM
  obtain ⟨γ, hγ⟩ := c.isInducedIso_refl.exists_hom c.isInducedIso_refl η (𝟙 (𝟙 N))
  obtain ⟨a, ha⟩ := exists_eq_smul_id_regular γ
  refine ⟨a, fun m => ?_⟩
  let g : m ⟶ m := η.1.app m
  change g = a • 𝟙 m
  refine sub_eq_zero.1 (eq_zero_of_composite c c' _ fun n => ?_)
  obtain ⟨hn, hnl, -⟩ := c.functor.isRightExactBilinear.2 n
  have h := hγ m n
  change γ.1.app _ ≫ 𝟙 _ = 𝟙 _ ≫ (c.functor.functor.map (η.1.app m)).app n ≫
    (c.functor.functor.obj m).map (𝟙 n) at h
  simp only [CategoryTheory.Functor.map_id] at h
  have h' : γ.1.app ((c.functor.functor.obj m).obj n) = (c.functor.functor.map (η.1.app m)).app n :=
    (Category.comp_id _).symm.trans (h.trans ((Category.id_comp _).trans (Category.comp_id _)))
  replace h' := (ha _).symm.trans h'
  change (c.functor.functor.flip.obj n).map (g - a • 𝟙 m) = 0
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero]
  exact h'.symm

/-- Bimodule endotransformations of an equivalence out of an invertible bimodule category are
scalars. -/
theorem IsInvertible.exists_eq_smul_of_isEquivalence
    [Fact (Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))]
    {M N : FinBimodCat k C C} (hM : M.IsInvertible) {F : M ⟶ N}
    (hF : F.toFunctor.IsEquivalence) (η : F ⟶ F) :
    ∃ a : k, ∀ m, η.1.app m = a • 𝟙 (F.toFunctor.obj m) := by
  obtain ⟨G, ⟨u⟩, ⟨v⟩⟩ := exists_inverse_of_isEquivalence F hF
  have hG : G.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' F.toFunctor (toFunctorIso v).symm (toFunctorIso u)
  obtain ⟨hGa, hGl, -⟩ := G.isRightExactLinear
  obtain ⟨a, ha⟩ := hM.exists_eq_smul_id (u.inv ≫ Bicategory.whiskerRight η G ≫ u.hom)
  refine ⟨a, fun m => G.toFunctor.map_injective ?_⟩
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  let i : m ≅ G.toFunctor.obj (F.toFunctor.obj m) := ((toFunctorIso u).app m).symm
  let g : G.toFunctor.obj (F.toFunctor.obj m) ⟶ G.toFunctor.obj (F.toFunctor.obj m) :=
    G.toFunctor.map (η.1.app m)
  have h : i.hom ≫ g ≫ i.inv = a • 𝟙 m := ha m
  change g = a • 𝟙 (G.toFunctor.obj (F.toFunctor.obj m))
  rw [← cancel_epi i.hom, ← cancel_mono i.inv, Category.assoc, h, Linear.comp_smul,
    Category.comp_id, Linear.smul_comp, Iso.hom_inv_id]

end FinBimodCat

end TensorCat
