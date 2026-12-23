/-
Module categories over graded vector spaces: natural transformations between module
endofunctors extend to morphisms of module endofunctors out of the product with the regular
module endofunctor.
-/
import Canon.Lemmas.TensorCat.VecGModule.AdjointTwist

/-!
# Frobenius reciprocity for the regular module endofunctor

Let `VecG k 1` act on `M`. The module endofunctor `regEnd` is the direct sum of copies of the
identity functor indexed by `G`, its module structure permuting the summands. For module
endofunctors `F'` and `F`, every natural transformation `ν` between the underlying functors
is the restriction to the summand at `1` of a morphism of module endofunctors
`regEnd ⊗ F' ⟶ F` (`exists_hom_regEnd_tensor`): on the summand at `g` it is the conjugate of
`ν` by the action of `δ_g`, which exists because acting by `δ_g` is an equivalence.

Consequently a monoidal natural endomorphism `θ` of the identity functor of the dual category
that is the identity on `regEnd` is natural with respect to all natural transformations
between the underlying functors (`twist_natural_of_regEnd`); if it is also the identity on
`adEnd`, it fixes every natural transformation from a functor `δ_y ⊙ₗ -` to a module
endofunctor (`comp_twist_of_adEnd`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe u v₂ u₂

namespace TensorCat

namespace VecGModule

open groupCohomology VecG
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (VecG k (1 : mulCocycles₃ G kˣ)) M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M]

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- Acting by `δ_g` is faithful. -/
private theorem actionHomRight_single_injective (g : G) {m m' : M} {p q : m ⟶ m'}
    (h : single k (1 : mulCocycles₃ G kˣ) g ⊴ₗ p = single k (1 : mulCocycles₃ G kˣ) g ⊴ₗ q) :
    p = q :=
  (actionLeft M (single k (1 : mulCocycles₃ G kˣ) g)).map_injective h

omit [Fintype G] [DecidableEq G] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The conjugate of a natural transformation `ν` between module endofunctors by the action
of `δ_g`: a natural transformation `ξ` such that `δ_g ⊴ₗ ξ` is `ν` on the objects `δ_g ⊙ₗ m`,
transported by the module structures. It exists because acting by `δ_g` is full and
faithful. -/
private theorem exists_conj {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν : F'.toFunctor ⟶ F.toFunctor) (g : G) :
    ∃ ξ : F'.toFunctor ⟶ F.toFunctor, ∀ m : M,
      single k (1 : mulCocycles₃ G kˣ) g ⊴ₗ ξ.app m =
        μₗ F'.toFunctor (single k 1 g) m ≫ ν.app (single k 1 g ⊙ₗ m) ≫
          δₗ F.toFunctor (single k 1 g) m := by
  have key : ∀ m : M, ∃ a : F'.toFunctor.obj m ⟶ F.toFunctor.obj m,
      single k (1 : mulCocycles₃ G kˣ) g ⊴ₗ a =
        μₗ F'.toFunctor (single k 1 g) m ≫ ν.app (single k 1 g ⊙ₗ m) ≫
          δₗ F.toFunctor (single k 1 g) m := fun m =>
    ⟨_, (actionLeft M (single k (1 : mulCocycles₃ G kˣ) g)).map_preimage _⟩
  choose a ha using key
  refine ⟨⟨a, fun m m' f => actionHomRight_single_injective (k := k) g ?_⟩, ha⟩
  rw [actionHomRight_comp, actionHomRight_comp, ha, ha, μₗ_naturality_right_assoc,
    NatTrans.naturality_assoc, δₗ_naturality_right]
  simp only [Category.assoc]

omit [Fintype G] [DecidableEq G] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The conjugate of `ν` by the action of the unit object `δ_1` is `ν`. -/
private theorem conj_one {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν ξ : F'.toFunctor ⟶ F.toFunctor)
    (hξ : ∀ m : M, single k (1 : mulCocycles₃ G kˣ) 1 ⊴ₗ ξ.app m =
      μₗ F'.toFunctor (single k 1 1) m ≫ ν.app (single k 1 1 ⊙ₗ m) ≫
        δₗ F.toFunctor (single k 1 1) m) : ξ = ν := by
  ext m
  refine actionHomRight_single_injective (k := k) (1 : G) ?_
  rw [hξ]
  change μₗ F'.toFunctor (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ))) m ≫
      ν.app (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) ⊙ₗ m) ≫
        δₗ F.toFunctor (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ))) m =
    𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) ⊴ₗ ν.app m
  rw [unit_actionHomRight, μₗ_unitality, δₗ_unitality_inv, Category.assoc,
    ← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, F'.toFunctor.map_id,
    Category.id_comp]

omit [Fintype G] [DecidableEq G] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The conjugates of `ν` by the actions of `δ_h` and of `δ_{h * x}` are intertwined by the
module structures at `δ_x`. -/
private theorem conj_app_comp_δₗ {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν ξ ξ' : F'.toFunctor ⟶ F.toFunctor) (h x : G)
    (hξ : ∀ m : M, single k (1 : mulCocycles₃ G kˣ) h ⊴ₗ ξ.app m =
      μₗ F'.toFunctor (single k 1 h) m ≫ ν.app (single k 1 h ⊙ₗ m) ≫
        δₗ F.toFunctor (single k 1 h) m)
    (hξ' : ∀ m : M, single k (1 : mulCocycles₃ G kˣ) (h * x) ⊴ₗ ξ'.app m =
      μₗ F'.toFunctor (single k 1 (h * x)) m ≫ ν.app (single k 1 (h * x) ⊙ₗ m) ≫
        δₗ F.toFunctor (single k 1 (h * x)) m) (m : M) :
    ξ.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫ δₗ F.toFunctor (single k 1 x) m =
      δₗ F'.toFunctor (single k 1 x) m ≫ single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ ξ'.app m := by
  refine actionHomRight_single_injective (k := k) h ?_
  have e1 : δₗ F.toFunctor (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x ⊙ₗ m) ≫
      single k (1 : mulCocycles₃ G kˣ) h ⊴ₗ δₗ F.toFunctor (single k 1 x) m =
      F.toFunctor.map ((αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x) m).inv ≫
        (singleMul k h x).hom ⊵ₗ m) ≫ δₗ F.toFunctor (single k 1 (h * x)) m ≫
          (singleMul k h x).inv ⊵ₗ F.toFunctor.obj m ≫
            (αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x) (F.toFunctor.obj m)).hom := by
    rw [Functor.map_comp, Category.assoc, δₗ_naturality_left_assoc, hom_inv_actionHomLeft_assoc,
      δₗ_associativity, ← Functor.map_comp_assoc, Iso.inv_hom_id, F.toFunctor.map_id,
      Category.id_comp]
  have e2 : single k (1 : mulCocycles₃ G kˣ) h ⊴ₗ single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ
        ξ'.app m =
      (αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x) (F'.toFunctor.obj m)).inv ≫
        (singleMul k h x).hom ⊵ₗ F'.toFunctor.obj m ≫
          single k (1 : mulCocycles₃ G kˣ) (h * x) ⊴ₗ ξ'.app m ≫
            (singleMul k h x).inv ⊵ₗ F.toFunctor.obj m ≫
              (αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x)
                (F.toFunctor.obj m)).hom := by
    rw [← action_exchange_assoc, hom_inv_actionHomLeft_assoc, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have e3 : μₗ F'.toFunctor (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x ⊙ₗ m) ≫
      F'.toFunctor.map ((αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x) m).inv ≫
        (singleMul k h x).hom ⊵ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) h ⊴ₗ δₗ F'.toFunctor (single k 1 x) m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) h) (single k 1 x) (F'.toFunctor.obj m)).inv ≫
          (singleMul k h x).hom ⊵ₗ F'.toFunctor.obj m ≫
            μₗ F'.toFunctor (single k 1 (h * x)) m := by
    rw [μₗ_naturality_left, ← μₗ_associativity_inv_assoc, ← actionHomRight_comp_assoc,
      δₗ_comp_μₗ, actionHomRight_id, Category.id_comp, Functor.map_comp]
  rw [actionHomRight_comp, actionHomRight_comp, hξ, e2, hξ']
  simp only [Category.assoc]
  rw [e1, ← NatTrans.naturality_assoc, reassoc_of% e3]

omit [Fintype G] [DecidableEq G] in
/-- Acting by an object on a finite sum of morphisms gives the sum of the actions. -/
private theorem actionHomRight_sum (c : VecG k (1 : mulCocycles₃ G kˣ)) {m m' : M}
    {ι : Type*} (s : Finset ι) (a : ι → (m ⟶ m')) :
    c ⊴ₗ (∑ i ∈ s, a i) = ∑ i ∈ s, c ⊴ₗ a i := by
  have : (actionLeft M c).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
  exact (actionLeft M c).map_sum a s

omit [DecidableEq G] in
/-- Frobenius reciprocity for a module endofunctor `K` with a family of natural projections
`q g` to the identity functor that the module structure of `K` at `δ_x` permutes as those of
`regEnd`: for a natural transformation `ν` between module endofunctors `F'` and `F`, the sum
of the conjugates of `ν` by the actions of the `δ_g`, each preceded by `q g`, is a morphism of
module endofunctors `K ⊗ F' ⟶ F`. -/
private theorem exists_hom_tensor_of_proj (K : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)
    (q : ∀ (_ : G) (m : M), K.toFunctor.obj m ⟶ m)
    (hq_nat : ∀ (g : G) {m m' : M} (f : m ⟶ m'), K.toFunctor.map f ≫ q g m' = q g m ≫ f)
    (hq : ∀ (h x : G) (m : M), δₗ K.toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ q h m =
      q (h * x⁻¹) (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m))
    {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M} (ν : F'.toFunctor ⟶ F.toFunctor) :
    ∃ (f : K ⊗ F' ⟶ F) (ξ : G → (F'.toFunctor ⟶ F.toFunctor)), ξ 1 = ν ∧ ∀ m : M,
      (ModuleEnd.natTrans f).app m = ∑ g : G, q g (F'.toFunctor.obj m) ≫ (ξ g).app m := by
  choose ξ hξ using fun g : G => exists_conj ν g
  have hnat : ∀ {m m' : M} (f : m ⟶ m'),
      K.toFunctor.map (F'.toFunctor.map f) ≫
          ∑ g : G, q g (F'.toFunctor.obj m') ≫ (ξ g).app m' =
        (∑ g : G, q g (F'.toFunctor.obj m) ≫ (ξ g).app m) ≫ F.toFunctor.map f := by
    intro m m' f
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [reassoc_of% (hq_nat g (F'.toFunctor.map f)), Category.assoc, (ξ g).naturality f]
  have hmod : ∀ (x : G) (m : M),
      (K.toFunctor.map (δₗ F'.toFunctor (single k 1 x) m) ≫
          δₗ K.toFunctor (single k 1 x) (F'.toFunctor.obj m)) ≫
          single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ
            ∑ g : G, q g (F'.toFunctor.obj m) ≫ (ξ g).app m =
        (∑ g : G, q g (F'.toFunctor.obj (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m)) ≫
            (ξ g).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m)) ≫
          δₗ F.toFunctor (single k 1 x) m := by
    intro x m
    rw [actionHomRight_sum (k := k), Preadditive.comp_sum, Preadditive.sum_comp]
    refine (Fintype.sum_equiv (Equiv.mulRight x) _ _ fun h => ?_).symm
    rw [Equiv.coe_mulRight, actionHomRight_comp, Category.assoc, Category.assoc,
      reassoc_of% (hq (h * x) x (F'.toFunctor.obj m)), mul_inv_cancel_right,
      reassoc_of% (hq_nat h (δₗ F'.toFunctor (single k 1 x) m)),
      ← conj_app_comp_δₗ ν (ξ h) (ξ (h * x)) h x (hξ h) (hξ (h * x)) m]
  exact ⟨homOfSingle ⟨fun m => ∑ g : G, q g (F'.toFunctor.obj m) ≫ (ξ g).app m,
    fun m m' f => hnat f⟩ hmod, ξ, conj_one ν (ξ 1) (hξ 1), fun m => rfl⟩

/-- **Frobenius reciprocity.** A natural transformation `ν` between the underlying functors of
two module endofunctors `F'` and `F` is the restriction to the summand at `1` of a morphism of
module endofunctors `regEnd ⊗ F' ⟶ F`. -/
theorem exists_hom_regEnd_tensor {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν : F'.toFunctor ⟶ F.toFunctor) :
    ∃ f : regEnd k G M ⊗ F' ⟶ F, ∀ m : M,
      (regJ 1).app (F'.toFunctor.obj m) ≫ (ModuleEnd.natTrans f).app m = ν.app m := by
  obtain ⟨f, ξ, h1, hf⟩ := exists_hom_tensor_of_proj (regEnd k G M)
    (fun g m => (regQ g).app m) (fun g _ _ f => (regQ (k := k) g).naturality f)
    (fun h x m => δₗ_regQ_app h x m) ν
  have hJQ : ∀ (g : G) (X : M), (regJ (k := k) 1).app X ≫ (regQ g).app X =
      if (1 : G) = g then 𝟙 X else 0 := by
    intro g X
    have h := congrArg (fun t => t.app X) (regJ_regQ (k := k) (M := M) 1 g)
    by_cases hg : (1 : G) = g
    · rw [if_pos hg] at h ⊢
      exact h
    · rw [if_neg hg] at h ⊢
      exact h
  refine ⟨f, fun m => ?_⟩
  calc (regJ 1).app (F'.toFunctor.obj m) ≫ (ModuleEnd.natTrans f).app m
      = (regJ 1).app (F'.toFunctor.obj m) ≫
          ∑ g : G, (regQ g).app (F'.toFunctor.obj m) ≫ (ξ g).app m :=
        congrArg (fun t => (regJ 1).app (F'.toFunctor.obj m) ≫ t) (hf m)
    _ = ∑ g : G, ((regJ 1).app (F'.toFunctor.obj m) ≫ (regQ g).app (F'.toFunctor.obj m)) ≫
          (ξ g).app m := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun g _ => (Category.assoc _ _ _).symm
    _ = (ξ 1).app m := by
        rw [Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _) (fun g _ hg => by
          rw [hJQ, if_neg (Ne.symm hg), zero_comp]), hJQ, if_pos rfl]
        exact Category.id_comp _
    _ = ν.app m := by rw [h1]

/-- A monoidal natural endomorphism of the identity functor of the dual category that is the
identity on `regEnd` is natural with respect to all natural transformations between the
underlying functors of module endofunctors. -/
theorem twist_natural_of_regEnd
    (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
      𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]
    (hR : θ.app (regEnd k G M) = 𝟙 _)
    {F' F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M} (ν : F'.toFunctor ⟶ F.toFunctor) :
    ModuleEnd.natTrans (θ.app F') ≫ ν = ν ≫ ModuleEnd.natTrans (θ.app F) := by
  obtain ⟨f, hf⟩ := exists_hom_regEnd_tensor ν
  ext m
  -- the component of `f` at `m`, with its source written as a value of `regObj ⊙ₗ -`
  obtain ⟨φ, hφ⟩ : ∃ φ : (actionLeft M (regObj k G)).obj (F'.toFunctor.obj m) ⟶
      F.toFunctor.obj m, φ = (ModuleEnd.natTrans f).app m := ⟨_, rfl⟩
  have hf' : (regJ 1).app (F'.toFunctor.obj m) ≫ φ = ν.app m := by
    rw [hφ]
    exact hf m
  have h : (actionLeft M (regObj k G)).map ((ModuleEnd.natTrans (θ.app F')).app m) ≫ φ =
      φ ≫ (ModuleEnd.natTrans (θ.app F)).app m := by
    have h := congrArg (fun t => (ModuleEnd.natTrans t).app m) (twist_comm θ f)
    simp only [twist_tensor, hR, ModuleEnd.natTrans_comp, NatTrans.comp_app,
      ModuleEnd.natTrans_tensorHom, ModuleEnd.natTrans_id, NatTrans.id_app, Category.id_comp] at h
    rw [hφ]
    exact h
  have hnat := (regJ (k := k) (1 : G)).naturality ((ModuleEnd.natTrans (θ.app F')).app m)
  simp only [Functor.id_obj, Functor.id_map] at hnat
  rw [NatTrans.comp_app, NatTrans.comp_app, ← hf', ← Category.assoc, hnat, Category.assoc, h,
    Category.assoc]

/-- A monoidal natural endomorphism of the identity functor of the dual category that is the
identity on `regEnd` and on `adEnd` fixes every natural transformation from a functor
`δ_y ⊙ₗ -` to the underlying functor of a module endofunctor. -/
theorem comp_twist_of_adEnd
    (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
      𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]
    (hR : θ.app (regEnd k G M) = 𝟙 _) (hQ : θ.app (adEnd k G M) = 𝟙 _)
    {F : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M} (y : G)
    (ν : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶ F.toFunctor) :
    ν ≫ ModuleEnd.natTrans (θ.app F) = ν := by
  -- the projection and the inclusion of the summand at `y`, as transformations of `adEnd`
  obtain ⟨q, hq⟩ : ∃ q : (adEnd k G M).toFunctor ⟶
      actionLeft M (single k (1 : mulCocycles₃ G kˣ) y), q = adQ y := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶
      (adEnd k G M).toFunctor, j = adJ y := ⟨_, rfl⟩
  have hjq : j ≫ q = 𝟙 _ := by
    rw [hj, hq]
    exact adJ_adQ y
  have h := twist_natural_of_regEnd θ hR (q ≫ ν)
  rw [hQ, ModuleEnd.natTrans_id, Category.id_comp] at h
  calc ν ≫ ModuleEnd.natTrans (θ.app F)
      = (j ≫ q) ≫ ν ≫ ModuleEnd.natTrans (θ.app F) := by rw [hjq, Category.id_comp]
    _ = j ≫ (q ≫ ν) ≫ ModuleEnd.natTrans (θ.app F) := by simp only [Category.assoc]
    _ = j ≫ q ≫ ν := by rw [← h]
    _ = ν := by rw [← Category.assoc, hjq, Category.id_comp]

end VecGModule

end TensorCat
