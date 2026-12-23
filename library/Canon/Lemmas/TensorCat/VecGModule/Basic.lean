/-
Module categories over graded vector spaces: the summands of the action of the regular and
the adjoint central object, and the reduction of module naturality to the objects `δ_x`.
-/
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.CenterAction
import Canon.Lemmas.TensorCat.VecG.RegularCentral
import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# Module categories over `Vec_G`: first tools

Let `G` be a finite group, `k` a field, and let `VecG k 1` act on a `k`-linear category `M` by
a bilinear action. The functions on `G` and the group algebra with the conjugation action are
objects of the centre of `VecG k 1` (`TensorCat.VecG.regCenter`, `TensorCat.VecG.adCenter`), so
they give module endofunctors `regEnd` and `adEnd` of `M` (`TensorCat.centerObj`).

* `regJ g`, `regQ g`: the underlying functor of `regEnd` is a direct sum of copies of the
  identity functor of `M` indexed by `G`, with these inclusions and projections.
* `adJ y`, `adQ y`: the underlying functor of `adEnd` is the direct sum of the functors
  `δ_y ⊙ₗ -`, with these inclusions and projections.
* `regJ_app_δₗ`, `δₗ_regQ_app`: the module structure of `regEnd` at `δ_x` moves the summand
  at `g * x` to the summand at `g`.
* `δₗ_comm_of_single`, `homOfSingle`: a natural transformation between module endofunctors is
  a morphism of module endofunctors as soon as it commutes with the module structures at the
  objects `δ_x`.
* `isEquivalence_actionLeft_single`: acting by `δ_y` is an equivalence of categories.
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

/-- Acting by an object of `VecG k ω` preserves finite colimits: the category is rigid. -/
instance preservesFiniteColimits_actionLeft_vecG {G : Type} [Group G]
    {ω : mulCocycles₃ G kˣ} {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction (VecG k ω) M]
    (X : VecG k ω) : PreservesFiniteColimits (actionLeft M X) :=
  preservesFiniteColimits_actionLeft M X

/-! ### The summands of the regular object -/

/-- The inclusion of the summand at `g` of the functor `regObj ⊙ₗ -`, a direct sum of copies
of the identity functor indexed by `G`. -/
def regJ (g : G) : 𝟭 M ⟶ actionLeft M (regObj k G) where
  app m := (λₗ m).inv ≫ regIncl g ⊵ₗ m
  naturality m m' f := by
    change f ≫ (λₗ m').inv ≫ regIncl g ⊵ₗ m' = ((λₗ m).inv ≫ regIncl g ⊵ₗ m) ≫ regObj k G ⊴ₗ f
    rw [← actionUnitIso_inv_naturality_assoc, action_exchange, Category.assoc]

/-- The projection to the summand at `g` of the functor `regObj ⊙ₗ -`. -/
def regQ (g : G) : actionLeft M (regObj k G) ⟶ 𝟭 M where
  app m := regProj g ⊵ₗ m ≫ (λₗ m).hom
  naturality m m' f := by
    change regObj k G ⊴ₗ f ≫ regProj g ⊵ₗ m' ≫ (λₗ m').hom = (regProj g ⊵ₗ m ≫ (λₗ m).hom) ≫ f
    rw [action_exchange_assoc, Category.assoc, actionUnitIso_hom_naturality]

variable [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M]

omit [Fintype G] [DecidableEq G] in
/-- A bilinear action commutes with finite sums of morphisms of the acting category. -/
theorem sum_actionHomLeft {ι : Type*} (s : Finset ι)
    {c c' : VecG k (1 : mulCocycles₃ G kˣ)} (f : ι → (c ⟶ c')) (m : M) :
    (∑ i ∈ s, f i) ⊵ₗ m = ∑ i ∈ s, f i ⊵ₗ m := by
  have : (actionRight (VecG k (1 : mulCocycles₃ G kˣ)) m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact (actionRight (VecG k (1 : mulCocycles₃ G kˣ)) m).map_sum f s

/-- The inclusions and projections of the summands of `regObj ⊙ₗ -` are orthonormal. -/
theorem regJ_regQ (g h : G) :
    regJ (k := k) (M := M) g ≫ regQ h = if g = h then 𝟙 (𝟭 M) else 0 := by
  ext m
  have key : (regJ (k := k) (M := M) g ≫ regQ h).app m =
      (λₗ m).inv ≫ (regIncl (k := k) g ≫ regProj h) ⊵ₗ m ≫ (λₗ m).hom := by
    change ((λₗ m).inv ≫ regIncl g ⊵ₗ m) ≫ regProj h ⊵ₗ m ≫ (λₗ m).hom = _
    rw [Category.assoc, comp_actionHomLeft, Category.assoc]
  rw [key, regIncl_regProj]
  split_ifs with hgh
  · simp
  · rw [ActionLinear.zero_actionHomLeft k]
    simp

/-- The summands exhaust `regObj ⊙ₗ -`. -/
theorem sum_regQ_regJ :
    ∑ g : G, regQ (k := k) (M := M) g ≫ regJ g = 𝟙 (actionLeft M (regObj k G)) := by
  ext m
  rw [NatTrans.app_sum]
  have h : ∀ g : G, (regQ (k := k) (M := M) g ≫ regJ g).app m =
      (regProj (k := k) g ≫ regIncl g) ⊵ₗ m := by
    intro g
    change (regProj g ⊵ₗ m ≫ (λₗ m).hom) ≫ (λₗ m).inv ≫ regIncl g ⊵ₗ m = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, comp_actionHomLeft]
  refine (Finset.sum_congr rfl fun g _ => h g).trans ?_
  refine (sum_actionHomLeft Finset.univ _ m).symm.trans ?_
  rw [sum_regProj_regIncl]
  exact id_actionHomLeft _ m

/-! ### The summands of the adjoint object -/

/-- The inclusion of the summand `δ_y ⊙ₗ -` of the functor `adObj ⊙ₗ -`. -/
def adJ (y : G) : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶ actionLeft M (adObj k G) :=
  (curriedAction (VecG k (1 : mulCocycles₃ G kˣ)) M).map (adIncl y)

/-- The projection of the functor `adObj ⊙ₗ -` to its summand `δ_y ⊙ₗ -`. -/
def adQ (y : G) : actionLeft M (adObj k G) ⟶ actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) :=
  (curriedAction (VecG k (1 : mulCocycles₃ G kˣ)) M).map (adProj y)

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- A summand of `adObj ⊙ₗ -` is a retract. -/
theorem adJ_adQ (y : G) : adJ (k := k) (M := M) y ≫ adQ y = 𝟙 _ := by
  rw [adJ, adQ, ← Functor.map_comp, adIncl_adProj, CategoryTheory.Functor.map_id]

/-- The summands exhaust `adObj ⊙ₗ -`. -/
theorem sum_adQ_adJ :
    ∑ y : G, adQ (k := k) (M := M) y ≫ adJ y = 𝟙 (actionLeft M (adObj k G)) := by
  ext m
  rw [NatTrans.app_sum]
  have h : ∀ y : G, (adQ (k := k) (M := M) y ≫ adJ y).app m =
      (adProj (k := k) y ≫ adIncl y) ⊵ₗ m := by
    intro y
    change adProj y ⊵ₗ m ≫ adIncl y ⊵ₗ m = _
    rw [comp_actionHomLeft]
  refine (Finset.sum_congr rfl fun y _ => h y).trans ?_
  refine (sum_actionHomLeft Finset.univ _ m).symm.trans ?_
  rw [sum_adProj_adIncl]
  exact id_actionHomLeft _ m

/-! ### The two module endofunctors -/

variable (k G M) in
/-- The module endofunctor `regObj ⊙ₗ -` of `M`, given by the functions on `G` as an object
of the centre of `VecG k 1`. -/
noncomputable abbrev regEnd : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M :=
  centerObj k M (regCenter k G)

variable (k G M) in
/-- The module endofunctor `adObj ⊙ₗ -` of `M`, given by the group algebra with the
conjugation action as an object of the centre of `VecG k 1`. -/
noncomputable abbrev adEnd : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M :=
  centerObj k M (adCenter k G)

/-- The module structure of `regEnd` at `δ_x`, on the summand at `g`: it is the summand at
`g * x` of the source. -/
theorem regJ_app_δₗ (g x : G) (m : M) :
    (regJ g).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
        δₗ (regEnd k G M).toFunctor (single k 1 x) m =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regJ (g * x)).app m := by
  rw [δₗ_centerObj, centerAction_inv]
  change ((λₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m)).inv ≫
      regIncl g ⊵ₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m)) ≫
      (αₗ (regObj k G) (single k (1 : mulCocycles₃ G kˣ) x) m).inv ≫
      (regSwap (single k (1 : mulCocycles₃ G kˣ) x)).hom ⊵ₗ m ≫
      (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (regObj k G) m).hom =
    single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ ((λₗ m).inv ≫ regIncl (g * x) ⊵ₗ m)
  rw [actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, regIncl_regSwap_single]
  simp [leftUnitor_actionHom, rightUnitor_inv_actionHomLeft, whiskerLeft_actionHomLeft]

/-- The module structure of `regEnd` at `δ_x`, followed by the projection at `h`: it is the
projection at `h * x⁻¹` of the source. -/
theorem δₗ_regQ_app (h x : G) (m : M) :
    δₗ (regEnd k G M).toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regQ h).app m =
      (regQ (h * x⁻¹)).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) := by
  rw [δₗ_centerObj, centerAction_inv]
  change ((αₗ (regObj k G) (single k (1 : mulCocycles₃ G kˣ) x) m).inv ≫
      (regSwap (single k (1 : mulCocycles₃ G kˣ) x)).hom ⊵ₗ m ≫
      (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (regObj k G) m).hom) ≫
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regProj h ⊵ₗ m ≫ (λₗ m).hom) =
    regProj (h * x⁻¹) ⊵ₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
      (λₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m)).hom
  have e : (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (regObj k G) m).hom ≫
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regProj h ⊵ₗ m) =
      (single k (1 : mulCocycles₃ G kˣ) x ◁ regProj h) ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (𝟙_ _) m).hom := by
    rw [whiskerLeft_actionHomLeft]
    simp
  rw [actionHomRight_comp]
  simp only [Category.assoc]
  rw [reassoc_of% e, ← comp_actionHomLeft_assoc, regSwap_single_regProj, actionHomLeft_action]
  simp [leftUnitor_actionHom, rightUnitor_inv_actionHomLeft]

/-! ### Module naturality is tested on the objects `δ_x` -/

omit [Fintype G] [DecidableEq G] in
/-- A natural transformation between module endofunctors of a module category over
`VecG k 1` commutes with the module structures as soon as it commutes with them at the
objects `δ_x`: every object is a direct sum of these, and the action is additive. -/
theorem δₗ_comm_of_single {F F' : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν : F.toFunctor ⟶ F'.toFunctor)
    (h : ∀ (x : G) (m : M), δₗ F.toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ ν.app m =
      ν.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫ δₗ F'.toFunctor (single k 1 x) m)
    (c : VecG k (1 : mulCocycles₃ G kˣ)) (m : M) :
    δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ F'.toFunctor c m := by
  -- the object `c` is the direct sum of the lines spanned by its basis vectors
  have hsum : ∑ i, (proj c i ≫ incl c i) ⊵ₗ m = 𝟙 (c ⊙ₗ m) := by
    rw [← sum_actionHomLeft, proj_incl_total]
    exact id_actionHomLeft c m
  -- so two morphisms out of `F (c ⊙ₗ m)` agree when they agree on the summands
  have hext : ∀ {Z : M} (a b : F.toFunctor.obj (c ⊙ₗ m) ⟶ Z),
      (∀ i, F.toFunctor.map (incl c i ⊵ₗ m) ≫ a = F.toFunctor.map (incl c i ⊵ₗ m) ≫ b) →
      a = b := by
    intro Z a b hab
    have key : ∀ a' : F.toFunctor.obj (c ⊙ₗ m) ⟶ Z, a' =
        ∑ i, F.toFunctor.map (proj c i ⊵ₗ m) ≫ F.toFunctor.map (incl c i ⊵ₗ m) ≫ a' := by
      intro a'
      have h1 : F.toFunctor.map (∑ i, (proj c i ≫ incl c i) ⊵ₗ m) ≫ a' = a' := by
        rw [hsum, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [Functor.map_sum, Preadditive.sum_comp] at h1
      refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [comp_actionHomLeft, Functor.map_comp, Category.assoc]
    rw [key a, key b]
    exact Finset.sum_congr rfl fun i _ => by rw [hab i]
  refine hext _ _ fun i => ?_
  rw [δₗ_naturality_left_assoc, ← action_exchange, reassoc_of% (h (c.deg i) m),
    ν.naturality_assoc, δₗ_naturality_left]

/-- The morphism of module endofunctors given by a natural transformation that commutes with
the module structures at the objects `δ_x`. -/
def homOfSingle {F F' : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν : F.toFunctor ⟶ F'.toFunctor)
    (h : ∀ (x : G) (m : M), δₗ F.toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ ν.app m =
      ν.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫ δₗ F'.toFunctor (single k 1 x) m) :
    F ⟶ F' :=
  ⟨ν, δₗ_comm_of_single ν h⟩

omit [Fintype G] [DecidableEq G] in
/-- The underlying natural transformation of `homOfSingle ν h` is `ν`. -/
@[simp]
theorem natTrans_homOfSingle {F F' : ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M}
    (ν : F.toFunctor ⟶ F'.toFunctor)
    (h : ∀ (x : G) (m : M), δₗ F.toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ ν.app m =
      ν.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫ δₗ F'.toFunctor (single k 1 x) m) :
    ModuleEnd.natTrans (homOfSingle ν h) = ν := rfl

/-! ### Acting by `δ_y` is an equivalence -/

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M] in
/-- Acting by `δ_y` is an equivalence of categories: acting by `δ_{y⁻¹}` is an inverse. -/
instance isEquivalence_actionLeft_single (y : G) :
    (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).IsEquivalence := by
  -- the coevaluation and the evaluation of the one-dimensional object `δ_y` are isomorphisms
  have hη : IsIso (η_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ) := by
    have e : η_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ =
        (monoIso (X := 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
          (Y := single k (1 : mulCocycles₃ G kˣ) y ⊗ (single k 1 y)ᘁ)
          (Equiv.prodPUnit PUnit).symm (fun _ => mul_inv_cancel y) (fun _ => 1)).hom := by
      apply hom_ext
      intro u p
      change (if p.1 = p.2 then (1 : k) else 0) =
        if (Equiv.prodPUnit PUnit).symm u = p then ((1 : kˣ) : k) else 0
      rw [if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _), Units.val_one]
    rw [e]
    infer_instance
  have hε : IsIso (ε_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ) := by
    have e : ε_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ =
        (monoIso (X := (single k (1 : mulCocycles₃ G kˣ) y)ᘁ ⊗ single k 1 y)
          (Y := 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
          (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel y).symm)
          (fun _ => evScalar (1 : mulCocycles₃ G kˣ) y)).hom := by
      apply hom_ext
      intro p u
      change (if p.1 = p.2 then (evScalar (1 : mulCocycles₃ G kˣ) y : k) else 0) =
        if Equiv.prodPUnit PUnit p = u then (evScalar (1 : mulCocycles₃ G kˣ) y : k) else 0
      rw [if_pos (Subsingleton.elim (α := PUnit) _ _), if_pos (Subsingleton.elim _ _)]
    rw [e]
    infer_instance
  -- hence the unit and the counit of the adjunction of the two actions are isomorphisms
  let adj := actionLeftAdjunction M (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ
  have hu : ∀ m : M, IsIso (adj.unit.app m) := fun m => by
    change IsIso ((λₗ m).inv ≫
      η_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ m).hom)
    infer_instance
  have hc : ∀ m : M, IsIso (adj.counit.app m) := fun m => by
    change IsIso ((αₗ (single k (1 : mulCocycles₃ G kˣ) y)ᘁ (single k 1 y) m).inv ≫
      ε_ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y)ᘁ ⊵ₗ m ≫ (λₗ m).hom)
    infer_instance
  exact adj.toEquivalence.isEquivalence_inverse

end VecGModule

end TensorCat
