/-
Module categories over graded vector spaces: a monoidal natural automorphism of the identity
functor of the dual category is the identity on the module endofunctor of the group algebra,
when the group is perfect.
-/
import Canon.Lemmas.TensorCat.VecGModule.RegularTwist
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Twists of the dual category on the adjoint module endofunctor

Let `VecG k 1` act on `M` and let `θ` be a monoidal natural automorphism of the identity
functor of the dual category `ModuleEnd k (VecG k 1) M` that is the identity on `regEnd`. The
module endofunctor `adEnd` is the direct sum of the functors `δ_y ⊙ₗ -`.

* Naturality of `θ` at the braiding of the functions on `G` with the group algebra makes `θ`
  on `adEnd` diagonal (`adQ_adJ_comm_twist`); its diagonal entries are natural automorphisms
  `adEntry (θ.app adEnd) y` of the functors `δ_y ⊙ₗ -`.
* Naturality at the multiplication of the group algebra and the law of a morphism of module
  functors make the diagonal multiplicative and equivariant (`adEntry_twist_mul`,
  `adEntry_app_single`).
* Acting by `δ_y` is an equivalence, so the diagonal entries come from natural endomorphisms
  of the identity functor of `M`, which form a commutative monoid; the two laws make them a
  homomorphism from `G`, trivial when `G` is perfect. Hence `twist_app_adEnd`: `θ` is the
  identity on `adEnd`.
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

/-- The diagonal entry at `y` of an endomorphism of the module endofunctor `adEnd`: its
restriction to the summand `δ_y ⊙ₗ -` followed by the projection to that summand. -/
noncomputable def adEntry (t : adEnd k G M ⟶ adEnd k G M) (y : G) :
    actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶
      actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) :=
  adJ y ≫ ModuleEnd.natTrans t ≫ adQ y

/-- An endomorphism of a direct sum that commutes with the projectors onto the summands is
the sum of its diagonal entries. -/
private theorem eq_sum_retracts {C : Type*} [Category C] [Preadditive C] {ι : Type*}
    [Fintype ι] {A : ι → C} {B : C} (J : ∀ i, A i ⟶ B) (Q : ∀ i, B ⟶ A i) (T : B ⟶ B)
    (hJQ : ∀ i, J i ≫ Q i = 𝟙 (A i)) (hsum : ∑ i, Q i ≫ J i = 𝟙 B)
    (h : ∀ i, (Q i ≫ J i) ≫ T = T ≫ Q i ≫ J i) :
    T = ∑ i, Q i ≫ (J i ≫ T ≫ Q i) ≫ J i := by
  have hi : ∀ i, Q i ≫ (J i ≫ T ≫ Q i) ≫ J i = (Q i ≫ J i) ≫ T := by
    intro i
    calc Q i ≫ (J i ≫ T ≫ Q i) ≫ J i = (Q i ≫ J i) ≫ T ≫ Q i ≫ J i := by
          simp only [Category.assoc]
      _ = (Q i ≫ J i) ≫ (Q i ≫ J i) ≫ T := by rw [h i]
      _ = Q i ≫ (J i ≫ Q i) ≫ J i ≫ T := by simp only [Category.assoc]
      _ = (Q i ≫ J i) ≫ T := by rw [hJQ, Category.id_comp, Category.assoc]
  calc T = (∑ i, Q i ≫ J i) ≫ T := by rw [hsum, Category.id_comp]
    _ = ∑ i, (Q i ≫ J i) ≫ T := Preadditive.sum_comp _ _ _
    _ = ∑ i, Q i ≫ (J i ≫ T ≫ Q i) ≫ J i := Finset.sum_congr rfl fun i _ => (hi i).symm

/-- An endomorphism of `adEnd` that commutes with the projectors onto the summands is the sum
of its diagonal entries. -/
theorem natTrans_eq_sum_adEntry (t : adEnd k G M ⟶ adEnd k G M)
    (ht : ∀ y : G, (adQ y ≫ adJ y) ≫ ModuleEnd.natTrans t =
      ModuleEnd.natTrans t ≫ adQ y ≫ adJ y) :
    ModuleEnd.natTrans t = ∑ y : G, adQ y ≫ adEntry t y ≫ adJ y :=
  eq_sum_retracts (fun y => adJ y) (fun y => adQ y) (ModuleEnd.natTrans t) adJ_adQ
    sum_adQ_adJ ht

/-- The module structure of `adEnd` at `δ_x`, on the summand `δ_z`: it is the summand
`δ_{x⁻¹zx}` of the target, under the isomorphism `δ_z ⊙ₗ δ_x ⊙ₗ m ≅ δ_x ⊙ₗ δ_{x⁻¹zx} ⊙ₗ m`. -/
theorem adJ_app_δₗ (z x : G) (m : M) :
    (adJ z).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
        δₗ (adEnd k G M).toFunctor (single k 1 x) m =
      ((αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
        (singleConj k z x).hom ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom) ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adJ (x⁻¹ * z * x)).app m := by
  change adIncl z ⊵ₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
      (αₗ (adObj k G) (single k 1 x) m).inv ≫ (adSwap (single k 1 x)).hom ⊵ₗ m ≫
        (αₗ (single k 1 x) (adObj k G) m).hom =
    ((αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
      (singleConj k z x).hom ⊵ₗ m ≫
      (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom) ≫
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adIncl (x⁻¹ * z * x) ⊵ₗ m)
  rw [actionHomLeft_action, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_actionHomLeft_assoc, adIncl_adSwap_single, comp_actionHomLeft_assoc,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, Category.assoc]

/-- The module structure of `adEnd` at `δ_x`, followed by the projection to the summand
`δ_{x⁻¹zx}`: it is the projection to the summand `δ_z` of the source, under the isomorphism
`δ_z ⊙ₗ δ_x ⊙ₗ m ≅ δ_x ⊙ₗ δ_{x⁻¹zx} ⊙ₗ m`. -/
theorem δₗ_adQ_app (z x : G) (m : M) :
    δₗ (adEnd k G M).toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adQ (x⁻¹ * z * x)).app m =
      (adQ z).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
        (singleConj k z x).hom ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom := by
  change ((αₗ (adObj k G) (single k 1 x) m).inv ≫ (adSwap (single k 1 x)).hom ⊵ₗ m ≫
        (αₗ (single k 1 x) (adObj k G) m).hom) ≫
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adProj (x⁻¹ * z * x) ⊵ₗ m) =
    adProj z ⊵ₗ (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
      (αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
      (singleConj k z x).hom ⊵ₗ m ≫
      (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom
  have h : (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (adObj k G) m).hom ≫
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adProj (x⁻¹ * z * x) ⊵ₗ m) =
      (single k (1 : mulCocycles₃ G kˣ) x ◁ adProj (x⁻¹ * z * x)) ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom := by
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [Category.assoc, Category.assoc, h, ← comp_actionHomLeft_assoc, adSwap_single_adProj,
    comp_actionHomLeft_assoc, actionHomLeft_action, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- If `D` intertwines two endomorphisms `T`, `T'` and carries a retract of the source to a
retract of the target along `Φ`, then `Φ` intertwines the two diagonal entries. -/
private theorem entry_comm_of_comm {C : Type*} [Category C] {A A' B B' : C} (J : A ⟶ B)
    (Q : B ⟶ A) (J' : A' ⟶ B') (Q' : B' ⟶ A') (T : B ⟶ B) (T' : B' ⟶ B') (D : B ⟶ B')
    (Φ : A ⟶ A') (hJ : J ≫ D = Φ ≫ J') (hQ : D ≫ Q' = Q ≫ Φ) (hT : D ≫ T' = T ≫ D) :
    Φ ≫ J' ≫ T' ≫ Q' = (J ≫ T ≫ Q) ≫ Φ := by
  rw [← reassoc_of% hJ, reassoc_of% hT, hQ, Category.assoc, Category.assoc]

/-- The law of a morphism of module functors at `δ_x`, for the diagonal entries of an
endomorphism of `adEnd`: the entry at `z` on `δ_x ⊙ₗ m` corresponds to `δ_x` acting on the
entry at `x⁻¹ * z * x` on `m`, under the isomorphism
`δ_z ⊙ₗ δ_x ⊙ₗ m ≅ δ_x ⊙ₗ δ_{x⁻¹zx} ⊙ₗ m`. -/
theorem adEntry_app_single (t : adEnd k G M ⟶ adEnd k G M) (z x : G) (m : M) :
    (αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
        (singleConj k z x).hom ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adEntry t (x⁻¹ * z * x)).app m =
      (adEntry t z).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) z) (single k 1 x) m).inv ≫
        (singleConj k z x).hom ⊵ₗ m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) x) (single k 1 (x⁻¹ * z * x)) m).hom := by
  have e : single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adEntry t (x⁻¹ * z * x)).app m =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adJ (x⁻¹ * z * x)).app m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (ModuleEnd.natTrans t).app m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (adQ (x⁻¹ * z * x)).app m :=
    (actionHomRight_comp (single k (1 : mulCocycles₃ G kˣ) x) ((adJ (x⁻¹ * z * x)).app m)
      ((ModuleEnd.natTrans t).app m ≫ (adQ (x⁻¹ * z * x)).app m)).trans
      (congrArg (CategoryStruct.comp _) (actionHomRight_comp _ _ _))
  have h := entry_comm_of_comm _ _ _ _ _ _ _ _ (adJ_app_δₗ z x m) (δₗ_adQ_app z x m)
    (ModuleEnd.δₗ_natTrans t (single k (1 : mulCocycles₃ G kˣ) x) m)
  exact (((Category.assoc _ _ _).trans
    (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _))).symm.trans
    (congrArg (CategoryStruct.comp _) e)).trans h

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The half-braiding of the functions on `G` with the group algebra, acting on `m`, between
the summand at `g` and the projection at `h`: the projector of `adObj ⊙ₗ m` onto its summand
`δ_{g⁻¹h} ⊙ₗ m`. -/
private theorem regIncl_regSwap_adObj_regProj_action (g h : G) (m : M) :
    ((λₗ (adObj k G ⊙ₗ m)).inv ≫ regIncl (k := k) g ⊵ₗ (adObj k G ⊙ₗ m)) ≫
        ((αₗ (regObj k G) (adObj k G) m).inv ≫ (regSwap (adObj k G)).hom ⊵ₗ m ≫
          (αₗ (adObj k G) (regObj k G) m).hom) ≫
        adObj k G ⊴ₗ (regProj (k := k) h ⊵ₗ m ≫ (λₗ m).hom) =
      adProj (g⁻¹ * h) ⊵ₗ m ≫ adIncl (g⁻¹ * h) ⊵ₗ m := by
  have hVC := congrArg (fun f => f ⊵ₗ m) (regIncl_regSwap_adObj_regProj (k := k) g h)
  simp only [comp_actionHomLeft] at hVC
  have h2 : (αₗ (adObj k G) (regObj k G) m).hom ≫ adObj k G ⊴ₗ regProj (k := k) h ⊵ₗ m =
      (adObj k G ◁ regProj (k := k) h) ⊵ₗ m ≫ (αₗ (adObj k G) (𝟙_ _) m).hom := by
    rw [whiskerLeft_actionHomLeft]
    simp
  rw [actionHomLeft_action, actionHomRight_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h2, reassoc_of% hVC]
  simp [rightUnitor_inv_actionHomLeft, leftUnitor_actionHom]

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The module structure of `regEnd` at the group algebra, between the summand at `g` and the
projection at `h`: the projector of `adObj ⊙ₗ m` onto its summand `δ_{g⁻¹h} ⊙ₗ m`. -/
private theorem regJ_centerAction_inv_regQ (g h : G) (m : M) :
    (regJ g).app (adObj k G ⊙ₗ m) ≫ (centerAction (regCenter k G) (adObj k G) m).inv ≫
        adObj k G ⊴ₗ (regQ h).app m =
      (adQ (g⁻¹ * h) ≫ adJ (g⁻¹ * h)).app m := by
  exact regIncl_regSwap_adObj_regProj_action (k := k) g h m

section Abstract

variable {C : Type*} [Category* C] [MonoidalCategory C] {N : Type*} [Category* N]
  [MonoidalLeftAction C N]

/-- A diagram chase. Let `τ₀`, `τ₁` and `κ₀`, `κ₁` be endomorphisms of `a ⊙ₗ m`,
`a ⊙ₗ r ⊙ₗ m` and of `r ⊙ₗ m`, `r ⊙ₗ a ⊙ₗ m` that are exchanged by a morphism
`c : r ⊙ₗ a ⊙ₗ m ⟶ a ⊙ₗ r ⊙ₗ m`, with `κ₀` and `κ₁` identities, and let `J` and `Q` be morphisms
into `r ⊙ₗ a ⊙ₗ m` and out of `r ⊙ₗ m` that are compatible with the `τ`. Then `τ₀` commutes
with `P = J ≫ c ≫ a ⊴ₗ Q`. -/
private theorem comm_of_exchange {a r : C} {m : N} (c : r ⊙ₗ a ⊙ₗ m ⟶ a ⊙ₗ r ⊙ₗ m)
    (τ₀ : a ⊙ₗ m ⟶ a ⊙ₗ m) (τ₁ : a ⊙ₗ r ⊙ₗ m ⟶ a ⊙ₗ r ⊙ₗ m) (κ₀ : r ⊙ₗ m ⟶ r ⊙ₗ m)
    (κ₁ : r ⊙ₗ a ⊙ₗ m ⟶ r ⊙ₗ a ⊙ₗ m) (J : a ⊙ₗ m ⟶ r ⊙ₗ a ⊙ₗ m) (Q : r ⊙ₗ m ⟶ m)
    (P : a ⊙ₗ m ⟶ a ⊙ₗ m) (hκ₀ : κ₀ = 𝟙 _) (hκ₁ : κ₁ = 𝟙 _)
    (hb : κ₁ ≫ r ⊴ₗ τ₀ ≫ c = c ≫ τ₁ ≫ a ⊴ₗ κ₀) (hJ : J ≫ r ⊴ₗ τ₀ = τ₀ ≫ J)
    (hQ : τ₁ ≫ a ⊴ₗ Q = a ⊴ₗ Q ≫ τ₀) (hP : J ≫ c ≫ a ⊴ₗ Q = P) :
    P ≫ τ₀ = τ₀ ≫ P := by
  subst hP hκ₀ hκ₁
  have hτ : r ⊴ₗ τ₀ ≫ c = c ≫ τ₁ := by simpa using hb
  simp only [Category.assoc]
  rw [← hQ, ← reassoc_of% hτ, reassoc_of% hJ]

/-- A diagram chase. Let `i`, `i'`, `i''` be morphisms from `d`, `d'`, `e` to `a`, with `i''`
split by `p''`, and let `μ : a ⊗ a ⟶ a` restrict to `σ : d ⊗ d' ⟶ e` on them. Let `τ₀`, `τ₁`
be endomorphisms of `a ⊙ₗ m` and `a ⊙ₗ a ⊙ₗ m` that are compatible with `μ`, and let `E`, `E₁`,
`E'` be endomorphisms of `d ⊙ₗ d' ⊙ₗ m`, `d ⊙ₗ a ⊙ₗ m` and `d' ⊙ₗ m` that correspond to
`τ₁`, to each other and to `τ₀` under `i` and `i'`. Then `E` followed by the action of `d` on
`E'` corresponds under `σ` to the restriction of `τ₀` to `e ⊙ₗ m`. -/
private theorem entry_mul_of_exchange {a d d' e : C} {m : N} (i : d ⟶ a) (i' : d' ⟶ a)
    (i'' : e ⟶ a) (p'' : a ⟶ e) (hip : i'' ≫ p'' = 𝟙 e) (μ : a ⊗ a ⟶ a) (σ : d ⊗ d' ⟶ e)
    (hμ : (i ⊗ₘ i') ≫ μ = σ ≫ i'') (τ₀ : a ⊙ₗ m ⟶ a ⊙ₗ m) (τ₁ : a ⊙ₗ a ⊙ₗ m ⟶ a ⊙ₗ a ⊙ₗ m)
    (E : d ⊙ₗ d' ⊙ₗ m ⟶ d ⊙ₗ d' ⊙ₗ m) (E₁ : d ⊙ₗ a ⊙ₗ m ⟶ d ⊙ₗ a ⊙ₗ m)
    (E' : d' ⊙ₗ m ⟶ d' ⊙ₗ m)
    (hN : τ₁ ≫ a ⊴ₗ τ₀ ≫ (αₗ a a m).inv ≫ μ ⊵ₗ m = (αₗ a a m).inv ≫ μ ⊵ₗ m ≫ τ₀)
    (h1 : i ⊵ₗ (a ⊙ₗ m) ≫ τ₁ = E₁ ≫ i ⊵ₗ (a ⊙ₗ m))
    (h2 : d ⊴ₗ (i' ⊵ₗ m) ≫ E₁ = E ≫ d ⊴ₗ (i' ⊵ₗ m)) (h3 : i' ⊵ₗ m ≫ τ₀ = E' ≫ i' ⊵ₗ m) :
    (αₗ d d' m).hom ≫ E ≫ d ⊴ₗ E' ≫ (αₗ d d' m).inv ≫ σ ⊵ₗ m =
      σ ⊵ₗ m ≫ i'' ⊵ₗ m ≫ τ₀ ≫ p'' ⊵ₗ m := by
  have s2 : d ⊴ₗ (i' ⊵ₗ m) ≫ i ⊵ₗ (a ⊙ₗ m) ≫ (αₗ a a m).inv ≫ μ ⊵ₗ m =
      (αₗ d d' m).inv ≫ σ ⊵ₗ m ≫ i'' ⊵ₗ m := by
    have h := congrArg (fun f => f ⊵ₗ m) hμ
    simp only [comp_actionHomLeft, tensorHom_def', whiskerLeft_actionHomLeft,
      whiskerRight_actionHomLeft, Category.assoc] at h
    rw [← h]
    simp
  have hip' : i'' ⊵ₗ m ≫ p'' ⊵ₗ m = 𝟙 _ := by
    rw [← comp_actionHomLeft, hip, id_actionHomLeft]
  have h3' : d ⊴ₗ (i' ⊵ₗ m) ≫ d ⊴ₗ τ₀ = d ⊴ₗ E' ≫ d ⊴ₗ (i' ⊵ₗ m) := by
    rw [← actionHomRight_comp, h3, actionHomRight_comp]
  have hex : i ⊵ₗ (a ⊙ₗ m) ≫ a ⊴ₗ τ₀ = d ⊴ₗ τ₀ ≫ i ⊵ₗ (a ⊙ₗ m) := (action_exchange i τ₀).symm
  calc (αₗ d d' m).hom ≫ E ≫ d ⊴ₗ E' ≫ (αₗ d d' m).inv ≫ σ ⊵ₗ m
      = (αₗ d d' m).hom ≫ E ≫ d ⊴ₗ E' ≫
          (d ⊴ₗ (i' ⊵ₗ m) ≫ i ⊵ₗ (a ⊙ₗ m) ≫ (αₗ a a m).inv ≫ μ ⊵ₗ m) ≫ p'' ⊵ₗ m := by
        rw [s2]
        simp only [Category.assoc, hip', Category.comp_id]
    _ = (αₗ d d' m).hom ≫ (E ≫ d ⊴ₗ (i' ⊵ₗ m)) ≫ (d ⊴ₗ τ₀ ≫ i ⊵ₗ (a ⊙ₗ m)) ≫
          (αₗ a a m).inv ≫ μ ⊵ₗ m ≫ p'' ⊵ₗ m := by
        simp only [Category.assoc, reassoc_of% h3']
    _ = (αₗ d d' m).hom ≫ d ⊴ₗ (i' ⊵ₗ m) ≫ i ⊵ₗ (a ⊙ₗ m) ≫
          (τ₁ ≫ a ⊴ₗ τ₀ ≫ (αₗ a a m).inv ≫ μ ⊵ₗ m) ≫ p'' ⊵ₗ m := by
        rw [← h2, ← hex]
        simp only [Category.assoc, reassoc_of% h1]
    _ = (αₗ d d' m).hom ≫ (d ⊴ₗ (i' ⊵ₗ m) ≫ i ⊵ₗ (a ⊙ₗ m) ≫ (αₗ a a m).inv ≫ μ ⊵ₗ m) ≫
          τ₀ ≫ p'' ⊵ₗ m := by
        rw [hN]
        simp only [Category.assoc]
    _ = σ ⊵ₗ m ≫ i'' ⊵ₗ m ≫ τ₀ ≫ p'' ⊵ₗ m := by
        rw [s2]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Abstract

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- A natural endomorphism of `adObj ⊙ₗ -` that commutes with the projector onto the summand
`δ_z ⊙ₗ -` restricts on that summand to its diagonal entry. -/
private theorem adJ_comp_of_comm (τ : actionLeft M (adObj k G) ⟶ actionLeft M (adObj k G))
    (z : G) (hτ : (adQ z ≫ adJ z) ≫ τ = τ ≫ adQ z ≫ adJ z) :
    adJ z ≫ τ = (adJ z ≫ τ ≫ adQ z) ≫ adJ z := by
  calc adJ z ≫ τ
      = (adJ z ≫ adQ z) ≫ adJ z ≫ τ := by rw [adJ_adQ, Category.id_comp]
    _ = adJ z ≫ (adQ z ≫ adJ z) ≫ τ := by simp only [Category.assoc]
    _ = adJ z ≫ τ ≫ adQ z ≫ adJ z := by rw [hτ]
    _ = (adJ z ≫ τ ≫ adQ z) ≫ adJ z := by simp only [Category.assoc]

section Twist

variable (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
    𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]

/-- Naturality at the braiding of the functions on `G` with the group algebra: if the twist
is the identity on `regEnd`, it commutes on `adEnd` with the projectors onto the summands. -/
theorem adQ_adJ_comm_twist (hR : θ.app (regEnd k G M) = 𝟙 _) (y : G) :
    (adQ y ≫ adJ y) ≫ ModuleEnd.natTrans (θ.app (adEnd k G M)) =
      ModuleEnd.natTrans (θ.app (adEnd k G M)) ≫ adQ y ≫ adJ y := by
  ext m
  have hκ : ∀ m' : M, (ModuleEnd.natTrans (θ.app (regEnd k G M))).app m' =
      𝟙 (regObj k G ⊙ₗ m') := fun m' => by
    rw [hR]
    rfl
  have hP := regJ_centerAction_inv_regQ (k := k) 1 y m
  rw [inv_one, one_mul] at hP
  exact comm_of_exchange (centerAction (regCenter k G) (adObj k G) m).inv
    ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m)
    ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app (regObj k G ⊙ₗ m))
    ((ModuleEnd.natTrans (θ.app (regEnd k G M))).app m)
    ((ModuleEnd.natTrans (θ.app (regEnd k G M))).app (adObj k G ⊙ₗ m))
    ((regJ (1 : G)).app (adObj k G ⊙ₗ m)) ((regQ y).app m) ((adQ y ≫ adJ y).app m)
    (hκ m) (hκ (adObj k G ⊙ₗ m))
    (twist_centerBraid k θ (regCenter k G) (adCenter k G) m)
    ((regJ (k := k) (1 : G)).naturality
      ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m)).symm
    ((ModuleEnd.natTrans (θ.app (adEnd k G M))).naturality
      ((regQ (k := k) (M := M) y).app m)).symm hP

/-- Naturality at the multiplication of the group algebra: the diagonal entries of a twist
that commutes with the projectors are multiplicative, under the isomorphisms
`δ_y ⊙ₗ δ_{y'} ⊙ₗ m ≅ δ_{yy'} ⊙ₗ m`. -/
theorem adEntry_twist_mul
    (hθ : ∀ y : G, (adQ y ≫ adJ y) ≫ ModuleEnd.natTrans (θ.app (adEnd k G M)) =
      ModuleEnd.natTrans (θ.app (adEnd k G M)) ≫ adQ y ≫ adJ y) (y y' : G) (m : M) :
    (αₗ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y') m).hom ≫
        (adEntry (θ.app (adEnd k G M)) y).app (single k (1 : mulCocycles₃ G kˣ) y' ⊙ₗ m) ≫
        single k (1 : mulCocycles₃ G kˣ) y ⊴ₗ (adEntry (θ.app (adEnd k G M)) y').app m ≫
        (αₗ (single k (1 : mulCocycles₃ G kˣ) y) (single k 1 y') m).inv ≫
        (singleMul k y y').hom ⊵ₗ m =
      (singleMul k y y').hom ⊵ₗ m ≫ (adEntry (θ.app (adEnd k G M)) (y * y')).app m := by
  have hN : (ModuleEnd.natTrans (θ.app (adEnd k G M))).app (adObj k G ⊙ₗ m) ≫
        adObj k G ⊴ₗ (ModuleEnd.natTrans (θ.app (adEnd k G M))).app m ≫
        (αₗ (adObj k G) (adObj k G) m).inv ≫ (adMul k G).f ⊵ₗ m =
      (αₗ (adObj k G) (adObj k G) m).inv ≫ (adMul k G).f ⊵ₗ m ≫
        (ModuleEnd.natTrans (θ.app (adEnd k G M))).app m := by
    have h := twist_comm θ ((centerTensorIso k M (adCenter k G) (adCenter k G)).hom ≫
      centerMap k M (adMul k G))
    rw [twist_tensor] at h
    have h' := congrArg (fun f => (ModuleEnd.natTrans f).app m) h
    simp only [ModuleEnd.natTrans_comp, NatTrans.comp_app, ModuleEnd.natTrans_tensorHom,
      natTrans_centerTensorIso_hom_app, natTrans_centerMap_app, Functor.id_obj] at h'
    exact (Category.assoc _ _ _).symm.trans (h'.trans (Category.assoc _ _ _))
  exact entry_mul_of_exchange (adIncl y) (adIncl y') (adIncl (y * y')) (adProj (y * y'))
    (adIncl_adProj (y * y')) (adMul k G).f (singleMul k y y').hom (adIncl_adMul y y')
    ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m)
    ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app (adObj k G ⊙ₗ m))
    ((adEntry (θ.app (adEnd k G M)) y).app (single k (1 : mulCocycles₃ G kˣ) y' ⊙ₗ m))
    ((adEntry (θ.app (adEnd k G M)) y).app (adObj k G ⊙ₗ m))
    ((adEntry (θ.app (adEnd k G M)) y').app m) hN
    (congrArg (fun ν => ν.app (adObj k G ⊙ₗ m)) (adJ_comp_of_comm _ y (hθ y)))
    ((adEntry (θ.app (adEnd k G M)) y).naturality (adIncl (k := k) y' ⊵ₗ m))
    (congrArg (fun ν => ν.app m) (adJ_comp_of_comm _ y' (hθ y')))

end Twist

/-! ### From natural endomorphisms of `δ_y ⊙ₗ -` to endomorphisms of the objects of `M` -/

/-- The endomorphism of `m` whose image under the equivalence `δ_y ⊙ₗ -` is the component at
`m` of a given natural endomorphism of that functor. -/
private noncomputable def descend (y : G)
    (β : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶
      actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)) (m : M) : m ⟶ m :=
  (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).preimage (β.app m)

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- Acting by `δ_y` on the descended endomorphism gives the component back. -/
private theorem single_actionHomRight_descend (y : G)
    (β : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶
      actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)) (m : M) :
    single k (1 : mulCocycles₃ G kˣ) y ⊴ₗ descend y β m = β.app m :=
  (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).map_preimage (β.app m)

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The descended endomorphisms are natural. -/
private theorem descend_naturality (y : G)
    (β : actionLeft M (single k (1 : mulCocycles₃ G kˣ) y) ⟶
      actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)) {m m' : M} (f : m ⟶ m') :
    f ≫ descend y β m' = descend y β m ≫ f := by
  apply (actionLeft M (single k (1 : mulCocycles₃ G kˣ) y)).map_injective
  change single k (1 : mulCocycles₃ G kˣ) y ⊴ₗ (f ≫ descend y β m') =
    single k (1 : mulCocycles₃ G kˣ) y ⊴ₗ (descend y β m ≫ f)
  rw [actionHomRight_comp, actionHomRight_comp, single_actionHomRight_descend,
    single_actionHomRight_descend]
  exact β.naturality f

/-- A map from a perfect group to a monoid that is multiplicative, sends `1` to `1` and has
commuting values is trivial. -/
private theorem eq_one_of_commutator_eq_top {H N : Type*} [Group H] [Monoid N] (f : H → N)
    (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hcomm : ∀ a b, f a * f b = f b * f a) (hH : commutator H = ⊤) (g : H) : f g = 1 := by
  let φ : H →* N := ⟨⟨f, h1⟩, hmul⟩
  have hle : commutator H ≤ φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    change f (a * b * a⁻¹ * b⁻¹) = 1
    rw [hmul, hmul, hmul, mul_assoc (f a), hcomm b, ← mul_assoc, ← hmul, mul_inv_cancel, h1,
      one_mul, ← hmul, mul_inv_cancel, h1]
  have hg : g ∈ φ.ker := hle (hH ▸ Subgroup.mem_top g)
  exact hg

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- A morphism `a ⊗ b ⟶ a' ⊗ b'` acts naturally on `M`, in the form with both sides
reassociated. -/
private theorem assoc_conj_naturality {a b a' b' : VecG k (1 : mulCocycles₃ G kˣ)}
    (e : a ⊗ b ⟶ a' ⊗ b') {m m' : M} (f : m ⟶ m') :
    ((αₗ a b m).inv ≫ e ⊵ₗ m ≫ (αₗ a' b' m).hom) ≫ a' ⊴ₗ b' ⊴ₗ f =
      a ⊴ₗ b ⊴ₗ f ≫ (αₗ a b m').inv ≫ e ⊵ₗ m' ≫ (αₗ a' b' m').hom := by
  have h1 : (αₗ a' b' m).hom ≫ a' ⊴ₗ b' ⊴ₗ f = (a' ⊗ b') ⊴ₗ f ≫ (αₗ a' b' m').hom := by
    rw [tensor_actionHomRight]; simp
  have h2 : (αₗ a b m).inv ≫ (a ⊗ b) ⊴ₗ f = a ⊴ₗ b ⊴ₗ f ≫ (αₗ a b m').inv := by
    rw [tensor_actionHomRight]; simp
  rw [Category.assoc, Category.assoc, h1, ← action_exchange_assoc, reassoc_of% h2]

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- If an endomorphism `q` of `a ⊙ₗ b ⊙ₗ m` corresponds, under an isomorphism
`a ⊗ b ≅ a' ⊗ b'`, to `a' ⊴ₗ b' ⊴ₗ d` for an endomorphism `d` of `m`, then `q` is
`a ⊴ₗ b ⊴ₗ d`. -/
private theorem eq_of_assoc_conj {a b a' b' : VecG k (1 : mulCocycles₃ G kˣ)}
    (e : a ⊗ b ≅ a' ⊗ b') {m : M} (d : m ⟶ m) (p : b' ⊙ₗ m ⟶ b' ⊙ₗ m)
    (q : a ⊙ₗ b ⊙ₗ m ⟶ a ⊙ₗ b ⊙ₗ m) (hp : p = b' ⊴ₗ d)
    (h : (αₗ a b m).inv ≫ e.hom ⊵ₗ m ≫ (αₗ a' b' m).hom ≫ a' ⊴ₗ p =
      q ≫ (αₗ a b m).inv ≫ e.hom ⊵ₗ m ≫ (αₗ a' b' m).hom) :
    q = a ⊴ₗ b ⊴ₗ d := by
  subst hp
  have h' := assoc_conj_naturality e.hom d
  simp only [Category.assoc] at h'
  rw [h'] at h
  have hiso : IsIso ((αₗ a b m).inv ≫ e.hom ⊵ₗ m ≫ (αₗ a' b' m).hom) := inferInstance
  exact ((cancel_mono _).1 h).symm

/-- The descended diagonal entries of an endomorphism of `adEnd` are equivariant: the entry
at `z` on `δ_x ⊙ₗ m` is `δ_x` acting on the entry at `x⁻¹ * z * x` on `m`. -/
private theorem descend_adEntry_single (t : adEnd k G M ⟶ adEnd k G M) (z x : G) (m : M) :
    descend z (adEntry t z) (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ
        descend (x⁻¹ * z * x) (adEntry t (x⁻¹ * z * x)) m := by
  apply (actionLeft M (single k (1 : mulCocycles₃ G kˣ) z)).map_injective
  change single k (1 : mulCocycles₃ G kˣ) z ⊴ₗ _ = single k (1 : mulCocycles₃ G kˣ) z ⊴ₗ _
  rw [single_actionHomRight_descend]
  exact eq_of_assoc_conj (singleConj k z x) _ _ _
    (single_actionHomRight_descend (x⁻¹ * z * x) _ m).symm (adEntry_app_single t z x m)

omit [Fintype G] [DecidableEq G] [Preadditive M] [Linear k M]
  [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- If an endomorphism `r` of `c ⊙ₗ m` corresponds, under an isomorphism `a ⊗ b ≅ c`, to the
composite of `a ⊴ₗ b ⊴ₗ d₁` and `a ⊴ₗ b ⊴ₗ d₂` for endomorphisms `d₁`, `d₂` of `m`, then `r` is
`c ⊴ₗ (d₁ ≫ d₂)`. -/
private theorem eq_of_assoc_mul {a b c : VecG k (1 : mulCocycles₃ G kˣ)} (e : a ⊗ b ≅ c)
    {m : M} (d₁ d₂ : m ⟶ m) (p : a ⊙ₗ b ⊙ₗ m ⟶ a ⊙ₗ b ⊙ₗ m) (p' : b ⊙ₗ m ⟶ b ⊙ₗ m)
    (r : c ⊙ₗ m ⟶ c ⊙ₗ m) (hp : p = a ⊴ₗ b ⊴ₗ d₁) (hp' : p' = b ⊴ₗ d₂)
    (h : (αₗ a b m).hom ≫ p ≫ a ⊴ₗ p' ≫ (αₗ a b m).inv ≫ e.hom ⊵ₗ m = e.hom ⊵ₗ m ≫ r) :
    r = c ⊴ₗ (d₁ ≫ d₂) := by
  subst hp hp'
  have h1 : (αₗ a b m).hom ≫ a ⊴ₗ b ⊴ₗ d₁ ≫ a ⊴ₗ b ⊴ₗ d₂ ≫ (αₗ a b m).inv =
      (a ⊗ b) ⊴ₗ (d₁ ≫ d₂) := by
    rw [tensor_actionHomRight, actionHomRight_comp, actionHomRight_comp, Category.assoc]
  have h2 : (a ⊗ b) ⊴ₗ (d₁ ≫ d₂) ≫ e.hom ⊵ₗ m = e.hom ⊵ₗ m ≫ c ⊴ₗ (d₁ ≫ d₂) :=
    action_exchange e.hom (d₁ ≫ d₂)
  have h3 : e.hom ⊵ₗ m ≫ c ⊴ₗ (d₁ ≫ d₂) = e.hom ⊵ₗ m ≫ r := by
    rw [← h2, ← h1, ← h]
    simp only [Category.assoc]
  have hiso : IsIso (e.hom ⊵ₗ m) := inferInstance
  exact ((cancel_epi _).1 h3).symm

section Twist

variable (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
    𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]

/-- The descended diagonal entries of a twist that commutes with the projectors are
multiplicative, up to a conjugation. -/
private theorem descend_adEntry_twist_mul
    (hθ : ∀ y : G, (adQ y ≫ adJ y) ≫ ModuleEnd.natTrans (θ.app (adEnd k G M)) =
      ModuleEnd.natTrans (θ.app (adEnd k G M)) ≫ adQ y ≫ adJ y) (y y' : G) (m : M) :
    descend (y * y') (adEntry (θ.app (adEnd k G M)) (y * y')) m =
      descend (y'⁻¹ * y * y') (adEntry (θ.app (adEnd k G M)) (y'⁻¹ * y * y')) m ≫
        descend y' (adEntry (θ.app (adEnd k G M)) y') m := by
  apply (actionLeft M (single k (1 : mulCocycles₃ G kˣ) (y * y'))).map_injective
  change single k (1 : mulCocycles₃ G kˣ) (y * y') ⊴ₗ _ =
    single k (1 : mulCocycles₃ G kˣ) (y * y') ⊴ₗ _
  rw [single_actionHomRight_descend]
  refine eq_of_assoc_mul (singleMul k y y') _ _ _ _ _ ?_
    (single_actionHomRight_descend y' _ m).symm (adEntry_twist_mul θ hθ y y' m)
  rw [← descend_adEntry_single _ y y' m]
  exact (single_actionHomRight_descend y _ _).symm

end Twist

/-- A retract of an invertible endomorphism that commutes with the projector of the retract
has a right inverse, the retract of the inverse. -/
private theorem retract_comp_retract_inv {C : Type*} [Category C] {A B : C} (J : A ⟶ B)
    (Q : B ⟶ A) (T T' : B ⟶ B) (hJQ : J ≫ Q = 𝟙 A) (hT : T ≫ T' = 𝟙 B)
    (h : (Q ≫ J) ≫ T = T ≫ Q ≫ J) : (J ≫ T ≫ Q) ≫ J ≫ T' ≫ Q = 𝟙 A := by
  calc (J ≫ T ≫ Q) ≫ J ≫ T' ≫ Q = J ≫ (T ≫ Q ≫ J) ≫ T' ≫ Q := by
        simp only [Category.assoc]
    _ = J ≫ ((Q ≫ J) ≫ T) ≫ T' ≫ Q := by rw [h]
    _ = (J ≫ Q) ≫ J ≫ (T ≫ T') ≫ Q := by simp only [Category.assoc]
    _ = 𝟙 A := by rw [hJQ, hT, Category.id_comp, Category.id_comp, hJQ]

/-- A diagonal entry of an invertible endomorphism of `adEnd` that commutes with the
projectors has a right inverse, the diagonal entry of the inverse. -/
private theorem adEntry_comp_adEntry_inv (t : adEnd k G M ⟶ adEnd k G M) [IsIso t]
    (ht : ∀ y : G, (adQ y ≫ adJ y) ≫ ModuleEnd.natTrans t =
      ModuleEnd.natTrans t ≫ adQ y ≫ adJ y) (y : G) :
    adEntry t y ≫ adEntry (inv t) y = 𝟙 _ := by
  have hinv : ModuleEnd.natTrans t ≫ ModuleEnd.natTrans (inv t) = 𝟙 _ := by
    rw [← ModuleEnd.natTrans_comp, IsIso.hom_inv_id, ModuleEnd.natTrans_id]
  exact retract_comp_retract_inv (adJ y) (adQ y) (ModuleEnd.natTrans t)
    (ModuleEnd.natTrans (inv t)) (adJ_adQ y) hinv (ht y)

/-- **The twist on the adjoint module endofunctor.** Let `θ` be a monoidal natural
automorphism of the identity functor of the dual category of a module category `M` over
`VecG k 1`. If `θ` is the identity on the module endofunctor of the functions on `G` and `G`
is perfect, then `θ` is the identity on the module endofunctor of the group algebra. -/
theorem twist_app_adEnd (hG : commutator G = ⊤)
    (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
      𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]
    [IsIso (θ.app (adEnd k G M))] (hR : θ.app (regEnd k G M) = 𝟙 _) :
    θ.app (adEnd k G M) = 𝟙 _ := by
  have ht := adQ_adJ_comm_twist θ hR
  have hmono : ∀ m : M, Mono (descend 1 (adEntry (θ.app (adEnd k G M)) 1) m) := by
    intro m
    have hsplit := congrArg (fun ν => ν.app m) (adEntry_comp_adEntry_inv _ ht 1)
    simp only [NatTrans.comp_app, NatTrans.id_app] at hsplit
    have : Mono ((adEntry (θ.app (adEnd k G M)) 1).app m) := mono_of_mono_fac hsplit
    rw [← single_actionHomRight_descend] at this
    exact (actionLeft M (single k (1 : mulCocycles₃ G kˣ) 1)).mono_of_mono_map this
  have hmul : ∀ (a b : G) (m : M), descend (a * b) (adEntry (θ.app (adEnd k G M)) (a * b)) m =
      descend b (adEntry (θ.app (adEnd k G M)) b) m ≫
        descend a (adEntry (θ.app (adEnd k G M)) a) m := by
    intro a b m
    have h := descend_adEntry_twist_mul θ ht (a * b * a⁻¹) a m
    have e1 : a * b * a⁻¹ * a = a * b := by group
    have e2 : a⁻¹ * (a * b * a⁻¹) * a = b := by group
    rw [e1, e2] at h
    exact h
  have hone : ∀ m : M, descend 1 (adEntry (θ.app (adEnd k G M)) 1) m = 𝟙 m := by
    intro m
    have h := hmul 1 1 m
    rw [mul_one] at h
    have := hmono m
    exact (cancel_mono (descend 1 (adEntry (θ.app (adEnd k G M)) 1) m)).1
      (by rw [Category.id_comp]; exact h.symm)
  have hall : ∀ (g : G) (m : M), descend g (adEntry (θ.app (adEnd k G M)) g) m = 𝟙 m := by
    intro g m
    exact eq_one_of_commutator_eq_top (N := End m)
      (fun g => descend g (adEntry (θ.app (adEnd k G M)) g) m) (hone m)
      (fun a b => hmul a b m) (fun a b => descend_naturality a _ _) hG g
  have hentry : ∀ y : G, adEntry (θ.app (adEnd k G M)) y = 𝟙 _ := by
    intro y
    ext m
    rw [← single_actionHomRight_descend, hall]
    exact actionHomRight_id _ _
  apply ModuleEnd.natTrans_injective
  rw [natTrans_eq_sum_adEntry _ ht, ModuleEnd.natTrans_id]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans sum_adQ_adJ
  rw [hentry, Category.id_comp]

end VecGModule

end TensorCat
