/-
Module categories over graded vector spaces: a monoidal natural automorphism of the identity
functor of the dual category is the identity on the module endofunctor of the functions on
the group, when the group has trivial centre.
-/
import Canon.Lemmas.TensorCat.CenterTwist
import Canon.Lemmas.TensorCat.VecGModule.Basic

/-!
# Twists of the dual category on the regular module endofunctor

Let `VecG k 1` act on `M`, let `E = ModuleEnd k (VecG k 1) M` be the dual category and let `θ`
be a monoidal natural automorphism of the identity functor of `E`. The module endofunctor
`regEnd` is a direct sum of copies of the identity functor of `M` indexed by `G`, so `θ` on it
is a matrix `regEntry (θ.app regEnd) g h` of natural endomorphisms of the identity functor of
`M`.

* Naturality of `θ` at the counit, the comultiplication and the left translations of the
  functions on `G` makes each row a family of orthogonal idempotents with sum `1`, and the
  matrix invariant under left translations (`sum_regEntry_twist`, `regEntry_twist_comp`,
  `regEntry_twist_transl`).
* The entries satisfy the law `regEntry_app_single` of a morphism of module functors.
* Naturality of `θ` at the braiding of the group algebra with the functions on `G` makes each
  entry commute with the action of the objects `δ_x` (`regEntry_twist_app_single`); if the
  endomorphisms of the unit of `E` are scalars, each entry is then a scalar.
* `eq_ite_of_class_idempotents`: scalars with these properties form the identity matrix when
  the centre of `G` is trivial. Hence `twist_app_regEnd`: `θ` is the identity on `regEnd`.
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

/-- The entry at `(g, h)` of an endomorphism of the module endofunctor `regEnd`: its
restriction to the summand at `g` followed by the projection to the summand at `h`, a natural
endomorphism of the identity functor of `M`. -/
noncomputable def regEntry (t : regEnd k G M ⟶ regEnd k G M) (g h : G) : 𝟭 M ⟶ 𝟭 M :=
  regJ g ≫ ModuleEnd.natTrans t ≫ regQ h

/-- In a preadditive category, an endomorphism of an object that is a direct sum, with
projections `q i` and inclusions `j i`, is the sum of its matrix entries. -/
private theorem eq_sum_sum_of_sum_comp_eq_id {A : Type*} [Category A] [Preadditive A] {ι : Type*}
    [Fintype ι] {X Y : A} (q : ι → (Y ⟶ X)) (j : ι → (X ⟶ Y)) (h : ∑ i, q i ≫ j i = 𝟙 Y)
    (T : Y ⟶ Y) : T = ∑ g, ∑ h, q g ≫ (j g ≫ T ≫ q h) ≫ j h := by
  have h2 : T = (∑ g, q g ≫ j g) ≫ T ≫ ∑ h, q h ≫ j h := by
    rw [h, Category.id_comp, Category.comp_id]
  conv_lhs => rw [h2]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  exact Finset.sum_comm

/-- A composite of three morphisms that is carried through a morphism `D` to the action of an
object on a composite of three morphisms. -/
private theorem comp_comp_eq_actionHomRight {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Category A] [MonoidalLeftAction C A] (c : C) {X RX RX' : A}
    {J' : c ⊙ₗ X ⟶ RX'} {T' : RX' ⟶ RX'} {Q' : RX' ⟶ c ⊙ₗ X} {D : RX' ⟶ c ⊙ₗ RX}
    {J : X ⟶ RX} {T : RX ⟶ RX} {Q : RX ⟶ X}
    (h1 : J' ≫ D = c ⊴ₗ J) (h3 : D ≫ c ⊴ₗ T = T' ≫ D) (h2 : D ≫ c ⊴ₗ Q = Q') :
    J' ≫ T' ≫ Q' = c ⊴ₗ (J ≫ T ≫ Q) := by
  rw [← h2, ← reassoc_of% h3, reassoc_of% h1, actionHomRight_comp, actionHomRight_comp]

/-- In a preadditive category, a row of the matrix of an endomorphism `T` of a direct sum
adds up to the identity if `T` preserves the sum of the projections. -/
private theorem sum_comp_comp_eq_id {A : Type*} [Category A] [Preadditive A] {ι : Type*}
    [Fintype ι] {X Y : A} (q : ι → (Y ⟶ X)) (j : X ⟶ Y) (T : Y ⟶ Y)
    (hT : T ≫ ∑ i, q i = ∑ i, q i) (hj : j ≫ ∑ i, q i = 𝟙 X) :
    ∑ i, j ≫ T ≫ q i = 𝟙 X := by
  rw [← hj, ← hT]
  simp only [Preadditive.comp_sum]

/-- The matrix of an endomorphism `t` that commutes with `τ` is invariant under the
permutation of the summands given by `τ`. -/
private theorem comp_comp_eq_of_comm {A : Type*} [Category A] {X Y : A} {J J' : X ⟶ Y} {τ t : Y ⟶ Y}
    {Q Q' : Y ⟶ X} (h1 : J ≫ τ = J') (h2 : τ ≫ Q' = Q) (h3 : t ≫ τ = τ ≫ t) :
    J' ≫ t ≫ Q' = J ≫ t ≫ Q := by
  rw [← h1, ← h2, Category.assoc, reassoc_of% h3]

/-- The product of two entries of a row of the matrix of an endomorphism `t` of a direct sum
that commutes with a diagonal morphism `Δ`. -/
private theorem comp_comp_comp_eq {A : Type*} [Category A] {m X Y : A} {J : m ⟶ X} {J₂ : X ⟶ Y}
    {t : X ⟶ X} {t₂ Rt : Y ⟶ Y} {Q₂ : Y ⟶ X} {Qh Qh' P : X ⟶ m} {Δ : X ⟶ Y}
    (hN : t ≫ Δ = Δ ≫ t₂ ≫ Rt) (ha : J ≫ Δ = J ≫ J₂) (hb : Δ ≫ Q₂ ≫ Qh' = P)
    (hQ : Rt ≫ Q₂ = Q₂ ≫ t) (he : J ≫ J₂ ≫ t₂ ≫ Q₂ = (J ≫ t ≫ Qh) ≫ J) :
    (J ≫ t ≫ Qh) ≫ J ≫ t ≫ Qh' = J ≫ t ≫ P := by
  calc (J ≫ t ≫ Qh) ≫ J ≫ t ≫ Qh' = ((J ≫ t ≫ Qh) ≫ J) ≫ t ≫ Qh' := by
        simp only [Category.assoc]
    _ = J ≫ J₂ ≫ t₂ ≫ (Q₂ ≫ t) ≫ Qh' := by rw [← he]; simp only [Category.assoc]
    _ = (J ≫ J₂) ≫ t₂ ≫ Rt ≫ Q₂ ≫ Qh' := by rw [← hQ]; simp only [Category.assoc]
    _ = J ≫ (Δ ≫ t₂ ≫ Rt) ≫ Q₂ ≫ Qh' := by rw [← ha]; simp only [Category.assoc]
    _ = J ≫ t ≫ P := by rw [← hN, ← hb]; simp only [Category.assoc]

/-- Two morphisms from the unit object act one after the other as their tensor product. -/
private theorem unit_tensorHom_actionHomLeft {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Category A] [MonoidalLeftAction C A] {X Y : C} (f : 𝟙_ C ⟶ X) (f' : 𝟙_ C ⟶ Y)
    (m : A) :
    (λₗ m).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ f')) ⊵ₗ m ≫ (αₗ X Y m).hom =
      ((λₗ m).inv ≫ f' ⊵ₗ m) ≫ (λₗ (Y ⊙ₗ m)).inv ≫ f ⊵ₗ (Y ⊙ₗ m) := by
  simp [tensorHom_def', actionHomLeft_action, leftUnitor_inv_actionHomLeft]

/-- Two morphisms to the unit object act one after the other as their tensor product. -/
private theorem tensorHom_unit_actionHomLeft {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Category A] [MonoidalLeftAction C A] {X Y : C} (p : X ⟶ 𝟙_ C) (p' : Y ⟶ 𝟙_ C)
    (m : A) :
    (αₗ X Y m).hom ≫ (p ⊵ₗ (Y ⊙ₗ m) ≫ (λₗ (Y ⊙ₗ m)).hom) ≫ p' ⊵ₗ m ≫ (λₗ m).hom =
      ((p ⊗ₘ p') ≫ (λ_ (𝟙_ C)).hom) ⊵ₗ m ≫ (λₗ m).hom := by
  simp [tensorHom_def, actionHomLeft_action]

/-- An endomorphism of `regEnd` is the sum of its entries. -/
theorem natTrans_eq_sum_regEntry (t : regEnd k G M ⟶ regEnd k G M) :
    ModuleEnd.natTrans t = ∑ g : G, ∑ h : G, regQ g ≫ regEntry t g h ≫ regJ h :=
  eq_sum_sum_of_sum_comp_eq_id (A := M ⥤ M) regQ regJ sum_regQ_regJ (ModuleEnd.natTrans t)

/-- The law of a morphism of module functors at `δ_x`, for the entries of an endomorphism of
`regEnd`: the entry at `(g, h * x⁻¹)` on `δ_x ⊙ₗ m` is `δ_x` acting on the entry at
`(g * x, h)` on `m`. -/
theorem regEntry_app_single (t : regEnd k G M ⟶ regEnd k G M) (g h x : G) (m : M) :
    (regEntry t g (h * x⁻¹)).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regEntry t (g * x) h).app m :=
  comp_comp_eq_actionHomRight _ (regJ_app_δₗ (k := k) (M := M) g x m)
    (ModuleEnd.δₗ_natTrans t (single k (1 : mulCocycles₃ G kˣ) x) m)
    (δₗ_regQ_app (k := k) (M := M) h x m)

section Abstract

variable {C : Type*} [Category* C] [MonoidalCategory C] {N : Type*} [Category* N]
  [MonoidalLeftAction C N]

/-- A diagram chase. Let `τ₀`, `τ₁` and `κ₀`, `κ₁` be endomorphisms of `a ⊙ₗ m`, `a ⊙ₗ r ⊙ₗ m`
and of `r ⊙ₗ m`, `r ⊙ₗ a ⊙ₗ m` that are exchanged by a morphism `c`, let `J` and `Q` be
morphisms into and out of `r ⊙ₗ -` at `m` and at `a ⊙ₗ m` that are compatible with `c` and
with the `τ`, and suppose `τ₀` has a left inverse and commutes with `J₁ ≫ κ₁ ≫ Q₁`. Then
acting by `a` on `J₀ ≫ κ₀ ≫ Q₀` gives `J₁ ≫ κ₁ ≫ Q₁`. -/
theorem actionHomRight_entry_eq {a r : C} {m : N} (c : a ⊙ₗ r ⊙ₗ m ⟶ r ⊙ₗ a ⊙ₗ m)
    (τ₀ τi : a ⊙ₗ m ⟶ a ⊙ₗ m) (τ₁ : a ⊙ₗ r ⊙ₗ m ⟶ a ⊙ₗ r ⊙ₗ m) (κ₀ : r ⊙ₗ m ⟶ r ⊙ₗ m)
    (κ₁ : r ⊙ₗ a ⊙ₗ m ⟶ r ⊙ₗ a ⊙ₗ m) (J₀ : m ⟶ r ⊙ₗ m) (J₁ : a ⊙ₗ m ⟶ r ⊙ₗ a ⊙ₗ m)
    (Q₀ : r ⊙ₗ m ⟶ m) (Q₁ : r ⊙ₗ a ⊙ₗ m ⟶ a ⊙ₗ m) (hτi : τi ≫ τ₀ = 𝟙 _)
    (hb : τ₁ ≫ a ⊴ₗ κ₀ ≫ c = c ≫ κ₁ ≫ r ⊴ₗ τ₀) (hJ : a ⊴ₗ J₀ ≫ c = J₁)
    (hQ : c ≫ Q₁ = a ⊴ₗ Q₀) (hτJ : a ⊴ₗ J₀ ≫ τ₁ = τ₀ ≫ a ⊴ₗ J₀)
    (hQτ : r ⊴ₗ τ₀ ≫ Q₁ = Q₁ ≫ τ₀) (ht : (J₁ ≫ κ₁ ≫ Q₁) ≫ τ₀ = τ₀ ≫ J₁ ≫ κ₁ ≫ Q₁) :
    a ⊴ₗ (J₀ ≫ κ₀ ≫ Q₀) = J₁ ≫ κ₁ ≫ Q₁ := by
  have key : τ₀ ≫ a ⊴ₗ (J₀ ≫ κ₀ ≫ Q₀) = τ₀ ≫ J₁ ≫ κ₁ ≫ Q₁ := by
    calc τ₀ ≫ a ⊴ₗ (J₀ ≫ κ₀ ≫ Q₀)
        = (τ₀ ≫ a ⊴ₗ J₀) ≫ a ⊴ₗ κ₀ ≫ a ⊴ₗ Q₀ := by
          rw [actionHomRight_comp, actionHomRight_comp, Category.assoc]
      _ = a ⊴ₗ J₀ ≫ (τ₁ ≫ a ⊴ₗ κ₀ ≫ c) ≫ Q₁ := by
          rw [← hτJ, ← hQ]
          simp only [Category.assoc]
      _ = (a ⊴ₗ J₀ ≫ c) ≫ κ₁ ≫ r ⊴ₗ τ₀ ≫ Q₁ := by
          rw [hb]
          simp only [Category.assoc]
      _ = (J₁ ≫ κ₁ ≫ Q₁) ≫ τ₀ := by
          rw [hJ, hQτ]
          simp only [Category.assoc]
      _ = τ₀ ≫ J₁ ≫ κ₁ ≫ Q₁ := ht
  calc a ⊴ₗ (J₀ ≫ κ₀ ≫ Q₀) = (τi ≫ τ₀) ≫ a ⊴ₗ (J₀ ≫ κ₀ ≫ Q₀) := by rw [hτi, Category.id_comp]
    _ = (τi ≫ τ₀) ≫ J₁ ≫ κ₁ ≫ Q₁ := by rw [Category.assoc, key, Category.assoc]
    _ = J₁ ≫ κ₁ ≫ Q₁ := by rw [hτi, Category.id_comp]

/-- If acting by `a` on an endomorphism `t₀` of `m` gives `t₁`, and `d` is a retract of `a`
by `i` and `p`, then an endomorphism `t₂` of `d ⊙ₗ m` that corresponds to `t₁` under `i` is
given by acting by `d` on `t₀`. -/
theorem eq_actionHomRight_of_retract {d a : C} (i : d ⟶ a) (p : a ⟶ d) (hip : i ≫ p = 𝟙 d)
    {m : N} (t₀ : m ⟶ m) (t₁ : a ⊙ₗ m ⟶ a ⊙ₗ m) (t₂ : d ⊙ₗ m ⟶ d ⊙ₗ m)
    (h1 : a ⊴ₗ t₀ = t₁) (h2 : t₂ ≫ i ⊵ₗ m = i ⊵ₗ m ≫ t₁) : t₂ = d ⊴ₗ t₀ := by
  have hmono : i ⊵ₗ m ≫ p ⊵ₗ m = 𝟙 _ := by
    rw [← comp_actionHomLeft, hip, id_actionHomLeft]
  have h3 : t₂ ≫ i ⊵ₗ m = d ⊴ₗ t₀ ≫ i ⊵ₗ m := by rw [h2, ← h1, action_exchange]
  calc t₂ = (t₂ ≫ i ⊵ₗ m) ≫ p ⊵ₗ m := by rw [Category.assoc, hmono, Category.comp_id]
    _ = d ⊴ₗ t₀ := by rw [h3, Category.assoc, hmono, Category.comp_id]

end Abstract

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The module structure of the endofunctor of a central object `Z` at the functions on `G`,
on a summand: the summand at `g` of `Z ⊙ₗ regObj ⊙ₗ m` goes to the summand at `g` of
`regObj ⊙ₗ Z ⊙ₗ m`. -/
theorem actionHomRight_regJ_centerAction_inv (Z : Center (VecG k (1 : mulCocycles₃ G kˣ)))
    (g : G) (m : M) :
    Z.1 ⊴ₗ ((λₗ m).inv ≫ regIncl (k := k) g ⊵ₗ m) ≫ (centerAction Z (regObj k G) m).inv =
      (λₗ (Z.1 ⊙ₗ m)).inv ≫ regIncl (k := k) g ⊵ₗ (Z.1 ⊙ₗ m) := by
  have h1 := centerAction_naturality_left Z (regIncl (k := k) g) m
  have h2 : (λₗ (Z.1 ⊙ₗ m)).inv =
      Z.1 ⊴ₗ (λₗ m).inv ≫ (centerAction Z (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ))) m).inv := by
    rw [← cancel_mono (λₗ (Z.1 ⊙ₗ m)).hom, Iso.inv_hom_id, centerAction_unitality Z m,
      Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
      actionHomRight_id]
  rw [actionHomRight_comp, Category.assoc, h2, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact h1.symm

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The module structure of the endofunctor of a central object `Z` at the functions on `G`,
followed by a projection: the projection at `h` of `regObj ⊙ₗ Z ⊙ₗ m` comes from the
projection at `h` of `Z ⊙ₗ regObj ⊙ₗ m`. -/
theorem centerAction_inv_regQ (Z : Center (VecG k (1 : mulCocycles₃ G kˣ))) (h : G) (m : M) :
    (centerAction Z (regObj k G) m).inv ≫
        regProj (k := k) h ⊵ₗ (Z.1 ⊙ₗ m) ≫ (λₗ (Z.1 ⊙ₗ m)).hom =
      Z.1 ⊴ₗ (regProj (k := k) h ⊵ₗ m ≫ (λₗ m).hom) := by
  have h1 := centerAction_naturality_left Z (regProj (k := k) h) m
  rw [centerAction_unitality Z m, reassoc_of% h1, Iso.inv_hom_id_assoc, ← actionHomRight_comp]

section Twist

variable (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
    𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]

/-- The morphism of module endofunctors given by the counit of the functions on `G` is the sum
of the projections of `regObj ⊙ₗ -`. -/
private theorem natTrans_regCounit :
    (ModuleEnd.natTrans (centerMap k M (regCounit k G) ≫
      (centerUnitIso k (C := VecG k (1 : mulCocycles₃ G kˣ)) M).inv) :
        actionLeft M (regObj k G) ⟶ 𝟭 M) = ∑ h : G, regQ (k := k) (M := M) h := by
  ext m
  rw [NatTrans.app_sum]
  have h1 : (regCounit k G).f ⊵ₗ m ≫ (λₗ m).hom =
      (∑ g : G, regProj (k := k) g) ⊵ₗ m ≫ (λₗ m).hom :=
    congrArg (fun f : regObj k G ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) =>
      f ⊵ₗ m ≫ (λₗ m).hom) regCounit_f
  refine h1.trans ?_
  rw [sum_actionHomLeft, Preadditive.sum_comp]
  rfl

/-- Naturality at the counit of the functions on `G`: the entries of a row of the twist add
up to the identity. -/
theorem sum_regEntry_twist (g : G) :
    ∑ h : G, regEntry (θ.app (regEnd k G M)) g h = 𝟙 (𝟭 M) := by
  refine sum_comp_comp_eq_id (A := M ⥤ M) (X := 𝟭 M) (Y := actionLeft M (regObj k G))
    regQ (regJ g) (ModuleEnd.natTrans (θ.app (regEnd k G M))) ?_ ?_
  · have h := twist_comm θ (centerMap k M (regCounit k G) ≫
      (centerUnitIso k (C := VecG k (1 : mulCocycles₃ G kˣ)) M).inv)
    rw [twist_unit, Category.comp_id] at h
    have h' := congrArg ModuleEnd.natTrans h
    rw [ModuleEnd.natTrans_comp] at h'
    exact natTrans_regCounit (k := k) (G := G) (M := M) ▸ h'
  · rw [Preadditive.comp_sum]
    simp only [regJ_regQ, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- The comultiplication of the functions on `G`, acting on `m`, on the summand at `g`: the
summand at `(g, g)` of `regObj ⊙ₗ regObj ⊙ₗ m`. -/
private theorem regJ_app_regComul (g : G) (m : M) :
    (regJ (k := k) g).app m ≫ (regComul k G).f ⊵ₗ m ≫ (αₗ (regObj k G) (regObj k G) m).hom =
      (regJ (k := k) g).app m ≫ (regJ g).app (regObj k G ⊙ₗ m) := by
  have h1 : regIncl (k := k) g ⊵ₗ m ≫ (regComul k G).f ⊵ₗ m =
      ((λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv ≫ (regIncl g ⊗ₘ regIncl g)) ⊵ₗ m :=
    (comp_actionHomLeft _ _ m).symm.trans (congrArg (· ⊵ₗ m) (regIncl_regComul g))
  have h2 := unit_tensorHom_actionHomLeft (regIncl (k := k) g) (regIncl (k := k) g) m
  have h3 : (regJ (k := k) g).app m ≫ (regComul k G).f ⊵ₗ m ≫
      (αₗ (regObj k G) (regObj k G) m).hom =
      (λₗ m).inv ≫ ((λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).inv ≫
        (regIncl g ⊗ₘ regIncl g)) ⊵ₗ m ≫ (αₗ (regObj k G) (regObj k G) m).hom :=
    (Category.assoc _ _ _).trans (congrArg ((λₗ m).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (αₗ (regObj k G) (regObj k G) m).hom)
        h1)))
  exact h3.trans h2

/-- The comultiplication of the functions on `G`, acting on `m`, followed by the projections
at `h` and at `h'`: the projection at `h` if `h = h'`, zero otherwise. -/
private theorem regComul_regQ_app (h h' : G) (m : M) :
    ((regComul k G).f ⊵ₗ m ≫ (αₗ (regObj k G) (regObj k G) m).hom) ≫
        (regQ (k := k) h).app (regObj k G ⊙ₗ m) ≫ (regQ h').app m =
      if h = h' then (regQ (k := k) h).app m else 0 := by
  have h1 := tensorHom_unit_actionHomLeft (regProj (k := k) h) (regProj (k := k) h') m
  have h2 : (regComul k G).f ⊵ₗ m ≫ ((regProj (k := k) h ⊗ₘ regProj h') ≫
      (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom) ⊵ₗ m =
      (((regComul k G).f ≫ (regProj (k := k) h ⊗ₘ regProj h')) ≫
        (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom) ⊵ₗ m :=
    (comp_actionHomLeft _ _ m).symm.trans (congrArg (· ⊵ₗ m) (Category.assoc _ _ _).symm)
  have h3 : ((regComul k G).f ⊵ₗ m ≫ (αₗ (regObj k G) (regObj k G) m).hom) ≫
      (regQ (k := k) h).app (regObj k G ⊙ₗ m) ≫ (regQ h').app m =
      (((regComul k G).f ≫ (regProj (k := k) h ⊗ₘ regProj h')) ≫
        (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom) ⊵ₗ m ≫ (λₗ m).hom :=
    (Category.assoc _ _ _).trans ((congrArg ((regComul k G).f ⊵ₗ m ≫ ·) h1).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (λₗ m).hom) h2)))
  have h4 : ((regComul k G).f ≫ (regProj (k := k) h ⊗ₘ regProj h')) ≫
      (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom = if h = h' then regProj h else 0 := by
    have h5 := regComul_regProj (k := k) h h'
    by_cases hh : h = h'
    · rw [if_pos hh] at h5 ⊢
      exact (congrArg (· ≫ (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom) h5).trans
        ((Category.assoc _ _ _).trans ((congrArg (regProj h ≫ ·) (Iso.inv_hom_id _)).trans
          (Category.comp_id _)))
    · rw [if_neg hh] at h5 ⊢
      exact (congrArg (· ≫ (λ_ (𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))).hom) h5).trans zero_comp
  refine h3.trans ((congrArg (fun f : regObj k G ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) =>
    f ⊵ₗ m ≫ (λₗ m).hom) h4).trans ?_)
  by_cases hh : h = h'
  · rw [if_pos hh, if_pos hh]
    rfl
  · rw [if_neg hh, if_neg hh, ActionLinear.zero_actionHomLeft k, zero_comp]
    rfl

/-- Naturality at the comultiplication of the functions on `G`: the entries of a row of the
twist are orthogonal idempotents. -/
theorem regEntry_twist_comp (g h h' : G) :
    regEntry (θ.app (regEnd k G M)) g h ≫ regEntry (θ.app (regEnd k G M)) g h' =
      if h = h' then regEntry (θ.app (regEnd k G M)) g h else 0 := by
  have hθ := twist_comm θ (centerMap k M (regComul k G) ≫
    (centerTensorIso k M (regCenter k G) (regCenter k G)).inv)
  rw [twist_tensor] at hθ
  ext m
  have hN := congrArg (fun f => (ModuleEnd.natTrans f).app m) hθ
  have key := comp_comp_comp_eq (J := (regJ (k := k) g).app m)
    (J₂ := (regJ (k := k) g).app (regObj k G ⊙ₗ m))
    (t := (ModuleEnd.natTrans (θ.app (regEnd k G M))).app m)
    (t₂ := (ModuleEnd.natTrans (θ.app (regEnd k G M))).app (regObj k G ⊙ₗ m))
    (Rt := regObj k G ⊴ₗ (ModuleEnd.natTrans (θ.app (regEnd k G M))).app m)
    (Q₂ := (regQ (k := k) h).app (regObj k G ⊙ₗ m)) (Qh := (regQ (k := k) h).app m)
    (Qh' := (regQ (k := k) h').app m)
    (Δ := (regComul k G).f ⊵ₗ m ≫ (αₗ (regObj k G) (regObj k G) m).hom)
    hN (regJ_app_regComul g m) (regComul_regQ_app h h' m)
    ((regQ (k := k) h).naturality ((ModuleEnd.natTrans (θ.app (regEnd k G M))).app m))
    ((regEntry (θ.app (regEnd k G M)) g h).naturality ((regJ (k := k) g).app m))
  refine key.trans ?_
  by_cases hh : h = h'
  · rw [if_pos hh, if_pos hh]
    rfl
  · rw [if_neg hh, if_neg hh]
    exact (congrArg ((regJ (k := k) g).app m ≫ ·) comp_zero).trans comp_zero

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- A left translation of the functions on `G`, acting on the module category, moves the
inclusions of the summands. -/
private theorem regJ_comp_regTransl (b g : G) :
    regJ (k := k) (M := M) g ≫ (curriedAction (VecG k (1 : mulCocycles₃ G kˣ)) M).map
      (regTransl (k := k) b).f = regJ (b * g) := by
  ext m
  exact (Category.assoc _ _ _).trans (congrArg ((λₗ m).inv ≫ ·)
    ((comp_actionHomLeft _ _ m).symm.trans (congrArg (· ⊵ₗ m) (regIncl_regTransl b g))))

omit [Preadditive M] [Linear k M] [ActionLinear k (VecG k (1 : mulCocycles₃ G kˣ)) M] in
/-- A left translation of the functions on `G`, acting on the module category, moves the
projections to the summands. -/
private theorem regTransl_comp_regQ (b h : G) :
    (curriedAction (VecG k (1 : mulCocycles₃ G kˣ)) M).map (regTransl (k := k) b).f ≫
      regQ (k := k) (M := M) (b * h) = regQ h := by
  ext m
  have h1 : (regTransl (k := k) b).f ≫ regProj (b * h) = regProj h := by
    rw [regTransl_regProj, inv_mul_cancel_left]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (λₗ m).hom)
    ((comp_actionHomLeft _ _ m).symm.trans (congrArg (· ⊵ₗ m) h1)))

omit [NatTrans.IsMonoidal θ] in
/-- Naturality at the left translations of the functions on `G`: the matrix of the twist is
invariant under left translations. -/
theorem regEntry_twist_transl (b g h : G) :
    regEntry (θ.app (regEnd k G M)) (b * g) (b * h) =
      regEntry (θ.app (regEnd k G M)) g h :=
  comp_comp_eq_of_comm (A := M ⥤ M) (regJ_comp_regTransl b g) (regTransl_comp_regQ b h)
    (congrArg ModuleEnd.natTrans (twist_comm θ (centerMap k M (regTransl (k := k) b))))

/-- Naturality at the braiding of the group algebra with the functions on `G`: each entry of
the twist on `regEnd` commutes with the action of `δ_x`, provided the twist on `adEnd` is an
isomorphism. -/
theorem regEntry_twist_app_single [IsIso (θ.app (adEnd k G M))] (g h x : G) (m : M) :
    (regEntry (θ.app (regEnd k G M)) g h).app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ (regEntry (θ.app (regEnd k G M)) g h).app m := by
  have hinv : (ModuleEnd.natTrans (inv (θ.app (adEnd k G M)))).app m ≫
      (ModuleEnd.natTrans (θ.app (adEnd k G M))).app m = 𝟙 (adObj k G ⊙ₗ m) := by
    rw [← NatTrans.comp_app, ← ModuleEnd.natTrans_comp, IsIso.inv_hom_id]
    rfl
  have key : adObj k G ⊴ₗ (regEntry (θ.app (regEnd k G M)) g h).app m =
      (regEntry (θ.app (regEnd k G M)) g h).app (adObj k G ⊙ₗ m) :=
    actionHomRight_entry_eq (centerAction (adCenter k G) (regObj k G) m).inv
      ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m)
      ((ModuleEnd.natTrans (inv (θ.app (adEnd k G M)))).app m)
      ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app (regObj k G ⊙ₗ m))
      ((ModuleEnd.natTrans (θ.app (regEnd k G M))).app m)
      ((ModuleEnd.natTrans (θ.app (regEnd k G M))).app (adObj k G ⊙ₗ m))
      ((regJ g).app m) ((regJ g).app (adObj k G ⊙ₗ m))
      ((regQ h).app m) ((regQ h).app (adObj k G ⊙ₗ m)) hinv
      (twist_centerBraid k θ (adCenter k G) (regCenter k G) m)
      (actionHomRight_regJ_centerAction_inv (adCenter k G) g m)
      (centerAction_inv_regQ (adCenter k G) h m)
      ((ModuleEnd.natTrans (θ.app (adEnd k G M))).naturality ((regJ (k := k) g).app m))
      ((regQ (k := k) (M := M) h).naturality
        ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m))
      ((regEntry (θ.app (regEnd k G M)) g h).naturality
        ((ModuleEnd.natTrans (θ.app (adEnd k G M))).app m)).symm
  exact eq_actionHomRight_of_retract (adIncl (k := k) x) (adProj x) (adIncl_adProj x)
    ((regEntry (θ.app (regEnd k G M)) g h).app m) _ _ key
    ((regEntry (θ.app (regEnd k G M)) g h).naturality (adIncl (k := k) x ⊵ₗ m)).symm

end Twist

omit [Fintype G] [DecidableEq G] in
/-- A natural endomorphism of the identity functor of `M` that commutes with the action of
the objects `δ_x` is a morphism of module functors, hence a scalar when the endomorphisms of
the unit of the dual category are scalars. -/
theorem exists_eq_smul_id_of_app_single
    (hE : ∀ f : 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ 𝟙_ _, ∃ c : k, f = c • 𝟙 _)
    (a : 𝟭 M ⟶ 𝟭 M)
    (ha : ∀ (x : G) (m : M), a.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) =
      single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ a.app m) :
    ∃ c : k, a = c • 𝟙 (𝟭 M) := by
  have h : ∀ (x : G) (m : M),
      δₗ (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)).toFunctor (single k 1 x) m ≫
        single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ a.app m =
      a.app (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≫
        δₗ (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)).toFunctor (single k 1 x) m :=
    fun x m => (Category.id_comp _).trans ((ha x m).symm.trans (Category.comp_id _).symm)
  obtain ⟨c, hc⟩ := hE (homOfSingle (F := 𝟙_ _) (F' := 𝟙_ _) a h)
  exact ⟨c, congrArg ModuleEnd.natTrans hc⟩

/-- A matrix of scalars indexed by a finite group whose rows are orthogonal idempotents with
sum `1`, which is invariant under left translations and satisfies
`c g (h * x⁻¹) = c (g * x) h`, is the identity matrix when the centre of the group is
trivial: the first row is the indicator of a central element. -/
theorem eq_ite_of_class_idempotents {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (c : G → G → k) (h1 : ∀ g, ∑ h, c g h = 1)
    (h2 : ∀ g h h', c g h * c g h' = if h = h' then c g h else 0)
    (h3 : ∀ b g h, c (b * g) (b * h) = c g h)
    (h4 : ∀ g h x, c g (h * x⁻¹) = c (g * x) h)
    (hG : ∀ z : G, (∀ x : G, x * z = z * x) → z = 1) (g h : G) :
    c g h = if g = h then 1 else 0 := by
  -- every entry is `0` or `1`
  have h01 : ∀ g h, c g h = 0 ∨ c g h = 1 := fun g h => by
    have e := h2 g h h
    rw [if_pos rfl] at e
    rcases eq_or_ne (c g h) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (e.trans (mul_one _).symm))
  -- every row has an entry `1`, and only one
  have hex : ∀ g, ∃ h, c g h = 1 := fun g => by
    by_contra hne
    have hz : ∀ h, c g h = 0 := fun h =>
      (h01 g h).resolve_right fun h' => hne ⟨h, h'⟩
    have e := h1 g
    rw [Finset.sum_eq_zero fun h _ => hz h] at e
    exact zero_ne_one e
  have huniq : ∀ g h h', c g h = 1 → c g h' = 1 → h = h' := fun g h h' e e' => by
    by_contra hne
    have e2 := h2 g h h'
    rw [e, e', if_neg hne, mul_one] at e2
    exact one_ne_zero e2
  -- the entry `1` of the row of `g` is at `g * u`, and `u` is central
  obtain ⟨u, hu⟩ := hex 1
  have hrow : ∀ g, c g (g * u) = 1 := fun g => by
    have e := h3 g 1 u
    rwa [mul_one, hu] at e
  have hcentral : ∀ x : G, x * u = u * x := fun x => by
    have e := h4 1 (u * x) x
    rw [mul_inv_cancel_right, one_mul, hu] at e
    exact huniq x _ _ (hrow x) e.symm
  have hu1 : u = 1 := hG u hcentral
  have hdiag : ∀ g, c g g = 1 := fun g => by
    have e := hrow g
    rwa [hu1, mul_one] at e
  split_ifs with hgh
  · rw [← hgh]
    exact hdiag g
  · exact (h01 g h).resolve_right fun e => hgh (huniq g g h (hdiag g) e)

omit [Fintype G] [DecidableEq G] in
/-- If the unit of the dual category is not zero, the identity transformation of the identity
functor of `M` is not zero. -/
theorem id_id_ne_zero
    (hM : 𝟙 (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) ≠ 0) :
    𝟙 (𝟭 M) ≠ 0 := fun h0 =>
  hM (ModuleEnd.natTrans_injective _ _ h0)

omit [Fintype G] [DecidableEq G] in
/-- If the unit of the dual category is not zero, acting by `δ_x` on some object gives an
object with non-zero identity. -/
theorem exists_id_single_action_ne_zero
    (hM : 𝟙 (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) ≠ 0) (x : G) :
    ∃ m : M, 𝟙 (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) ≠ 0 := by
  by_contra hcon
  have hcon : ∀ m : M, 𝟙 (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) = 0 :=
    fun m => by_contra fun h => hcon ⟨m, h⟩
  refine id_id_ne_zero (G := G) hM ?_
  ext m
  apply (actionLeft M (single k (1 : mulCocycles₃ G kˣ) x)).map_injective
  change single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ 𝟙 m = single k (1 : mulCocycles₃ G kˣ) x ⊴ₗ 0
  rw [actionHomRight_id, hcon m, ← zero_smul k (𝟙 m), ActionLinear.actionHomRight_smul,
    zero_smul]

/-- **The twist on the regular module endofunctor.** Let `θ` be a monoidal natural
automorphism of the identity functor of the dual category of a module category `M` over
`VecG k 1`. If the endomorphisms of the unit of the dual category are the scalars, `M` is not
zero and the centre of `G` is trivial, then `θ` is the identity on the module endofunctor of
the functions on `G`. -/
theorem twist_app_regEnd
    (hE : ∀ f : 𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶ 𝟙_ _, ∃ c : k, f = c • 𝟙 _)
    (hM : 𝟙 (𝟙_ (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) ≠ 0)
    (hG : ∀ z : G, (∀ x : G, x * z = z * x) → z = 1)
    (θ : 𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M) ⟶
      𝟭 (ModuleEnd k (VecG k (1 : mulCocycles₃ G kˣ)) M)) [NatTrans.IsMonoidal θ]
    [IsIso (θ.app (adEnd k G M))] :
    θ.app (regEnd k G M) = 𝟙 _ := by
  have hid : 𝟙 (𝟭 M) ≠ 0 := id_id_ne_zero (G := G) hM
  have inj : ∀ r s : k, r • 𝟙 (𝟭 M) = s • 𝟙 (𝟭 M) → r = s := by
    intro r s hrs
    by_contra hne
    have h0 : (r - s) • 𝟙 (𝟭 M) = 0 := by rw [sub_smul, hrs, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hid h
  have hsc : ∀ g h : G, ∃ r : k, regEntry (θ.app (regEnd k G M)) g h = r • 𝟙 (𝟭 M) :=
    fun g h => exists_eq_smul_id_of_app_single hE _
      (fun x m => regEntry_twist_app_single θ g h x m)
  choose c hc using hsc
  have h1 : ∀ g, ∑ h, c g h = 1 := by
    intro g
    apply inj
    rw [Finset.sum_smul, one_smul]
    exact (Finset.sum_congr rfl fun h _ => (hc g h).symm).trans (sum_regEntry_twist θ g)
  have h2 : ∀ g h h', c g h * c g h' = if h = h' then c g h else 0 := by
    intro g h h'
    apply inj
    have e := regEntry_twist_comp θ g h h'
    rw [hc g h, hc g h', Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at e
    rw [e]
    split_ifs
    · rfl
    · rw [zero_smul]
  have h3 : ∀ b g h, c (b * g) (b * h) = c g h := by
    intro b g h
    apply inj
    rw [← hc, ← hc, regEntry_twist_transl θ b g h]
  have h4 : ∀ g h x, c g (h * x⁻¹) = c (g * x) h := by
    intro g h x
    obtain ⟨m, hm⟩ := exists_id_single_action_ne_zero (G := G) hM x
    have e := regEntry_app_single (θ.app (regEnd k G M)) g h x m
    rw [hc g (h * x⁻¹), hc (g * x) h] at e
    simp only [NatTrans.app_smul, NatTrans.id_app, Functor.id_obj,
      ActionLinear.actionHomRight_smul, actionHomRight_id] at e
    by_contra hne
    have h0 : (c g (h * x⁻¹) - c (g * x) h) •
        𝟙 (single k (1 : mulCocycles₃ G kˣ) x ⊙ₗ m) = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hm h
  have hcv := eq_ite_of_class_idempotents c h1 h2 h3 h4 hG
  apply ModuleEnd.natTrans_injective
  rw [natTrans_eq_sum_regEntry]
  have hsum := sum_regQ_regJ (k := k) (G := G) (M := M)
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · rw [hc g g, hcv g g, if_pos rfl, one_smul, Category.id_comp]
  · intro h _ hne
    rw [hc g h, hcv g h, if_neg (Ne.symm hne), zero_smul, zero_comp, comp_zero]
  · intro h
    exact absurd (Finset.mem_univ g) h

end VecGModule

end TensorCat
