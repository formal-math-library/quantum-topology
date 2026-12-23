/-
The induced objects as modules over the regular algebra of an equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.RegularPoints
import Canon.Lemmas.TensorCat.EquivariantFusion.InducedFunctor
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.ModEquivalence
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The category recovered from its equivariantization

Let `A` be the regular algebra in an equivariantization `C^G`, with its points.  A point acts on
an `A`-module by an idempotent of the underlying object; these idempotents are orthogonal, sum to
the identity and are moved by the structure morphisms.  The induced object `⊕_g T_g X` is an
`A`-module, the point of `g` acting by the projection to the summand of `g`, and this is an
equivalence from `C` to the category of `A`-modules when idempotents split in `C`.

## Main definitions

* `TensorCat.Gauging.RegularPoints.pointAct`: the idempotent by which a point acts.
* `TensorCat.Gauging.RegularPoints.indModule`: the induced object as a module.
* `TensorCat.Gauging.RegularPoints.indModuleFunctor`: the functor, an equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}

namespace RegularPoints

open Equivariant (indFamily indHom indMap indFunctor)

variable (P : RegularPoints T)

/-- The action of a module, in `C`. -/
noncomputable abbrev act (M : Mod (Equivariant a) T.regularAlgebra.X) :
    T.regularAlgebra.X.obj ⊗ M.X.obj ⟶ M.X.obj :=
  (ModObj.smul (M := T.regularAlgebra.X) (X := M.X)).1

/-- The idempotent of the underlying object of a module by which a point acts. -/
noncomputable def pointAct (M : Mod (Equivariant a) T.regularAlgebra.X) (x : G) : M.X.obj ⟶ M.X.obj :=
  Bimod.leftPoint (act M) (P.point x)

omit [DecidableEq G] [Preadditive C] [MonoidalPreadditive C] in
/-- The action of a module is associative, in `C`. -/
theorem mul_act (M : Mod (Equivariant a) T.regularAlgebra.X) :
    (MonObj.mul (X := T.regularAlgebra.X)).1 ▷ M.X.obj ≫ act M =
      (α_ _ _ _).hom ≫ T.regularAlgebra.X.obj ◁ act M ≫ act M :=
  congrArg Subtype.val (ModObj.mul_smul (M := T.regularAlgebra.X) M.X)

/-- The points act on a module by orthogonal idempotents. -/
@[reassoc]
theorem pointAct_comp (M : Mod (Equivariant a) T.regularAlgebra.X) (x y : G) :
    P.pointAct M x ≫ P.pointAct M y = if x = y then P.pointAct M x else 0 :=
  Bimod.leftPoint_comp_leftPoint_of_idempotents P.point_mul (mul_act M) x y

/-- The points act on a module by idempotents that sum to the identity. -/
theorem sum_pointAct (M : Mod (Equivariant a) T.regularAlgebra.X) :
    ∑ x, P.pointAct M x = 𝟙 M.X.obj :=
  Bimod.sum_leftPoint P.sum_point
    (congrArg Subtype.val (ModObj.one_smul (M := T.regularAlgebra.X) M.X))

omit [MonoidalPreadditive C] in
/-- The action on a module through a point. -/
@[reassoc]
theorem point_whiskerRight_act (M : Mod (Equivariant a) T.regularAlgebra.X) (x : G) :
    P.point x ▷ M.X.obj ≫ act M = (λ_ M.X.obj).hom ≫ P.pointAct M x :=
  Bimod.whiskerRight_comp_eq_leftPoint _ _

omit [MonoidalPreadditive C] in
/-- A morphism of modules commutes with the actions of the points. -/
@[reassoc]
theorem pointAct_naturality {M N : Mod (Equivariant a) T.regularAlgebra.X} (f : M ⟶ N) (x : G) :
    P.pointAct M x ≫ f.hom.1 = f.hom.1 ≫ P.pointAct N x :=
  Bimod.leftPoint_comp_hom (congrArg Subtype.val
    (IsModHom.smul_hom (A := T.regularAlgebra.X) (f := f.hom))) _

omit [MonoidalPreadditive C] in
/-- The structure morphisms of a module move the idempotents by left multiplication. -/
theorem map_pointAct (M : Mod (Equivariant a) T.regularAlgebra.X) (h x : G) :
    (a.F h).map (P.pointAct M x) ≫ (M.X.u h).hom =
      (M.X.u h).hom ≫ P.pointAct M (h * x) := by
  refine Bimod.map_leftPoint_comp (a.F h) (uA := (T.regularAlgebra.X.u h).hom) ?_
    (P.map_point' h x)
  have := (ModObj.smul (M := T.regularAlgebra.X) (X := M.X)).2 h
  exact this.trans (Category.assoc _ _ _)

include P in
/-- A morphism of the underlying objects that commutes with the points is a map of modules. -/
theorem smul_comp_of_pointAct {M N : Mod (Equivariant a) T.regularAlgebra.X} (f : M.X ⟶ N.X)
    (hf : ∀ x, P.pointAct M x ≫ f.1 = f.1 ≫ P.pointAct N x) :
    ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ≫ f =
      T.regularAlgebra.X ◁ f ≫ ModObj.smul (M := T.regularAlgebra.X) (X := N.X) :=
  Equivariant.hom_ext (Bimod.comp_hom_of_leftPoint P.sum_copoint_point hf)

include P in
omit [MonoidalPreadditive C] in
/-- Two morphisms out of the image of the algebra under an additive functor agree when they
agree on the points. -/
theorem map_hom_ext_of_points (F : C ⥤ C) [F.Additive] {Z : C}
    {f f' : F.obj T.regularAlgebra.X.obj ⟶ Z}
    (h : ∀ x, F.map (P.point x) ≫ f = F.map (P.point x) ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← F.map_id, ← P.sum_copoint_point]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc, h]

section Induced

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]

/-- The action on an induced object, in `C`: the coordinate at `x` and the projection to the
summand of `x`. -/
noncomputable def indActHom (X : C) :
    T.regularAlgebra.X.obj ⊗ (⨁ indFamily a X) ⟶ ⨁ indFamily a X :=
  ∑ x, P.copoint x ▷ (⨁ indFamily a X) ≫ (λ_ _).hom ≫
    biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x

omit [∀ g, (a.F g).Additive] in
/-- On an induced object a point acts by the projection to its summand. -/
@[reassoc]
theorem point_whiskerRight_indActHom (X : C) (x : G) :
    P.point x ▷ (⨁ indFamily a X) ≫ P.indActHom X =
      (λ_ _).hom ≫ biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x := by
  rw [indActHom, Preadditive.comp_sum, Finset.sum_eq_single x]
  · rw [← comp_whiskerRight_assoc, P.point_copoint, if_pos rfl, id_whiskerRight,
      Category.id_comp]
  · intro y _ hy
    rw [← comp_whiskerRight_assoc, P.point_copoint, if_neg (Ne.symm hy),
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalPreadditive C] in
/-- The action on an induced object is a morphism of equivariant objects. -/
theorem isHom_indActHom (X : C) :
    Equivariant.IsHom (T.regularAlgebra.X ⊗ Equivariant.ind a X) (Equivariant.ind a X)
      (P.indActHom X) := fun h => by
  change (a.F h).map (P.indActHom X) ≫ indHom a X h =
    (δ (a.F h) T.regularAlgebra.X.obj (⨁ indFamily a X) ≫
      ((T.regularAlgebra.X.u h).hom ⊗ₘ indHom a X h)) ≫ P.indActHom X
  simp only [indActHom, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => ?_
  rw [Equiv.coe_mulLeft, Category.assoc,
    tensorHom_def'_assoc, ← comp_whiskerRight_assoc, P.u_comp_copoint, comp_whiskerRight_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
    Equivariant.indHom_π_assoc, δ_natural_left_assoc,
    Functor.OplaxMonoidal.left_unitality_hom_assoc]
  simp only [Functor.map_comp, Category.assoc, Equivariant.map_ι_indHom]

/-- The induced object as a module over the regular algebra. -/
noncomputable def indModule (X : C) : Mod (Equivariant a) T.regularAlgebra.X where
  X := Equivariant.ind a X
  mod :=
    { smul := ⟨P.indActHom X, P.isHom_indActHom X⟩
      one_smul := Equivariant.hom_ext <| by
        change (MonObj.one (X := T.regularAlgebra.X)).1 ▷ (⨁ indFamily a X) ≫ P.indActHom X =
          (λ_ (⨁ indFamily a X)).hom
        rw [← P.sum_point, sum_whiskerRight, Preadditive.sum_comp]
        simp only [point_whiskerRight_indActHom]
        rw [← Preadditive.comp_sum, IsBilimit.total (biproduct.isBilimit (indFamily a X)),
          Category.comp_id]
      mul_smul := Equivariant.hom_ext <| by
        change (MonObj.mul (X := T.regularAlgebra.X)).1 ▷ (⨁ indFamily a X) ≫ P.indActHom X =
          (α_ _ _ _).hom ≫ T.regularAlgebra.X.obj ◁ P.indActHom X ≫ P.indActHom X
        rw [← cancel_epi (α_ _ _ _).inv, Iso.inv_hom_id_assoc]
        refine map_hom_ext_of_points P (tensorRight (T.regularAlgebra.X.obj ⊗ (⨁ indFamily a X)))
          fun x => ?_
        change P.point x ▷ _ ≫ _ = P.point x ▷ _ ≫ _
        rw [← whisker_exchange_assoc, P.point_whiskerRight_indActHom, leftUnitor_naturality_assoc,
          ← cancel_epi (λ_ _).inv, Iso.inv_hom_id_assoc]
        refine map_hom_ext_of_points P (tensorRight (⨁ indFamily a X)) fun y => ?_
        change P.point y ▷ _ ≫ _ = P.point y ▷ _ ≫ _
        rw [P.point_whiskerRight_indActHom_assoc,
          show P.point y ▷ (⨁ indFamily a X) ≫ (λ_ _).inv ≫
              P.point x ▷ _ ≫ (α_ _ _ _).inv ≫
                (MonObj.mul (X := T.regularAlgebra.X)).1 ▷ (⨁ indFamily a X) ≫ P.indActHom X =
            ((λ_ (𝟙_ C)).inv ≫ (P.point x ⊗ₘ P.point y) ≫
              (MonObj.mul (X := T.regularAlgebra.X)).1) ▷ (⨁ indFamily a X) ≫ P.indActHom X from by
            rw [tensorHom_def']; monoidal,
          P.point_mul]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, Iso.inv_hom_id_assoc, P.point_whiskerRight_indActHom,
            biproduct.ι_π_self_assoc]
        · rw [if_neg hxy, comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp,
            biproduct.ι_π_ne_assoc _ (Ne.symm hxy), zero_comp, comp_zero, comp_zero] }

/-- The points act on an induced module by the projections to the summands. -/
theorem pointAct_indModule (X : C) (x : G) :
    P.pointAct (P.indModule X) x =
      biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x := by
  change Bimod.leftPoint (P.indActHom X) (P.point x) = _
  rw [Bimod.leftPoint, P.point_whiskerRight_indActHom, Iso.inv_hom_id_assoc]

/-- The induced objects as a functor to the modules over the regular algebra. -/
noncomputable def indModuleFunctor : C ⥤ Mod (Equivariant a) T.regularAlgebra.X where
  obj := P.indModule
  map {X Y} f := Mod.Hom.mk' (M := P.indModule X) (N := P.indModule Y) (indMap a f)
    (P.smul_comp_of_pointAct (M := P.indModule X) (N := P.indModule Y) (indMap a f) fun x => by
      rw [pointAct_indModule, pointAct_indModule]
      change (biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x) ≫
          (biproduct.map fun g => (a.F g).map f) =
        (biproduct.map fun g => (a.F g).map f) ≫
          biproduct.π (indFamily a Y) x ≫ biproduct.ι (indFamily a Y) x
      rw [Category.assoc, biproduct.ι_map, biproduct.map_π_assoc])
  map_id X := Mod.hom_ext _ _ ((indFunctor a).map_id X)
  map_comp f f' := Mod.hom_ext _ _ ((indFunctor a).map_comp f f')

/-- The functor to the modules is additive. -/
instance indModuleFunctor_additive : P.indModuleFunctor.Additive where
  map_add {_ _ f f'} := Mod.hom_ext _ _ ((indFunctor a).map_add (f := f) (g := f'))

/-- The functor to the modules is faithful. -/
instance indModuleFunctor_faithful : P.indModuleFunctor.Faithful where
  map_injective h := (indFunctor a).map_injective (congrArg Mod.Hom.hom h)

/-- The functor to the modules is full: a morphism of induced modules is diagonal, and its
components are the translates of one morphism. -/
instance indModuleFunctor_full : P.indModuleFunctor.Full where
  map_surjective {X Y} f := by
    obtain ⟨F, hF⟩ : ∃ F : ⨁ indFamily a X ⟶ ⨁ indFamily a Y, F = f.hom.1 := ⟨_, rfl⟩
    have hcomm : ∀ x, (biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x) ≫ F =
        F ≫ biproduct.π (indFamily a Y) x ≫ biproduct.ι (indFamily a Y) x := fun x => by
      rw [← P.pointAct_indModule, ← P.pointAct_indModule, hF]
      exact P.pointAct_naturality f x
    have hequiv : ∀ h, (a.F h).map F ≫ indHom a Y h = indHom a X h ≫ F := fun h => by
      rw [hF]
      exact f.hom.2 h
    obtain ⟨φ, hφ⟩ := (a.F 1).map_surjective
      (biproduct.ι (indFamily a X) 1 ≫ F ≫ biproduct.π (indFamily a Y) 1)
    have key : ∀ g z, z = g * 1 → biproduct.ι (indFamily a X) z ≫ F ≫
        biproduct.π (indFamily a Y) z = (a.F z).map φ := by
      rintro g z rfl
      have h1 := (a.γ g 1).hom.naturality φ
      simp only [Functor.comp_map] at h1
      rw [← cancel_epi ((a.γ g 1).hom.app X), ← h1, hφ, ← Equivariant.map_ι_indHom_assoc,
        ← reassoc_of% hequiv g, Equivariant.indHom_π, Functor.map_comp, Functor.map_comp,
        Category.assoc, Category.assoc]
    refine ⟨φ, Mod.hom_ext _ _ (Equivariant.hom_ext ?_)⟩
    change (biproduct.map fun g => (a.F g).map φ) = f.hom.1
    rw [← hF]
    refine biproduct.hom_ext _ _ fun g => ?_
    calc (biproduct.map fun g => (a.F g).map φ) ≫ biproduct.π (indFamily a Y) g
        = (biproduct.π (indFamily a X) g ≫ biproduct.ι (indFamily a X) g) ≫ F ≫
            biproduct.π (indFamily a Y) g := by
          rw [biproduct.map_π, Category.assoc, key g g (mul_one g).symm]
      _ = F ≫ biproduct.π (indFamily a Y) g := by
          rw [← Category.assoc, hcomm g, Category.assoc, Category.assoc, biproduct.ι_π_self,
            Category.comp_id]

/-- Every module is induced when idempotents split: from the image of the idempotent by which
the point of the unit element acts. -/
instance indModuleFunctor_essSurj [IsIdempotentComplete C] : P.indModuleFunctor.EssSurj where
  mem_essImage M := by
    have hpp : P.pointAct M 1 ≫ P.pointAct M 1 = P.pointAct M 1 := by
      rw [pointAct_comp, if_pos rfl]
    obtain ⟨Y, i, r, hir, hri⟩ :=
      IsIdempotentComplete.idempotents_split M.X.obj (P.pointAct M 1) hpp
    have K1 : ∀ g, (a.F g).map (P.pointAct M 1) ≫ (M.X.u g).hom =
        (M.X.u g).hom ≫ P.pointAct M g := fun g => by rw [P.map_pointAct, mul_one]
    have K3 : ∀ g, ((a.F g).map i ≫ (M.X.u g).hom) ≫ P.pointAct M g =
        (a.F g).map i ≫ (M.X.u g).hom := fun g => by
      rw [Category.assoc, ← K1 g, ← Functor.map_comp_assoc, ← hri, ← Category.assoc, hir,
        Category.id_comp]
    have K4 : ∀ g, P.pointAct M g ≫ (M.X.u g).inv ≫ (a.F g).map r =
        (M.X.u g).inv ≫ (a.F g).map r := fun g => by
      have h : P.pointAct M g ≫ (M.X.u g).inv =
          (M.X.u g).inv ≫ (a.F g).map (P.pointAct M 1) := by
        rw [← cancel_mono (M.X.u g).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, K1 g, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h, ← Functor.map_comp, ← hri, Category.assoc, hir, Category.comp_id]
    obtain ⟨H, hH⟩ : ∃ H : ⨁ indFamily a Y ⟶ M.X.obj,
        H = biproduct.desc fun g => (a.F g).map i ≫ (M.X.u g).hom := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : M.X.obj ⟶ ⨁ indFamily a Y,
        K = biproduct.lift fun g => (M.X.u g).inv ≫ (a.F g).map r := ⟨_, rfl⟩
    have hιH : ∀ g, biproduct.ι (indFamily a Y) g ≫ H = (a.F g).map i ≫ (M.X.u g).hom :=
      fun g => by rw [hH, biproduct.ι_desc]
    have hKπ : ∀ g, K ≫ biproduct.π (indFamily a Y) g = (M.X.u g).inv ≫ (a.F g).map r :=
      fun g => by rw [hK, biproduct.lift_π]
    have hHK : H ≫ K = 𝟙 _ := by
      refine biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun h => ?_
      rw [Category.assoc, Category.assoc, hKπ, reassoc_of% hιH g, Category.comp_id]
      by_cases hgh : g = h
      · subst hgh
        rw [Iso.hom_inv_id_assoc, ← Functor.map_comp, hir, CategoryTheory.Functor.map_id,
          biproduct.ι_π_self]
      · rw [biproduct.ι_π_ne _ hgh, ← Category.assoc, ← K3 g, ← K4 h]
        simp only [Category.assoc]
        rw [P.pointAct_comp_assoc, if_neg hgh, zero_comp, comp_zero, comp_zero]
    have hKH : K ≫ H = 𝟙 _ := by
      calc K ≫ H = K ≫ (∑ g, biproduct.π (indFamily a Y) g ≫ biproduct.ι (indFamily a Y) g) ≫
            H := by rw [IsBilimit.total (biproduct.isBilimit (indFamily a Y)), Category.id_comp]
        _ = ∑ g, P.pointAct M g := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Category.assoc, hιH, reassoc_of% hKπ g, ← Functor.map_comp_assoc, hri, K1 g,
              Iso.inv_hom_id_assoc]
        _ = 𝟙 _ := P.sum_pointAct M
    have hcomm : ∀ g, P.pointAct (P.indModule Y) g ≫ H = H ≫ P.pointAct M g := fun g => by
      rw [P.pointAct_indModule]
      change (biproduct.π (indFamily a Y) g ≫ biproduct.ι (indFamily a Y) g) ≫ H =
        H ≫ P.pointAct M g
      refine biproduct.hom_ext' _ _ fun h => ?_
      rw [Category.assoc, reassoc_of% hιH h]
      by_cases hgh : h = g
      · subst hgh
        rw [biproduct.ι_π_self_assoc, ← Category.assoc, K3]
        exact hιH h
      · rw [biproduct.ι_π_ne_assoc _ hgh, zero_comp, ← Category.assoc, ← K3 h, Category.assoc,
          pointAct_comp, if_neg hgh, comp_zero]
    have hHom : Equivariant.IsHom (Equivariant.ind a Y) M.X H := by
      rw [hH]
      exact Equivariant.isHom_indLift i
    let e : Equivariant.ind a Y ≅ M.X := Equivariant.isoMk ⟨H, K, hHK, hKH⟩ hHom
    let f : P.indModule Y ⟶ M :=
      Mod.Hom.mk' (M := P.indModule Y) (N := M) e.hom (P.smul_comp_of_pointAct (M := P.indModule Y) (N := M) e.hom hcomm)
    have hcomm' : ∀ g, P.pointAct M g ≫ K = K ≫ P.pointAct (P.indModule Y) g := fun g => by
      have h1 := hcomm g
      obtain ⟨p, hp⟩ : ∃ p : ⨁ indFamily a Y ⟶ ⨁ indFamily a Y,
          p = P.pointAct (P.indModule Y) g := ⟨_, rfl⟩
      rw [← hp] at h1 ⊢
      change P.pointAct M g ≫ K = K ≫ p
      calc P.pointAct M g ≫ K = (K ≫ H) ≫ P.pointAct M g ≫ K := by rw [hKH, Category.id_comp]
        _ = K ≫ (H ≫ P.pointAct M g) ≫ K := by simp only [Category.assoc]
        _ = K ≫ (p ≫ H) ≫ K := congrArg (fun t => K ≫ t ≫ K) h1.symm
        _ = _ := by rw [Category.assoc, hHK, Category.comp_id]
    let f' : M ⟶ P.indModule Y := Mod.Hom.mk' (M := M) (N := P.indModule Y) e.inv
      (P.smul_comp_of_pointAct (M := M) (N := P.indModule Y) e.inv hcomm')
    exact ⟨Y, ⟨⟨f, f', Mod.hom_ext _ _ e.hom_inv_id, Mod.hom_ext _ _ e.inv_hom_id⟩⟩⟩

end Induced

end RegularPoints

end TensorCat.Gauging
