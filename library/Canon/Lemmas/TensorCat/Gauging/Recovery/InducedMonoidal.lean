/-
The induced-module equivalence is monoidal.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedModule
import Canon.Lemmas.TensorCat.Gauging.ModuleAction

/-!
# The induced-module functor is monoidal

Let `A` be the regular algebra in an equivariantization, whose half-braidings are the unit
constraints on the points, and let the `A`-modules carry a tensor product over `A`.  The
projection onto the diagonal summands identifies the tensor product over `A` of two induced
modules with the induced module of the tensor product.

## Main definitions

* `TensorCat.Gauging.RegularPoints.IsPointFlip`: the hypothesis on the half-braidings.
* `TensorCat.Gauging.RegularPoints.exists_coreMonoidal`: the monoidal structure.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}

namespace RegularPoints

open Equivariant (indFamily indMulHom indComulHom)

variable (P : RegularPoints T)

/-- The half-braidings of the regular algebra are the unit constraints on the points. -/
def IsPointFlip : Prop :=
  ∀ (X : Equivariant a) (x : G),
    P.point x ▷ X.obj ≫ (T.regularBraiding X).hom.1 =
      (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ P.point x

variable {P} (hP : P.IsPointFlip)

include hP in
omit [MonoidalPreadditive C] in
/-- A point acts on the right as it acts on the left. -/
@[reassoc]
theorem whiskerLeft_point_rightAction (M : Mod (Equivariant a) T.regularAlgebra.X) (x : G) :
    M.X.obj ◁ P.point x ≫ (T.regularRightAction M).1 = (ρ_ M.X.obj).hom ≫ P.pointAct M x := by
  have h : M.X.obj ◁ P.point x ≫ (T.regularBraiding M.X).inv.1 =
      (ρ_ M.X.obj).hom ≫ (λ_ M.X.obj).inv ≫ P.point x ▷ M.X.obj := by
    have e : (T.regularBraiding M.X).hom.1 ≫ (T.regularBraiding M.X).inv.1 = 𝟙 _ :=
      congrArg Subtype.val (T.regularBraiding M.X).hom_inv_id
    have h1 := hP M.X x
    calc M.X.obj ◁ P.point x ≫ (T.regularBraiding M.X).inv.1
        = (ρ_ _).hom ≫ (λ_ _).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv ≫ M.X.obj ◁ P.point x) ≫
            (T.regularBraiding M.X).inv.1 := by simp
      _ = (ρ_ _).hom ≫ (λ_ _).inv ≫ P.point x ▷ M.X.obj ≫
            (T.regularBraiding M.X).hom.1 ≫ (T.regularBraiding M.X).inv.1 := by
          rw [← h1]
          simp only [Category.assoc]
      _ = _ := by
          rw [e]
          exact congrArg ((ρ_ M.X.obj).hom ≫ (λ_ M.X.obj).inv ≫ ·) (Category.comp_id _)
  change M.X.obj ◁ P.point x ≫ (T.regularBraiding M.X).inv.1 ≫ act M = _
  rw [← Category.assoc, h]
  simp only [Category.assoc, point_whiskerRight_act, Iso.inv_hom_id_assoc]

variable [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal]
  (h : T.IsRelativeTensor inferInstance inferInstance)

include h in
omit [MonoidalPreadditive C] in
/-- A point acts on a relative tensor product through the first factor. -/
@[reassoc]
theorem proj_pointAct (M N : Mod (Equivariant a) T.regularAlgebra.X) (x : G) :
    (proj T M N).1 ≫ P.pointAct (M ⊗ N) x = P.pointAct M x ▷ N.X.obj ≫ (proj T M N).1 :=
  Bimod.comp_leftPoint_of_whiskerLeft (congrArg Subtype.val (h.2.1 M N)) _

include hP h in
omit [MonoidalPreadditive C] in
/-- The projection to a relative tensor product does not distinguish the actions of a point on
the two factors. -/
theorem pointAct_whiskerRight_proj (M N : Mod (Equivariant a) T.regularAlgebra.X) (x : G) :
    P.pointAct M x ▷ N.X.obj ≫ (proj T M N).1 =
      M.X.obj ◁ P.pointAct N x ≫ (proj T M N).1 := by
  obtain ⟨e, -⟩ := h.2.2 M N
  have e' := congrArg Subtype.val e
  have hr : Bimod.rightPoint (T.regularRightAction M).1 (P.point x) = P.pointAct M x := by
    rw [Bimod.rightPoint, whiskerLeft_point_rightAction hP, Iso.inv_hom_id_assoc]
  rw [← hr]
  exact Bimod.rightPoint_whiskerRight_comp (e'.trans (Category.assoc _ _ _)) _

include hP h in
/-- A morphism out of a product of two modules that does not distinguish the actions of the
points on the factors factors through the relative tensor product. -/
theorem exists_proj_desc_of_points {M N : Mod (Equivariant a) T.regularAlgebra.X}
    {Z : Equivariant a} (f : M.X ⊗ N.X ⟶ Z)
    (hf : ∀ x, P.pointAct M x ▷ N.X.obj ≫ f.1 = M.X.obj ◁ P.pointAct N x ≫ f.1) :
    ∃ f' : (M ⊗ N).X ⟶ Z, proj T M N ≫ f' = f := by
  obtain ⟨e, ⟨hc⟩⟩ := h.2.2 M N
  have hw : T.regularRightAction M ▷ N.X ≫ f =
      ((α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) ≫ f := by
    refine Equivariant.hom_ext ?_
    change (T.regularRightAction M).1 ▷ N.X.obj ≫ f.1 =
      ((α_ _ _ _).hom ≫ M.X.obj ◁ act N) ≫ f.1
    refine map_hom_ext_of_points P (tensorLeft M.X.obj ⋙ tensorRight N.X.obj) fun x => ?_
    change (M.X.obj ◁ P.point x) ▷ N.X.obj ≫ _ = (M.X.obj ◁ P.point x) ▷ N.X.obj ≫ _
    rw [← comp_whiskerRight_assoc, whiskerLeft_point_rightAction hP, comp_whiskerRight_assoc,
      hf x, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, point_whiskerRight_act,
      MonoidalCategory.whiskerLeft_comp_assoc, ← triangle_assoc]
  exact ⟨Cofork.IsColimit.desc hc f hw, Cofork.IsColimit.π_desc' hc _ _⟩

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]

/-- The projection onto the diagonal summands, between the tensor product of two induced
modules and the induced module. -/
noncomputable abbrev indMul (X Y : C) :
    (P.indModule X).X ⊗ (P.indModule Y).X ⟶ (P.indModule (X ⊗ Y)).X :=
  μ (Equivariant.indFunctor a) X Y

omit [DecidableEq G] [∀ g, (a.F g).Additive] [MonoidalPreadditive C] in
/-- The projection onto the diagonal summands on a summand. -/
theorem π_ι_indMulHom (X Y : C) (x : G) :
    indMulHom a X Y ≫ biproduct.π (indFamily a (X ⊗ Y)) x ≫
        biproduct.ι (indFamily a (X ⊗ Y)) x =
      (biproduct.π (indFamily a X) x ⊗ₘ biproduct.π (indFamily a Y) x) ≫
        μ (a.F x) X Y ≫ biproduct.ι (indFamily a (X ⊗ Y)) x := by
  rw [Equivariant.indMulHom_π_assoc]

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] in
/-- The projection onto the diagonal summands and the actions of the points. -/
theorem indMulHom_pointAct (X Y : C) (x : G) :
    indMulHom a X Y ≫ P.pointAct (P.indModule (X ⊗ Y)) x =
      P.pointAct (P.indModule X) x ▷ (⨁ indFamily a Y) ≫ indMulHom a X Y ∧
    indMulHom a X Y ≫ P.pointAct (P.indModule (X ⊗ Y)) x =
      (⨁ indFamily a X) ◁ P.pointAct (P.indModule Y) x ≫ indMulHom a X Y := by
  rw [P.pointAct_indModule, P.pointAct_indModule, P.pointAct_indModule]
  change indMulHom a X Y ≫ biproduct.π _ x ≫ biproduct.ι (indFamily a (X ⊗ Y)) x =
      (biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x) ▷ (⨁ indFamily a Y) ≫
        indMulHom a X Y ∧
    indMulHom a X Y ≫ biproduct.π _ x ≫ biproduct.ι (indFamily a (X ⊗ Y)) x =
      (⨁ indFamily a X) ◁ (biproduct.π (indFamily a Y) x ≫ biproduct.ι (indFamily a Y) x) ≫
        indMulHom a X Y
  rw [π_ι_indMulHom]
  constructor <;> refine biproduct.hom_ext _ _ fun y => ?_
  · simp only [Category.assoc, Equivariant.indMulHom_π, whiskerRight_comp_tensorHom_assoc]
    by_cases hy : x = y
    · subst hy
      rw [biproduct.ι_π_self, biproduct.ι_π_self, Category.comp_id, Category.comp_id]
    · rw [biproduct.ι_π_ne _ hy, biproduct.ι_π_ne _ hy, comp_zero, comp_zero, comp_zero,
        MonoidalPreadditive.zero_tensor, zero_comp]
  · simp only [Category.assoc, Equivariant.indMulHom_π, whiskerLeft_comp_tensorHom_assoc]
    by_cases hy : x = y
    · subst hy
      rw [biproduct.ι_π_self, biproduct.ι_π_self, Category.comp_id, Category.comp_id]
    · rw [biproduct.ι_π_ne _ hy, biproduct.ι_π_ne _ hy, comp_zero, comp_zero, comp_zero,
        MonoidalPreadditive.tensor_zero, zero_comp]

include hP h in
/-- The projection onto the diagonal summands factors through the tensor product over `A`. -/
theorem exists_proj_indMul (X Y : C) :
    ∃ f : (P.indModule X ⊗ P.indModule Y).X ⟶ (P.indModule (X ⊗ Y)).X,
      proj T (P.indModule X) (P.indModule Y) ≫ f = P.indMul X Y :=
  exists_proj_desc_of_points hP h _ fun x =>
    ((indMulHom_pointAct (P := P) X Y x).1.symm.trans (indMulHom_pointAct (P := P) X Y x).2)

/-- The comparison of the tensor product over `A` of two induced modules with the induced
module, in the equivariantization. -/
noncomputable def indTensorHom (X Y : C) :
    (P.indModule X ⊗ P.indModule Y).X ⟶ (P.indModule (X ⊗ Y)).X :=
  (exists_proj_indMul hP h X Y).choose

/-- The comparison after the projection. -/
@[reassoc]
theorem proj_indTensorHom (X Y : C) :
    proj T (P.indModule X) (P.indModule Y) ≫ indTensorHom hP h X Y = P.indMul X Y :=
  (exists_proj_indMul hP h X Y).choose_spec

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] in
/-- The inclusion of the diagonal summands and the actions of the points. -/
@[reassoc]
theorem pointAct_indComulHom (X Y : C) (x : G) :
    P.pointAct (P.indModule (X ⊗ Y)) x ≫ indComulHom a X Y =
      indComulHom a X Y ≫ P.pointAct (P.indModule X) x ▷ (⨁ indFamily a Y) := by
  rw [P.pointAct_indModule, P.pointAct_indModule]
  change (biproduct.π (indFamily a (X ⊗ Y)) x ≫ biproduct.ι _ x) ≫ indComulHom a X Y =
    indComulHom a X Y ≫
      (biproduct.π (indFamily a X) x ≫ biproduct.ι (indFamily a X) x) ▷ (⨁ indFamily a Y)
  refine biproduct.hom_ext' _ _ fun y => ?_
  rw [Equivariant.ι_indComulHom_assoc, tensorHom_comp_whiskerRight]
  by_cases hy : y = x
  · subst hy
    rw [Category.assoc, biproduct.ι_π_self_assoc, biproduct.ι_π_self_assoc,
      Equivariant.ι_indComulHom]
  · rw [Category.assoc, biproduct.ι_π_ne_assoc _ hy, biproduct.ι_π_ne_assoc _ hy, zero_comp,
      zero_comp, MonoidalPreadditive.zero_tensor, comp_zero]

include hP h in
/-- The projection to the diagonal summands, included back, does not change the projection to
the tensor product over `A`. -/
theorem indMulHom_indComulHom_proj (X Y : C) :
    indMulHom a X Y ≫ indComulHom a X Y ≫ (proj T (P.indModule X) (P.indModule Y)).1 =
      (proj T (P.indModule X) (P.indModule Y)).1 :=
  Equivariant.indMulHom_comp_indComulHom_comp_of_balanced a X Y _ fun x => by
    have := pointAct_whiskerRight_proj hP h (P.indModule X) (P.indModule Y) x
    rw [P.pointAct_indModule, P.pointAct_indModule] at this
    exact this

include hP h in
/-- The projection to the tensor product over `A` of two induced modules is an epimorphism in
`C`. -/
theorem epi_proj_indModule (X Y : C) :
    Epi (proj T (P.indModule X) (P.indModule Y)).1 := by
  obtain ⟨f, hf⟩ := exists_proj_indMul hP h X Y
  have hfv : (proj T (P.indModule X) (P.indModule Y)).1 ≫ f.1 = indMulHom a X Y :=
    congrArg Subtype.val hf
  have hid : f ≫ Equivariant.indComul a X Y ≫ proj T (P.indModule X) (P.indModule Y) = 𝟙 _ := by
    refine proj_hom_ext h _ _ ?_
    rw [reassoc_of% hf, Category.comp_id]
    exact Equivariant.hom_ext (indMulHom_indComulHom_proj hP h X Y)
  exact epi_of_epi_fac (f := f.1 ≫ indComulHom a X Y) (h := 𝟙 _)
    ((Category.assoc _ _ _).trans (congrArg Subtype.val hid))

/-- The comparison as an isomorphism of modules, with inverse the inclusion of the diagonal
summands followed by the projection. -/
noncomputable def indTensorIso (X Y : C) :
    P.indModule X ⊗ P.indModule Y ≅ P.indModule (X ⊗ Y) where
  hom := Mod.Hom.mk' (M := P.indModule X ⊗ P.indModule Y) (N := P.indModule (X ⊗ Y))
    (indTensorHom hP h X Y) <|
    P.smul_comp_of_pointAct (M := P.indModule X ⊗ P.indModule Y) (N := P.indModule (X ⊗ Y))
      (indTensorHom hP h X Y) fun x => by
      have h1 := congrArg Subtype.val (proj_indTensorHom hP h X Y)
      have := epi_proj_indModule hP h X Y
      rw [← cancel_epi (proj T (P.indModule X) (P.indModule Y)).1,
        reassoc_of% proj_pointAct (P := P) h]
      refine (congrArg (_ ≫ ·) h1).trans (Eq.trans ?_ (congrArg (· ≫ _) h1).symm |>.trans
        (Category.assoc _ _ _))
      exact (indMulHom_pointAct (P := P) X Y x).1.symm
  inv := Mod.Hom.mk' (M := P.indModule (X ⊗ Y)) (N := P.indModule X ⊗ P.indModule Y)
    (Equivariant.indComul a X Y ≫ proj T (P.indModule X) (P.indModule Y)) <|
    P.smul_comp_of_pointAct (M := P.indModule (X ⊗ Y)) (N := P.indModule X ⊗ P.indModule Y)
      (Equivariant.indComul a X Y ≫ proj T (P.indModule X) (P.indModule Y)) fun x => by
      change P.pointAct (P.indModule (X ⊗ Y)) x ≫ indComulHom a X Y ≫
          (proj T (P.indModule X) (P.indModule Y)).1 =
        (indComulHom a X Y ≫ (proj T (P.indModule X) (P.indModule Y)).1) ≫ _
      refine Eq.trans ?_ ((congrArg (indComulHom a X Y ≫ ·)
        (proj_pointAct (P := P) h _ _ x)).symm.trans (Category.assoc _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pointAct_indComulHom (P := P) X Y x)).trans (Category.assoc _ _ _))
  hom_inv_id := Mod.hom_ext _ _ <| proj_hom_ext h _ _ <| by
    change proj T (P.indModule X) (P.indModule Y) ≫ indTensorHom hP h X Y ≫
      Equivariant.indComul a X Y ≫ proj T (P.indModule X) (P.indModule Y) = _ ≫ 𝟙 _
    rw [proj_indTensorHom_assoc, Category.comp_id]
    exact Equivariant.hom_ext
      (indMulHom_indComulHom_proj hP h X Y)
  inv_hom_id := Mod.hom_ext _ _ <| by
    change (Equivariant.indComul a X Y ≫ proj T (P.indModule X) (P.indModule Y)) ≫
      indTensorHom hP h X Y = 𝟙 _
    refine ((Category.assoc _ _ _).trans
      (congrArg (Equivariant.indComul a X Y ≫ ·) (proj_indTensorHom hP h X Y))).trans ?_
    exact Equivariant.hom_ext (Equivariant.indComulHom_comp_indMulHom a X Y)

section Unit

open Equivariant (indPoint indCopoint)

/-- The regular algebra and the induced object of the unit object, in `C`, point by point. -/
noncomputable def unitHom : T.regularAlgebra.X.obj ⟶ ⨁ indFamily a (𝟙_ C) :=
  ∑ x, P.copoint x ≫ indPoint a x

/-- The inverse comparison of the regular algebra and the induced object of the unit object. -/
noncomputable def unitInv : (⨁ indFamily a (𝟙_ C)) ⟶ T.regularAlgebra.X.obj :=
  ∑ x, indCopoint a x ≫ P.point x

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [MonoidalPreadditive C]
  [∀ g, (a.F g).Additive] in
/-- The comparison on a point. -/
@[reassoc]
theorem point_unitHom (x : G) : P.point x ≫ P.unitHom = indPoint a x := by
  rw [unitHom, Preadditive.comp_sum, Finset.sum_eq_single x]
  · rw [← Category.assoc, P.point_copoint, if_pos rfl, Category.id_comp]
  · intro y _ hy
    rw [← Category.assoc, P.point_copoint, if_neg (Ne.symm hy), zero_comp]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [MonoidalPreadditive C]
  [∀ g, (a.F g).Additive] in
/-- The inverse comparison on a point. -/
@[reassoc]
theorem indPoint_unitInv (x : G) : indPoint a x ≫ P.unitInv = P.point x := by
  rw [unitInv, Preadditive.comp_sum, Finset.sum_eq_single x]
  · simp only [Equivariant.indPoint, Equivariant.indCopoint, Category.assoc,
      biproduct.ι_π_self_assoc, Functor.Monoidal.ε_η_assoc]
  · intro y _ hy
    simp only [Equivariant.indPoint, Equivariant.indCopoint, Category.assoc,
      biproduct.ι_π_ne_assoc _ (Ne.symm hy), zero_comp, comp_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [MonoidalPreadditive C] in
/-- The comparison is a morphism of equivariant objects. -/
theorem isHom_unitHom :
    Equivariant.IsHom T.regularAlgebra.X (Equivariant.ind a (𝟙_ C)) P.unitHom := fun g => by
  refine map_hom_ext_of_points P (a.F g) fun x => ?_
  change (a.F g).map (P.point x) ≫ (a.F g).map P.unitHom ≫ Equivariant.indHom a (𝟙_ C) g = _
  rw [← Functor.map_comp_assoc, point_unitHom, Equivariant.map_indPoint_comp_indHom]
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ P.unitHom) (P.map_point' g x))).trans (Category.assoc _ _ _)).symm
  exact congrArg (η (a.F g) ≫ ·) (point_unitHom (P := P) (g * x)).symm

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [MonoidalPreadditive C]
  [∀ g, (a.F g).Additive] in
/-- The comparisons are inverse to each other. -/
theorem unitHom_unitInv :
    P.unitHom ≫ P.unitInv = 𝟙 T.regularAlgebra.X.obj ∧
      P.unitInv ≫ P.unitHom = 𝟙 (⨁ indFamily a (𝟙_ C)) :=
  ⟨Bimod.hom_ext_of_points P.sum_copoint_point fun x => by
      rw [point_unitHom_assoc, indPoint_unitInv, Category.comp_id],
    Bimod.hom_ext_of_points (Equivariant.sum_indCopoint_comp_indPoint a) fun x => by
      rw [indPoint_unitInv_assoc, point_unitHom, Category.comp_id]⟩

/-- The regular module is the induced module of the unit object. -/
noncomputable def regularModuleIso :
    Mod.regular T.regularAlgebra.X ≅ P.indModule (𝟙_ C) :=
  let e₀ : T.regularAlgebra.X ≅ Equivariant.ind a (𝟙_ C) := Equivariant.isoMk
    { hom := P.unitHom
      inv := P.unitInv
      hom_inv_id := (unitHom_unitInv (P := P)).1
      inv_hom_id := (unitHom_unitInv (P := P)).2 } (isHom_unitHom (P := P))
  have hf : ∀ x, Bimod.leftPoint (MonObj.mul (X := T.regularAlgebra.X)).1 (P.point x) ≫
      P.unitHom = P.unitHom ≫ P.pointAct (P.indModule (𝟙_ C)) x := fun x => by
    rw [P.pointAct_indModule]
    change _ = P.unitHom ≫ biproduct.π (indFamily a (𝟙_ C)) x ≫ biproduct.ι _ x
    refine Bimod.hom_ext_of_points P.sum_copoint_point fun y => ?_
    rw [← Category.assoc (P.point y), Bimod.comp_leftPoint_mul P.point_mul, point_unitHom_assoc]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl, point_unitHom, Equivariant.indPoint, Category.assoc,
        biproduct.ι_π_self_assoc]
    · rw [if_neg hy, zero_comp, Equivariant.indPoint, Category.assoc,
        biproduct.ι_π_ne_assoc _ hy, zero_comp, comp_zero]
  have hg : ∀ x, P.pointAct (P.indModule (𝟙_ C)) x ≫ P.unitInv =
      P.unitInv ≫ Bimod.leftPoint (MonObj.mul (X := T.regularAlgebra.X)).1 (P.point x) := fun x => by
    rw [P.pointAct_indModule]
    change (biproduct.π (indFamily a (𝟙_ C)) x ≫ biproduct.ι _ x) ≫ P.unitInv = _
    refine Bimod.hom_ext_of_points (Equivariant.sum_indCopoint_comp_indPoint a) fun y => ?_
    rw [indPoint_unitInv_assoc, Bimod.comp_leftPoint_mul P.point_mul]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl, ← indPoint_unitInv (P := P) y, Equivariant.indPoint]
      simp
    · rw [if_neg hy, Equivariant.indPoint]
      simp [biproduct.ι_π_ne_assoc _ hy]
  { hom := Mod.Hom.mk' (M := Mod.regular T.regularAlgebra.X) (N := P.indModule (𝟙_ C)) e₀.hom
      (P.smul_comp_of_pointAct (M := Mod.regular T.regularAlgebra.X) (N := P.indModule (𝟙_ C))
        e₀.hom hf)
    inv := Mod.Hom.mk' (M := P.indModule (𝟙_ C)) (N := Mod.regular T.regularAlgebra.X) e₀.inv
      (P.smul_comp_of_pointAct (M := P.indModule (𝟙_ C)) (N := Mod.regular T.regularAlgebra.X)
        e₀.inv hg)
    hom_inv_id := Mod.hom_ext _ _ e₀.hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ e₀.inv_hom_id }

omit [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [MonoidalPreadditive C]
  [∀ g, (a.F g).Additive] in
/-- The comparison carries the unit of the algebra to the unit of the induction functor. -/
theorem one_unitHom :
    (MonObj.one (X := T.regularAlgebra.X)).1 ≫ P.unitHom = Equivariant.indUnitHom a := by
  rw [← P.sum_point, Preadditive.sum_comp, ← Equivariant.sum_indPoint]
  exact Finset.sum_congr rfl fun x _ => point_unitHom x

end Unit

section Coherence

omit [MonoidalPreadditive C] [HasFiniteBiproducts C] [∀ g, (a.F g).Additive] [DecidableEq G]
  [Preadditive C] in
/-- The projections are natural in the first variable. -/
theorem proj_whiskerRight {M M' : Mod (Equivariant a) T.regularAlgebra.X} (f : M ⟶ M')
    (N : Mod (Equivariant a) T.regularAlgebra.X) :
    proj T M N ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ proj T M' N :=
  (μ_natural_left (Mod.forget (D := Equivariant a) T.regularAlgebra.X) f N).symm

omit [MonoidalPreadditive C] [HasFiniteBiproducts C] [∀ g, (a.F g).Additive] [DecidableEq G]
  [Preadditive C] in
/-- The projections are natural in the second variable. -/
theorem proj_whiskerLeft (M : Mod (Equivariant a) T.regularAlgebra.X)
    {N N' : Mod (Equivariant a) T.regularAlgebra.X} (f : N ⟶ N') :
    proj T M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ proj T M N' :=
  (μ_natural_right (Mod.forget (D := Equivariant a) T.regularAlgebra.X) M f).symm

include hP h in
/-- The projection to the tensor product over `A` of two induced modules splits. -/
theorem exists_section_proj (X Y : C) :
    ∃ s, s ≫ proj T (P.indModule X) (P.indModule Y) = 𝟙 _ :=
  ⟨(indTensorIso hP h X Y).hom.hom ≫ Equivariant.indComul a X Y,
    (Category.assoc _ _ _).trans (congrArg Mod.Hom.hom (indTensorIso hP h X Y).hom_inv_id)⟩

include hP h in
/-- The tensorators are associative. -/
theorem associativity_ind (X Y Z : C) :
    ((indTensorIso hP h X Y).hom ▷ P.indModule Z ≫ (indTensorIso hP h (X ⊗ Y) Z).hom ≫
        P.indModuleFunctor.map (α_ X Y Z).hom).hom =
      ((α_ (P.indModule X) (P.indModule Y) (P.indModule Z)).hom ≫
        P.indModule X ◁ (indTensorIso hP h Y Z).hom ≫ (indTensorIso hP h X (Y ⊗ Z)).hom).hom := by
  obtain ⟨s, hs⟩ := exists_section_proj hP h X Y
  have : IsSplitEpi (proj T (P.indModule X) (P.indModule Y)) := ⟨⟨⟨s, hs⟩⟩⟩
  have : Epi (proj T (P.indModule X) (P.indModule Y) ▷ (P.indModule Z).X) :=
    (IsSplitEpi.mk' ⟨s ▷ _, by rw [← comp_whiskerRight, hs, id_whiskerRight]⟩ :
      IsSplitEpi _).epi
  let φ : P.indModule ((X ⊗ Y) ⊗ Z) ⟶ P.indModule (X ⊗ Y ⊗ Z) :=
    P.indModuleFunctor.map (α_ X Y Z).hom
  change ((indTensorIso hP h X Y).hom ▷ P.indModule Z ≫ (indTensorIso hP h (X ⊗ Y) Z).hom ≫
    φ).hom = _
  refine proj_hom_ext h _ _ ?_
  rw [← cancel_epi (proj T (P.indModule X) (P.indModule Y) ▷ (P.indModule Z).X)]
  simp only [Mod.comp_hom']
  rw [reassoc_of% proj_whiskerRight (indTensorIso hP h X Y).hom (P.indModule Z),
    ← comp_whiskerRight_assoc, reassoc_of% proj_associativity (T := T) (P.indModule X)
      (P.indModule Y) (P.indModule Z),
    reassoc_of% proj_whiskerLeft (P.indModule X) (indTensorIso hP h Y Z).hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine Eq.trans (congrArg (fun t => t ▷ (P.indModule Z).X ≫ _ ≫ _ ≫ _)
    (proj_indTensorHom hP h X Y)) ?_
  refine Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (proj_indTensorHom hP h (X ⊗ Y) Z)))) ?_
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ (P.indModule X).X ◁ t ≫ _)
    (proj_indTensorHom hP h Y Z)).symm
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ _ ≫ t) (proj_indTensorHom hP h X (Y ⊗ Z))).symm
  exact Functor.LaxMonoidal.associativity (Equivariant.indFunctor a) X Y Z

include hP h in
/-- The unit and the tensorators are unital on the left. -/
theorem left_unitality_ind (X : C)
    (e : 𝟙_ (Mod (Equivariant a) T.regularAlgebra.X) ≅ P.indModule (𝟙_ C))
    (he : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ e.hom.hom =
      ε (Equivariant.indFunctor a)) :
    (λ_ (P.indModule X)).hom = e.hom ▷ P.indModule X ≫ (indTensorIso hP h (𝟙_ C) X).hom ≫
      P.indModuleFunctor.map (λ_ X).hom := by
  refine Mod.hom_ext _ _ ?_
  have hl := Functor.LaxMonoidal.left_unitality
    (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (P.indModule X)
  let ε₀ : 𝟙_ (Equivariant a) ⟶ (𝟙_ (Mod (Equivariant a) T.regularAlgebra.X)).X :=
    ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X)
  have he' : ε₀ ≫ e.hom.hom = ε (Equivariant.indFunctor a) := he
  let q := ε₀ ▷ (P.indModule X).X ≫
    proj T (𝟙_ _) (P.indModule X)
  have hq : q ≫ (λ_ (P.indModule X)).hom.hom = (λ_ (P.indModule X).X).hom :=
    (Category.assoc _ _ _).trans hl.symm
  have : IsIso (λ_ (P.indModule X)).hom.hom :=
    inferInstanceAs (IsIso ((Mod.forget (D := Equivariant a) _).map (λ_ (P.indModule X)).hom))
  have : IsIso (q ≫ (λ_ (P.indModule X)).hom.hom) := hq ▸ inferInstance
  have : IsIso q := IsIso.of_isIso_comp_right q (λ_ (P.indModule X)).hom.hom
  let φ : P.indModule (𝟙_ C ⊗ X) ⟶ P.indModule X :=
    P.indModuleFunctor.map (λ_ X).hom
  change _ = (e.hom ▷ P.indModule X ≫ (indTensorIso hP h (𝟙_ C) X).hom ≫ φ).hom
  rw [← cancel_epi q, hq, Mod.comp_hom', Mod.comp_hom']
  simp only [q, Category.assoc]
  rw [reassoc_of% proj_whiskerRight e.hom (P.indModule X), ← comp_whiskerRight_assoc, he']
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (proj_indTensorHom hP h (𝟙_ C) X)))).symm
  exact Functor.LaxMonoidal.left_unitality (Equivariant.indFunctor a) X

include hP h in
/-- The unit and the tensorators are unital on the right. -/
theorem right_unitality_ind (X : C)
    (e : 𝟙_ (Mod (Equivariant a) T.regularAlgebra.X) ≅ P.indModule (𝟙_ C))
    (he : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ e.hom.hom =
      ε (Equivariant.indFunctor a)) :
    (ρ_ (P.indModule X)).hom = P.indModule X ◁ e.hom ≫ (indTensorIso hP h X (𝟙_ C)).hom ≫
      P.indModuleFunctor.map (ρ_ X).hom := by
  refine Mod.hom_ext _ _ ?_
  have hl := Functor.LaxMonoidal.right_unitality
    (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (P.indModule X)
  let ε₀ : 𝟙_ (Equivariant a) ⟶ (𝟙_ (Mod (Equivariant a) T.regularAlgebra.X)).X :=
    ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X)
  have he' : ε₀ ≫ e.hom.hom = ε (Equivariant.indFunctor a) := he
  let q := (P.indModule X).X ◁ ε₀ ≫
    proj T (P.indModule X) (𝟙_ _)
  have hq : q ≫ (ρ_ (P.indModule X)).hom.hom = (ρ_ (P.indModule X).X).hom :=
    (Category.assoc _ _ _).trans hl.symm
  have : IsIso (ρ_ (P.indModule X)).hom.hom :=
    inferInstanceAs (IsIso ((Mod.forget (D := Equivariant a) _).map (ρ_ (P.indModule X)).hom))
  have : IsIso (q ≫ (ρ_ (P.indModule X)).hom.hom) := hq ▸ inferInstance
  have : IsIso q := IsIso.of_isIso_comp_right q (ρ_ (P.indModule X)).hom.hom
  let φ : P.indModule (X ⊗ 𝟙_ C) ⟶ P.indModule X :=
    P.indModuleFunctor.map (ρ_ X).hom
  change _ = (P.indModule X ◁ e.hom ≫ (indTensorIso hP h X (𝟙_ C)).hom ≫ φ).hom
  rw [← cancel_epi q, hq, Mod.comp_hom', Mod.comp_hom']
  simp only [q, Category.assoc]
  rw [reassoc_of% proj_whiskerLeft (P.indModule X) e.hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, he']
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (proj_indTensorHom hP h X (𝟙_ C))))).symm
  exact Functor.LaxMonoidal.right_unitality (Equivariant.indFunctor a) X

end Coherence

include hP h in
/-- The induced-module functor has a monoidal structure, with tensorator the projection onto the
diagonal summands. -/
theorem exists_coreMonoidal :
    ∃ M : P.indModuleFunctor.CoreMonoidal,
      (∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫ (M.μIso X Y).hom.hom = P.indMul X Y) ∧
        ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫ M.εIso.hom.hom =
          ε (Equivariant.indFunctor a) := by
  obtain ⟨u, hu⟩ := h.1
  have hεv : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      (u.symm ≪≫ regularModuleIso (P := P)).hom.hom = ε (Equivariant.indFunctor a) := by
    rw [hu]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (MonObj.one (X := T.regularAlgebra.X) ≫ ·) (congrArg Mod.Hom.hom
      (u.hom_inv_id_assoc (regularModuleIso (P := P)).hom))).trans ?_
    exact Equivariant.hom_ext one_unitHom
  have hμ : ∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫
      (indTensorIso hP h X Y).hom.hom = P.indMul X Y := fun X Y => proj_indTensorHom hP h X Y
  refine ⟨
    { εIso := u.symm ≪≫ regularModuleIso
      μIso := indTensorIso hP h
      μIso_hom_natural_left := fun {X Y} f Z => Mod.hom_ext _ _ <| proj_hom_ext h _ _ ?_
      μIso_hom_natural_right := fun {X Y} Z f => Mod.hom_ext _ _ <| proj_hom_ext h _ _ ?_
      associativity := fun X Y Z => Mod.hom_ext _ _ ?_
      left_unitality := fun X => ?_
      right_unitality := fun X => ?_ }, hμ, hεv⟩
  · have e := μ_natural_left (Mod.forget (D := Equivariant a) T.regularAlgebra.X)
      (P.indModuleFunctor.map f) (P.indModule Z)
    refine ((reassoc_of% e) _).symm.trans ?_
    refine (congrArg (_ ≫ ·) (hμ Y Z)).trans ?_
    refine Eq.trans ?_ ((reassoc_of% hμ X Z) _).symm
    exact μ_natural_left (Equivariant.indFunctor a) f Z
  · have e := μ_natural_right (Mod.forget (D := Equivariant a) T.regularAlgebra.X)
      (P.indModule Z) (P.indModuleFunctor.map f)
    refine ((reassoc_of% e) _).symm.trans ?_
    refine (congrArg (_ ≫ ·) (hμ Z Y)).trans ?_
    refine Eq.trans ?_ ((reassoc_of% hμ Z X) _).symm
    exact μ_natural_right (Equivariant.indFunctor a) Z f
  · exact associativity_ind hP h X Y Z
  · exact left_unitality_ind hP h X _ hεv
  · exact right_unitality_ind hP h X _ hεv

end RegularPoints

end TensorCat.Gauging
