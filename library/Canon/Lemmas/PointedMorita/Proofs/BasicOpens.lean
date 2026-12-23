import Canon.Lemmas.InfinityCat.Proofs.MapsOverBaseChange
import Canon.Lemmas.PointedMorita.AlignedOpens
import Canon.Lemmas.PointedMorita.Proofs.BasicExtension

/-!
# Algebras on families of basic open boxes

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  An algebra on families of open subsets
whose values on aligned families of boxes depend on the families of cells only is a left Kan
extension from the aligned families of basic boxes to all families of basic boxes.

## Main results

* `FactorizationHomology.BoxTuple.isColimitOver_of_alignedOpens`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite

noncomputable section

namespace FactorizationHomology

/-- Functors with the same objects are equal if they are equal after a faithful functor. -/
theorem functor_eq_of_comp_eq {J C D : Type*} [Category* J] [Category* C] [Category* D] (T : C ⥤ D)
    [T.Faithful] {A B : J ⥤ C} (h₀ : ∀ j, A.obj j = B.obj j) (h : A ⋙ T = B ⋙ T) : A = B := by
  have key {a a' b b' : C} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
      (h : HEq (T.map f) (T.map g)) : HEq f g := by
    subst ha hb
    exact heq_of_eq (T.map_injective (eq_of_heq h))
  exact CategoryTheory.Functor.hext h₀ fun i j f => key (h₀ i) (h₀ j)
    (CategoryTheory.Functor.hcongr_hom h f)

instance {X : Type*} [TopologicalSpace X] : (OpenFam.index X).Faithful :=
  ⟨fun h => Subtype.ext h⟩

namespace BoxTuple

variable {n : ℕ} {K : Fin n → SimplexCategory} (s : ∀ d, Fin (K d).len → ℝ) {V X : SSet.{u}}
  {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q] {top : X ⟶ V}
  {p : X ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ)))} (sq : IsPullback top p q (OpenFam.proj _))
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ X} {N : nerve (CellFamily.{u} K) ⟶ V}

include sq in
/-- **Algebras on families of basic boxes are left Kan extensions from the aligned families**, if
their values on these depend on the families of cells only. -/
theorem isColimitOver_of_alignedOpens (hFp : F ≫ p = 𝟙 _)
    (hF : IsOperadMap (OpenFam.proj _) q (F ≫ top))
    (hN : CellFamily.IsAlgebra q (nerveMap CellFamily.IsBasic.ι ≫ N))
    (h : AreNaturallyEquivalentOver q (nerveMap (cellsOfOpens s) ≫ N)
      (nerveMap (opensWith IsAligned).ι ≫ F ≫ top))
    {U : OpenFam (ULift.{u} (Fin n → ℝ))} (hU : opensWith (IsBasic s) U)
    (hU' : ¬ opensWith (IsAligned ⊓ IsBasic s) U) : NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (opensWith (IsAligned ⊓ IsBasic s))
        (ComposableArrows.mk₀ U)) ≫ F) := by
  let e : (opensWith.{u} (IsBasic s)).FullSubcategory ⥤ BoxTuple n := boxesOf _ ⋙ ObjectProperty.ι _
  have hb b : IsBasic s (e.obj b) := ((boxesOf (IsBasic s)).obj b).property
  have he T (hT : IsBasic s T) : ∃ b, e.obj b = T := ⟨⟨opens T, T.box, fun _ => rfl, hT⟩,
    of_choose (Q' := (· = T)) _ ⟨T.box, fun _ => rfl, rfl⟩⟩
  have hι : e ⋙ toOpenFam n = ObjectProperty.ι _ := functor_eq_of_comp_eq (OpenFam.index _)
    (fun U => congrArg (OpenFam.mk U.obj.card) (funext U.property.choose_spec.1)) rfl
  have hY : (fun a : (opensWith.{u} (IsBasic s)).FullSubcategory =>
      opensWith (IsAligned ⊓ IsBasic s) a.obj) = IsAligned.inverseImage e :=
    funext fun a => propext ⟨fun h => of_choose a.property (opensWith_mono inf_le_left _ h),
      fun h => ⟨_, a.property.choose_spec.1, h, a.property.choose_spec.2⟩⟩
  refine (KanExtension.isColimitOver_cone_fullSubcategory_iff (opensWith_mono inf_le_right) F
    ⟨U, hU⟩).1 ?_
  rw [hY]
  refine isColimitOver_of_aligned e hb he hN sq ?_ (hq.isOperadMap_of_rho ?_ fun b j => ?_) ?_
    fun h => hU' ((congrFun hY ⟨U, hU⟩).mpr h)
  · rw [Category.assoc, hFp, hι, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ← Category.assoc F, hF.1]
    exact congrArg (fun G => nerveMap (G ⋙ OpenFam.index _)) hι.symm
  · obtain ⟨c, r, i, hir, -, _, hr⟩ := exists_toBox e he (hb b) j
    refine ⟨c, r, edge_eq_rho e hr, isCoCartesianEdge_of_comp_eq_id (indexOf.{u} e) hir, ?_⟩
    have hi : NFin.IsInertEdge ((OpenFam.proj _).app (op ⦋1⦌) (ComposableArrows.mk₁ r.hom)) :=
      cast (congrArg NFin.IsInertEdge ((edge_eq_rho e hr).symm.trans
        ((InfinityCat.nerveMap_app_mk₁ _ _).trans
          (InfinityCat.nerveMap_app_mk₁ (OpenFam.index _) r.hom).symm))) (NFin.isInertEdge_rho _ j)
    exact cast (congrArg (fun e => IsCoCartesianEdge q ((F ≫ top).app _ e))
      (InfinityCat.nerveMap_app_mk₁ _ _).symm) (hF.2 _ ⟨hi, isCoCartesianEdge_of_comp_eq_id
        (OpenFam.index _) (congrArg (fun f => f.hom) hir)⟩).2
  · let G : (IsAligned.inverseImage e).FullSubcategory ⥤
        (opensWith.{u} (IsAligned (n := n))).FullSubcategory :=
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) fun x =>
        ⟨_, x.obj.property.choose_spec.1, x.property⟩
    have hG : G ⋙ cellsOfOpens.{u} s = alignedCells e hb ⋙ ObjectProperty.ι _ :=
      functor_eq_of_comp_eq (CellFamily.index K) (fun x => congrArg (toCellFamily s).obj
        (ObjectProperty.FullSubcategory.ext (of_choose (Q' := (· = _)) (G.obj x).property
          ⟨_, x.obj.property.choose_spec.1, rfl⟩))) rfl
    have := CatTransfer.areNaturallyEquivalentOver_symm hq.isCoCartesianFibration
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap G) h)
    exact cast (congrArg (fun H => AreNaturallyEquivalentOver q _ (nerveMap H ≫ N)) hG) this

end BoxTuple

end FactorizationHomology
