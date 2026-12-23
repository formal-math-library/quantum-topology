/-
The trivial component of the bimodules over the algebra of functions on the group.
-/
import Canon.Lemmas.TensorCat.EquivariantFusion.BimoduleGrading
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The trivial component of the bimodules over the algebra of functions

Let `T` be an action of a finite group `G` on a monoidal category `C`, as in
`TensorCat.Equivariant.funAlg`. The induced objects are bimodules over the algebra of functions
on `G` in the equivariantization, and the functor `C ⥤ BimodCatB (funAlg T)` so obtained is
monoidal, full and faithful. Its values are the bimodules on which each point acts in the same
way on the left and on the right; when idempotents split in `C`, every such bimodule is
isomorphic to a value. Hence `C` is tensor equivalent to the component of degree `1` of the
grading of the bimodules by `G`.

* `TensorCat.Equivariant.bimodFunctor T`: the functor, with its monoidal structure
  `TensorCat.Equivariant.bimodFunctorMonoidal`.
* `TensorCat.Equivariant.bimodFunctor_full`.
* `TensorCat.Equivariant.gradeProj_bimodFunctor_obj`,
  `TensorCat.Equivariant.exists_bimodFunctor_obj_iso`: its essential image.
* `TensorCat.Equivariant.isTensorEquivalent_component_one`: `C` is tensor equivalent to the
  component of degree `1`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] (T : GroupAction G C)
  [∀ g, (T.F g).Additive]

/-- The functor from `C` to the bimodules over the algebra of functions on the group, with
values the induced objects. -/
noncomputable abbrev bimodFunctor : C ⥤ BimodCatB (funAlg T) :=
  BimodCatB.laxFunctor (indFunctor T)

/-- On an induced object the points act on the left by the projections onto the summands. -/
theorem lproj_bimodFunctor_obj (Y : C) (g : G) :
    lproj ((bimodFunctor T).obj Y) g =
      biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g := by
  change (λ_ (⨁ indFamily T Y)).inv ≫ indPoint T g ▷ (⨁ indFamily T Y) ≫
    indMulHom T (𝟙_ C) Y ≫ (biproduct.map fun x => (T.F x).map (λ_ Y).hom) = _
  rw [indPoint_whiskerRight_comp, Iso.inv_hom_id_assoc]

/-- On an induced object the points act on the right by the projections onto the summands. -/
theorem rproj_bimodFunctor_obj (Y : C) (g : G) :
    rproj ((bimodFunctor T).obj Y) g =
      biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g := by
  change (ρ_ (⨁ indFamily T Y)).inv ≫ (⨁ indFamily T Y) ◁ indPoint T g ≫
    indMulHom T Y (𝟙_ C) ≫ (biproduct.map fun x => (T.F x).map (ρ_ Y).hom) = _
  rw [whiskerLeft_indPoint_comp, Iso.inv_hom_id_assoc]

/-- The induced objects have degree `1`. -/
theorem gradeProj_bimodFunctor_obj (Y : C) :
    gradeProj ((bimodFunctor T).obj Y) 1 = 𝟙 ((bimodFunctor T).obj Y) :=
  Bimod.hom_ext _ _ (Subtype.ext (gradeProj_val_of_lproj_eq_rproj _ fun g => by
    rw [mul_one, lproj_bimodFunctor_obj, rproj_bimodFunctor_obj]))

/-- The functor to the bimodules over the algebra of functions is full: a map of bimodules
between induced objects is diagonal, and its components are the translates of one morphism. -/
instance bimodFunctor_full : (bimodFunctor T).Full where
  map_surjective {X Y} f := by
    obtain ⟨F, hF⟩ : ∃ F : ⨁ indFamily T X ⟶ ⨁ indFamily T Y, F = f.hom.1 := ⟨_, rfl⟩
    have hcomm : ∀ g, (biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ≫ F =
        F ≫ biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g := fun g => by
      rw [← lproj_bimodFunctor_obj, ← lproj_bimodFunctor_obj, hF]
      exact lproj_comp_hom f g
    have hequiv : ∀ h, (T.F h).map F ≫ indHom T Y h = indHom T X h ≫ F := fun h => by
      rw [hF]
      exact f.hom.2 h
    obtain ⟨φ, hφ⟩ := (T.F 1).map_surjective
      (biproduct.ι (indFamily T X) 1 ≫ F ≫ biproduct.π (indFamily T Y) 1)
    have key : ∀ g z, z = g * 1 → biproduct.ι (indFamily T X) z ≫ F ≫
        biproduct.π (indFamily T Y) z = (T.F z).map φ := by
      rintro g z rfl
      have h1 := (T.γ g 1).hom.naturality φ
      simp only [Functor.comp_map] at h1
      rw [← cancel_epi ((T.γ g 1).hom.app X), ← h1, hφ, ← map_ι_indHom_assoc,
        ← reassoc_of% hequiv g, indHom_π, Functor.map_comp, Functor.map_comp, Category.assoc,
        Category.assoc]
    refine ⟨φ, Bimod.hom_ext _ _ (Subtype.ext ?_)⟩
    change (biproduct.map fun g => (T.F g).map φ) = f.hom.1
    rw [← hF]
    refine biproduct.hom_ext _ _ fun g => ?_
    calc (biproduct.map fun g => (T.F g).map φ) ≫ biproduct.π (indFamily T Y) g
        = (biproduct.π (indFamily T X) g ≫ biproduct.ι (indFamily T X) g) ≫ F ≫
            biproduct.π (indFamily T Y) g := by
          rw [biproduct.map_π, Category.assoc, key g g (mul_one g).symm]
      _ = F ≫ biproduct.π (indFamily T Y) g := by
          rw [← Category.assoc, hcomm g, Category.assoc, Category.assoc, biproduct.ι_π_self,
            Category.comp_id]

/-- A bimodule of degree `1` over the algebra of functions is isomorphic to an induced object,
when idempotents split in `C`: to the induced object of the image of the idempotent by which
the point of the unit element acts. -/
theorem exists_bimodFunctor_obj_iso [IsIdempotentComplete C] (M : BimodCatB (funAlg T))
    (hM : gradeProj M 1 = 𝟙 M) : ∃ Y : C, Nonempty ((bimodFunctor T).obj Y ≅ M) := by
  classical
  have hpp : lproj M 1 ≫ lproj M 1 = lproj M 1 := by rw [lproj_comp_lproj, if_pos rfl]
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split M.X.obj (lproj M 1) hpp
  have K1 : ∀ g, (T.F g).map (lproj M 1) ≫ (M.X.u g).hom = (M.X.u g).hom ≫ lproj M g :=
    fun g => by
    have h := map_lproj_comp M g 1
    rwa [mul_one] at h
  have K2 : ∀ g, rproj M g = lproj M g := fun g => by
    have h := lproj_eq_rproj_of_gradeProj M (congrArg (fun f : M ⟶ M => f.hom.1) hM) g
    rw [mul_one] at h
    exact h.symm
  have K3 : ∀ g, ((T.F g).map i ≫ (M.X.u g).hom) ≫ lproj M g =
      (T.F g).map i ≫ (M.X.u g).hom := fun g => by
    rw [Category.assoc, ← K1 g, ← Functor.map_comp_assoc, ← hri, ← Category.assoc, hir,
      Category.id_comp]
  have K4 : ∀ g, lproj M g ≫ (M.X.u g).inv ≫ (T.F g).map r =
      (M.X.u g).inv ≫ (T.F g).map r := fun g => by
    have h : lproj M g ≫ (M.X.u g).inv = (M.X.u g).inv ≫ (T.F g).map (lproj M 1) := by
      rw [← cancel_mono (M.X.u g).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc, K1 g, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, ← Functor.map_comp, ← hri, Category.assoc, hir, Category.comp_id]
  obtain ⟨H, hH⟩ : ∃ H : ⨁ indFamily T Y ⟶ M.X.obj,
      H = biproduct.desc fun g => (T.F g).map i ≫ (M.X.u g).hom := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : M.X.obj ⟶ ⨁ indFamily T Y,
      K = biproduct.lift fun g => (M.X.u g).inv ≫ (T.F g).map r := ⟨_, rfl⟩
  have hιH : ∀ g, biproduct.ι (indFamily T Y) g ≫ H = (T.F g).map i ≫ (M.X.u g).hom :=
    fun g => by rw [hH, biproduct.ι_desc]
  have hKπ : ∀ g, K ≫ biproduct.π (indFamily T Y) g = (M.X.u g).inv ≫ (T.F g).map r :=
    fun g => by rw [hK, biproduct.lift_π]
  have hHK : H ≫ K = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun h => ?_
    rw [Category.assoc, Category.assoc, hKπ, reassoc_of% hιH g, Category.comp_id]
    by_cases hgh : g = h
    · subst hgh
      rw [Iso.hom_inv_id_assoc, ← Functor.map_comp, hir, CategoryTheory.Functor.map_id,
        biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ hgh]
      calc (T.F g).map i ≫ (M.X.u g).hom ≫ (M.X.u h).inv ≫ (T.F h).map r
          = (((T.F g).map i ≫ (M.X.u g).hom) ≫ lproj M g) ≫ lproj M h ≫ (M.X.u h).inv ≫
              (T.F h).map r := by rw [K3 g, K4 h, Category.assoc]
        _ = ((T.F g).map i ≫ (M.X.u g).hom) ≫ (lproj M g ≫ lproj M h) ≫ (M.X.u h).inv ≫
              (T.F h).map r := by simp only [Category.assoc]
        _ = 0 := by rw [lproj_comp_lproj, if_neg hgh, zero_comp, comp_zero]
  have hKH : K ≫ H = 𝟙 _ := by
    calc K ≫ H = K ≫ (∑ g, biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g) ≫
          H := by rw [IsBilimit.total (biproduct.isBilimit (indFamily T Y)), Category.id_comp]
      _ = ∑ g, lproj M g := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Category.assoc, hιH, reassoc_of% hKπ g, ← Functor.map_comp_assoc, hri, K1 g,
            Iso.inv_hom_id_assoc]
      _ = 𝟙 _ := sum_lproj M
  have hcomm : ∀ g, (biproduct.π (indFamily T Y) g ≫ biproduct.ι (indFamily T Y) g) ≫ H =
      H ≫ lproj M g := fun g => by
    refine biproduct.hom_ext' _ _ fun h => ?_
    rw [reassoc_of% hιH h, Category.assoc, hιH]
    by_cases hgh : h = g
    · subst hgh
      rw [biproduct.ι_π_self_assoc, ← Category.assoc, K3]
    · rw [biproduct.ι_π_ne_assoc _ hgh, zero_comp, ← Category.assoc, ← K3 h, Category.assoc,
        lproj_comp_lproj, if_neg hgh, comp_zero]
  have hl : actL ((bimodFunctor T).obj Y) ≫ H = (⨁ indFamily T (𝟙_ C)) ◁ H ≫ actL M :=
    Bimod.comp_hom_of_leftPoint (sum_indCopoint_comp_indPoint T) fun g =>
      (congrArg (· ≫ H) (lproj_bimodFunctor_obj T Y g)).trans (hcomm g)
  have hr : actR ((bimodFunctor T).obj Y) ≫ H = H ▷ (⨁ indFamily T (𝟙_ C)) ≫ actR M :=
    Bimod.comp_hom_of_rightPoint (sum_indCopoint_comp_indPoint T) fun g =>
      (congrArg (· ≫ H) (rproj_bimodFunctor_obj T Y g)).trans
        ((hcomm g).trans (congrArg (H ≫ ·) (K2 g).symm))
  have hHom : IsHom (ind T Y) M.X H := by
    rw [hH]
    exact isHom_indLift i
  exact ⟨Y, ⟨Bimod.isoOfIso (isoMk ⟨H, K, hHK, hKH⟩ hHom) (Subtype.ext hl) (Subtype.ext hr)⟩⟩

section Monoidal

variable [HasCoequalizers (Equivariant T)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Equivariant T, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection onto the diagonal summands of the tensor product of two induced objects
does not change the projection onto their tensor product over the algebra of functions. -/
theorem indMulHom_comp_indComulHom_comp_tensorπHom (X Y : C) :
    indMulHom T X Y ≫ indComulHom T X Y ≫
        tensorπHom ((bimodFunctor T).obj X) ((bimodFunctor T).obj Y) =
      tensorπHom ((bimodFunctor T).obj X) ((bimodFunctor T).obj Y) :=
  indMulHom_comp_indComulHom_comp_of_balanced T X Y _ fun g =>
    (congrArg (fun f => f ▷ (⨁ indFamily T Y) ≫
        tensorπHom ((bimodFunctor T).obj X) ((bimodFunctor T).obj Y))
      (rproj_bimodFunctor_obj T X g).symm).trans
    ((rproj_whiskerRight_comp_tensorπHom ((bimodFunctor T).obj X) ((bimodFunctor T).obj Y) g).trans
      (congrArg (fun f => (⨁ indFamily T X) ◁ f ≫
        tensorπHom ((bimodFunctor T).obj X) ((bimodFunctor T).obj Y))
      (lproj_bimodFunctor_obj T Y g)))

/-- The functor to the bimodules over the algebra of functions is monoidal: the comparison map
from the tensor product over the algebra of two induced objects to the induced object of the
tensor product is an isomorphism, with inverse the inclusion of the diagonal summands. -/
noncomputable instance bimodFunctorMonoidal : (bimodFunctor T).Monoidal :=
  (BimodCatB.laxFunctorCoreMonoidal (indFunctor T) (indComul T)
    (fun X Y => Subtype.ext (indComulHom_comp_indMulHom T X Y))
    (fun X Y => Subtype.ext (indMulHom_comp_indComulHom_comp_tensorπHom T X Y))).toMonoidal

variable (k : Type w') [Field k] [Linear k C] [MonoidalLinear k C] [∀ g, (T.F g).Linear k]
  [IsIdempotentComplete C] [HasKernels (BimodCatB (funAlg T))]
  (hss : ∀ M : BimodCatB (funAlg T), ∃ (n : ℕ) (S : Fin n → BimodCatB (funAlg T))
    (b : Bicone S), (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt))

/-- The category `C` is tensor equivalent to the component of degree `1` of the bimodules over
the algebra of functions on the group, when each bimodule is a direct sum of finitely many
simple bimodules. -/
theorem isTensorEquivalent_component_one :
    IsTensorEquivalent k C ((bimodGrading T hss).component 1).FullSubcategory :=
  SubcategoryLift.isTensorEquivalent ((bimodGrading T hss).component 1) (bimodFunctor T)
    (fun Y => gradeProj_bimodFunctor_obj T Y) (fun M hM => exists_bimodFunctor_obj_iso T M hM)

end Monoidal

end Equivariant

end TensorCat
