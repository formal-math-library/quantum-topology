/-
A two-coloured invariant of framed tangles on two strands that does not see the framing: the
linking scalar of a string link with two components.
-/
import Canon.Lemmas.Tangle.ColouredBraidColours
import Canon.Lemmas.Tangle.Coloured.ValueTwist
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.StrandTwists
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The linking scalar of two strands

The scalar of a framed tangle under a ribbon functor to a pointed category counts the crossings
and the full turns of the framing together, so it says nothing about a string link whose framing
is set aside. Two colours separate the two: a finite family `U` of objects of a ribbon category
`C` gives a functor from the category `TangleB.FT` of framed tangles to the additive envelope of
`C`, which sends a class of framed tangles to a matrix whose rows and columns are the choices of
a member of `U` for each end point (`TangleB.FT.mat`), and a nonzero entry joins two choices that
are colourings of the strings of the tangle.

For the pointed category of the bicharacter `((a, b), (c, d)) ↦ 2 ^ (a d)` on `ℤ × ℤ` and the
two objects of degrees `(1, 0)` and `(0, 1)`, the twist is trivial on both colours, so the matrix
does not see the framing; the matrices of pure braids are diagonal and their diagonal entries
are characters of the pure braid group; and the two strands linked once have the entry `2` at
the choice of the first colour for the first strand and the second colour for the second.

## Main definitions and results

* `TangleB.FT.mat`: the matrix of a class of framed tangles for a family of colours.
* `TangleB.FT.linkingScalar`: the linking scalar of a class of framed tangles on two strands
  directed downwards.
* `TangleB.FT.linkingScalar_comp_strandTwists`: it does not see the framing.
* `TangleB.FT.linkingScalar_id`, `TangleB.FT.linkingScalar_braiding_sq`: the values `1` on two
  straight strands and `2` on two strands linked once.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB

namespace FT

open RibbonCat

section Matrix

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (U : Mat_ C)

/-- The functor from the category of framed tangles to the additive envelope of a ribbon
category given by a finite family `U` of objects: the inverse of the class functor followed by
the evaluation of the presented ribbon category at `U`. -/
noncomputable def matFunctor : FT ⥤ Mat_ C :=
  wordFunctor ⋙ eval (Mat_.isRibbon_twist hθ) U

/-- The functor to the additive envelope is monoidal. -/
noncomputable instance : (matFunctor hθ U).Monoidal :=
  inferInstanceAs (wordFunctor ⋙ eval (Mat_.isRibbon_twist hθ) U).Monoidal

/-- The matrix of a class of framed tangles: its rows and columns are the choices of a member
of `U` for every letter of the two words. -/
noncomputable def mat {v w : List Bool} (f : of v ⟶ of w) :
    listObj (valuationObj U) v ⟶ listObj (valuationObj U) w :=
  (matFunctor hθ U).map f

/-- The matrix of vertical strands is the identity. -/
theorem mat_id (v : List Bool) : mat hθ U (𝟙 (of v)) = 𝟙 (listObj (valuationObj U) v) :=
  (matFunctor hθ U).map_id (of v)

/-- The matrix of a composite is the product of the matrices. -/
theorem mat_comp {u v w : List Bool} (f : of u ⟶ of v) (g : of v ⟶ of w) :
    mat hθ U (f ≫ g) = mat hθ U f ≫ mat hθ U g :=
  (matFunctor hθ U).map_comp f g

/-- A nonzero entry of the matrix of a class joins two choices of members that the class admits
as colours. -/
theorem admits_of_mat_apply_ne_zero [Nonempty U.ι] {v w : List Bool} (f : of v ⟶ of w)
    {i : (listObj (valuationObj U) v).ι} {k : (listObj (valuationObj U) w).ι}
    (h : mat hθ U f i k ≠ 0) :
    FramedHom.Admits (v := v) (w := w) f (memberColours U v i) (memberColours U w k) := by
  have h1 := evalMat_apply_ne_zero FramedHom.stacking U hθ
    (wordHom (v := ofList v) (w := ofList w) f) h
  have e : FramedHom.stacking.real (wordHom (v := ofList v) (w := ofList w) f) = f :=
    classFunctor_map_wordHom f
  exact e ▸ h1

/-- The matrix of a pure braid drawn on a word is diagonal. -/
theorem mat_colouredBraid_apply_of_ne [Nonempty U.ι] (W : List Bool) {n : ℕ} (h : W.length = n)
    (β : ↥(Braid.PureBraidGroup n)) {i k : (listObj (valuationObj U) W).ι} (hik : i ≠ k) :
    mat hθ U (colouredBraid W h β) i k = 0 := by
  by_contra hne
  exact hik (memberColours_injective U W
    (eq_of_admits_colouredBraid W h β (admits_of_mat_apply_ne_zero hθ U _ hne)))

/-- The matrix of the twist of a word is the twist of the additive envelope. -/
theorem mat_twist_hom_app (v : List Bool) :
    mat hθ U (FT.twist.hom.app (of v)) = (Mat_.twist θ).hom.app (listObj (valuationObj U) v) := by
  let F := eval (Mat_.isRibbon_twist hθ) U
  let _ : F.Braided :=
    { braided := braided_of_pt F (μ_comp_eval_map_X (Mat_.isRibbon_twist hθ) U) }
  have hpres : TensorCat.PreservesTwist F RibbonCat.twist (Mat_.twist θ) :=
    preservesTwist_of_pt F (Mat_.isRibbon_twist hθ).1
      (eval_map_curlR (Mat_.isRibbon_twist hθ) U)
  exact (congrArg F.map (preservesTwist_wordFunctor (of v))).trans (hpres (ofList v))

/-- A tensor product of two classes with identity matrices has the identity matrix. -/
theorem mat_tensorHom_eq_id {u w : List Bool} {f : of u ⟶ of u} {g : of w ⟶ of w}
    (hf : mat hθ U f = 𝟙 _) (hg : mat hθ U g = 𝟙 _) :
    mat hθ U (f ⊗ₘ g : of (u ++ w) ⟶ of (u ++ w)) = 𝟙 _ := by
  have h := Functor.Monoidal.map_tensor (matFunctor hθ U) f g
  have hf' : (matFunctor hθ U).map f = 𝟙 _ := hf
  have hg' : (matFunctor hθ U).map g = 𝟙 _ := hg
  rw [hf', hg', id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ] at h
  exact h

end Matrix

section Linking

open TensorCat

/-- The bicharacter `((a, b), (c, d)) ↦ 2 ^ (a d)` on `ℤ × ℤ`, with rational values. -/
def linkingBicharacter : Bicharacter (ℤ × ℤ) ℚ where
  toFun x y := Units.mk0 (2 : ℚ) two_ne_zero ^ (x.1 * y.2)
  map_add_left x y z := by rw [Prod.fst_add, add_mul, zpow_add]
  map_add_right x y z := by rw [Prod.snd_add, mul_add, zpow_add]

/-- The two colours: the objects of degrees `(1, 0)` and `(0, 1)` of the pointed category of
`linkingBicharacter`. -/
def linkingFamily : Mat_ (Pointed linkingBicharacter) :=
  ⟨Fin 2, fun c => ⟨((1 - (c.val : ℤ)), (c.val : ℤ))⟩⟩

/-- There are two colours. -/
instance : Nonempty linkingFamily.ι := ⟨(0 : Fin 2)⟩

/-- The ribbon structure of the pointed category of `linkingBicharacter`. -/
theorem isRibbon_linking : IsRibbon (Pointed.quadraticTwist linkingBicharacter) :=
  Pointed.isRibbon_quadraticTwist linkingBicharacter

/-- The scalar of the twist of the pointed category of `linkingBicharacter` at an object of
degree `(a, b)` is `2 ^ (a b)`. -/
theorem scalar_quadraticTwist_linking (Y : Pointed linkingBicharacter) :
    Pointed.scalar ((Pointed.quadraticTwist linkingBicharacter).hom.app Y) =
      2 ^ (Y.deg.1 * Y.deg.2) := by
  rw [Pointed.quadraticTwist, Pointed.scalar_autOfUnits_hom_app]
  simp [Bicharacter.quadratic, linkingBicharacter]

/-- The twist is trivial on the two colours. -/
theorem quadraticTwist_hom_app_linkingFamily (c : Fin 2) :
    (Pointed.quadraticTwist linkingBicharacter).hom.app (linkingFamily.X c ⊗ 𝟙_ _) =
      𝟙 _ := by
  apply Pointed.hom_ext
  rw [scalar_quadraticTwist_linking, Pointed.scalar_id, Pointed.deg_tensorObj,
    Pointed.deg_tensorUnit, add_zero]
  fin_cases c <;> simp [linkingFamily]

/-- The matrix of the twist of one strand directed downwards is the identity. -/
theorem mat_twist_hom_app_singleton :
    mat isRibbon_linking linkingFamily (FT.twist.hom.app (of [true])) = 𝟙 _ := by
  rw [mat_twist_hom_app, Mat_.twist_hom_app, Mat_.id_eq_mono]
  refine Mat_.mono_congr fun i => ⟨rfl, ?_⟩
  obtain ⟨c, ⟨⟩⟩ := i
  rw [eqToHom_refl, Category.comp_id]
  exact quadraticTwist_hom_app_linkingFamily c

/-- The matrix of a power of the twist of one strand directed downwards is the identity. -/
theorem mat_strandTwistAut_zpow (k : ℤ) :
    mat isRibbon_linking linkingFamily (strandTwistAut ^ k).hom = 𝟙 _ := by
  have h1 : (matFunctor isRibbon_linking linkingFamily).mapAut (of [true]) strandTwistAut = 1 :=
    Iso.ext mat_twist_hom_app_singleton
  have h2 := map_zpow ((matFunctor isRibbon_linking linkingFamily).mapAut (of [true]))
    strandTwistAut k
  rw [h1, one_zpow] at h2
  exact congrArg Iso.hom h2

/-- The matrix of full turns of the framings of parallel strands is the identity: the two
colours do not see the framing. -/
theorem mat_strandTwists : ∀ (m : ℕ) (a : Fin m → ℤ),
    mat isRibbon_linking linkingFamily (strandTwists m a) = 𝟙 _
  | 0, _ => mat_id _ _ []
  | m + 1, a => mat_tensorHom_eq_id isRibbon_linking linkingFamily (u := [true])
      (w := List.replicate m true) (mat_strandTwistAut_zpow (a 0))
      (mat_strandTwists m fun i => a i.succ)

/-- Two pure braids whose quotient lies in the commutator subgroup have the same matrix on every
word: the matrices of pure braids are diagonal, and the diagonal entries are characters. -/
theorem mat_colouredBraid_eq_of_mem_commutator (W : List Bool) {n : ℕ} (h : W.length = n)
    {β β' : ↥(Braid.PureBraidGroup n)}
    (hβ : β * β'⁻¹ ∈ commutator ↥(Braid.PureBraidGroup n)) :
    mat isRibbon_linking linkingFamily (colouredBraid W h β) =
      mat isRibbon_linking linkingFamily (colouredBraid W h β') := by
  refine Mat_.hom_ext _ _ fun i k => ?_
  by_cases hik : i = k
  · subst hik
    let χ : ↥(Braid.PureBraidGroup n) →* ℚ :=
      { toFun := fun γ =>
          Pointed.scalar (mat isRibbon_linking linkingFamily (colouredBraid W h γ) i i)
        map_one' := by
          rw [colouredBraid_one, mat_id, Mat_.id_apply_self]
          exact Pointed.scalar_id _
        map_mul' := fun γ δ => by
          rw [colouredBraid_mul, mat_comp, Mat_.comp_apply, Finset.sum_eq_single i,
            Pointed.scalar_comp, mul_comm]
          · intro j _ hj
            rw [mat_colouredBraid_apply_of_ne _ _ W h δ (Ne.symm hj), Limits.zero_comp]
          · intro hi
            exact absurd (Finset.mem_univ i) hi }
    have h2 : χ.toHomUnits (β * β'⁻¹) = 1 :=
      Abelianization.commutator_subset_ker χ.toHomUnits hβ
    have h3 : χ.toHomUnits β = χ.toHomUnits β' := by
      rw [map_mul, map_inv, mul_inv_eq_one] at h2
      exact h2
    exact Pointed.hom_ext (congrArg Units.val h3)
  · rw [mat_colouredBraid_apply_of_ne _ _ W h β hik,
      mat_colouredBraid_apply_of_ne _ _ W h β' hik]

end Linking

end FT

end TangleB

namespace TangleB

namespace FT

open RibbonCat TensorCat

/-- The choice of the first colour for the first of two strands directed downwards and of the
second colour for the second strand. -/
def linkingMember : (listObj (valuationObj linkingFamily) [true, true]).ι :=
  ((0 : Fin 2), ((1 : Fin 2), PUnit.unit))

/-- The scalar of the entry of a matrix on two strands directed downwards at the choice
`linkingMember` of the two colours, below and above. -/
noncomputable def linkingEntry (M : listObj (valuationObj linkingFamily) [true, true] ⟶
    listObj (valuationObj linkingFamily) [true, true]) : ℚ :=
  Pointed.scalar (M linkingMember linkingMember)

/-- The linking scalar of a class of framed tangles on two strands directed downwards: the
scalar of the entry of its matrix, for the two colours of `linkingFamily`, at the choice of the
first colour for the first strand and of the second colour for the second strand, below and
above. It is `1` for two straight strands (`linkingScalar_id`) and `2` for two strands linked
once (`linkingScalar_braiding_sq`). -/
noncomputable def linkingScalar (L : of [true, true] ⟶ of [true, true]) : ℚ :=
  linkingEntry (mat isRibbon_linking linkingFamily L)

/-- The linking scalar does not see the framing: full turns of the framings of the two strands
do not change it. -/
theorem linkingScalar_comp_strandTwists (L : of [true, true] ⟶ of [true, true])
    (a : Fin 2 → ℤ) : linkingScalar (L ≫ strandTwists 2 a) = linkingScalar L := by
  have e : mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
      (L ≫ strandTwists 2 a) = mat isRibbon_linking linkingFamily L :=
    (mat_comp isRibbon_linking linkingFamily (u := [true, true]) (v := [true, true])
      (w := [true, true]) L (strandTwists 2 a)).trans
      ((congrArg (mat isRibbon_linking linkingFamily L ≫ ·) (mat_strandTwists 2 a)).trans
        (Category.comp_id _))
  exact congrArg linkingEntry e

/-- The linking scalar of two straight strands is `1`. -/
theorem linkingScalar_id : linkingScalar (𝟙 (of [true, true])) = 1 := by
  have e : mat isRibbon_linking linkingFamily (𝟙 (of [true, true])) = 𝟙 _ :=
    mat_id isRibbon_linking linkingFamily [true, true]
  refine (congrArg linkingEntry e).trans ?_
  unfold linkingEntry
  rw [Mat_.id_apply_self]
  exact Pointed.scalar_id _

/-- The linking scalar of the twist of two parallel strands directed downwards is `2`. -/
theorem linkingScalar_twist_hom_app :
    linkingScalar (FT.twist.hom.app (of [true, true])) = 2 := by
  refine (congrArg linkingEntry
    (mat_twist_hom_app isRibbon_linking linkingFamily [true, true])).trans ?_
  unfold linkingEntry
  have h4 : (Mat_.twist (Pointed.quadraticTwist linkingBicharacter)).hom.app
      (listObj (valuationObj linkingFamily) [true, true]) linkingMember linkingMember =
      (Pointed.quadraticTwist linkingBicharacter).hom.app
        ((listObj (valuationObj linkingFamily) [true, true]).X linkingMember) := by
    rw [Mat_.twist_hom_app]
    exact Mat_.mono_apply_self (M := listObj (valuationObj linkingFamily) [true, true])
      (N := listObj (valuationObj linkingFamily) [true, true]) id _ linkingMember
  have h5 : ((listObj (valuationObj linkingFamily) [true, true]).X linkingMember).deg =
      ((1, 1) : ℤ × ℤ) := by
    rfl
  rw [h4, scalar_quadraticTwist_linking, h5]
  norm_num

/-- The linking scalar of two strands linked once, the braiding of two strands taken twice,
is `2`. -/
theorem linkingScalar_braiding_sq :
    linkingScalar ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) =
      2 := by
  have h1 := congrArg (mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true]))
    (isTwist_twist (of [true]) (of [true]))
  have h2 : mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
      (FT.twist.hom.app (of [true]) ⊗ₘ FT.twist.hom.app (of [true])) = 𝟙 _ :=
    mat_tensorHom_eq_id isRibbon_linking linkingFamily (u := [true]) (w := [true])
      mat_twist_hom_app_singleton mat_twist_hom_app_singleton
  have h3 : mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
      ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) =
      (Mat_.twist (Pointed.quadraticTwist linkingBicharacter)).hom.app
        (listObj (valuationObj linkingFamily) [true, true]) :=
    calc mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
          ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom)
        = mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) ≫
          mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            (FT.twist.hom.app (of [true]) ⊗ₘ FT.twist.hom.app (of [true])) :=
          ((congrArg (mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) ≫ ·)
            h2).trans (Category.comp_id _)).symm
      _ = mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            (((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom) ≫
              (FT.twist.hom.app (of [true]) ⊗ₘ FT.twist.hom.app (of [true]))) :=
          (mat_comp isRibbon_linking linkingFamily (u := [true, true]) (v := [true, true])
            (w := [true, true]) _ _).symm
      _ = mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            ((β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom ≫
              (FT.twist.hom.app (of [true]) ⊗ₘ FT.twist.hom.app (of [true]))) :=
          congrArg (mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true]))
            (Category.assoc _ _ _)
      _ = mat isRibbon_linking linkingFamily (v := [true, true]) (w := [true, true])
            (FT.twist.hom.app (of [true, true])) := h1.symm
      _ = _ := mat_twist_hom_app isRibbon_linking linkingFamily [true, true]
  exact (congrArg linkingEntry h3).trans ((congrArg linkingEntry
    (mat_twist_hom_app isRibbon_linking linkingFamily [true, true])).symm.trans
      linkingScalar_twist_hom_app)

/-- The linking scalar of pure braids drawn on two strands directed downwards turns products
into products: their matrices are diagonal. -/
theorem linkingScalar_colouredBraid_mul {n : ℕ} (h : [true, true].length = n)
    (β γ : ↥(Braid.PureBraidGroup n)) :
    linkingScalar (colouredBraid [true, true] h (β * γ)) =
      linkingScalar (colouredBraid [true, true] h β) *
        linkingScalar (colouredBraid [true, true] h γ) := by
  unfold linkingScalar linkingEntry
  rw [colouredBraid_mul, mat_comp, Mat_.comp_apply, Finset.sum_eq_single linkingMember,
    Pointed.scalar_comp, mul_comm]
  · intro j _ hj
    rw [mat_colouredBraid_apply_of_ne _ _ [true, true] h γ (Ne.symm hj), Limits.zero_comp]
  · intro hi
    exact absurd (Finset.mem_univ linkingMember) hi

/-- The linking scalar of the full twist `σ₀²` of two strands directed downwards is `2`. -/
theorem linkingScalar_colouredBraid_σ_zero_sq {n : ℕ} (h : [true, true].length = n)
    (i : Fin (n - 1)) (hi : i.val = 0)
    (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n) :
    linkingScalar (colouredBraid [true, true] h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩) = 2 := by
  refine (congrArg linkingScalar
    ((colouredBraid_σ_zero_sq true true [] h i hi hmem).trans ?_)).trans
    linkingScalar_braiding_sq
  exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The linking scalar of the inverse full twist of two strands directed downwards is `1/2`. -/
theorem linkingScalar_colouredBraid_σ_zero_sq_inv {n : ℕ} (h : [true, true].length = n)
    (i : Fin (n - 1)) (hi : i.val = 0)
    (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n) :
    linkingScalar (colouredBraid [true, true] h
      (⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ : ↥(Braid.PureBraidGroup n))⁻¹) = 1 / 2 := by
  have e := linkingScalar_colouredBraid_mul h
    (⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ : ↥(Braid.PureBraidGroup n))⁻¹
    ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩
  rw [inv_mul_cancel, colouredBraid_one,
    linkingScalar_colouredBraid_σ_zero_sq h i hi hmem] at e
  have h1 : linkingScalar (𝟙 (of [true, true])) = 1 := linkingScalar_id
  rw [h1] at e
  linarith

end FT

end TangleB
