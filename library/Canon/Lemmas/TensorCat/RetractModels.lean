import Canon.Lemmas.TensorCat.VecTensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Small models of products generated under direct summands

The tensor product restricted to the finite-dimensional vector spaces of one dimension `d ≠ 0`
generates all finite-dimensional spaces under direct sums and direct summands.  For planes it
takes values in the spaces of dimension divisible by four, a category with direct sums in which
the idempotents of rank one do not split.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- The class of the finite-dimensional spaces of dimension `d`. -/
def hasFinrank (d : ℕ) : ObjectProperty (FGModuleCat.{u} k) := fun V => Module.finrank k V = d

/-- The tensor product of two spaces of dimension `d`. -/
noncomputable def dimTensor (d : ℕ) :
    (hasFinrank k d).FullSubcategory × (hasFinrank k d).FullSubcategory ⥤ FGModuleCat.{u} k :=
  ((hasFinrank k d).ι.prod (hasFinrank k d).ι) ⋙ tensor (FGModuleCat.{u} k)

/-- The tensor product of two spaces of dimension `d` has dimension `d * d`. -/
theorem finrank_dimTensor_obj (d : ℕ)
    (Z : (hasFinrank k d).FullSubcategory × (hasFinrank k d).FullSubcategory) :
    Module.finrank k ((dimTensor k d).obj Z) = d * d :=
  fgModuleCat_tensor_restrict_finrank_obj k (hasFinrank k d) (hasFinrank k d) (fun _ hV => hV)
    (fun _ hV => hV) Z.1 Z.2

/-- For `d ≠ 0` every space is a direct summand of a finite sum of tensor products of spaces of
dimension `d`. -/
theorem exists_retract_dimTensor (d : ℕ) (hd : d ≠ 0) (Z : FGModuleCat.{u} k) :
    ∃ (n : ℕ) (X Y : Fin n → (hasFinrank k d).FullSubcategory)
      (into : ∀ i, Z ⟶ (dimTensor k d).obj (X i, Y i))
      (back : ∀ i, (dimTensor k d).obj (X i, Y i) ⟶ Z), ∑ i, into i ≫ back i = 𝟙 Z := by
  let V : (hasFinrank k d).FullSubcategory :=
    ⟨FGModuleCat.of k (Fin d → k), Module.finrank_fin_fun k⟩
  obtain ⟨n, b, ⟨hb⟩, i, r, hir⟩ := fgModuleCat_exists_retract_biproduct k
    ((dimTensor k d).obj (V, V)) Z
    (ne_of_eq_of_ne (finrank_dimTensor_obj k d (V, V)) (Nat.mul_ne_zero hd hd))
  refine ⟨n, fun _ => V, fun _ => V, fun j => i ≫ b.π j, fun j => b.ι j ≫ r, ?_⟩
  have h1 : ∀ j, (i ≫ b.π j) ≫ b.ι j ≫ r = i ≫ (b.π j ≫ b.ι j) ≫ r :=
    fun j => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb, Category.id_comp, hir]

/-- The class of the spaces of dimension divisible by four. -/
def hasFinrankDvdFour : ObjectProperty (FGModuleCat.{u} k) := fun V => 4 ∣ Module.finrank k V

/-- The spaces of dimension divisible by four have finite direct sums. -/
theorem hasFinrankDvdFour_hasFiniteBiproducts :
    HasFiniteBiproducts (hasFinrankDvdFour k).FullSubcategory := by
  have := fgModuleCat_hasFiniteBiproducts k
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  have h4 : 4 ∣ Module.finrank k (biproduct.bicone fun i => (F i).obj).pt := by
    rw [fgModuleCat_finrank_bicone_pt k _ (biproduct.isBilimit _)]
    exact Finset.dvd_sum fun i _ => (F i).property
  let b : Bicone F :=
    { pt := ⟨(biproduct.bicone fun i => (F i).obj).pt, h4⟩
      π := fun i => ObjectProperty.homMk (biproduct.π (fun i => (F i).obj) i)
      ι := fun i => ObjectProperty.homMk (biproduct.ι (fun i => (F i).obj) i)
      ι_π := fun i j => ObjectProperty.hom_ext _ (by
        change biproduct.ι (fun i => (F i).obj) i ≫ biproduct.π (fun i => (F i).obj) j = _
        by_cases h : i = j
        · subst h
          simp
        · rw [biproduct.ι_π_ne _ h, dif_neg h]
          rfl) }
  refine HasBiproduct.mk ⟨b, isBilimitOfTotal b (ObjectProperty.hom_ext _ ?_)⟩
  rw [← (hasFinrankDvdFour k).ι_map, Functor.map_sum]
  exact biproduct.total

/-- The tensor product of two planes, with values in the spaces of dimension divisible by
four. -/
noncomputable def planeTensor :
    (hasFinrank k 2).FullSubcategory × (hasFinrank k 2).FullSubcategory ⥤
      (hasFinrankDvdFour k).FullSubcategory :=
  (hasFinrankDvdFour k).lift (dimTensor k 2) fun Z =>
    dvd_of_eq (finrank_dimTensor_obj k 2 Z).symm

/-- The tensor product of planes induces isomorphisms on tensor products of morphism spaces. -/
theorem planeTensor_exists_homEquiv (X X' Y Y' : (hasFinrank k 2).FullSubcategory) :
    ∃ e : (TensorProduct k (X ⟶ X') (Y ⟶ Y')) ≃ₗ[k]
        ((planeTensor k).obj (X, Y) ⟶ (planeTensor k).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (TensorProduct.tmul k f g) =
        (planeTensor k).map (Prod.mkHom f g) :=
  exists_homEquiv_lift (dimTensor k 2) (fgModuleCat_tensor_restrict_exists_homEquiv k _ _)
    (hasFinrankDvdFour k) _ X X' Y Y'

/-- Every space of dimension divisible by four is a direct summand of a finite sum of tensor
products of planes, inside that category. -/
theorem exists_retract_planeTensor (Z : (hasFinrankDvdFour k).FullSubcategory) :
    ∃ (n : ℕ) (X Y : Fin n → (hasFinrank k 2).FullSubcategory)
      (into : ∀ i, Z ⟶ (planeTensor k).obj (X i, Y i))
      (back : ∀ i, (planeTensor k).obj (X i, Y i) ⟶ Z), ∑ i, into i ≫ back i = 𝟙 Z := by
  obtain ⟨n, X, Y, into, back, h⟩ := exists_retract_dimTensor k 2 two_ne_zero Z.obj
  refine ⟨n, X, Y, fun i => ObjectProperty.homMk (into i),
    fun i => ObjectProperty.homMk (back i), ObjectProperty.hom_ext _ ?_⟩
  rw [← (hasFinrankDvdFour k).ι_map, Functor.map_sum]
  exact h

end TensorCat
