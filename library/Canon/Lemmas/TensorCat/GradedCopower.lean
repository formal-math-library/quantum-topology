/-
Direct sums of copies of the identity functor, graded by a group, as module functors for the
fibre action.
-/
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Canon.Lemmas.TensorCat.FiberAction
import Canon.Lemmas.TensorCat.AlphaInduction

/-!
# Graded direct sums of the identity functor

Let `M` be a preadditive monoidal category with finite biproducts and `G` a group, and let
`Action M G` act on `M` through the forgetful functor (`TensorCat.fiberAction`).

* `TensorCat.copower M ι`: the functor `m ↦ ⨁ (fun _ : ι => m)`, with its inclusions
  `copowerIncl`, projections `copowerProj`; it is additive, linear, and adjoint to itself.
* `TensorCat.gradedLeftLinear d`: for a map `d : ι → G`, the module structure on `copower M ι`
  in which `V ⊗ ⨁ m ≅ ⨁ (V ⊗ m)` acts on the copy with index `i` by the element `d i` of `G`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w w' w'' v u v' u'

section Copower

variable (M : Type u) [Category.{v} M] [Preadditive M] [HasFiniteBiproducts M]

/-- The direct sum of `ι` copies of the identity functor: `m ↦ ⨁ (fun _ : ι => m)`. -/
noncomputable def copower (ι : Type w) [Finite ι] : M ⥤ M where
  obj m := ⨁ fun _ : ι => m
  map f := biproduct.map fun _ => f

variable {M} {ι : Type w} [Finite ι]

/-- The inclusion of the copy with index `i`. -/
noncomputable def copowerIncl (i : ι) (m : M) : m ⟶ (copower M ι).obj m :=
  biproduct.ι (fun _ : ι => m) i

/-- The projection to the copy with index `i`. -/
noncomputable def copowerProj (i : ι) (m : M) : (copower M ι).obj m ⟶ m :=
  biproduct.π (fun _ : ι => m) i

/-- The inclusions are natural in the object. -/
@[reassoc (attr := simp)]
theorem copowerIncl_map (i : ι) {m m' : M} (f : m ⟶ m') :
    copowerIncl i m ≫ (copower M ι).map f = f ≫ copowerIncl i m' :=
  biproduct.ι_map (fun _ : ι => f) i

/-- The projections are natural in the object. -/
@[reassoc (attr := simp)]
theorem copower_map_proj (i : ι) {m m' : M} (f : m ⟶ m') :
    (copower M ι).map f ≫ copowerProj i m' = copowerProj i m ≫ f :=
  biproduct.map_π (fun _ : ι => f) i

/-- An inclusion followed by the projection with the same index is the identity. -/
@[reassoc (attr := simp)]
theorem copowerIncl_proj_self (i : ι) (m : M) : copowerIncl i m ≫ copowerProj i m = 𝟙 m :=
  biproduct.ι_π_self _ _

/-- An inclusion followed by a projection with another index is zero. -/
@[reassoc]
theorem copowerIncl_proj_ne {i j : ι} (h : i ≠ j) (m : M) :
    copowerIncl i m ≫ copowerProj j m = 0 :=
  biproduct.ι_π_ne _ h

/-- An inclusion followed by a projection is the identity or zero, according to whether the
two indices agree. -/
@[reassoc]
theorem copowerIncl_proj [DecidableEq ι] (i j : ι) (m : M) :
    copowerIncl i m ≫ copowerProj j m = if i = j then 𝟙 m else 0 := by
  split_ifs with h
  · subst h
    exact copowerIncl_proj_self i m
  · exact copowerIncl_proj_ne h m

/-- The projections followed by the inclusions sum to the identity of the direct sum. -/
theorem copower_total {ι : Type w} [Fintype ι] (m : M) :
    ∑ i : ι, copowerProj i m ≫ copowerIncl i m = 𝟙 ((copower M ι).obj m) :=
  IsBilimit.total (biproduct.isBilimit fun _ : ι => m)

/-- Morphisms out of the direct sum are determined by their restrictions to the summands. -/
theorem copower_hom_ext {m n : M} {f g : (copower M ι).obj m ⟶ n}
    (h : ∀ i : ι, copowerIncl i m ≫ f = copowerIncl i m ≫ g) : f = g :=
  biproduct.hom_ext' _ _ h

/-- Morphisms into the direct sum are determined by their components. -/
theorem copower_hom_ext' {m n : M} {f g : n ⟶ (copower M ι).obj m}
    (h : ∀ i : ι, f ≫ copowerProj i m = g ≫ copowerProj i m) : f = g :=
  biproduct.hom_ext _ _ h

/-- The direct sum of copies of the identity functor is additive. -/
instance copower_additive : (copower M ι).Additive where
  map_add := by
    intro m m' f g
    apply copower_hom_ext'
    intro i
    simp

/-- The direct sum of copies of the identity functor is linear. -/
instance copower_linear (k : Type w') [Semiring k] [Linear k M] : (copower M ι).Linear k where
  map_smul := by
    intro m m' f r
    apply copower_hom_ext'
    intro i
    simp

/-- The direct sum of copies of the identity functor is left adjoint to itself. -/
noncomputable def copowerAdjunction (M : Type u) [Category.{v} M] [Preadditive M]
    [HasFiniteBiproducts M] (ι : Type w) [Fintype ι] : copower M ι ⊣ copower M ι :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun m => ∑ i : ι, copowerIncl i m ≫ copowerIncl i ((copower M ι).obj m)
          naturality := by
            intro m m' f
            simp [Preadditive.comp_sum, Preadditive.sum_comp] }
      counit :=
        { app := fun m => ∑ i : ι, copowerProj i ((copower M ι).obj m) ≫ copowerProj i m
          naturality := by
            intro m m' f
            simp [Preadditive.comp_sum, Preadditive.sum_comp] }
      left_triangle := by
        classical
        ext m
        apply copower_hom_ext
        intro l
        simp [Preadditive.comp_sum, Preadditive.sum_comp, copowerIncl_proj_assoc,
          copowerIncl_proj, ite_comp, comp_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
      right_triangle := by
        classical
        ext m
        simp [Preadditive.comp_sum, Preadditive.sum_comp, copowerIncl_proj_assoc,
          ite_comp, Finset.sum_ite_eq', copower_total] }

/-- The direct sum of copies of the identity functor preserves finite colimits. -/
theorem preservesFiniteColimits_copower (M : Type u) [Category.{v} M] [Preadditive M]
    [HasFiniteBiproducts M] (ι : Type w) [Finite ι] : PreservesFiniteColimits (copower M ι) := by
  have := Fintype.ofFinite ι
  have : PreservesColimitsOfSize.{0, 0} (copower M ι) :=
    (copowerAdjunction M ι).leftAdjoint_preservesColimits
  exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

end Copower

section Graded

variable {M : Type u} [Category.{v} M] [Preadditive M] [HasFiniteBiproducts M]
  [MonoidalCategory M] [MonoidalPreadditive M] {G : Type w'} [Group G]
  {ι : Type w} [Fintype ι] (d : ι → G)

attribute [local instance] fiberAction

/-- Morphisms out of `X ⊗ ⨁ m` are determined by their restrictions to the summands. -/
theorem whiskerLeft_copower_hom_ext {X m n : M} {f g : X ⊗ (copower M ι).obj m ⟶ n}
    (h : ∀ i : ι, X ◁ copowerIncl i m ≫ f = X ◁ copowerIncl i m ≫ g) : f = g := by
  have h1 : 𝟙 (X ⊗ (copower M ι).obj m) = ∑ i : ι, X ◁ copowerProj i m ≫ X ◁ copowerIncl i m := by
    simp only [← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum, copower_total,
      MonoidalCategory.whiskerLeft_id]
  rw [← Category.id_comp f, ← Category.id_comp g, h1, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h i]

/-- The structure morphism `V ⊗ ⨁ m ⟶ ⨁ (V ⊗ m)` of the graded direct sum: on the copy with
index `i` it acts on `V` by the element `d i`. -/
noncomputable def gradedHom (V : Action M G) (m : M) :
    V.V ⊗ (copower M ι).obj m ⟶ (copower M ι).obj (V.V ⊗ m) :=
  ∑ i : ι, V.V ◁ copowerProj i m ≫ rhoHom V (d i) ▷ m ≫ copowerIncl i (V.V ⊗ m)

/-- The inverse structure morphism `⨁ (V ⊗ m) ⟶ V ⊗ ⨁ m` of the graded direct sum. -/
noncomputable def gradedInv (V : Action M G) (m : M) :
    (copower M ι).obj (V.V ⊗ m) ⟶ V.V ⊗ (copower M ι).obj m :=
  ∑ i : ι, copowerProj i (V.V ⊗ m) ≫ rhoHom V (d i)⁻¹ ▷ m ≫ V.V ◁ copowerIncl i m

/-- On the copy with index `i`, the structure morphism of the graded direct sum is the action
of `d i` on `V`. -/
@[reassoc]
theorem whiskerLeft_incl_gradedHom (V : Action M G) (m : M) (i : ι) :
    V.V ◁ copowerIncl i m ≫ gradedHom d V m =
      rhoHom V (d i) ▷ m ≫ copowerIncl i (V.V ⊗ m) := by
  rw [gradedHom, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, copowerIncl_proj_self,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · intro j _ hj
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, copowerIncl_proj_ne (Ne.symm hj),
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [MonoidalPreadditive M] in
/-- The component with index `i` of the structure morphism of the graded direct sum is the
action of `d i` on `V`. -/
@[reassoc]
theorem gradedHom_proj (V : Action M G) (m : M) (i : ι) :
    gradedHom d V m ≫ copowerProj i (V.V ⊗ m) =
      V.V ◁ copowerProj i m ≫ rhoHom V (d i) ▷ m := by
  rw [gradedHom, Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp only [Category.assoc, copowerIncl_proj_self, Category.comp_id]
  · intro j _ hj
    simp only [Category.assoc, copowerIncl_proj_ne hj, comp_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [MonoidalPreadditive M] in
/-- On the copy with index `i`, the inverse of the structure morphism of the graded direct sum
is the action of `(d i)⁻¹` on `V`. -/
@[reassoc]
theorem incl_gradedInv (V : Action M G) (m : M) (i : ι) :
    copowerIncl i (V.V ⊗ m) ≫ gradedInv d V m =
      rhoHom V (d i)⁻¹ ▷ m ≫ V.V ◁ copowerIncl i m := by
  rw [gradedInv, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [copowerIncl_proj_self_assoc]
  · intro j _ hj
    rw [copowerIncl_proj_ne_assoc (Ne.symm hj), zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The structure isomorphism `V ⊗ ⨁ m ≅ ⨁ (V ⊗ m)` of the graded direct sum. -/
noncomputable def gradedIso (V : Action M G) (m : M) :
    V.V ⊗ (copower M ι).obj m ≅ (copower M ι).obj (V.V ⊗ m) where
  hom := gradedHom d V m
  inv := gradedInv d V m
  hom_inv_id := by
    apply whiskerLeft_copower_hom_ext
    intro i
    rw [whiskerLeft_incl_gradedHom_assoc, incl_gradedInv, ← comp_whiskerRight_assoc,
      rhoHom_comp_inv, id_whiskerRight, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply copower_hom_ext
    intro i
    rw [incl_gradedInv_assoc, whiskerLeft_incl_gradedHom, ← comp_whiskerRight_assoc,
      rhoHom_inv_comp, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The structure morphism of the graded direct sum is natural in the acting object. -/
theorem gradedHom_naturality_left {V V' : Action M G} (f : V ⟶ V') (m : M) :
    f.hom ▷ (copower M ι).obj m ≫ gradedHom d V' m =
      gradedHom d V m ≫ (copower M ι).map (f.hom ▷ m) := by
  apply whiskerLeft_copower_hom_ext
  intro i
  rw [whisker_exchange_assoc, whiskerLeft_incl_gradedHom, whiskerLeft_incl_gradedHom_assoc,
    copowerIncl_map, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rhoHom_comm]

/-- The structure morphism of the graded direct sum is natural in the object acted on. -/
theorem gradedHom_naturality_right (V : Action M G) {m m' : M} (f : m ⟶ m') :
    V.V ◁ (copower M ι).map f ≫ gradedHom d V m' =
      gradedHom d V m ≫ (copower M ι).map (V.V ◁ f) := by
  apply whiskerLeft_copower_hom_ext
  intro i
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, copowerIncl_map,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_incl_gradedHom,
    whiskerLeft_incl_gradedHom_assoc, copowerIncl_map, whisker_exchange_assoc]

/-- The structure morphism of the graded direct sum at a tensor product of two actions is the
composite of the structure morphisms at the factors. -/
theorem gradedHom_associativity (V V' : Action M G) (m : M) :
    gradedHom d (V ⊗ V') m ≫ (copower M ι).map (α_ V.V V'.V m).hom =
      (α_ V.V V'.V ((copower M ι).obj m)).hom ≫ V.V ◁ gradedHom d V' m ≫
        gradedHom d V (V'.V ⊗ m) := by
  apply whiskerLeft_copower_hom_ext
  intro i
  have h1 : (V ⊗ V').V ◁ copowerIncl i m ≫ (α_ V.V V'.V ((copower M ι).obj m)).hom =
      (α_ V.V V'.V m).hom ≫ V.V ◁ V'.V ◁ copowerIncl i m := by
    change (V.V ⊗ V'.V) ◁ copowerIncl i m ≫ _ = _
    simp
  rw [whiskerLeft_incl_gradedHom_assoc, copowerIncl_map, reassoc_of% h1,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_incl_gradedHom,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_incl_gradedHom, rhoHom_tensor,
    tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- The structure morphism of the graded direct sum at the unit object is the unit
constraint. -/
theorem gradedHom_unitality (m : M) :
    (λ_ ((copower M ι).obj m)).hom =
      gradedHom d (𝟙_ (Action M G)) m ≫ (copower M ι).map (λ_ m).hom := by
  apply whiskerLeft_copower_hom_ext
  intro i
  have h : 𝟙_ M ◁ copowerIncl i m ≫ gradedHom d (𝟙_ (Action M G)) m =
      𝟙 (𝟙_ M) ▷ m ≫ copowerIncl i (𝟙_ M ⊗ m) :=
    whiskerLeft_incl_gradedHom d (𝟙_ (Action M G)) m i
  rw [reassoc_of% h, copowerIncl_map]
  simp

/-- The module structure on the direct sum of `ι` copies of the identity functor given by a
grading `d : ι → G`: the isomorphism `V ⊗ ⨁ m ≅ ⨁ (V ⊗ m)` acts on `V` in the copy with
index `i` by the element `d i` of the group. -/
@[instance_reducible]
noncomputable def gradedLeftLinear : (copower M ι).LeftLinear (Action M G) :=
  leftLinearOfIso (copower M ι) (fun V m => gradedIso d V m)
    (fun f m => gradedHom_naturality_left d f m)
    (fun V _ _ f => gradedHom_naturality_right d V f)
    (fun V V' m => gradedHom_associativity d V V' m)
    (fun m => gradedHom_unitality d m)

end Graded

section Matrix

variable {k : Type w'} [Semiring k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [HasFiniteBiproducts M] {ι κ : Type w} [Fintype ι] [Fintype κ]

/-- The natural transformation between direct sums of copies of the identity functor with a
given matrix: its component from the copy `i` to the copy `j` is the scalar `A i j`. -/
noncomputable def copowerMatrix (A : Matrix ι κ k) : copower M ι ⟶ copower M κ where
  app m := ∑ i : ι, ∑ j : κ, A i j • (copowerProj i m ≫ copowerIncl j m)
  naturality := by
    intro m m' f
    simp [Preadditive.comp_sum, Preadditive.sum_comp]

/-- The component at `m` of the transformation given by a matrix `A` has entries the scalars
`A i j`. -/
theorem copowerMatrix_app (A : Matrix ι κ k) (m : M) :
    (copowerMatrix A).app m = ∑ i : ι, ∑ j : κ, A i j • (copowerProj i m ≫ copowerIncl j m) :=
  rfl

/-- The transformation given by a matrix `A` sends the copy with index `i` to the combination
of the copies with coefficients the row `i` of `A`. -/
@[reassoc]
theorem copowerIncl_matrix (A : Matrix ι κ k) (i : ι) (m : M) :
    copowerIncl i m ≫ (copowerMatrix A).app m = ∑ j : κ, A i j • copowerIncl j m := by
  classical
  rw [copowerMatrix_app, Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp [Preadditive.comp_sum]
  · intro l _ hl
    simp [Preadditive.comp_sum, copowerIncl_proj_ne_assoc (Ne.symm hl)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The entry `(i, j)` of the transformation given by a matrix `A` is the scalar `A i j`. -/
@[reassoc]
theorem copowerIncl_matrix_proj (A : Matrix ι κ k) (i : ι) (j : κ) (m : M) :
    copowerIncl i m ≫ (copowerMatrix A).app m ≫ copowerProj j m = A i j • 𝟙 m := by
  classical
  rw [copowerIncl_matrix_assoc, Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [copowerIncl_proj_ne hl]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- A morphism between direct sums of copies is determined by its matrix of components. -/
theorem copower_hom_ext_matrix {m n : M} {f g : (copower M ι).obj m ⟶ (copower M κ).obj n}
    (h : ∀ (i : ι) (j : κ), copowerIncl i m ≫ f ≫ copowerProj j n =
      copowerIncl i m ≫ g ≫ copowerProj j n) : f = g :=
  copower_hom_ext fun i => copower_hom_ext' fun j => by
    simpa only [Category.assoc] using h i j

/-- The identity matrix gives the identity transformation. -/
theorem copowerMatrix_one [DecidableEq ι] :
    copowerMatrix (1 : Matrix ι ι k) = 𝟙 (copower M ι) := by
  ext m
  apply copower_hom_ext_matrix
  intro i j
  rw [copowerIncl_matrix_proj, NatTrans.id_app, Category.id_comp, copowerIncl_proj,
    Matrix.one_apply]
  split_ifs <;> simp

/-- A product of matrices gives the composite of the transformations. -/
theorem copowerMatrix_mul {μ : Type w} [Fintype μ] (A : Matrix ι κ k) (B : Matrix κ μ k) :
    copowerMatrix (M := M) (A * B) = copowerMatrix A ≫ copowerMatrix B := by
  ext m
  apply copower_hom_ext_matrix
  intro i l
  rw [copowerIncl_matrix_proj, NatTrans.comp_app, Category.assoc, copowerIncl_matrix_assoc,
    Preadditive.sum_comp, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, copowerIncl_matrix_proj, smul_smul]

/-- A sum of matrices gives the sum of the transformations. -/
theorem copowerMatrix_add (A B : Matrix ι κ k) :
    copowerMatrix (M := M) (A + B) = copowerMatrix A + copowerMatrix B := by
  ext m
  apply copower_hom_ext_matrix
  intro i j
  rw [copowerIncl_matrix_proj, NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add,
    copowerIncl_matrix_proj, copowerIncl_matrix_proj, Matrix.add_apply, add_smul]

/-- A scalar multiple of a matrix gives the scalar multiple of the transformation. -/
theorem copowerMatrix_smul (r : k) (A : Matrix ι κ k) :
    copowerMatrix (M := M) (r • A) = r • copowerMatrix A := by
  ext m
  apply copower_hom_ext_matrix
  intro i j
  rw [copowerIncl_matrix_proj, NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul,
    copowerIncl_matrix_proj, Matrix.smul_apply, smul_eq_mul, mul_smul]

attribute [local instance] fiberAction

/-- A matrix that vanishes between indices of different degrees commutes with the structure
morphisms of the graded direct sums. -/
theorem copowerMatrix_gradedHom [MonoidalCategory M] [MonoidalPreadditive M]
    [MonoidalLinear k M] {G : Type w'} [Group G] (d : ι → G) (d' : κ → G) (A : Matrix ι κ k)
    (hA : ∀ i j, d i ≠ d' j → A i j = 0) (V : Action M G) (m : M) :
    V.V ◁ (copowerMatrix A).app m ≫ gradedHom d' V m =
      gradedHom d V m ≫ (copowerMatrix A).app (V.V ⊗ m) := by
  apply whiskerLeft_copower_hom_ext
  intro i
  apply copower_hom_ext'
  intro j
  simp only [Category.assoc]
  rw [gradedHom_proj, whiskerLeft_incl_gradedHom_assoc, copowerIncl_matrix_proj,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, copowerIncl_matrix_proj, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Category.comp_id]
  by_cases h : d i = d' j
  · rw [h]
  · rw [hA i j h, zero_smul, zero_smul]

end Matrix

section Comparison

variable {M : Type u} [Category.{v} M] [Preadditive M] [HasFiniteBiproducts M]

/-- The identity functor is the direct sum of one copy of itself. -/
noncomputable def copowerUnitIso : 𝟭 M ≅ copower M PUnit.{w + 1} where
  hom := { app := fun m => copowerIncl PUnit.unit m }
  inv := { app := fun m => copowerProj PUnit.unit m }
  hom_inv_id := by
    ext m
    simp
  inv_hom_id := by
    ext m
    have h := copower_total (M := M) (ι := PUnit.{w + 1}) m
    simpa using h

variable (ι κ : Type w) [Fintype ι] [Fintype κ]

/-- A direct sum of `κ` copies of a direct sum of `ι` copies is a direct sum of `ι × κ`
copies. -/
noncomputable def copowerCompHom (m : M) :
    (copower M κ).obj ((copower M ι).obj m) ⟶ (copower M (ι × κ)).obj m :=
  ∑ p : ι × κ, copowerProj p.2 ((copower M ι).obj m) ≫ copowerProj p.1 m ≫ copowerIncl p m

/-- The inverse of `copowerCompHom`. -/
noncomputable def copowerCompInv (m : M) :
    (copower M (ι × κ)).obj m ⟶ (copower M κ).obj ((copower M ι).obj m) :=
  ∑ p : ι × κ, copowerProj p m ≫ copowerIncl p.1 m ≫ copowerIncl p.2 ((copower M ι).obj m)

variable {ι κ}

/-- The comparison morphism sends the copy with index `i` inside the copy with index `j` to
the copy with index `(i, j)`. -/
@[reassoc]
theorem incl_incl_copowerCompHom (i : ι) (j : κ) (m : M) :
    copowerIncl i m ≫ copowerIncl j ((copower M ι).obj m) ≫ copowerCompHom ι κ m =
      copowerIncl (i, j) m := by
  classical
  simp [copowerCompHom, Fintype.sum_prod_type, Preadditive.comp_sum, copowerIncl_proj_assoc,
    ite_comp, Finset.sum_ite_eq]

/-- The component with index `(i, j)` of the comparison morphism is the projection with index
`j` followed by the projection with index `i`. -/
@[reassoc]
theorem copowerCompHom_proj (i : ι) (j : κ) (m : M) :
    copowerCompHom ι κ m ≫ copowerProj (i, j) m =
      copowerProj j ((copower M ι).obj m) ≫ copowerProj i m := by
  classical
  rw [copowerCompHom, Preadditive.sum_comp, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    simp [copowerIncl_proj_ne hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inverse comparison morphism sends the copy with index `(i, j)` to the copy with index
`i` inside the copy with index `j`. -/
@[reassoc]
theorem incl_copowerCompInv (p : ι × κ) (m : M) :
    copowerIncl p m ≫ copowerCompInv ι κ m =
      copowerIncl p.1 m ≫ copowerIncl p.2 ((copower M ι).obj m) := by
  classical
  rw [copowerCompInv, Preadditive.comp_sum, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [copowerIncl_proj_ne_assoc (Ne.symm hq)]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (M ι κ) in
/-- The composite of the direct sums of `ι` and of `κ` copies of the identity functor is the
direct sum of `ι × κ` copies. -/
noncomputable def copowerCompIso : copower M ι ⋙ copower M κ ≅ copower M (ι × κ) where
  hom :=
    { app := fun m => copowerCompHom ι κ m
      naturality := by
        intro m m' f
        simp [copowerCompHom, Preadditive.comp_sum, Preadditive.sum_comp] }
  inv :=
    { app := fun m => copowerCompInv ι κ m
      naturality := by
        intro m m' f
        simp [copowerCompInv, Preadditive.comp_sum, Preadditive.sum_comp] }
  hom_inv_id := by
    ext m
    apply copower_hom_ext
    intro j
    apply copower_hom_ext
    intro i
    simp [incl_incl_copowerCompHom_assoc, incl_copowerCompInv]
  inv_hom_id := by
    ext m
    apply copower_hom_ext
    intro p
    simp [incl_copowerCompInv_assoc, incl_incl_copowerCompHom]

attribute [local instance] fiberAction

variable [MonoidalCategory M] [MonoidalPreadditive M] {G : Type w'} [Group G]

/-- The structure morphism of the direct sum of one copy in degree `1` is the identity. -/
theorem whiskerLeft_incl_gradedHom_one (V : Action M G) (m : M) :
    V.V ◁ copowerIncl PUnit.unit m ≫ gradedHom (fun _ : PUnit.{w + 1} => (1 : G)) V m =
      copowerIncl PUnit.unit (V.V ⊗ m) := by
  rw [whiskerLeft_incl_gradedHom, rhoHom_one, id_whiskerRight, Category.id_comp]

omit [MonoidalPreadditive M] in
/-- The structure morphisms of a composite of graded direct sums are those of the graded
direct sum over the product, with the product of the degrees. -/
theorem copowerCompHom_gradedHom (d : ι → G) (d' : κ → G) (V : Action M G) (m : M) :
    V.V ◁ copowerCompHom ι κ m ≫ gradedHom (fun p : ι × κ => d p.1 * d' p.2) V m =
      (gradedHom d' V ((copower M ι).obj m) ≫ (copower M κ).map (gradedHom d V m)) ≫
        copowerCompHom ι κ (V.V ⊗ m) := by
  apply copower_hom_ext'
  rintro ⟨i, j⟩
  simp only [Category.assoc]
  rw [gradedHom_proj, ← MonoidalCategory.whiskerLeft_comp_assoc, copowerCompHom_proj,
    copowerCompHom_proj, copower_map_proj_assoc, gradedHom_proj_assoc, gradedHom_proj,
    MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight,
    ← rhoHom_mul]

end Comparison

section Tens

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- The morphism `m ⟶ X ⊗ m` that tensors with a morphism `v : 𝟙 ⟶ X` on the left. -/
def tens {X : M} (v : 𝟙_ M ⟶ X) (m : M) : m ⟶ X ⊗ m := (λ_ m).inv ≫ v ▷ m

/-- The morphism `X ⊗ m ⟶ m` that contracts with a morphism `c : X ⟶ 𝟙` on the left. -/
def untens {X : M} (c : X ⟶ 𝟙_ M) (m : M) : X ⊗ m ⟶ m := c ▷ m ≫ (λ_ m).hom

/-- Tensoring with an element on the left is natural in the object. -/
@[reassoc]
theorem tens_naturality {X : M} (v : 𝟙_ M ⟶ X) {m m' : M} (f : m ⟶ m') :
    f ≫ tens v m' = tens v m ≫ X ◁ f := by
  rw [tens, tens, leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]

/-- Contracting with a functional on the left is natural in the object. -/
@[reassoc]
theorem untens_naturality {X : M} (c : X ⟶ 𝟙_ M) {m m' : M} (f : m ⟶ m') :
    X ◁ f ≫ untens c m' = untens c m ≫ f := by
  rw [untens, untens, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- Tensoring with an element and then applying a morphism to the first factor is tensoring
with the image of the element. -/
@[reassoc]
theorem tens_whiskerRight {X Y : M} (v : 𝟙_ M ⟶ X) (g : X ⟶ Y) (m : M) :
    tens v m ≫ g ▷ m = tens (v ≫ g) m := by
  simp [tens]

/-- Tensoring with the identity of the unit object is the inverse of the left unit
constraint. -/
theorem tens_id (m : M) : tens (𝟙 (𝟙_ M)) m = (λ_ m).inv := by
  simp [tens]

/-- Tensoring with an element and then contracting with a functional is multiplication by the
value of the functional on the element, an endomorphism of the unit object. -/
@[reassoc]
theorem tens_untens {X : M} (v : 𝟙_ M ⟶ X) (c : X ⟶ 𝟙_ M) (m : M) :
    tens v m ≫ untens c m = (λ_ m).inv ≫ (v ≫ c) ▷ m ≫ (λ_ m).hom := by
  simp [tens, untens]

/-- The morphism `𝟙 ⟶ X ⊗ Y` given by two morphisms `𝟙 ⟶ X` and `𝟙 ⟶ Y`. -/
def pairElem {X Y : M} (v : 𝟙_ M ⟶ X) (v' : 𝟙_ M ⟶ Y) : 𝟙_ M ⟶ X ⊗ Y :=
  (λ_ (𝟙_ M)).inv ≫ (v ⊗ₘ v')

/-- The tensor product of two elements is natural in both of them. -/
theorem pairElem_comp {X Y X' Y' : M} (v : 𝟙_ M ⟶ X) (v' : 𝟙_ M ⟶ Y) (f : X ⟶ X')
    (f' : Y ⟶ Y') : pairElem v v' ≫ (f ⊗ₘ f') = pairElem (v ≫ f) (v' ≫ f') := by
  simp [pairElem]

/-- Tensoring with the tensor product of two elements is tensoring with the second and then
with the first. -/
theorem tens_pairElem {X Y : M} (v : 𝟙_ M ⟶ X) (v' : 𝟙_ M ⟶ Y) (m : M) :
    tens (pairElem v v') m = tens v' m ≫ tens v (Y ⊗ m) ≫ (α_ X Y m).inv := by
  symm
  calc tens v' m ≫ tens v (Y ⊗ m) ≫ (α_ X Y m).inv
      = (λ_ m).inv ≫ v' ▷ m ≫ tens v (Y ⊗ m) ≫ (α_ X Y m).inv := by
        rw [show tens v' m = (λ_ m).inv ≫ v' ▷ m from rfl, Category.assoc]
    _ = (λ_ m).inv ≫ tens v (𝟙_ M ⊗ m) ≫ X ◁ v' ▷ m ≫ (α_ X Y m).inv := by
        rw [tens_naturality_assoc]
    _ = (λ_ m).inv ≫ tens v (𝟙_ M ⊗ m) ≫ (α_ X (𝟙_ M) m).inv ≫ (X ◁ v') ▷ m := by
        rw [associator_inv_naturality_middle]
    _ = (λ_ m).inv ≫ ((λ_ (𝟙_ M)).inv ≫ v ▷ 𝟙_ M) ▷ m ≫ (X ◁ v') ▷ m := by
        simp [tens]
    _ = tens (pairElem v v') m := by
        simp [tens, pairElem, tensorHom_def]

end Tens

section Regular

variable (M : Type u) [Category.{v} M] [Preadditive M] [HasFiniteBiproducts M]
  [MonoidalCategory M] (G : Type w) [Group G] [Fintype G]

/-- Left translation by `h` of the summands of the direct sum of copies of the unit object
indexed by the group. -/
noncomputable def regularTranslate (h : G) :
    (copower M G).obj (𝟙_ M) ⟶ (copower M G).obj (𝟙_ M) :=
  ∑ g : G, copowerProj g (𝟙_ M) ≫ copowerIncl (h * g) (𝟙_ M)

/-- The unit of the group translates the regular object by the identity. -/
theorem regularTranslate_one : regularTranslate M G 1 = 𝟙 _ := by
  simp only [regularTranslate, one_mul, copower_total]

/-- The translations of the regular object compose as a left action of the group. -/
theorem regularTranslate_mul (h h' : G) :
    regularTranslate M G (h * h') = regularTranslate M G h' ≫ regularTranslate M G h := by
  classical
  simp only [regularTranslate, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Preadditive.comp_sum, copowerIncl_proj_assoc, ite_comp, comp_ite, Finset.sum_ite_eq,
    mul_assoc]

/-- The regular object of `Action M G`: the direct sum of copies of the unit object indexed by
the group, which acts by left translation of the summands. -/
noncomputable def regularAction : Action M G where
  V := (copower M G).obj (𝟙_ M)
  ρ :=
    { toFun := fun h => regularTranslate M G h
      map_one' := regularTranslate_one M G
      map_mul' := fun h h' => regularTranslate_mul M G h h' }

/-- The inclusion of the summand of the regular object with index `g`. -/
noncomputable def regularIncl (g : G) : 𝟙_ M ⟶ (regularAction M G).V := copowerIncl g (𝟙_ M)

/-- The projection to the summand of the regular object with index `g`. -/
noncomputable def regularProj (g : G) : (regularAction M G).V ⟶ 𝟙_ M := copowerProj g (𝟙_ M)

variable {M G}

/-- An inclusion of the regular object followed by a projection is the identity or zero,
according to whether the two elements agree. -/
@[reassoc]
theorem regularIncl_proj [DecidableEq G] (g a : G) :
    regularIncl M G g ≫ regularProj M G a = if g = a then 𝟙 (𝟙_ M) else 0 :=
  copowerIncl_proj g a (𝟙_ M)

variable (M G) in
/-- The projections of the regular object followed by its inclusions sum to the identity. -/
theorem regular_total : ∑ g : G, regularProj M G g ≫ regularIncl M G g = 𝟙 (regularAction M G).V :=
  copower_total (𝟙_ M)

/-- Morphisms out of the regular object are determined by their restrictions to the copies of
the unit object. -/
theorem regular_hom_ext {n : M} {f f' : (regularAction M G).V ⟶ n}
    (h : ∀ g : G, regularIncl M G g ≫ f = regularIncl M G g ≫ f') : f = f' :=
  copower_hom_ext h

/-- The element `h` of the group sends the copy with index `g` of the regular object to the
copy with index `h * g`. -/
@[reassoc]
theorem regularIncl_rhoHom (g h : G) :
    regularIncl M G g ≫ rhoHom (regularAction M G) h = regularIncl M G (h * g) := by
  classical
  change copowerIncl g (𝟙_ M) ≫ regularTranslate M G h = copowerIncl (h * g) (𝟙_ M)
  simp [regularTranslate, Preadditive.comp_sum, copowerIncl_proj_assoc, ite_comp,
    Finset.sum_ite_eq]

/-- The morphism from the regular object to `V` given by a morphism `v : 𝟙 ⟶ V.V`: on the
summand with index `g` it is `v` followed by the action of `g`. -/
noncomputable def orbitHom (V : Action M G) (v : 𝟙_ M ⟶ V.V) : regularAction M G ⟶ V where
  hom := ∑ g : G, regularProj M G g ≫ v ≫ rhoHom V g
  comm := fun h => by
    classical
    apply regular_hom_ext
    intro g
    change regularIncl M G g ≫ rhoHom (regularAction M G) h ≫ _ = regularIncl M G g ≫ _ ≫ rhoHom V h
    rw [regularIncl_rhoHom_assoc]
    simp [Preadditive.comp_sum, Preadditive.sum_comp, regularIncl_proj_assoc, ite_comp,
      Finset.sum_ite_eq, rhoHom_mul]

/-- The orbit morphism of an element `v` sends the copy with index `g` of the regular object
to the translate of `v` by `g`. -/
@[reassoc]
theorem regularIncl_orbitHom (V : Action M G) (v : 𝟙_ M ⟶ V.V) (g : G) :
    regularIncl M G g ≫ (orbitHom V v).hom = v ≫ rhoHom V g := by
  classical
  change regularIncl M G g ≫ ∑ g' : G, regularProj M G g' ≫ v ≫ rhoHom V g' = _
  simp [Preadditive.comp_sum, regularIncl_proj_assoc, ite_comp, Finset.sum_ite_eq]

end Regular

section GradeProj

variable {M : Type u} [Category.{v} M] [Preadditive M] [HasFiniteBiproducts M]
  [MonoidalCategory M] [MonoidalPreadditive M] {G : Type w} [Group G] [Fintype G]

attribute [local instance] fiberAction

/-- Tensoring with the inclusion with index `g` of the regular object and then contracting
with the projection with index `a` is the identity or zero, according to whether `g = a`. -/
@[reassoc]
theorem tens_untens_regular [DecidableEq G] (g a : G) (m : M) :
    tens (regularIncl M G g) m ≫ untens (regularProj M G a) m = if g = a then 𝟙 m else 0 := by
  rw [tens_untens, regularIncl_proj]
  split_ifs <;> simp

/-- The tensor product of the regular object with `m` is the direct sum of copies of `m`
indexed by the group. -/
theorem untens_tens_regular_total (m : M) :
    ∑ g : G, untens (regularProj M G g) m ≫ tens (regularIncl M G g) m =
      𝟙 ((regularAction M G).V ⊗ m) := by
  simp only [untens, tens, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    ← sum_whiskerRight, regular_total, id_whiskerRight]

variable (F : M ⥤ M) [F.LeftLinear (Action M G)]

/-- The component of degree `g` of a module endofunctor `F` for the fibre action: the
endomorphism of `F m` read off from the module structure at the regular object. -/
noncomputable def gradeProj (g : G) (m : M) : F.obj m ⟶ F.obj m :=
  tens (regularIncl M G 1) (F.obj m) ≫ μₗ F (regularAction M G) m ≫
    F.map (untens (regularProj M G g) m)

omit [MonoidalPreadditive M] in
/-- The endomorphisms `gradeProj F g` are natural in the object. -/
@[reassoc]
theorem gradeProj_naturality (g : G) {m m' : M} (f : m ⟶ m') :
    gradeProj F g m ≫ F.map f = F.map f ≫ gradeProj F g m' := by
  have h := μₗ_naturality_right F (regularAction M G) f
  change (regularAction M G).V ◁ F.map f ≫ μₗ F (regularAction M G) m' =
    μₗ F (regularAction M G) m ≫ F.map ((regularAction M G).V ◁ f) at h
  rw [gradeProj, gradeProj, Category.assoc, Category.assoc, ← F.map_comp, ← untens_naturality,
    F.map_comp, ← reassoc_of% h, ← tens_naturality_assoc]

variable [F.Additive]

/-- The module structure of `F` on a morphism `v : 𝟙 ⟶ V.V`, in terms of the components of
`F`: the component of degree `g` is followed by tensoring with `v` moved by `g`. -/
theorem tens_μₗ (V : Action M G) (v : 𝟙_ M ⟶ V.V) (m : M) :
    tens v (F.obj m) ≫ μₗ F V m =
      ∑ g : G, gradeProj F g m ≫ F.map (tens (v ≫ rhoHom V g) m) := by
  have h := μₗ_naturality_left F (orbitHom V v) m
  change (orbitHom V v).hom ▷ F.obj m ≫ μₗ F V m =
    μₗ F (regularAction M G) m ≫ F.map ((orbitHom V v).hom ▷ m) at h
  have h1 : tens v (F.obj m) =
      tens (regularIncl M G 1) (F.obj m) ≫ (orbitHom V v).hom ▷ F.obj m := by
    rw [tens_whiskerRight, regularIncl_orbitHom, rhoHom_one, Category.comp_id]
  have h2 : F.map ((orbitHom V v).hom ▷ m) =
      ∑ g : G, F.map (untens (regularProj M G g) m) ≫ F.map (tens (v ≫ rhoHom V g) m) := by
    rw [← Category.id_comp ((orbitHom V v).hom ▷ m), ← untens_tens_regular_total,
      Preadditive.sum_comp, F.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Category.assoc, tens_whiskerRight, regularIncl_orbitHom, F.map_comp]
  rw [h1, Category.assoc, h, h2, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [gradeProj, Category.assoc, Category.assoc]

/-- The components of a module endofunctor sum to the identity. -/
theorem gradeProj_sum (m : M) : ∑ g : G, gradeProj F g m = 𝟙 (F.obj m) := by
  have h := tens_μₗ F (𝟙_ (Action M G)) (𝟙 (𝟙_ M)) m
  have h' := μₗ_unitality_inv F (C := Action M G) m
  change (λ_ (F.obj m)).inv ≫ μₗ F (𝟙_ (Action M G)) m = F.map (λ_ m).inv at h'
  have h3 : ∀ g : G, tens (𝟙 (𝟙_ M) ≫ rhoHom (𝟙_ (Action M G)) g) m = (λ_ m).inv := by
    intro g
    rw [rhoHom_tensorUnit, Category.comp_id, tens_id]
  have h4 : tens (X := (𝟙_ (Action M G)).V) (𝟙 (𝟙_ M)) (F.obj m) = (λ_ (F.obj m)).inv :=
    tens_id (F.obj m)
  rw [h4, h'] at h
  rw [← cancel_mono (F.map (λ_ m).inv), Preadditive.sum_comp, Category.id_comp]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h.symm
  rw [h3]

/-- The associativity of the module structure, on two morphisms out of the unit object. -/
theorem gradeProj_comp_aux (V V' : Action M G) (v : 𝟙_ M ⟶ V.V) (v' : 𝟙_ M ⟶ V'.V) (m : M) :
    ∑ g : G, gradeProj F g m ≫
        F.map (tens (v' ≫ rhoHom V' g) m ≫ tens (v ≫ rhoHom V g) (V'.V ⊗ m)) =
      ∑ g : G, ∑ h : G, gradeProj F g m ≫ gradeProj F h m ≫
        F.map (tens (v' ≫ rhoHom V' g) m ≫ tens (v ≫ rhoHom V h) (V'.V ⊗ m)) := by
  have ha := μₗ_associativity F V V' m
  change μₗ F (V ⊗ V') m ≫ F.map (α_ V.V V'.V m).hom =
    (α_ V.V V'.V (F.obj m)).hom ≫ V.V ◁ μₗ F V' m ≫ μₗ F V (V'.V ⊗ m) at ha
  have hL : tens (pairElem v v') (F.obj m) ≫ μₗ F (V ⊗ V') m ≫ F.map (α_ V.V V'.V m).hom =
      ∑ g : G, gradeProj F g m ≫
        F.map (tens (v' ≫ rhoHom V' g) m ≫ tens (v ≫ rhoHom V g) (V'.V ⊗ m)) := by
    rw [← Category.assoc, tens_μₗ F (V ⊗ V') (pairElem v v') m, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Category.assoc, ← F.map_comp, rhoHom_tensor, pairElem_comp, tens_pairElem,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hR : tens (pairElem v v') (F.obj m) ≫ (α_ V.V V'.V (F.obj m)).hom ≫
        V.V ◁ μₗ F V' m ≫ μₗ F V (V'.V ⊗ m) =
      ∑ g : G, ∑ h : G, gradeProj F g m ≫ gradeProj F h m ≫
        F.map (tens (v' ≫ rhoHom V' g) m ≫ tens (v ≫ rhoHom V h) (V'.V ⊗ m)) := by
    have hn : tens v (V'.V ⊗ F.obj m) ≫ V.V ◁ μₗ F V' m =
        μₗ F V' m ≫ tens v (F.obj (V'.V ⊗ m)) :=
      (tens_naturality v (μₗ F V' m)).symm
    rw [tens_pairElem, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hn, ← Category.assoc, tens_μₗ F V' v' m,
      tens_μₗ F V v (V'.V ⊗ m), Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Category.assoc, ← gradeProj_naturality_assoc, F.map_comp]
  rw [← hL, ← hR, ha]

omit [F.LeftLinear (Action M G)] [F.Additive] in
/-- Tensoring with two inclusions of the regular object and then contracting with two of its
projections is the identity or zero, according to whether the indices agree in pairs. -/
theorem tens_tens_untens_untens [DecidableEq G] (g h a b : G) (m : M) :
    tens (regularIncl M G g) m ≫ tens (regularIncl M G h) ((regularAction M G).V ⊗ m) ≫
        untens (regularProj M G a) ((regularAction M G).V ⊗ m) ≫ untens (regularProj M G b) m =
      if h = a ∧ g = b then 𝟙 m else 0 := by
  rw [tens_untens_regular_assoc, ite_comp, zero_comp, Category.id_comp, comp_ite, comp_zero,
    tens_untens_regular, ite_and]

/-- The components of a module endofunctor are orthogonal idempotents. -/
theorem gradeProj_comp [DecidableEq G] (a b : G) (m : M) :
    gradeProj F b m ≫ gradeProj F a m = if a = b then gradeProj F a m else 0 := by
  have key := gradeProj_comp_aux F (regularAction M G) (regularAction M G)
    (regularIncl M G 1) (regularIncl M G 1) m
  simp only [regularIncl_rhoHom, mul_one] at key
  have key2 := congrArg (fun φ => φ ≫ F.map (untens (regularProj M G a)
    ((regularAction M G).V ⊗ m) ≫ untens (regularProj M G b) m)) key
  simp only [Preadditive.sum_comp, Category.assoc, ← F.map_comp, tens_tens_untens_untens,
    ite_and] at key2
  have hmap : ∀ (P : Prop) [Decidable P] (f : m ⟶ m), F.map (if P then f else 0) =
      if P then F.map f else 0 := by
    intro P _ f
    split_ifs <;> simp
  simp only [hmap, F.map_id, comp_ite, comp_zero, Category.comp_id, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at key2
  exact key2.symm

end GradeProj

section ModuleHom

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M]

/-- A natural transformation between module functors that commutes with the structure
morphisms `μₗ` commutes with their inverses `δₗ`. -/
theorem δₗ_comp_of_comp_μₗ {F F' : M ⥤ M} [F.LeftLinear C] [F'.LeftLinear C] (ν : F ⟶ F')
    (c : C) (m : M) (h : c ⊴ₗ ν.app m ≫ μₗ F' c m = μₗ F c m ≫ ν.app (c ⊙ₗ m)) :
    δₗ F c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ F' c m := by
  rw [← cancel_mono (μₗ F' c m), Category.assoc, h, δₗ_comp_μₗ_assoc, Category.assoc,
    δₗ_comp_μₗ, Category.comp_id]

end ModuleHom

section Decomposition

variable {M : Type u} [Category.{v} M] [Preadditive M] {N : Type u'} [Category.{v'} N]
  [Preadditive N]

/-- A natural transformation between additive functors is invertible at every object that is a
finite sum of retracts of an object at which it is invertible. -/
theorem isIso_app_of_decomposition {F F' : M ⥤ N} [F.Additive] [F'.Additive] (η : F ⟶ F')
    {S m : M} [IsIso (η.app S)] {n : ℕ} (inn : Fin n → (S ⟶ m)) (out : Fin n → (m ⟶ S))
    (h : ∑ a, out a ≫ inn a = 𝟙 m) : IsIso (η.app m) := by
  refine ⟨⟨∑ a, F'.map (out a) ≫ inv (η.app S) ≫ F.map (inn a), ?_, ?_⟩⟩
  · rw [Preadditive.comp_sum]
    have h1 : ∀ a, η.app m ≫ F'.map (out a) ≫ inv (η.app S) ≫ F.map (inn a) =
        F.map (out a ≫ inn a) := by
      intro a
      rw [← η.naturality_assoc, IsIso.hom_inv_id_assoc, F.map_comp]
    simp only [h1]
    rw [← F.map_sum, h, F.map_id]
  · rw [Preadditive.sum_comp]
    have h1 : ∀ a, (F'.map (out a) ≫ inv (η.app S) ≫ F.map (inn a)) ≫ η.app m =
        F'.map (out a ≫ inn a) := by
      intro a
      rw [Category.assoc, Category.assoc, η.naturality, IsIso.inv_hom_id_assoc, F'.map_comp]
    simp only [h1]
    rw [← F'.map_sum, h, F'.map_id]

/-- Two natural transformations out of an additive functor that agree at an object agree at
every finite sum of retracts of it. -/
theorem natTrans_app_eq_of_decomposition {F F' : M ⥤ N} [F.Additive] (α β : F ⟶ F')
    {S m : M} (hS : α.app S = β.app S) {n : ℕ} (inn : Fin n → (S ⟶ m)) (out : Fin n → (m ⟶ S))
    (h : ∑ a, out a ≫ inn a = 𝟙 m) : α.app m = β.app m := by
  rw [← Category.id_comp (α.app m), ← Category.id_comp (β.app m), ← F.map_id, ← h, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, α.naturality, β.naturality, hS]

/-- Morphisms out of `X ⊗ m` are determined by their composites with the morphisms
`m ⟶ X ⊗ m` that tensor with a morphism `𝟙 ⟶ X`, when `X` is a finite sum of retracts of the
unit object. -/
theorem tens_hom_ext_of_decomposition [MonoidalCategory M] [MonoidalPreadditive M] {X m n : M}
    {l : ℕ} (inn : Fin l → (𝟙_ M ⟶ X)) (out : Fin l → (X ⟶ 𝟙_ M))
    (h : ∑ a, out a ≫ inn a = 𝟙 X) {f g : X ⊗ m ⟶ n}
    (hfg : ∀ v : 𝟙_ M ⟶ X, tens v m ≫ f = tens v m ≫ g) : f = g := by
  have h1 : 𝟙 (X ⊗ m) = ∑ a, untens (out a) m ≫ tens (inn a) m := by
    simp only [untens, tens, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      ← sum_whiskerRight, h, id_whiskerRight]
  rw [← Category.id_comp f, ← Category.id_comp g, h1, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, Category.assoc, hfg]

end Decomposition

section Coherence

variable {k : Type w'} [Semiring k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [HasFiniteBiproducts M] {ι ι' κ κ' μ : Type w} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] [Fintype μ]

/-- Morphisms out of a direct sum of copies of a direct sum of copies are determined by their
restrictions to the summands. -/
theorem copower_comp_hom_ext {m n : M} {f g : (copower M κ).obj ((copower M ι).obj m) ⟶ n}
    (h : ∀ (i : ι) (j : κ), copowerIncl i m ≫ copowerIncl j ((copower M ι).obj m) ≫ f =
      copowerIncl i m ≫ copowerIncl j ((copower M ι).obj m) ≫ g) : f = g :=
  copower_hom_ext fun j => copower_hom_ext fun i => h i j

/-- The comparison morphism is natural for matrix transformations in the inner direct sum:
the matrix `A` there corresponds to its Kronecker product with the identity matrix. -/
theorem copowerCompHom_matrix_left [DecidableEq κ] (A : Matrix ι ι' k)
    (A' : Matrix (ι × κ) (ι' × κ) k)
    (hA' : ∀ p q, A' p q = if p.2 = q.2 then A p.1 q.1 else 0) (m : M) :
    (copower M κ).map ((copowerMatrix A).app m) ≫ copowerCompHom ι' κ m =
      copowerCompHom ι κ m ≫ (copowerMatrix A').app m := by
  apply copower_comp_hom_ext
  intro i j
  apply copower_hom_ext'
  rintro ⟨i', j'⟩
  simp only [Category.assoc]
  rw [copowerIncl_map_assoc, copowerCompHom_proj, copowerIncl_proj_assoc,
    incl_incl_copowerCompHom_assoc, copowerIncl_matrix_proj, hA']
  split_ifs with h
  · rw [Category.id_comp, copowerIncl_matrix_proj]
  · simp

/-- The comparison morphism is natural for matrix transformations in the outer direct sum:
the matrix `B` there corresponds to the Kronecker product of the identity matrix with it. -/
theorem copowerCompHom_matrix_right [DecidableEq ι] (B : Matrix κ κ' k)
    (B' : Matrix (ι × κ) (ι × κ') k)
    (hB' : ∀ p q, B' p q = if p.1 = q.1 then B p.2 q.2 else 0) (m : M) :
    (copowerMatrix B).app ((copower M ι).obj m) ≫ copowerCompHom ι κ' m =
      copowerCompHom ι κ m ≫ (copowerMatrix B').app m := by
  apply copower_comp_hom_ext
  intro i j
  apply copower_hom_ext'
  rintro ⟨i', j'⟩
  simp only [Category.assoc]
  rw [copowerCompHom_proj, copowerIncl_matrix_proj_assoc, incl_incl_copowerCompHom_assoc,
    copowerIncl_matrix_proj, hB', Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    copowerIncl_proj]
  split_ifs with h <;> simp

/-- The component of a matrix transformation on a summand, for a matrix with a single entry
`1` in each row. -/
theorem copowerIncl_matrix_of_eq [DecidableEq ι'] (A : Matrix ι ι' k) (e : ι → ι')
    (hA : ∀ p q, A p q = if e p = q then 1 else 0) (p : ι) (m : M) :
    copowerIncl p m ≫ (copowerMatrix A).app m = copowerIncl (e p) m := by
  rw [copowerIncl_matrix]
  simp [hA, Finset.sum_ite_eq]

/-- The comparison morphisms are associative, up to the transformation given by the
reindexing of a triple product. -/
theorem copowerCompHom_assoc [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ((ι × κ) × μ) (ι × κ × μ) k)
    (hA : ∀ p q, A p q = if (p.1.1, p.1.2, p.2) = q then 1 else 0) (m : M) :
    (copower M μ).map (copowerCompHom ι κ m) ≫ copowerCompHom (ι × κ) μ m ≫
        (copowerMatrix A).app m =
      copowerCompHom κ μ ((copower M ι).obj m) ≫ copowerCompHom ι (κ × μ) m := by
  apply copower_hom_ext
  intro l
  apply copower_comp_hom_ext
  intro i j
  rw [copowerIncl_map_assoc, incl_incl_copowerCompHom_assoc, incl_incl_copowerCompHom_assoc,
    incl_incl_copowerCompHom_assoc, incl_incl_copowerCompHom,
    copowerIncl_matrix_of_eq A (fun p => (p.1.1, p.1.2, p.2)) hA]

/-- The comparison morphism with a direct sum over one index, taken inside, is the reindexing
of `PUnit × κ` by `κ`. -/
theorem copowerCompHom_leftUnit [DecidableEq κ] (A : Matrix (PUnit.{w + 1} × κ) κ k)
    (hA : ∀ p q, A p q = if p.2 = q then 1 else 0) (m : M) :
    (copower M κ).map (copowerIncl PUnit.unit m) ≫ copowerCompHom PUnit.{w + 1} κ m ≫
        (copowerMatrix A).app m = 𝟙 ((copower M κ).obj m) := by
  apply copower_hom_ext
  intro j
  rw [copowerIncl_map_assoc, incl_incl_copowerCompHom_assoc,
    copowerIncl_matrix_of_eq A (fun p => p.2) hA, Category.comp_id]

/-- The comparison morphism with a direct sum over one index, taken outside, is the
reindexing of `ι × PUnit` by `ι`. -/
theorem copowerCompHom_rightUnit [DecidableEq ι] (A : Matrix (ι × PUnit.{w + 1}) ι k)
    (hA : ∀ p q, A p q = if p.1 = q then 1 else 0) (m : M) :
    copowerIncl PUnit.unit ((copower M ι).obj m) ≫ copowerCompHom ι PUnit.{w + 1} m ≫
        (copowerMatrix A).app m = 𝟙 ((copower M ι).obj m) := by
  apply copower_hom_ext
  intro i
  rw [incl_incl_copowerCompHom_assoc, copowerIncl_matrix_of_eq A (fun p => p.1) hA,
    Category.comp_id]

end Coherence

section Converse

variable {k : Type w'} [Semiring k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [HasFiniteBiproducts M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
  {G : Type w''} [Group G] [Fintype G] {ι κ : Type w} [Fintype ι] [Fintype κ]

attribute [local instance] fiberAction

/-- The bilinearity of the action through the forgetful functor. -/
theorem actionLinear_fiberAction (k : Type w') [Semiring k] (M : Type u) [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M]
    [MonoidalLinear k M] (G : Type w) [Monoid G] : ActionLinear k (Action M G) M where
  add_actionHomLeft f g m := MonoidalPreadditive.add_whiskerRight (f := f.hom) (g := g.hom)
    (X := m)
  actionHomRight_add c _ _ f g :=
    MonoidalPreadditive.whiskerLeft_add (X := c.V) (f := f) (g := g)
  smul_actionHomLeft r _ _ f m := MonoidalLinear.smul_whiskerRight (X := m) r f.hom
  actionHomRight_smul r c _ _ f := MonoidalLinear.whiskerLeft_smul c.V r f

omit [MonoidalLinear k M] in
/-- A matrix transformation that commutes with the structure morphisms of two graded direct
sums at the regular object vanishes between indices of different degrees. -/
theorem smul_id_eq_zero_of_copowerMatrix_gradedHom (d : ι → G) (d' : κ → G) (A : Matrix ι κ k)
    (h : (regularAction M G).V ◁ (copowerMatrix A).app (𝟙_ M) ≫
        gradedHom d' (regularAction M G) (𝟙_ M) =
      gradedHom d (regularAction M G) (𝟙_ M) ≫
        (copowerMatrix A).app ((regularAction M G).V ⊗ 𝟙_ M))
    (i : ι) (j : κ) (hij : d i ≠ d' j) : A i j • 𝟙 (𝟙_ M) = 0 := by
  classical
  have key := congrArg (fun φ => copowerIncl i (𝟙_ M) ≫
    tens (regularIncl M G 1) ((copower M ι).obj (𝟙_ M)) ≫ φ ≫
      copowerProj j ((regularAction M G).V ⊗ 𝟙_ M) ≫ untens (regularProj M G (d i)) (𝟙_ M)) h
  simp only [Category.assoc] at key
  rw [← tens_naturality_assoc, gradedHom_proj_assoc, ← tens_naturality_assoc,
    tens_whiskerRight_assoc, regularIncl_rhoHom, mul_one, tens_untens_regular,
    if_neg (Ne.symm hij), comp_zero, comp_zero, comp_zero,
    tens_naturality_assoc, whiskerLeft_incl_gradedHom_assoc, copowerIncl_matrix_proj_assoc,
    tens_whiskerRight_assoc, regularIncl_rhoHom, mul_one, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, tens_untens_regular, if_pos rfl] at key
  exact key.symm

end Converse

end TensorCat
