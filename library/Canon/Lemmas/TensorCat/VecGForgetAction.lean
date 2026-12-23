/-
Finite-dimensional vector spaces as a module category over graded vector spaces.
-/
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Graded vector spaces act on vector spaces through the forgetful functor

Let `G` be a group and `k` a field. The category `Vec_G` of finite-dimensional `G`-graded
vector spaces with the trivial associator, in the matrix model `TensorCat.VecG k 1`, acts on
the category of finite-dimensional vector spaces by forgetting the grading and tensoring.
An object `X` of the matrix model is a homogeneous basis `X.ι`, so the vector space under `X`
is `X.ι → k` and its tensor product with a vector space `m` is the space `X.ι → m` of families
in `m`. The action is written in this form:

* `TensorCat.VecG.matAct`: a matrix `A` sends the family `v` to `j ↦ ∑ i, A i j • v i`;
* `TensorCat.VecG.forgetAction`: the action, `X ⊙ m = (X.ι → m)`, with the associativity
  constraint currying families over `X.ι × Y.ι` and the unit constraint evaluating a family
  over the one-point basis of the unit object. In particular `δ_g ⊙ m` is `m` for every `g`.

The action is bilinear on morphisms (`forgetAction_add_actionHomLeft` and the three lemmas
after it) and, for finite `G`, exact in the first variable
(`forgetAction_preservesFiniteLimits`, `forgetAction_preservesFiniteColimits`), because
every object of a semisimple category is projective
(`TensorCat.preservesFiniteLimits_of_isSemisimple`).

Nothing here mentions module categories; the statements are about Mathlib's actions of
monoidal categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe u v w

section Exact

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {D : Type*} [Category D] [Abelian D] (F : C ⥤ D)
  [F.Additive]

include k in
/-- Every object of a locally finite semisimple category is projective for its abelian
structure, so an additive functor out of it sends short exact sequences to short exact
sequences; here, that it preserves finite limits. -/
theorem preservesFiniteLimits_of_isSemisimple : PreservesFiniteLimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact preservesFiniteLimits_of_forall_projective F fun X =>
    CategoryTheory.Semisimple.projective_of_isSemisimple
      (fun X => IsSemisimple.isSemisimpleObject X) X

include k in
/-- An additive functor out of a locally finite semisimple category preserves finite
colimits. -/
theorem preservesFiniteColimits_of_isSemisimple : PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact preservesFiniteColimits_of_forall_projective F fun X =>
    CategoryTheory.Semisimple.projective_of_isSemisimple
      (fun X => IsSemisimple.isSemisimpleObject X) X

end Exact

namespace VecG

section MatAct

variable {k : Type u} [CommRing k] {ι κ μ : Type} [Fintype ι]
  (m : Type w) [AddCommGroup m] [Module k m]

/-- A matrix acts on families of vectors: the family `v` indexed by the rows goes to the family
`j ↦ ∑ i, A i j • v i` indexed by the columns. -/
def matAct (A : Matrix ι κ k) : (ι → m) →ₗ[k] (κ → m) :=
  LinearMap.pi fun j => ∑ i, A i j • LinearMap.proj i

variable {m}

/-- The value of the action of a matrix on a family, at a column. -/
theorem matAct_apply (A : Matrix ι κ k) (v : ι → m) (j : κ) :
    matAct m A v j = ∑ i, A i j • v i := by
  simp [matAct]

variable (m)

/-- The identity matrix acts as the identity. -/
theorem matAct_one [DecidableEq ι] : matAct m (1 : Matrix ι ι k) = LinearMap.id := by
  ext v j
  simp [matAct_apply, Matrix.one_apply]

/-- A product of matrices acts as the composite: first the left factor, then the right
one. -/
theorem matAct_mul [Fintype κ] (A : Matrix ι κ k) (B : Matrix κ μ k) :
    matAct m (A * B) = matAct m B ∘ₗ matAct m A := by
  ext v l
  simp only [matAct_apply, LinearMap.coe_comp, Function.comp_apply, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- The action of matrices on families is additive in the matrix. -/
theorem matAct_add (A B : Matrix ι κ k) : matAct m (A + B) = matAct m A + matAct m B := by
  ext v j
  simp [matAct_apply, add_smul, Finset.sum_add_distrib]

/-- The action of matrices on families commutes with scalars. -/
theorem matAct_smul (r : k) (A : Matrix ι κ k) : matAct m (r • A) = r • matAct m A := by
  ext v j
  simp [matAct_apply, Finset.smul_sum, smul_smul]

/-- The action of a matrix on families commutes with applying a linear map to every member
of a family. -/
theorem compLeft_comp_matAct {m' : Type w} [AddCommGroup m'] [Module k m'] (g : m →ₗ[k] m')
    (A : Matrix ι κ k) : g.compLeft κ ∘ₗ matAct m A = matAct m' A ∘ₗ g.compLeft ι := by
  ext v j
  simp [matAct_apply]

/-- A Kronecker product of matrices acts on a family indexed by pairs by letting the first
factor act on the first index and the second factor on the second index. -/
theorem matAct_kronecker {ι' κ' : Type} [Fintype ι'] (A : Matrix ι κ k) (B : Matrix ι' κ' k)
    (v : ι × ι' → m) (j : κ) (l : κ') :
    matAct m (Matrix.kroneckerMap (fun a b => a * b) A B) v (j, l) =
      matAct m B (matAct (ι' → m) A (fun i i' => v (i, i')) j) l := by
  simp only [matAct_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_apply,
    Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- A monomial matrix, with entry `s i` at `(i, e i)` for a bijection `e`, acts by reindexing
and scaling. -/
theorem matAct_of_equiv [DecidableEq κ] (e : ι ≃ κ) (s : ι → k) (v : ι → m) (j : κ) :
    matAct m (Matrix.of fun i j => if e i = j then s i else 0) v j =
      s (e.symm j) • v (e.symm j) := by
  rw [matAct_apply, Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

end MatAct

section Action

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- Finite-dimensional vector spaces as a module category over `G`-graded vector spaces
(with trivial associator), through the forgetful functor: the module product of the graded
vector space with homogeneous basis `X.ι` and the vector space `m` is the direct sum `X.ι → m`
of copies of `m`, so that `δ_g ⊙ m = m`; a matrix acts on families of vectors, and a linear
map acts on each member of a family. It is a definition and not an instance. -/
@[instance_reducible]
noncomputable def forgetAction :
    MonoidalLeftAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) where
  actionObj X m := FGModuleCat.of k (X.ι → m)
  actionHomLeft f m := FGModuleCat.ofHom (matAct m (mat f))
  actionHomRight X _ _ g := FGModuleCat.ofHom (g.hom.hom.compLeft X.ι)
  actionAssocIso X Y m := (LinearEquiv.curry k m X.ι Y.ι).toFGModuleCatIso
  actionUnitIso m := (LinearEquiv.funUnique PUnit k m).toFGModuleCatIso
  actionHom_def f g := rfl
  actionHomRight_id X m := rfl
  id_actionHomLeft X m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change matAct m (1 : Matrix X.ι X.ι k) v = v
    rw [matAct_one]
    rfl
  actionHom_comp {X Y Z m m' m''} f₁ f₂ g₁ g₂ := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext j
    change g₂.hom.hom (g₁.hom.hom (matAct m (mat f₁ * mat f₂) v j)) =
      g₂.hom.hom (matAct m' (mat f₂) (fun i => g₁.hom.hom (matAct m (mat f₁) v i)) j)
    have h := LinearMap.congr_fun (compLeft_comp_matAct m g₁.hom.hom (mat f₂))
      (matAct m (mat f₁) v)
    rw [matAct_mul]
    exact congrArg g₂.hom.hom (congrFun h j)
  actionAssocIso_hom_naturality {X₁ X₂ X₃ X₄ m m'} f g h := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext j l
    change h.hom.hom (matAct m (mat (f ⊗ₘ g)) v (j, l)) =
      h.hom.hom (matAct m (mat g) (matAct (X₃.ι → m) (mat f) (fun i i' => v (i, i')) j) l)
    exact congrArg h.hom.hom (matAct_kronecker m (mat f) (mat g) v j l)
  actionUnitIso_hom_naturality f := rfl
  whiskerLeft_actionHomLeft X Y Z f m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext p
    change matAct m (mat (X ◁ f)) v p = matAct m (mat f) (fun i' => v (p.1, i')) p.2
    have h := matAct_kronecker m (1 : Matrix X.ι X.ι k) (mat f) v p.1 p.2
    rw [matAct_one] at h
    exact h
  whiskerRight_actionHomLeft {X Y} Z f m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext p
    change matAct m (mat (f ▷ Z)) v p = matAct (Z.ι → m) (mat f) (fun i i' => v (i, i')) p.1 p.2
    have h := matAct_kronecker m (mat f) (1 : Matrix Z.ι Z.ι k) v p.1 p.2
    rw [matAct_one] at h
    exact h
  associator_actionHom X Y Z m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext i j l
    change matAct m (mat (α_ X Y Z).hom) v (i, j, l) = v ((i, j), l)
    rw [associator_hom_eq]
    exact (matAct_of_equiv m _ _ v (i, j, l)).trans (one_smul k _)
  leftUnitor_actionHom X m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext i
    change matAct m (mat (λ_ X).hom) v i = v (PUnit.unit, i)
    rw [leftUnitor_hom_eq]
    refine (matAct_of_equiv m _ _ v i).trans ?_
    change (((1 : kˣ)⁻¹ : kˣ) : k) • v (PUnit.unit, i) = _
    rw [inv_one, Units.val_one, one_smul]
  rightUnitor_actionHom X m := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    funext i
    change matAct m (mat (ρ_ X).hom) v i = v (i, PUnit.unit)
    rw [rightUnitor_hom_eq]
    exact (matAct_of_equiv m _ _ v i).trans (one_smul k _)

variable {k G}

/-- The carrier of the module product `X ⊙ m` is the type of families `X.ι → m`. -/
theorem forgetAction_actionHomLeft_apply
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : X ⟶ Y) (m : FGModuleCat.{u} k)
    (v : X.ι → m) (j : Y.ι) :
    ((forgetAction k G).actionHomLeft f m).hom.hom v j = ∑ i, mat f i j • v i :=
  matAct_apply (mat f) v j

/-- A linear map acts on the module product `X ⊙ m = (X.ι → m)` memberwise. -/
theorem forgetAction_actionHomRight_apply
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) {m m' : FGModuleCat.{u} k} (g : m ⟶ m')
    (v : X.ι → m) (i : X.ι) :
    ((forgetAction k G).actionHomRight X g).hom.hom v i = g.hom.hom (v i) := rfl

/-- The associativity constraint of the forgetful action is currying of families. -/
theorem forgetAction_actionAssocIso_hom_apply
    (X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k)
    (v : X.ι × Y.ι → m) (i : X.ι) (j : Y.ι) :
    ((forgetAction k G).actionAssocIso X Y m).hom.hom.hom v i j = v (i, j) := rfl

/-- The unit constraint of the forgetful action evaluates a family at its only index. -/
theorem forgetAction_actionUnitIso_hom_apply (m : FGModuleCat.{u} k) (v : PUnit → m) :
    ((forgetAction k G).actionUnitIso m).hom.hom.hom v = v PUnit.unit := rfl

/-- The forgetful action is additive in the morphism of graded vector spaces. -/
theorem forgetAction_add_actionHomLeft
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f g : X ⟶ Y)
    (m : FGModuleCat.{u} k) :
    (forgetAction k G).actionHomLeft (f + g) m =
      (forgetAction k G).actionHomLeft f m + (forgetAction k G).actionHomLeft g m := by
  refine FGModuleCat.hom_ext ?_
  change matAct m (mat f + mat g) = matAct m (mat f) + matAct m (mat g)
  rw [matAct_add]

/-- The forgetful action is additive in the morphism of vector spaces. -/
theorem forgetAction_actionHomRight_add
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) {m m' : FGModuleCat.{u} k}
    (f g : m ⟶ m') :
    (forgetAction k G).actionHomRight X (f + g) =
      (forgetAction k G).actionHomRight X f + (forgetAction k G).actionHomRight X g := rfl

/-- The forgetful action is `k`-linear in the morphism of graded vector spaces. -/
theorem forgetAction_smul_actionHomLeft (r : k)
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : X ⟶ Y)
    (m : FGModuleCat.{u} k) :
    (forgetAction k G).actionHomLeft (r • f) m = r • (forgetAction k G).actionHomLeft f m := by
  refine FGModuleCat.hom_ext ?_
  change matAct m (r • mat f) = r • matAct m (mat f)
  rw [matAct_smul]

/-- The forgetful action is `k`-linear in the morphism of vector spaces. -/
theorem forgetAction_actionHomRight_smul (r : k)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) {m m' : FGModuleCat.{u} k}
    (f : m ⟶ m') :
    (forgetAction k G).actionHomRight X (r • f) = r • (forgetAction k G).actionHomRight X f :=
  rfl

/-- For the forgetful action, acting on a fixed vector space is an additive functor of the
graded vector space. -/
theorem forgetAction_actionRight_additive (m : FGModuleCat.{u} k) :
    letI := forgetAction k G
    (actionRight (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) m).Additive := by
  let _ := forgetAction k G
  exact ⟨fun {X Y f g} => forgetAction_add_actionHomLeft f g m⟩

/-- The forgetful action is exact in the first variable: acting on a fixed vector space
preserves finite limits. -/
theorem forgetAction_preservesFiniteLimits [Finite G] (m : FGModuleCat.{u} k) :
    letI := forgetAction k G
    PreservesFiniteLimits (actionRight (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) m) := by
  let _ := forgetAction k G
  have := forgetAction_actionRight_additive (G := G) m
  exact preservesFiniteLimits_of_isSemisimple k _

/-- The forgetful action is exact in the first variable: acting on a fixed vector space
preserves finite colimits. -/
theorem forgetAction_preservesFiniteColimits [Finite G] (m : FGModuleCat.{u} k) :
    letI := forgetAction k G
    PreservesFiniteColimits
      (actionRight (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) m) := by
  let _ := forgetAction k G
  have := forgetAction_actionRight_additive (G := G) m
  exact preservesFiniteColimits_of_isSemisimple k _

end Action

end VecG

end TensorCat
