/-
The coordinate functor of graded vector spaces; graded vector spaces over a trivial group.
-/
import Canon.Lemmas.TensorCat.VecG.Comap
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# The coordinate functor of `Vec_G^ω`

The coordinate functor `TensorCat.VecG.toModuleCat ω` sends an object of `Vec_G^ω` to the
space of functions on its basis vectors and a morphism to the linear map of its matrix; it
forgets the degrees. It is linear and faithful, and when the cocycle is constant equal to
`1` it is monoidal: this is the fibre functor of `Vec_G`.

* `TensorCat.VecG.toModuleCat ω`, with instances `Additive`, `Linear k`, `Faithful`;
  `TensorCat.VecG.toModuleCat_full`: it is full when `G` is trivial.
* `TensorCat.VecG.toModuleCatCoreMonoidal hω`: the monoidal structure, when `ω` is constant
  equal to `1`.
* `TensorCat.VecG.isTensorEquivalent_fgModuleCat_of_subsingleton`: for a trivial group `G`,
  the category `Vec_G^ω` is tensor equivalent to the category of finite dimensional vector
  spaces.
* `TensorCat.VecG.subsingleton_of_isTensorEquivalent_fgModuleCat`: conversely, if `Vec_G^ω`
  is tensor equivalent to the category of finite dimensional vector spaces then `G` is
  trivial.
* `TensorCat.VecG.isTensorEquivalent_component_one_fgModuleCat`: the component of degree
  `1` of the grading defined by an injective homomorphism is tensor equivalent to the
  category of finite dimensional vector spaces.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace TensorCat

namespace VecG

open groupCohomology

section Coordinates

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The coordinate functor of `Vec_G^ω`: an object goes to the space of functions on its
basis vectors, a morphism to the linear map given by its matrix acting on row vectors. It
forgets the degrees. -/
noncomputable def toModuleCat : VecG k ω ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (X.ι → k)
  map t := ModuleCat.ofHom (Matrix.toLinearMapRight' (mat t))
  map_id X := by
    ext1
    exact Matrix.toLinearMapRight'_one
  map_comp s t := by
    ext1
    exact Matrix.toLinearMapRight'_mul (mat s) (mat t)

variable {ω}

theorem toModuleCat_map_apply {X Y : VecG k ω} (t : X ⟶ Y) (x : X.ι → k) (j : Y.ι) :
    ((toModuleCat ω).map t).hom x j = ∑ i, x i * mat t i j := rfl

theorem hom_toModuleCat_map {X Y : VecG k ω} (t : X ⟶ Y) :
    ((toModuleCat ω).map t).hom = Matrix.toLinearMapRight' (mat t) := rfl

instance toModuleCat_additive : (toModuleCat ω).Additive where
  map_add {_ _} s t := by
    ext1
    exact map_add Matrix.toLinearMapRight' (mat s) (mat t)

instance toModuleCat_linear : (toModuleCat ω).Linear k where
  map_smul {X Y} t a := by
    ext x
    funext j
    change ∑ i, x i * (a * mat t i j) = a * ∑ i, x i * mat t i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

instance toModuleCat_faithful : (toModuleCat ω).Faithful where
  map_injective h :=
    mat_injective (Matrix.toLinearMapRight'.injective (congrArg ModuleCat.Hom.hom h))

/-- On `Vec` of a trivial group the coordinate functor is full. -/
theorem toModuleCat_full [Subsingleton G] : (toModuleCat ω).Full where
  map_surjective f :=
    ⟨ofMat (Matrix.toLinearMapRight'.symm f.hom)
        (fun _ _ h => absurd (Subsingleton.elim _ _) h),
      ModuleCat.hom_ext (Matrix.toLinearMapRight'.apply_symm_apply f.hom)⟩

end Coordinates

section Monoidal

variable {k : Type u} [CommRing k]

/-- Functions on a product of two finite types are the tensor product of the functions on
the factors: `v ⊗ w` is the function `(i, j) ↦ v i * w j`. -/
noncomputable def piTensorEquiv (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] : (I → k) ⊗[k] (J → k) ≃ₗ[k] (I × J → k) :=
  ((Pi.basisFun k I).tensorProduct (Pi.basisFun k J)).equivFun

theorem piTensorEquiv_tmul {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (v : I → k) (w : J → k) (p : I × J) :
    piTensorEquiv I J (v ⊗ₜ[k] w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [piTensorEquiv, mul_comm]

variable {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The comparison `𝟙 ≅ F 𝟙` of the coordinate functor. -/
noncomputable def toModuleCatε :
    𝟙_ (ModuleCat.{u} k) ≅ (toModuleCat ω).obj (𝟙_ (VecG k ω)) :=
  (LinearEquiv.funUnique PUnit k k).symm.toModuleIso

/-- The comparison `F X ⊗ F Y ≅ F (X ⊗ Y)` of the coordinate functor. -/
noncomputable def toModuleCatμ (X Y : VecG k ω) :
    (toModuleCat ω).obj X ⊗ (toModuleCat ω).obj Y ≅ (toModuleCat ω).obj (X ⊗ Y) :=
  (piTensorEquiv X.ι Y.ι).toModuleIso

variable {ω}

theorem toModuleCatε_hom_apply (c : k) (u : PUnit) :
    (toModuleCatε ω).hom.hom c u = c := rfl

theorem toModuleCatμ_hom_tmul {X Y : VecG k ω} (x : X.ι → k) (y : Y.ι → k)
    (p : X.ι × Y.ι) : (toModuleCatμ ω X Y).hom.hom (x ⊗ₜ[k] y) p = x p.1 * y p.2 :=
  piTensorEquiv_tmul x y p

theorem sum_prod_mul_ite_snd {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (a c : I → k) (b : J → k) (j₀ : J) :
    ∑ p : I × J, a p.1 * b p.2 * (if p.2 = j₀ then c p.1 else 0) =
      (∑ i, a i * c i) * b j₀ := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos rfl]
    ring
  · intro j _ hj
    rw [if_neg hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_prod_mul_ite_fst {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (a : I → k) (b c : J → k) (i₀ : I) :
    ∑ p : I × J, a p.1 * b p.2 * (if p.1 = i₀ then c p.2 else 0) =
      a i₀ * ∑ j, b j * c j := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos rfl]
    ring
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem toLinearMapRight'_apply_apply {I J : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I J k) (x : I → k) (j : J) :
    Matrix.toLinearMapRight' M x j = ∑ i, x i * M i j := rfl

theorem toModuleCatμ_natural_left {X Y : VecG k ω} (t : X ⟶ Y) (X' : VecG k ω) :
    (toModuleCat ω).map t ▷ (toModuleCat ω).obj X' ≫ (toModuleCatμ ω Y X').hom =
      (toModuleCatμ ω X X').hom ≫ (toModuleCat ω).map (t ▷ X') := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x : X.ι → k) (x' : X'.ι → k)
  funext (q : Y.ι × X'.ι)
  change piTensorEquiv Y.ι X'.ι ((Matrix.toLinearMapRight' (mat t) x) ⊗ₜ[k] x') q =
    Matrix.toLinearMapRight' (mat (t ▷ X')) (piTensorEquiv X.ι X'.ι (x ⊗ₜ[k] x')) q
  rw [piTensorEquiv_tmul, toLinearMapRight'_apply_apply, toLinearMapRight'_apply_apply]
  simp only [piTensorEquiv_tmul]
  refine (sum_prod_mul_ite_snd x (fun i => mat t i q.1) x' q.2).symm.trans ?_
  exact Finset.sum_congr rfl fun p _ => by rw [mat_whiskerRight]

theorem toModuleCatμ_natural_right {X Y : VecG k ω} (X' : VecG k ω) (t : X ⟶ Y) :
    (toModuleCat ω).obj X' ◁ (toModuleCat ω).map t ≫ (toModuleCatμ ω X' Y).hom =
      (toModuleCatμ ω X' X).hom ≫ (toModuleCat ω).map (X' ◁ t) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x' : X'.ι → k) (x : X.ι → k)
  funext (q : X'.ι × Y.ι)
  change piTensorEquiv X'.ι Y.ι (x' ⊗ₜ[k] (Matrix.toLinearMapRight' (mat t) x)) q =
    Matrix.toLinearMapRight' (mat (X' ◁ t)) (piTensorEquiv X'.ι X.ι (x' ⊗ₜ[k] x)) q
  rw [piTensorEquiv_tmul, toLinearMapRight'_apply_apply, toLinearMapRight'_apply_apply]
  simp only [piTensorEquiv_tmul]
  refine (sum_prod_mul_ite_fst x' x (fun j => mat t j q.2) q.1).symm.trans ?_
  exact Finset.sum_congr rfl fun p _ => by rw [mat_whiskerLeft]

theorem toLinearMapRight'_monomial_apply {I J : Type} [Fintype I] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (s x : I → k) (j : J) :
    Matrix.toLinearMapRight' (Matrix.of fun i j => if e i = j then s i else 0) x j =
      x (e.symm j) * s (e.symm j) := by
  rw [toLinearMapRight'_apply_apply, Finset.sum_eq_single (e.symm j)]
  · rw [Matrix.of_apply, if_pos (e.apply_symm_apply j)]
  · intro i _ hi
    rw [Matrix.of_apply, if_neg, mul_zero]
    rintro rfl
    exact hi (e.symm_apply_apply i).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem toModuleCat_associativity (hω : ∀ a b c : G, ω.1 a b c = 1) (X Y Z : VecG k ω) :
    (toModuleCatμ ω X Y).hom ▷ (toModuleCat ω).obj Z ≫ (toModuleCatμ ω (X ⊗ Y) Z).hom ≫
        (toModuleCat ω).map (α_ X Y Z).hom =
      (α_ ((toModuleCat ω).obj X) ((toModuleCat ω).obj Y) ((toModuleCat ω).obj Z)).hom ≫
        (toModuleCat ω).obj X ◁ (toModuleCatμ ω Y Z).hom ≫ (toModuleCatμ ω X (Y ⊗ Z)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro (x : X.ι → k) (y : Y.ι → k) (z : Z.ι → k)
  funext (q : X.ι × Y.ι × Z.ι)
  refine (toLinearMapRight'_monomial_apply (Equiv.prodAssoc X.ι Y.ι Z.ι)
    (fun p => (ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k))
    (piTensorEquiv (X.ι × Y.ι) Z.ι (piTensorEquiv X.ι Y.ι (x ⊗ₜ[k] y) ⊗ₜ[k] z)) q).trans ?_
  change piTensorEquiv (X.ι × Y.ι) Z.ι (piTensorEquiv X.ι Y.ι (x ⊗ₜ[k] y) ⊗ₜ[k] z)
      ((q.1, q.2.1), q.2.2) * (ω.1 (X.deg q.1) (Y.deg q.2.1) (Z.deg q.2.2) : k) =
    piTensorEquiv X.ι (Y.ι × Z.ι) (x ⊗ₜ[k] piTensorEquiv Y.ι Z.ι (y ⊗ₜ[k] z)) q
  rw [hω, Units.val_one, mul_one, piTensorEquiv_tmul, piTensorEquiv_tmul, piTensorEquiv_tmul,
    piTensorEquiv_tmul, mul_assoc]

theorem toModuleCat_left_unitality (hω : ∀ a b c : G, ω.1 a b c = 1) (X : VecG k ω) :
    (λ_ ((toModuleCat ω).obj X)).hom =
      (toModuleCatε ω).hom ▷ (toModuleCat ω).obj X ≫ (toModuleCatμ ω (𝟙_ (VecG k ω)) X).hom ≫
        (toModuleCat ω).map (λ_ X).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (c : k) (x : X.ι → k)
  funext (i : X.ι)
  refine Eq.trans ?_ (toLinearMapRight'_monomial_apply (Equiv.punitProd X.ι)
    (fun p => (((ω.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k))
    (piTensorEquiv PUnit X.ι ((fun _ : PUnit => c) ⊗ₜ[k] x)) i).symm
  change c * x i = piTensorEquiv PUnit X.ι ((fun _ : PUnit => c) ⊗ₜ[k] x) (PUnit.unit, i) *
    (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k)
  rw [hω, inv_one, Units.val_one, mul_one, piTensorEquiv_tmul]

theorem toModuleCat_right_unitality (hω : ∀ a b c : G, ω.1 a b c = 1) (X : VecG k ω) :
    (ρ_ ((toModuleCat ω).obj X)).hom =
      (toModuleCat ω).obj X ◁ (toModuleCatε ω).hom ≫ (toModuleCatμ ω X (𝟙_ (VecG k ω))).hom ≫
        (toModuleCat ω).map (ρ_ X).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro (x : X.ι → k) (c : k)
  funext (i : X.ι)
  refine Eq.trans ?_ (toLinearMapRight'_monomial_apply (Equiv.prodPUnit X.ι)
    (fun p => (ω.1 (X.deg p.1) 1 1 : k))
    (piTensorEquiv X.ι PUnit (x ⊗ₜ[k] (fun _ : PUnit => c))) i).symm
  change c * x i = piTensorEquiv X.ι PUnit (x ⊗ₜ[k] (fun _ : PUnit => c)) (i, PUnit.unit) *
    (ω.1 (X.deg i) 1 1 : k)
  rw [hω, Units.val_one, mul_one, piTensorEquiv_tmul, mul_comm]

/-- When the cocycle is constant equal to `1`, the coordinate functor is monoidal. -/
noncomputable def toModuleCatCoreMonoidal (hω : ∀ a b c : G, ω.1 a b c = 1) :
    (toModuleCat ω).CoreMonoidal where
  εIso := toModuleCatε ω
  μIso := toModuleCatμ ω
  μIso_hom_natural_left t X' := toModuleCatμ_natural_left t X'
  μIso_hom_natural_right X' t := toModuleCatμ_natural_right X' t
  associativity X Y Z := toModuleCat_associativity hω X Y Z
  left_unitality X := toModuleCat_left_unitality hω X
  right_unitality X := toModuleCat_right_unitality hω X

end Monoidal

section Equivalence

variable {k : Type u} [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- A 3-cocycle on a trivial group is constant equal to `1`. -/
theorem cocycle_eq_one_of_subsingleton [Subsingleton G] (a b c : G) : ω.1 a b c = 1 := by
  rw [Subsingleton.elim a 1, Subsingleton.elim b 1, Subsingleton.elim c 1]
  exact (groupCohomology.mem_mulCocycles₃.1 ω.2).map_one_one_one

/-- Every finite dimensional vector space is, up to isomorphism, the space of coordinates
of an object of `Vec_G^ω`. -/
theorem exists_iso_toModuleCat_obj (Y : ModuleCat.{u} k) (hY : Module.Finite k Y) :
    ∃ X : VecG k ω, Nonempty ((toModuleCat ω).obj X ≅ Y) :=
  ⟨Obj.of k ω (Fin (Module.finrank k Y)) fun _ => 1,
    ⟨(Module.finBasis k Y).equivFun.symm.toModuleIso⟩⟩

/-- For a trivial group `G`, the category `Vec_G^ω` is tensor equivalent to the category of
finite dimensional vector spaces, by the coordinate functor. -/
theorem isTensorEquivalent_fgModuleCat_of_subsingleton [Subsingleton G] :
    IsTensorEquivalent k (VecG k ω) (FGModuleCat.{u} k) := by
  let _ := (toModuleCatCoreMonoidal (cocycle_eq_one_of_subsingleton ω)).toMonoidal
  have := toModuleCat_full (ω := ω)
  exact SubcategoryLift.isTensorEquivalent (ModuleCat.isFG k) (toModuleCat ω)
    (fun X => (inferInstance : Module.Finite k (X.ι → k)))
    (fun Y hY => exists_iso_toModuleCat_obj ω Y hY)

/-- If `Vec_G^ω` is tensor equivalent to the category of finite dimensional vector spaces,
then `G` is trivial: the simple objects `δ_g` all go to the one simple vector space. -/
theorem subsingleton_of_isTensorEquivalent_fgModuleCat
    (h : IsTensorEquivalent k (VecG k ω) (FGModuleCat.{u} k)) : Subsingleton G := by
  obtain ⟨F, _, _, hE⟩ := h
  refine ⟨fun g g' => ?_⟩
  have hg : Simple (F.obj (single k ω g)) := simple_obj F _
  have hg' : Simple (F.obj (single k ω g')) := simple_obj F _
  obtain ⟨e⟩ := fgModuleCat_simple_iso (F.obj (single k ω g))
  obtain ⟨e'⟩ := fgModuleCat_simple_iso (F.obj (single k ω g'))
  exact single_iso_iff.1 ⟨F.preimageIso (e ≪≫ e'.symm)⟩

/-- The kernel of an injective homomorphism is a trivial group. -/
theorem subsingleton_ker_of_injective {Z : Type*} [Group Z] {φ : G →* Z}
    (hφ : Function.Injective φ) : Subsingleton φ.ker :=
  ⟨fun a b => Subtype.ext (hφ ((MonoidHom.mem_ker.1 a.2).trans (MonoidHom.mem_ker.1 b.2).symm))⟩

/-- The component of degree `1` of the grading of `Vec_G^ω` defined by an injective
homomorphism is tensor equivalent to the category of finite dimensional vector spaces. -/
theorem isTensorEquivalent_component_one_fgModuleCat {Z : Type*} [Group Z] (φ : G →* Z)
    (hφ : Function.Injective φ) :
    IsTensorEquivalent k ((gradingOfHom (k := k) (ω := ω) φ).component 1).FullSubcategory
      (FGModuleCat.{u} k) := by
  have := subsingleton_ker_of_injective hφ
  exact (isTensorEquivalent_comap_ker φ ω).symm.trans
    (isTensorEquivalent_fgModuleCat_of_subsingleton _)

end Equivalence

end VecG

end TensorCat
