import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The augmentation of zeroth singular homology

Mathlib defines the augmentation `TopCat.singularHomology₀ε X R : H_0(X; R) ⟶ R`, which sends the
class of every point to the identity of the coefficient object `R`, and shows that it is an
isomorphism for a path-connected space.  This file adds:

* `SSet.homology₀_hom_ext`: morphisms out of the zeroth homology of a simplicial set are
  determined by their values on the classes of vertices;
* `SSet.homologyMap_homology₀εB`, `AlgebraicTopology.singularHomologyFunctor_map_singularHomology₀ε`:
  the augmentation is natural;
* `AlgebraicTopology.isIso_singularHomologyFunctor_zero_map`: every continuous map between
  path-connected spaces induces an isomorphism on `H_0`;
* `AlgebraicTopology.exists_isLimit_kernelFork_singularHomology₀ε`: for a space with exactly two
  path components the kernel of the augmentation (the reduced zeroth homology) is the coefficient
  object;
* `Joined.eq_of_totallyDisconnectedSpace`: in a totally disconnected space distinct points are
  not joined by a path.

The file begins with three facts on kernels in preadditive categories used for the last-but-one
item: a kernel of `g` gives a kernel of `e ≫ g` for an isomorphism `e`
(`CategoryTheory.Limits.KernelFork.isLimitOfIsoComp`), two kernels of one morphism have isomorphic
sources (`CategoryTheory.Limits.KernelFork.nonempty_iso_of_isLimit`), and in a coproduct of two
copies of an object the difference of the two inclusions is a kernel of the fold map
(`CategoryTheory.Limits.isLimitKernelForkSigmaDescId`).
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A kernel of `g` gives a kernel of `e ≫ g` when `e` is an isomorphism. -/
noncomputable def KernelFork.isLimitOfIsoComp {X X' Y K : C} {g : X ⟶ Y} {i : K ⟶ X}
    {w : i ≫ g = 0} (hi : IsLimit (KernelFork.ofι i w)) (e : X' ⟶ X) [IsIso e] :
    IsLimit (KernelFork.ofι (i ≫ inv e) (by simp [w] : (i ≫ inv e) ≫ e ≫ g = 0)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g' h => KernelFork.IsLimit.lift' hi (g' ≫ e) (by rw [Category.assoc, h]) |>.1)
    (fun g' h => by
      have := (KernelFork.IsLimit.lift' hi (g' ≫ e) (by rw [Category.assoc, h])).2
      simp only [Fork.ι_ofι] at this
      rw [reassoc_of% this, IsIso.hom_inv_id, Category.comp_id])
    (fun g' h m hm => by
      apply Fork.IsLimit.hom_ext hi
      have := (KernelFork.IsLimit.lift' hi (g' ≫ e) (by rw [Category.assoc, h])).2
      simp only [Fork.ι_ofι] at this ⊢
      rw [this, ← hm, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])

/-- Two kernels of the same morphism have isomorphic sources. -/
theorem KernelFork.nonempty_iso_of_isLimit {X Y K K' : C} {f f' : X ⟶ Y} (hf : f = f')
    {i : K ⟶ X} {w : i ≫ f = 0} {i' : K' ⟶ X} {w' : i' ≫ f' = 0}
    (h : IsLimit (KernelFork.ofι i w)) (h' : IsLimit (KernelFork.ofι i' w')) :
    Nonempty (K ≅ K') := by
  subst hf
  exact ⟨IsLimit.conePointUniqueUpToIso h h'⟩

/-- In a coproduct of copies of an object `A` indexed by a type with exactly two elements `a`
and `b`, the difference of the two inclusions is a kernel of the fold map to `A`. -/
noncomputable def isLimitKernelForkSigmaDescId {J : Type w} (A : C)
    [HasCoproduct (fun _ : J => A)] {a b : J} (hab : a ≠ b) (h : ∀ c, c = a ∨ c = b) :
    IsLimit (KernelFork.ofι (Sigma.ι (fun _ : J => A) a - Sigma.ι (fun _ : J => A) b)
      (by simp : _ ≫ Sigma.desc (fun _ => 𝟙 A) = 0)) := by
  classical
  let p : (∐ fun _ : J => A) ⟶ A := Sigma.desc (fun j => if j = a then 𝟙 A else 0)
  let q : (∐ fun _ : J => A) ⟶ A := Sigma.desc (fun j => if j = b then 𝟙 A else 0)
  have hpa : Sigma.ι (fun _ : J => A) a ≫ p = 𝟙 A := by simp [p]
  have hpb : Sigma.ι (fun _ : J => A) b ≫ p = 0 := by simp [p, hab.symm]
  have hqa : Sigma.ι (fun _ : J => A) a ≫ q = 0 := by simp [q, hab]
  have hqb : Sigma.ι (fun _ : J => A) b ≫ q = 𝟙 A := by simp [q]
  have hid : p ≫ Sigma.ι (fun _ : J => A) a + q ≫ Sigma.ι (fun _ : J => A) b = 𝟙 _ := by
    ext c
    rcases h c with rfl | rfl
    · rw [Preadditive.comp_add, reassoc_of% hpa, reassoc_of% hqa]; simp
    · rw [Preadditive.comp_add, reassoc_of% hpb, reassoc_of% hqb]; simp
  have hfold : p + q = Sigma.desc (fun _ => 𝟙 A) := by
    ext c
    rcases h c with rfl | rfl
    · rw [Preadditive.comp_add, hpa, hqa]; simp
    · rw [Preadditive.comp_add, hpb, hqb]; simp
  refine KernelFork.IsLimit.ofι _ _ (fun g' _ => g' ≫ p) (fun g' hg' => ?_)
    (fun g' hg' m hm => ?_)
  · have h0 : g' ≫ q = -(g' ≫ p) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← Preadditive.comp_add, hfold, hg']
    calc (g' ≫ p) ≫ (Sigma.ι (fun _ : J => A) a - Sigma.ι (fun _ : J => A) b)
        = g' ≫ (p ≫ Sigma.ι (fun _ : J => A) a + q ≫ Sigma.ι (fun _ : J => A) b) := by
          rw [Preadditive.comp_sub, Preadditive.comp_add, Category.assoc,
            ← Category.assoc g' q, h0, Preadditive.neg_comp, Category.assoc, sub_eq_add_neg]
      _ = g' := by rw [hid, Category.comp_id]
  · rw [← hm, Category.assoc, Preadditive.sub_comp, hpa, hpb, sub_zero, Category.comp_id]

end CategoryTheory.Limits

open CategoryTheory Limits Simplicial

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- Two morphisms out of the zeroth homology of a simplicial set agree as soon as they agree on
the classes of all vertices. -/
theorem homology₀_hom_ext {X : SSet.{w}} {R T : C} {g h : X.homology R 0 ⟶ T}
    (H : ∀ x : X _⦋0⦌,
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ g =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ h) : g = h := by
  rw [← cancel_epi ((X.chainComplex R).homologyπ 0),
    ← cancel_epi (inv ((X.chainComplex R).iCycles 0))]
  apply chainComplex_hom_ext
  intro x
  have hx : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0)
      = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles 0), Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  rw [reassoc_of% hx, reassoc_of% hx]
  exact H x

/-- The augmentation of the zeroth homology of simplicial sets is natural. -/
@[reassoc (attr := simp)]
theorem homologyMap_homology₀εB {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply homology₀_hom_ext
  intro x
  rw [liftCycles_ιChainComplex_homologyπ_homology₀ε]
  dsimp only [SSet.homologyMap]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [ι_chainComplexMap_f]
  exact liftCycles_ιChainComplex_homologyπ_homology₀ε Y R (f.app _ x)

end SSet

/-- In a totally disconnected space two points joined by a path are equal. -/
theorem Joined.eq_of_totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨p⟩ := h
  exact (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- The augmentation of zeroth singular homology is natural in the space. -/
@[reassoc (attr := simp)]
theorem singularHomologyFunctor_map_singularHomology₀ε {X Y : TopCat.{w}} (f : X ⟶ Y) (R : C) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R
      = X.singularHomology₀ε R :=
  SSet.homologyMap_homology₀εB (TopCat.toSSet.map f) R

/-- A continuous map between path-connected spaces induces an isomorphism on zeroth singular
homology. -/
theorem isIso_singularHomologyFunctor_zero_map {X Y : TopCat.{w}} [PathConnectedSpace X]
    [PathConnectedSpace Y] (f : X ⟶ Y) (R : C) :
    IsIso (((singularHomologyFunctor C 0).obj R).map f) := by
  have h := singularHomologyFunctor_map_singularHomology₀ε f R
  have : IsIso (((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε R)

/-- For a space with exactly two path components, the kernel of the augmentation of zeroth
singular homology is the coefficient object. -/
theorem exists_isLimit_kernelFork_singularHomology₀ε (X : TopCat.{w}) (R : C)
    {a b : ZerothHomotopy X} (hab : a ≠ b) (h : ∀ c, c = a ∨ c = b) :
    ∃ (i : R ⟶ ((singularHomologyFunctor C 0).obj R).obj X)
      (w : i ≫ X.singularHomology₀ε R = 0), Nonempty (IsLimit (KernelFork.ofι i w)) := by
  suffices H : ∀ f : ((singularHomologyFunctor C 0).obj R).obj X ⟶ R,
      (X.singularHomology₀Iso R).hom ≫ Sigma.desc (fun _ => 𝟙 R) = f →
        ∃ (i : R ⟶ ((singularHomologyFunctor C 0).obj R).obj X) (w : i ≫ f = 0),
          Nonempty (IsLimit (KernelFork.ofι i w)) from
    H _ (X.singularHomology₀Iso_sigma_desc_id R)
  rintro f rfl
  exact ⟨_, _, ⟨KernelFork.isLimitOfIsoComp (isLimitKernelForkSigmaDescId R hab h)
    (X.singularHomology₀Iso R).hom⟩⟩

end AlgebraicTopology
