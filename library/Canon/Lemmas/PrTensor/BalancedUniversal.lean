/-
The lineator laws of the functor out of a relative Deligne–Kelly tensor product of bimodule
categories that a balanced functor of bimodule categories induces, and the resulting
universal property for balanced functors of bimodule categories.
-/
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.Lemmas.PrTensor.BalancedComparison

/-!
# The universal property of the relative tensor product for bimodule categories

Let `b : M × N → P` be a relative Deligne–Kelly tensor product that is a balanced functor of
bimodule categories, and let `R : M × N → P'` be a cocontinuous balanced functor of bimodule
categories. The cocontinuous linear functor `H₀ : P ⥤ P'` through which `R` factors carries
the natural families of isomorphisms `H₀ (a ⊙ₗ q) ≅ a ⊙ₗ H₀ q` and `H₀ (q ⊙ᵣ c) ≅ H₀ q ⊙ᵣ c`
of `PrTensorLemmas.exists_leftLineator` and `PrTensorLemmas.exists_rightLineator`. This file
shows that they satisfy the laws of the lineators of a bimodule functor: each law is an
equality of natural transformations of cocontinuous linear functors on `P`, so that it may
be checked on the objects `b (m, n)`, where it follows from the laws of the lineators of `b`
and of `R`.

## Main results

* `PrTensorLemmas.leftLineator_naturality_obj`, `leftLineator_associativity`,
  `leftLineator_unitality`, and their analogues on the right: the laws of a left and of a
  right lineator.
* `PrTensorLemmas.lineators_middle`: the compatibility of the two with the middle
  associators.
* `PrTensorLemmas.exists_bimoduleFunctor_isBalancedComparison`: the universal property: `R`
  factors through `b` by a cocontinuous bimodule functor, compatibly with the lineators.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section middle

variable {A C P' : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} C]
  [MonoidalCategory C] [Category.{v} P'] [MonoidalLeftAction A P'] [MonoidalRightAction C P']
  [TensorCat.BimoduleCategory A C P']

/-- The middle associator of a bimodule category is natural in the object acted on. -/
theorem actionHomRight_actionHomLeft_middleAssocIso_hom (a : A) {q q' : P'} (f : q ⟶ q')
    (c : C) :
    ((a ⊴ₗ f) ⊵ᵣ c) ≫ (TensorCat.BimoduleCategory.middleAssocIso a q' c).hom =
      (TensorCat.BimoduleCategory.middleAssocIso a q c).hom ≫ (a ⊴ₗ (f ⊵ᵣ c)) := by
  have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) f (𝟙 c)
  simpa using h

end middle

section comparison

variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {R : TensorCat.BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (R.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (R.functor.obj m) C]
  {H₀ : P ⥤ P'}
variable {e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n}

omit [TensorCat.BimoduleCategory A B M] in
/-- A natural family of morphisms `H₀ (a ⊙ₗ q) ⟶ a ⊙ₗ H₀ q` with the prescribed values at the
objects `b (m, n)` is natural in the acting object. -/
theorem leftLineator_naturality_obj (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b R H₀ e) {a a' : A} (f : a ⟶ a')
    (t : ∀ q : P, H₀.obj (a ⊙ₗ q) ⟶ a ⊙ₗ H₀.obj q)
    (ht : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (a ⊴ₗ g) ≫ t q' = t q ≫ (a ⊴ₗ H₀.map g))
    (hp : ∀ (m : M) (n : N), t ((b.functor.obj m).obj n) = (pureLeftLineator e a m n).hom)
    (t' : ∀ q : P, H₀.obj (a' ⊙ₗ q) ⟶ a' ⊙ₗ H₀.obj q)
    (ht' : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (a' ⊴ₗ g) ≫ t' q' = t' q ≫ (a' ⊴ₗ H₀.map g))
    (hp' : ∀ (m : M) (n : N), t' ((b.functor.obj m).obj n) = (pureLeftLineator e a' m n).hom)
    (q : P) : H₀.map (f ⊵ₗ q) ≫ t' q = t q ≫ (f ⊵ₗ H₀.obj q) := by
  let x : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a' :=
    { app := fun q => H₀.map (f ⊵ₗ q) ≫ t' q
      naturality := fun q q' g => by
        change H₀.map (a ⊴ₗ g) ≫ H₀.map (f ⊵ₗ q') ≫ t' q' =
          (H₀.map (f ⊵ₗ q) ≫ t' q) ≫ (a' ⊴ₗ H₀.map g)
        rw [← H₀.map_comp_assoc, MonoidalLeftAction.action_exchange f g, H₀.map_comp_assoc,
          ht' g, Category.assoc] }
  let y : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a' :=
    { app := fun q => t q ≫ (f ⊵ₗ H₀.obj q)
      naturality := fun q q' g => by
        change H₀.map (a ⊴ₗ g) ≫ t q' ≫ (f ⊵ₗ H₀.obj q') =
          (t q ≫ (f ⊵ₗ H₀.obj q)) ≫ (a' ⊴ₗ H₀.map g)
        rw [reassoc_of% ht g, MonoidalLeftAction.action_exchange f (H₀.map g),
          Category.assoc] }
  have h := hU.natTrans_ext ((hPl a).comp k hH) (hH.comp k (hP'l a')) x y (fun m n => by
    have h1 := congrArg H₀.map (μₗ_naturality_left (b.functor.flip.obj n) f m)
    have h2 := he.1 (f ⊵ₗ m) n
    have h3 := δₗ_naturality_left (R.functor.flip.obj n) f m
    have h4 := MonoidalLeftAction.action_exchange f (e m n).inv
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1 h3
    simp only [Functor.map_comp] at h1
    change H₀.map (f ⊵ₗ _) ≫ t' _ = t _ ≫ (f ⊵ₗ _)
    rw [hp, hp', pureLeftLineator_hom, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4])
  exact congrArg (fun s => s.app q) h

omit [TensorCat.BimoduleCategory A B M] in
/-- Natural families of morphisms `H₀ (a ⊙ₗ q) ⟶ a ⊙ₗ H₀ q` with the prescribed values at the
objects `b (m, n)` satisfy the associativity law of a left lineator. -/
theorem leftLineator_associativity (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b R H₀ e) (a a' : A)
    (t₁ : ∀ q : P, H₀.obj (a ⊙ₗ q) ⟶ a ⊙ₗ H₀.obj q)
    (ht₁ : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (a ⊴ₗ g) ≫ t₁ q' = t₁ q ≫ (a ⊴ₗ H₀.map g))
    (hp₁ : ∀ (m : M) (n : N), t₁ ((b.functor.obj m).obj n) = (pureLeftLineator e a m n).hom)
    (t₂ : ∀ q : P, H₀.obj (a' ⊙ₗ q) ⟶ a' ⊙ₗ H₀.obj q)
    (ht₂ : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (a' ⊴ₗ g) ≫ t₂ q' = t₂ q ≫ (a' ⊴ₗ H₀.map g))
    (hp₂ : ∀ (m : M) (n : N), t₂ ((b.functor.obj m).obj n) = (pureLeftLineator e a' m n).hom)
    (t₁₂ : ∀ q : P, H₀.obj ((a ⊗ a') ⊙ₗ q) ⟶ (a ⊗ a') ⊙ₗ H₀.obj q)
    (ht₁₂ : ∀ {q q' : P} (g : q ⟶ q'),
      H₀.map ((a ⊗ a') ⊴ₗ g) ≫ t₁₂ q' = t₁₂ q ≫ ((a ⊗ a') ⊴ₗ H₀.map g))
    (hp₁₂ : ∀ (m : M) (n : N),
      t₁₂ ((b.functor.obj m).obj n) = (pureLeftLineator e (a ⊗ a') m n).hom)
    (q : P) :
    t₁₂ q ≫ (αₗ a a' (H₀.obj q)).hom =
      H₀.map (αₗ a a' q).hom ≫ t₁ (a' ⊙ₗ q) ≫ (a ⊴ₗ t₂ q) := by
  let x : (MonoidalLeftAction.curriedAction A P).obj (a ⊗ a') ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a' ⋙
        (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun q => t₁₂ q ≫ (αₗ a a' (H₀.obj q)).hom
      naturality := fun q q' g => by
        change H₀.map ((a ⊗ a') ⊴ₗ g) ≫ t₁₂ q' ≫ (αₗ a a' (H₀.obj q')).hom =
          (t₁₂ q ≫ (αₗ a a' (H₀.obj q)).hom) ≫ (a ⊴ₗ (a' ⊴ₗ H₀.map g))
        rw [reassoc_of% ht₁₂ g]
        simp }
  let y : (MonoidalLeftAction.curriedAction A P).obj (a ⊗ a') ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalLeftAction.curriedAction A P').obj a' ⋙
        (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun q => H₀.map (αₗ a a' q).hom ≫ t₁ (a' ⊙ₗ q) ≫ (a ⊴ₗ t₂ q)
      naturality := fun q q' g => by
        change H₀.map ((a ⊗ a') ⊴ₗ g) ≫ H₀.map (αₗ a a' q').hom ≫ t₁ (a' ⊙ₗ q') ≫
            (a ⊴ₗ t₂ q') =
          (H₀.map (αₗ a a' q).hom ≫ t₁ (a' ⊙ₗ q) ≫ (a ⊴ₗ t₂ q)) ≫ (a ⊴ₗ (a' ⊴ₗ H₀.map g))
        have n1 : H₀.map ((a ⊗ a') ⊴ₗ g) ≫ H₀.map (αₗ a a' q').hom =
            H₀.map (αₗ a a' q).hom ≫ H₀.map (a ⊴ₗ (a' ⊴ₗ g)) := by
          rw [← H₀.map_comp, ← H₀.map_comp]
          congr 1
          simp
        have n2 : (a ⊴ₗ H₀.map (a' ⊴ₗ g)) ≫ (a ⊴ₗ t₂ q') =
            (a ⊴ₗ t₂ q) ≫ (a ⊴ₗ (a' ⊴ₗ H₀.map g)) := by
          rw [← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalLeftAction.actionHomRight_comp, ht₂ g]
        rw [reassoc_of% n1, reassoc_of% ht₁ (a' ⊴ₗ g), n2]
        simp only [Category.assoc] }
  have h := hU.natTrans_ext ((hPl (a ⊗ a')).comp k hH)
    (hH.comp k ((hP'l a').comp k (hP'l a))) x y (fun m n => by
    have h0 := ht₁ (μₗ (b.functor.flip.obj n) a' m)
    have h1 := congrArg H₀.map (μₗ_associativity (b.functor.flip.obj n) a a' m)
    have h2 := he.1 (αₗ a a' m).hom n
    have h3 := δₗ_associativity (R.functor.flip.obj n) a a' m
    have h4 : ((a ⊗ a') ⊴ₗ (e m n).inv) ≫ (αₗ a a' (H₀.obj ((b.functor.obj m).obj n))).hom =
        (αₗ a a' ((R.functor.obj m).obj n)).hom ≫ (a ⊴ₗ (a' ⊴ₗ (e m n).inv)) := by
      simp
    have h5 : (a ⊴ₗ (e (a' ⊙ₗ m) n).inv) ≫ (a ⊴ₗ (e (a' ⊙ₗ m) n).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h0 h1 h3
    simp only [Functor.map_comp] at h1
    change t₁₂ _ ≫ (αₗ a a' _).hom = H₀.map (αₗ a a' _).hom ≫ t₁ (a' ⊙ₗ _) ≫ (a ⊴ₗ t₂ _)
    rw [hp₁₂, hp₂, pureLeftLineator_hom, pureLeftLineator_hom]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% h0, hp₁, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h5, ← reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3, h4])
  exact congrArg (fun s => s.app q) h

omit [TensorCat.BimoduleCategory A B M] in
/-- A natural family of morphisms `H₀ (𝟙 ⊙ₗ q) ⟶ 𝟙 ⊙ₗ H₀ q` with the prescribed values at the
objects `b (m, n)` satisfies the unit law of a left lineator. -/
theorem leftLineator_unitality (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (he : IsBalancedComparison b R H₀ e)
    (t : ∀ q : P, H₀.obj (𝟙_ A ⊙ₗ q) ⟶ 𝟙_ A ⊙ₗ H₀.obj q)
    (ht : ∀ {q q' : P} (g : q ⟶ q'),
      H₀.map (𝟙_ A ⊴ₗ g) ≫ t q' = t q ≫ (𝟙_ A ⊴ₗ H₀.map g))
    (hp : ∀ (m : M) (n : N),
      t ((b.functor.obj m).obj n) = (pureLeftLineator e (𝟙_ A) m n).hom)
    (q : P) : t q ≫ (λₗ (H₀.obj q)).hom = H₀.map (λₗ q).hom := by
  let x : (MonoidalLeftAction.curriedAction A P).obj (𝟙_ A) ⋙ H₀ ⟶ H₀ :=
    { app := fun q => t q ≫ (λₗ (H₀.obj q)).hom
      naturality := fun q q' g => by
        change H₀.map (𝟙_ A ⊴ₗ g) ≫ t q' ≫ (λₗ (H₀.obj q')).hom =
          (t q ≫ (λₗ (H₀.obj q)).hom) ≫ H₀.map g
        rw [reassoc_of% ht g]
        simp }
  let y : (MonoidalLeftAction.curriedAction A P).obj (𝟙_ A) ⋙ H₀ ⟶ H₀ :=
    { app := fun q => H₀.map (λₗ q).hom
      naturality := fun q q' g => by
        change H₀.map (𝟙_ A ⊴ₗ g) ≫ H₀.map (λₗ q').hom = H₀.map (λₗ q).hom ≫ H₀.map g
        rw [← H₀.map_comp, ← H₀.map_comp]
        congr 1
        simp }
  have h := hU.natTrans_ext ((hPl (𝟙_ A)).comp k hH) hH x y (fun m n => by
    have h1 := congrArg H₀.map (μₗ_unitality (C := A) (b.functor.flip.obj n) m)
    have h2 := he.inv_naturality_left (λₗ[A] m).hom n
    have h3 := δₗ_unitality_hom (C := A) (R.functor.flip.obj n) m
    have h4 : (𝟙_ A ⊴ₗ (e m n).inv) ≫ (λₗ (H₀.obj ((b.functor.obj m).obj n))).hom =
        (λₗ ((R.functor.obj m).obj n)).hom ≫ (e m n).inv := by
      simp
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1 h3
    simp only [Functor.map_comp] at h1
    change t _ ≫ (λₗ _).hom = H₀.map (λₗ _).hom
    rw [hp, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [h4, reassoc_of% h3, h2, Iso.hom_inv_id_assoc, h1])
  exact congrArg (fun s => s.app q) h

omit [TensorCat.BimoduleCategory B C N] in
/-- A natural family of morphisms `H₀ (q ⊙ᵣ c) ⟶ H₀ q ⊙ᵣ c` with the prescribed values at the
objects `b (m, n)` is natural in the acting object. -/
theorem rightLineator_naturality_obj (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (he : IsBalancedComparison b R H₀ e) {c c' : C} (f : c ⟶ c')
    (t : ∀ q : P, H₀.obj (q ⊙ᵣ c) ⟶ H₀.obj q ⊙ᵣ c)
    (ht : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (g ⊵ᵣ c) ≫ t q' = t q ≫ (H₀.map g ⊵ᵣ c))
    (hp : ∀ (m : M) (n : N), t ((b.functor.obj m).obj n) = (pureRightLineator e m n c).hom)
    (t' : ∀ q : P, H₀.obj (q ⊙ᵣ c') ⟶ H₀.obj q ⊙ᵣ c')
    (ht' : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (g ⊵ᵣ c') ≫ t' q' = t' q ≫ (H₀.map g ⊵ᵣ c'))
    (hp' : ∀ (m : M) (n : N), t' ((b.functor.obj m).obj n) = (pureRightLineator e m n c').hom)
    (q : P) : H₀.map (q ⊴ᵣ f) ≫ t' q = t q ≫ (H₀.obj q ⊴ᵣ f) := by
  let x : (MonoidalRightAction.curriedAction C P).obj c ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c' :=
    { app := fun q => H₀.map (q ⊴ᵣ f) ≫ t' q
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ c) ≫ H₀.map (q' ⊴ᵣ f) ≫ t' q' =
          (H₀.map (q ⊴ᵣ f) ≫ t' q) ≫ (H₀.map g ⊵ᵣ c')
        rw [← H₀.map_comp_assoc, ← MonoidalRightAction.action_exchange g f,
          H₀.map_comp_assoc, ht' g, Category.assoc] }
  let y : (MonoidalRightAction.curriedAction C P).obj c ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c' :=
    { app := fun q => t q ≫ (H₀.obj q ⊴ᵣ f)
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ c) ≫ t q' ≫ (H₀.obj q' ⊴ᵣ f) =
          (t q ≫ (H₀.obj q ⊴ᵣ f)) ≫ (H₀.map g ⊵ᵣ c')
        rw [reassoc_of% ht g, ← MonoidalRightAction.action_exchange (H₀.map g) f,
          Category.assoc] }
  have h := hU.natTrans_ext ((hPr c).comp k hH) (hH.comp k (hP'r c')) x y (fun m n => by
    have h1 := congrArg H₀.map (μᵣ_naturality_right (b.functor.obj m) n f)
    have h2 := he.2.1 m (n ⊴ᵣ f)
    have h3 := δᵣ_naturality_right (R.functor.obj m) n f
    have h4 := MonoidalRightAction.action_exchange (e m n).inv f
    simp only [Functor.map_comp] at h1
    change H₀.map (_ ⊴ᵣ f) ≫ t' _ = t _ ≫ (_ ⊴ᵣ f)
    rw [hp, hp', pureRightLineator_hom, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4])
  exact congrArg (fun s => s.app q) h

omit [TensorCat.BimoduleCategory B C N] in
/-- Natural families of morphisms `H₀ (q ⊙ᵣ c) ⟶ H₀ q ⊙ᵣ c` with the prescribed values at the
objects `b (m, n)` satisfy the associativity law of a right lineator. -/
theorem rightLineator_associativity (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (he : IsBalancedComparison b R H₀ e) (c c' : C)
    (t₁ : ∀ q : P, H₀.obj (q ⊙ᵣ c) ⟶ H₀.obj q ⊙ᵣ c)
    (ht₁ : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (g ⊵ᵣ c) ≫ t₁ q' = t₁ q ≫ (H₀.map g ⊵ᵣ c))
    (hp₁ : ∀ (m : M) (n : N), t₁ ((b.functor.obj m).obj n) = (pureRightLineator e m n c).hom)
    (t₂ : ∀ q : P, H₀.obj (q ⊙ᵣ c') ⟶ H₀.obj q ⊙ᵣ c')
    (ht₂ : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (g ⊵ᵣ c') ≫ t₂ q' = t₂ q ≫ (H₀.map g ⊵ᵣ c'))
    (hp₂ : ∀ (m : M) (n : N), t₂ ((b.functor.obj m).obj n) = (pureRightLineator e m n c').hom)
    (t₁₂ : ∀ q : P, H₀.obj (q ⊙ᵣ (c ⊗ c')) ⟶ H₀.obj q ⊙ᵣ (c ⊗ c'))
    (ht₁₂ : ∀ {q q' : P} (g : q ⟶ q'),
      H₀.map (g ⊵ᵣ (c ⊗ c')) ≫ t₁₂ q' = t₁₂ q ≫ (H₀.map g ⊵ᵣ (c ⊗ c')))
    (hp₁₂ : ∀ (m : M) (n : N),
      t₁₂ ((b.functor.obj m).obj n) = (pureRightLineator e m n (c ⊗ c')).hom)
    (q : P) :
    t₁₂ q ≫ (αᵣ (H₀.obj q) c c').hom =
      H₀.map (αᵣ q c c').hom ≫ t₂ (q ⊙ᵣ c) ≫ (t₁ q ⊵ᵣ c') := by
  let x : (MonoidalRightAction.curriedAction C P).obj (c ⊗ c') ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c ⋙
        (MonoidalRightAction.curriedAction C P').obj c' :=
    { app := fun q => t₁₂ q ≫ (αᵣ (H₀.obj q) c c').hom
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ (c ⊗ c')) ≫ t₁₂ q' ≫ (αᵣ (H₀.obj q') c c').hom =
          (t₁₂ q ≫ (αᵣ (H₀.obj q) c c').hom) ≫ ((H₀.map g ⊵ᵣ c) ⊵ᵣ c')
        rw [reassoc_of% ht₁₂ g]
        simp }
  let y : (MonoidalRightAction.curriedAction C P).obj (c ⊗ c') ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c ⋙
        (MonoidalRightAction.curriedAction C P').obj c' :=
    { app := fun q => H₀.map (αᵣ q c c').hom ≫ t₂ (q ⊙ᵣ c) ≫ (t₁ q ⊵ᵣ c')
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ (c ⊗ c')) ≫ H₀.map (αᵣ q' c c').hom ≫ t₂ (q' ⊙ᵣ c) ≫
            (t₁ q' ⊵ᵣ c') =
          (H₀.map (αᵣ q c c').hom ≫ t₂ (q ⊙ᵣ c) ≫ (t₁ q ⊵ᵣ c')) ≫ ((H₀.map g ⊵ᵣ c) ⊵ᵣ c')
        have n1 : H₀.map (g ⊵ᵣ (c ⊗ c')) ≫ H₀.map (αᵣ q' c c').hom =
            H₀.map (αᵣ q c c').hom ≫ H₀.map ((g ⊵ᵣ c) ⊵ᵣ c') := by
          rw [← H₀.map_comp, ← H₀.map_comp]
          congr 1
          simp
        have n2 : (H₀.map (g ⊵ᵣ c) ⊵ᵣ c') ≫ (t₁ q' ⊵ᵣ c') =
            (t₁ q ⊵ᵣ c') ≫ ((H₀.map g ⊵ᵣ c) ⊵ᵣ c') := by
          rw [← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft, ht₁ g]
        rw [reassoc_of% n1, reassoc_of% ht₂ (g ⊵ᵣ c), n2]
        simp only [Category.assoc] }
  have h := hU.natTrans_ext ((hPr (c ⊗ c')).comp k hH)
    (hH.comp k ((hP'r c).comp k (hP'r c'))) x y (fun m n => by
    have h0 := ht₂ (μᵣ (b.functor.obj m) n c)
    have h1 := congrArg H₀.map (μᵣ_associativity (b.functor.obj m) n c c')
    have h2 := he.2.1 m (αᵣ n c c').hom
    have h3 := δᵣ_associativity (R.functor.obj m) n c c'
    have h4 : ((e m n).inv ⊵ᵣ (c ⊗ c')) ≫ (αᵣ (H₀.obj ((b.functor.obj m).obj n)) c c').hom =
        (αᵣ ((R.functor.obj m).obj n) c c').hom ≫ (((e m n).inv ⊵ᵣ c) ⊵ᵣ c') := by
      simp
    have h5 : ((e m (n ⊙ᵣ c)).inv ⊵ᵣ c') ≫ ((e m (n ⊙ᵣ c)).hom ⊵ᵣ c') = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    simp only [Functor.map_comp] at h1
    change t₁₂ _ ≫ (αᵣ _ c c').hom = H₀.map (αᵣ _ c c').hom ≫ t₂ (_ ⊙ᵣ c) ≫ (t₁ _ ⊵ᵣ c')
    rw [hp₁₂, hp₁, pureRightLineator_hom, pureRightLineator_hom]
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% h0, hp₂, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h5, ← reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3, h4])
  exact congrArg (fun s => s.app q) h

omit [TensorCat.BimoduleCategory B C N] in
/-- A natural family of morphisms `H₀ (q ⊙ᵣ 𝟙) ⟶ H₀ q ⊙ᵣ 𝟙` with the prescribed values at the
objects `b (m, n)` satisfies the unit law of a right lineator. -/
theorem rightLineator_unitality (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hH : IsCocontinuousLinear k H₀)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (he : IsBalancedComparison b R H₀ e)
    (t : ∀ q : P, H₀.obj (q ⊙ᵣ 𝟙_ C) ⟶ H₀.obj q ⊙ᵣ 𝟙_ C)
    (ht : ∀ {q q' : P} (g : q ⟶ q'),
      H₀.map (g ⊵ᵣ 𝟙_ C) ≫ t q' = t q ≫ (H₀.map g ⊵ᵣ 𝟙_ C))
    (hp : ∀ (m : M) (n : N),
      t ((b.functor.obj m).obj n) = (pureRightLineator e m n (𝟙_ C)).hom)
    (q : P) : t q ≫ (ρᵣ (H₀.obj q)).hom = H₀.map (ρᵣ q).hom := by
  let x : (MonoidalRightAction.curriedAction C P).obj (𝟙_ C) ⋙ H₀ ⟶ H₀ :=
    { app := fun q => t q ≫ (ρᵣ (H₀.obj q)).hom
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ 𝟙_ C) ≫ t q' ≫ (ρᵣ (H₀.obj q')).hom =
          (t q ≫ (ρᵣ (H₀.obj q)).hom) ≫ H₀.map g
        rw [reassoc_of% ht g]
        simp }
  let y : (MonoidalRightAction.curriedAction C P).obj (𝟙_ C) ⋙ H₀ ⟶ H₀ :=
    { app := fun q => H₀.map (ρᵣ q).hom
      naturality := fun q q' g => by
        change H₀.map (g ⊵ᵣ 𝟙_ C) ≫ H₀.map (ρᵣ q').hom = H₀.map (ρᵣ q).hom ≫ H₀.map g
        rw [← H₀.map_comp, ← H₀.map_comp]
        congr 1
        simp }
  have h := hU.natTrans_ext ((hPr (𝟙_ C)).comp k hH) hH x y (fun m n => by
    have h1 := congrArg H₀.map (μᵣ_unitality (C := C) (b.functor.obj m) n)
    have h2 := he.inv_naturality_right m (ρᵣ[C] n).hom
    have h3 := δᵣ_unitality_hom (C := C) (R.functor.obj m) n
    have h4 : ((e m n).inv ⊵ᵣ 𝟙_ C) ≫ (ρᵣ (H₀.obj ((b.functor.obj m).obj n))).hom =
        (ρᵣ ((R.functor.obj m).obj n)).hom ≫ (e m n).inv := by
      simp
    simp only [Functor.map_comp] at h1
    change t _ ≫ (ρᵣ _).hom = H₀.map (ρᵣ _).hom
    rw [hp, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [h4, reassoc_of% h3, h2, Iso.hom_inv_id_assoc, h1])
  exact congrArg (fun s => s.app q) h

/-- Natural families of morphisms `H₀ (a ⊙ₗ q) ⟶ a ⊙ₗ H₀ q` and `H₀ (q ⊙ᵣ c) ⟶ H₀ q ⊙ᵣ c`
with the prescribed values at the objects `b (m, n)` are compatible with the middle
associators. -/
theorem lineators_middle (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (a : A) (c : C) (t : ∀ q : P, H₀.obj (a ⊙ₗ q) ⟶ a ⊙ₗ H₀.obj q)
    (ht : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (a ⊴ₗ g) ≫ t q' = t q ≫ (a ⊴ₗ H₀.map g))
    (hp : ∀ (m : M) (n : N), t ((b.functor.obj m).obj n) = (pureLeftLineator e a m n).hom)
    (s : ∀ q : P, H₀.obj (q ⊙ᵣ c) ⟶ H₀.obj q ⊙ᵣ c)
    (hs : ∀ {q q' : P} (g : q ⟶ q'), H₀.map (g ⊵ᵣ c) ≫ s q' = s q ≫ (H₀.map g ⊵ᵣ c))
    (hq : ∀ (m : M) (n : N), s ((b.functor.obj m).obj n) = (pureRightLineator e m n c).hom)
    (q : P) :
    H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q c).hom ≫ t (q ⊙ᵣ c) ≫ (a ⊴ₗ s q) =
      s (a ⊙ₗ q) ≫ (t q ⊵ᵣ c) ≫
        (TensorCat.BimoduleCategory.middleAssocIso a (H₀.obj q) c).hom := by
  let x : (MonoidalLeftAction.curriedAction A P).obj a ⋙
        (MonoidalRightAction.curriedAction C P).obj c ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c ⋙
        (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun q => H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q c).hom ≫
        t (q ⊙ᵣ c) ≫ (a ⊴ₗ s q)
      naturality := fun q q' g => by
        change H₀.map ((a ⊴ₗ g) ⊵ᵣ c) ≫
            H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q' c).hom ≫ t (q' ⊙ᵣ c) ≫
              (a ⊴ₗ s q') =
          (H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q c).hom ≫ t (q ⊙ᵣ c) ≫
            (a ⊴ₗ s q)) ≫ (a ⊴ₗ (H₀.map g ⊵ᵣ c))
        have n1 : H₀.map ((a ⊴ₗ g) ⊵ᵣ c) ≫
            H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q' c).hom =
            H₀.map (TensorCat.BimoduleCategory.middleAssocIso a q c).hom ≫
              H₀.map (a ⊴ₗ (g ⊵ᵣ c)) := by
          rw [← H₀.map_comp, ← H₀.map_comp, actionHomRight_actionHomLeft_middleAssocIso_hom]
        have n2 : (a ⊴ₗ H₀.map (g ⊵ᵣ c)) ≫ (a ⊴ₗ s q') =
            (a ⊴ₗ s q) ≫ (a ⊴ₗ (H₀.map g ⊵ᵣ c)) := by
          rw [← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalLeftAction.actionHomRight_comp, hs g]
        rw [reassoc_of% n1, reassoc_of% ht (g ⊵ᵣ c), n2]
        simp only [Category.assoc] }
  let y : (MonoidalLeftAction.curriedAction A P).obj a ⋙
        (MonoidalRightAction.curriedAction C P).obj c ⋙ H₀ ⟶
      H₀ ⋙ (MonoidalRightAction.curriedAction C P').obj c ⋙
        (MonoidalLeftAction.curriedAction A P').obj a :=
    { app := fun q => s (a ⊙ₗ q) ≫ (t q ⊵ᵣ c) ≫
        (TensorCat.BimoduleCategory.middleAssocIso a (H₀.obj q) c).hom
      naturality := fun q q' g => by
        change H₀.map ((a ⊴ₗ g) ⊵ᵣ c) ≫ s (a ⊙ₗ q') ≫ (t q' ⊵ᵣ c) ≫
            (TensorCat.BimoduleCategory.middleAssocIso a (H₀.obj q') c).hom =
          (s (a ⊙ₗ q) ≫ (t q ⊵ᵣ c) ≫
            (TensorCat.BimoduleCategory.middleAssocIso a (H₀.obj q) c).hom) ≫
              (a ⊴ₗ (H₀.map g ⊵ᵣ c))
        have n2 : (H₀.map (a ⊴ₗ g) ⊵ᵣ c) ≫ (t q' ⊵ᵣ c) =
            (t q ⊵ᵣ c) ≫ ((a ⊴ₗ H₀.map g) ⊵ᵣ c) := by
          rw [← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft, ht g]
        rw [reassoc_of% hs (a ⊴ₗ g), reassoc_of% n2,
          actionHomRight_actionHomLeft_middleAssocIso_hom]
        simp only [Category.assoc] }
  have h := hU.natTrans_ext ((hPl a).comp k ((hPr c).comp k hH))
    (hH.comp k ((hP'r c).comp k (hP'l a))) x y (fun m n => by
    have k0 := ht (μᵣ (b.functor.obj m) n c)
    have k0' := hs (μₗ (b.functor.flip.obj n) a m)
    have k1 := congrArg H₀.map (middleAssocIso_hom_μᵣ_μₗ hb a m n c)
    have k2 := hR.2.2.1 a m n c
    have k3 := actionHomRight_actionHomLeft_middleAssocIso_hom a (e m n).inv c
    have k5 : (a ⊴ₗ (e m (n ⊙ᵣ c)).inv) ≫ (a ⊴ₗ (e m (n ⊙ᵣ c)).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    have k6 : ((e (a ⊙ₗ m) n).inv ⊵ᵣ c) ≫ ((e (a ⊙ₗ m) n).hom ⊵ᵣ c) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    dsimp only [Functor.flip_obj_obj] at k0'
    simp only [Functor.map_comp] at k1
    change H₀.map (TensorCat.BimoduleCategory.middleAssocIso a _ c).hom ≫ t (_ ⊙ᵣ c) ≫
        (a ⊴ₗ s _) =
      s (a ⊙ₗ _) ≫ (t _ ⊵ᵣ c) ≫ (TensorCat.BimoduleCategory.middleAssocIso a _ c).hom
    rw [hp m n, hq m n, pureLeftLineator_hom, pureRightLineator_hom]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% k0, ← reassoc_of% k0', hp, hq, pureLeftLineator_hom,
      pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% k5, reassoc_of% k6, reassoc_of% k1, reassoc_of% k2, k3])
  exact congrArg (fun s => s.app q) h

/-- The universal property of a relative Deligne–Kelly tensor product `b : M × N → P` of
bimodule categories, for balanced functors of bimodule categories: a cocontinuous balanced
functor `R : M × N → P'` of bimodule categories factors through `b` by a cocontinuous
bimodule functor `H : P → P'`, with isomorphisms `e m n : H (b (m, n)) ≅ R (m, n)` that are
natural, take the balancing of `b` to that of `R`, and take the left and right lineators of
`b` and of `H` to those of `R`. -/
theorem exists_bimoduleFunctor_isBalancedComparison (hU : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] (hb : b.IsBimoduleBalanced A C)
    (hR : R.IsBimoduleBalanced A C) (hRc : IsCocontinuousBilinear k R.functor)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c)) :
    ∃ (H : TensorCat.BimoduleFunctor k A C P P')
      (e : ∀ (m : M) (n : N),
        H.toFunctor.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n),
      IsCocontinuousLinear k H.toFunctor ∧ IsBalancedComparison b R H.toFunctor e ∧
        (∀ (a : A) (m : M) (n : N),
          H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
              δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
            (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m) ∧
        ∀ (m : M) (n : N) (c : C),
          H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
              δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ((e m n).hom ⊵ᵣ c) =
            (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c := by
  obtain ⟨H₀, hH, ⟨φ⟩⟩ := hU.exists_factorization R hRc
  let e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n :=
    fun m n => ((TensorCat.BalancedFunctor.functorIso φ).app m).app n
  have he : IsBalancedComparison b R H₀ e :=
    ⟨fun f n => congrArg (fun t => t.app n)
        ((TensorCat.BalancedFunctor.functorIso φ).hom.naturality f),
      fun m _ _ g => ((TensorCat.BalancedFunctor.functorIso φ).hom.app m).naturality g,
      fun m β n => φ.hom.comm m β n⟩
  choose tl htl hpl using fun a => exists_leftLineator e hU hb hR hH hPl hP'l he a
  choose tr htr hpr using fun c => exists_rightLineator e hU hb hR hH hPr hP'r he c
  let H : TensorCat.BimoduleFunctor k A C P P' :=
    { toFunctor := H₀
      leftLinear := TensorCat.leftLinearOfLineator H₀ tl
        (fun {a a'} f q => leftLineator_naturality_obj hU hH hPl hP'l he f
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a') q)
        (fun a _ _ g => htl a g)
        (fun a a' q => leftLineator_associativity hU hH hPl hP'l he a a'
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a')
          (fun q => (tl (a ⊗ a') q).hom) (htl (a ⊗ a')) (hpl (a ⊗ a')) q)
        (fun q => leftLineator_unitality hU hH hPl he (fun q => (tl (𝟙_ A) q).hom)
          (htl (𝟙_ A)) (hpl (𝟙_ A)) q)
      rightLinear := TensorCat.rightLinearOfLineator H₀ (fun q c => tr c q)
        (fun q {c c'} f => rightLineator_naturality_obj hU hH hPr hP'r he f
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c') q)
        (fun g c => htr c g)
        (fun q c c' => rightLineator_associativity hU hH hPr hP'r he c c'
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c')
          (fun q => (tr (c ⊗ c') q).hom) (htr (c ⊗ c')) (hpr (c ⊗ c')) q)
        (fun q => rightLineator_unitality hU hH hPr he (fun q => (tr (𝟙_ C) q).hom)
          (htr (𝟙_ C)) (hpr (𝟙_ C)) q)
      isRightExactLinear := hH.isRightExactLinear
      middle := fun a q c => lineators_middle hU hb hR hH hPl hPr hP'l hP'r a c
        (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tr c q).hom) (htr c) (hpr c) q }
  refine ⟨H, e, hH, he, fun a m n => ?_, fun m n c => ?_⟩
  · have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
    have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
      (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m
    rw [hpl a m n, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  · have h1 : H₀.map (δᵣ (b.functor.obj m) n c) ≫ H₀.map (μᵣ (b.functor.obj m) n c) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, H₀.map_id]
    have h2 : ((e m n).inv ⊵ᵣ c) ≫ ((e m n).hom ⊵ᵣ c) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    change H₀.map (δᵣ (b.functor.obj m) n c) ≫ (tr c ((b.functor.obj m).obj n)).hom ≫
      ((e m n).hom ⊵ᵣ c) = (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c
    rw [hpr c m n, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end comparison

end PrTensorLemmas
