import Canon.PrTensor.Multilinear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Functors of several variables: first properties

Lemmas on `PrTensor.single` and `PrTensor.IsCocontinuousMultilinear`: the coordinates of
`single x i`, its compatibility with restriction of the variables, and the fact that
substituting functors of several variables in a functor of several variables preserves
cocontinuity and linearity in each variable, and that such a functor is additive and
homogeneous on morphisms in each coordinate.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe w v u

section Single

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The `i`-th coordinate of `single x i` is the identity functor. -/
theorem singleComponent_self (x : ∀ j, C j) (i : I) : singleComponent x i i = 𝟭 (C i) := by
  simp [singleComponent]

/-- The `j`-th coordinate of `single x i`, for `j ≠ i`, is the constant functor at `x j`. -/
theorem singleComponent_of_ne (x : ∀ j, C j) {i j : I} (h : i ≠ j) :
    singleComponent x i j = (Functor.const (C i)).obj (x j) := by
  simp [singleComponent, h]

/-- The `i`-th coordinate of `single x i` is the identity functor. -/
theorem single_comp_eval_self (x : ∀ j, C j) (i : I) : single x i ⋙ Pi.eval C i = 𝟭 (C i) :=
  singleComponent_self x i

/-- The `j`-th coordinate of `single x i`, for `j ≠ i`, is the constant functor at `x j`. -/
theorem single_comp_eval_of_ne (x : ∀ j, C j) {i j : I} (h : i ≠ j) :
    single x i ⋙ Pi.eval C j = (Functor.const (C i)).obj (x j) :=
  singleComponent_of_ne x h

/-- The family `single x i` at `y` has `y` in the `i`-th coordinate. -/
theorem single_obj_self (x : ∀ j, C j) (i : I) (y : C i) : (single x i).obj y i = y :=
  Functor.congr_obj (single_comp_eval_self x i) y

/-- The family `single x i` at `y` has `x j` in the `j`-th coordinate, for `j ≠ i`. -/
theorem single_obj_of_ne (x : ∀ j, C j) {i j : I} (h : i ≠ j) (y : C i) :
    (single x i).obj y j = x j :=
  Functor.congr_obj (single_comp_eval_of_ne x h) y

/-- The family `single x i` at the `i`-th coordinate of `x` is `x`. -/
theorem single_obj_apply_self (x : ∀ j, C j) (i : I) : (single x i).obj (x i) = x := by
  funext j
  by_cases h : i = j
  · subst h
    exact single_obj_self x i (x i)
  · exact single_obj_of_ne x h (x i)

variable {J : Type} [DecidableEq J]

/-- Restricting the variables along an injective map of index sets turns `single x (ι j)` into
`single (x ∘ ι) j`. -/
theorem single_comp_comap (x : ∀ i, C i) {ι : J → I} (hι : Function.Injective ι) (j : J) :
    single x (ι j) ⋙ Pi.comap C ι = single (fun j' => x (ι j')) j := by
  refine Functor.pi_ext _ _ fun j' => ?_
  by_cases h : j = j'
  · subst h
    exact (single_comp_eval_self x (ι j)).trans
      (single_comp_eval_self (C := fun j' => C (ι j')) (fun j' => x (ι j')) j).symm
  · exact (single_comp_eval_of_ne x (fun h' => h (hι h'))).trans
      (single_comp_eval_of_ne (C := fun j' => C (ι j')) (fun j' => x (ι j')) h).symm

omit [DecidableEq J] in
/-- Restricting the variables along a map of index sets that misses `i` turns `single x i`
into a constant functor. -/
theorem single_comp_comap_of_forall_ne (x : ∀ i, C i) (ι : J → I) (i : I) (h : ∀ j, i ≠ ι j) :
    single x i ⋙ Pi.comap C ι = (Functor.const (C i)).obj (fun j => x (ι j)) :=
  Functor.pi_ext _ _ fun j => single_comp_eval_of_ne x (h j)

end Single

end PrTensor

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe w v u

section Comp

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {C : I → Type u} [∀ i, Category.{v} (C i)] {D : J → Type u} [∀ j, Category.{v} (D j)]

/-- A functor `P` to a product category is recovered, along the `i`-th variable, from its
coordinate at an index `j₀` when its other coordinates do not depend on the `i`-th variable:
`single x i ⋙ P` is then `single x i ⋙ P ⋙ eval j₀` followed by `single (P x) j₀`. -/
theorem single_comp_eq_of_const (P : (∀ i, C i) ⥤ (∀ j, D j)) (x : ∀ i, C i) (i : I) (j₀ : J)
    (h : ∀ j, j₀ ≠ j → single x i ⋙ P ⋙ Pi.eval D j = (Functor.const (C i)).obj (P.obj x j)) :
    single x i ⋙ P = (single x i ⋙ P ⋙ Pi.eval D j₀) ⋙ single (P.obj x) j₀ := by
  refine Functor.pi_ext _ _ fun j => ?_
  by_cases hj : j₀ = j
  · subst hj
    rw [Functor.assoc, Functor.assoc, Functor.assoc, single_comp_eval_self]
    rfl
  · rw [Functor.assoc, h j hj, Functor.assoc, Functor.assoc, single_comp_eval_of_ne _ hj]
    rfl

variable (k : Type w) [Semiring k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ j, Preadditive (D j)] [∀ j, Linear k (D j)]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- Substitution: let `P` be a functor from the product of the `C i` to the product of the
`D j` and `π : I → J` a map of index sets such that the `j`-th coordinate of `P` depends only
on the variables `i` with `π i = j`, and is cocontinuous and linear in each of them.  If `H`
is cocontinuous and linear in each variable, then so is `P ⋙ H`. -/
theorem IsCocontinuousMultilinear.comp (π : I → J) (P : (∀ i, C i) ⥤ (∀ j, D j))
    (H : (∀ j, D j) ⥤ E)
    (hP₁ : ∀ (i : I) (x : ∀ i, C i), (single x i ⋙ P ⋙ Pi.eval D (π i)).Additive ∧
      (single x i ⋙ P ⋙ Pi.eval D (π i)).Linear k ∧
        PreservesColimitsOfSize.{v, v} (single x i ⋙ P ⋙ Pi.eval D (π i)))
    (hP₂ : ∀ (i : I) (x : ∀ i, C i) (j : J), π i ≠ j →
      single x i ⋙ P ⋙ Pi.eval D j = (Functor.const (C i)).obj (P.obj x j))
    (hH : IsCocontinuousMultilinear k H) : IsCocontinuousMultilinear k (P ⋙ H) := by
  intro i x
  obtain ⟨h₁, h₂, h₃⟩ := hP₁ i x
  obtain ⟨h₄, h₅, h₆⟩ := hH (π i) (P.obj x)
  have key : single x i ⋙ P ⋙ H =
      (single x i ⋙ P ⋙ Pi.eval D (π i)) ⋙ (single (P.obj x) (π i) ⋙ H) := by
    rw [← Functor.assoc, single_comp_eq_of_const P x i (π i) (hP₂ i x)]
    rfl
  rw [key]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A functor of several variables is cocontinuous and linear in each variable as soon as
each of its functors of one variable is isomorphic to an additive, linear and cocontinuous
functor. -/
theorem isCocontinuousMultilinear_of_forall_iso (F : (∀ i, C i) ⥤ E)
    (h : ∀ (i : I) (x : ∀ j, C j), ∃ H : C i ⥤ E, H.Additive ∧ H.Linear k ∧
      PreservesColimitsOfSize.{v, v} H ∧ Nonempty (H ≅ single x i ⋙ F)) :
    IsCocontinuousMultilinear k F := by
  intro i x
  obtain ⟨H, h₁, h₂, h₃, ⟨e⟩⟩ := h i x
  exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- Being cocontinuous and linear in each variable is invariant under natural isomorphism. -/
theorem IsCocontinuousMultilinear.of_iso {F G : (∀ i, C i) ⥤ E} (e : F ≅ G)
    (hF : IsCocontinuousMultilinear k F) : IsCocontinuousMultilinear k G :=
  isCocontinuousMultilinear_of_forall_iso k G fun i x =>
    ⟨single x i ⋙ F, (hF i x).1, (hF i x).2.1, (hF i x).2.2,
      ⟨Functor.isoWhiskerLeft (single x i) e⟩⟩

end Comp

section MapUpdate

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Conjugating a morphism by the morphisms of two pairs of mutually inverse equalities of
objects gives it back. -/
theorem eqToHom_conj_aux {A : Type*} [Category A] {a a' b b' : A} (g : a ⟶ b) (h₁ : a = a')
    (h₂ : a' = a) (h₃ : b = b') (h₄ : b' = b) :
    g = eqToHom h₁ ≫ (eqToHom h₂ ≫ g ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst h₁ h₃
  simp

/-- Composing a morphism with the morphisms of equalities of objects that go round a loop
gives it back. -/
theorem eqToHom_comp_aux {A : Type*} [Category A] {a a' a'' c b : A} (g : a ⟶ b) (h₁ : a = a')
    (h₂ : a' = c) (h₃ : c = a'') (h₄ : a'' = a) :
    g = eqToHom h₁ ≫ (eqToHom h₂ ≫ 𝟙 c ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ g := by
  subst h₁ h₂ h₃
  simp

/-- Replacing the `i`-th coordinate of a morphism `f : x ⟶ y` of a product category by `g`
gives the image of `g` under `single x i` followed by a morphism that does not depend on
`g`: it has the identity in the `i`-th coordinate and the coordinates of `f` elsewhere. -/
theorem exists_update_eq_single_map_comp {x y : ∀ j, C j} (f : x ⟶ y) (i : I) :
    ∃ ψ : (single x i).obj (y i) ⟶ y, ∀ g : x i ⟶ y i, Function.update f i g =
      eqToHom (single_obj_apply_self x i).symm ≫ (single x i).map g ≫ ψ := by
  refine ⟨fun j => if h : i = j then eqToHom (by subst h; exact single_obj_self x i (y i))
    else eqToHom (single_obj_of_ne x h (y i)) ≫ f j, fun g => ?_⟩
  funext j
  change _ = (eqToHom (single_obj_apply_self x i).symm : x ⟶ _) j ≫
    (singleComponent x i j).map g ≫ _
  rw [Functor.eqToHom_proj]
  by_cases h : i = j
  · subst h
    rw [Function.update_self, Functor.congr_hom (singleComponent_self x i) g]
    simp only [dif_pos]
    exact eqToHom_conj_aux g _ _ _ _
  · rw [Function.update_of_ne (Ne.symm h), Functor.congr_hom (singleComponent_of_ne x h) g]
    simp only [dif_neg h, Functor.const_obj_map]
    exact eqToHom_comp_aux (f j) _ _ _ _

variable {k : Type w} [Semiring k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {F : (∀ i, C i) ⥤ D}

/-- A functor that is cocontinuous and linear in each variable is additive on morphisms in
each coordinate, the other coordinates of the morphism being fixed. -/
theorem IsCocontinuousMultilinear.map_update_add (hF : IsCocontinuousMultilinear k F)
    {x y : ∀ j, C j} (f : x ⟶ y) (i : I) (g h : x i ⟶ y i) :
    F.map (Function.update f i (g + h)) =
      F.map (Function.update f i g) + F.map (Function.update f i h) := by
  have := (hF i x).1
  obtain ⟨ψ, hψ⟩ := exists_update_eq_single_map_comp f i
  have key (g : x i ⟶ y i) : F.map (Function.update f i g) =
      F.map (eqToHom (single_obj_apply_self x i).symm) ≫ (single x i ⋙ F).map g ≫ F.map ψ := by
    rw [hψ, F.map_comp, F.map_comp]
    rfl
  rw [key, key g, key h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- A functor that is cocontinuous and linear in each variable is homogeneous on morphisms in
each coordinate, the other coordinates of the morphism being fixed. -/
theorem IsCocontinuousMultilinear.map_update_smul (hF : IsCocontinuousMultilinear k F)
    {x y : ∀ j, C j} (f : x ⟶ y) (i : I) (r : k) (g : x i ⟶ y i) :
    F.map (Function.update f i (r • g)) = r • F.map (Function.update f i g) := by
  have := (hF i x).1
  have := (hF i x).2.1
  obtain ⟨ψ, hψ⟩ := exists_update_eq_single_map_comp f i
  have key (g : x i ⟶ y i) : F.map (Function.update f i g) =
      F.map (eqToHom (single_obj_apply_self x i).symm) ≫ (single x i ⋙ F).map g ≫ F.map ψ := by
    rw [hψ, F.map_comp, F.map_comp]
    rfl
  rw [key, key g, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end MapUpdate

section Currying

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

/-- In a functor of two variables, the morphism induced by a morphism of the first variable
and the identity of the second is the component of the natural transformation. -/
theorem bifunctor_map_fst (T : A ⥤ B ⥤ D) {a a' : A} (f : a ⟶ a') (b : B) :
    (T.map f).app b ≫ 𝟙 _ = 𝟙 _ ≫ (T.map f).app b ≫ (T.obj a').map (𝟙 b) := by
  simp

/-- In a functor of two variables, the morphism induced by the identity of the first variable
and a morphism of the second is the image of the latter. -/
theorem bifunctor_map_snd (T : A ⥤ B ⥤ D) (a : A) {b b' : B} (f : b ⟶ b') :
    (T.obj a).map f ≫ 𝟙 _ = 𝟙 _ ≫ (T.map (𝟙 a)).app b ≫ (T.obj a).map f := by
  simp

/-- In a functor of two variables, composing the morphism of a morphism of the first variable
with the image of an identity of the second changes nothing. -/
theorem bifunctor_map_fst' (T : A ⥤ B ⥤ D) {a a' : A} (f : a ⟶ a') (b : B) :
    (T.map f).app b ≫ (T.obj a').map (𝟙 b) = (T.map f).app b := by
  simp

/-- In a functor of two variables, composing the morphism of an identity of the first variable
with the image of a morphism of the second changes nothing. -/
theorem bifunctor_map_snd' (T : A ⥤ B ⥤ D) (a : A) {b b' : B} (g : b ⟶ b') :
    (T.map (𝟙 a)).app b ≫ (T.obj a).map g = (T.obj a).map g := by
  simp

/-- In a functor of three variables, the morphism induced by a morphism of the first variable
and identities of the two others. -/
theorem trifunctor_map_fst (T : A ⥤ B ⥤ C ⥤ D) {a a' : A} (f : a ⟶ a') (b : B) (c : C) :
    ((T.map f).app b).app c ≫ 𝟙 _ = 𝟙 _ ≫
      ((T.map f).app b ≫ (T.obj a').map (𝟙 b)).app c ≫ ((T.obj a').obj b).map (𝟙 c) := by
  simp

/-- In a functor of three variables, the morphism induced by a morphism of the second
variable and identities of the two others. -/
theorem trifunctor_map_snd (T : A ⥤ B ⥤ C ⥤ D) (a : A) {b b' : B} (f : b ⟶ b') (c : C) :
    ((T.obj a).map f).app c ≫ 𝟙 _ = 𝟙 _ ≫
      ((T.map (𝟙 a)).app b ≫ (T.obj a).map f).app c ≫ ((T.obj a).obj b').map (𝟙 c) := by
  simp

/-- In a functor of three variables, the morphism induced by a morphism of the third variable
and identities of the two others. -/
theorem trifunctor_map_thd (T : A ⥤ B ⥤ C ⥤ D) (a : A) (b : B) {c c' : C} (f : c ⟶ c') :
    ((T.obj a).obj b).map f ≫ 𝟙 _ = 𝟙 _ ≫
      ((T.map (𝟙 a)).app b ≫ (T.obj a).map (𝟙 b)).app c ≫ ((T.obj a).obj b).map f := by
  simp

end Currying

end PrTensor
