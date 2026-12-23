import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitVect
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Copowers of a coded category by vector spaces

A copower of a linear category by the code of vector spaces is a bifunctor `(V, X) ↦ V ⊙ X`
together with morphisms `X ⟶ V ⊙ X` for the elements of `V`, universal among families depending
linearly on the element. It is right exact linear in both variables, and it exists in every
abelian category; in the code of vector spaces the tensor product from either side is one.

## Main definitions

* `Canon.UnitVect.Copower`: a choice of copowers;
* `Canon.UnitVect.copower`, `Canon.UnitVect.rightCopower`: choices for every coded category, equal
  to the tensor product from the left and from the right on the code of vector spaces.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon.UnitVect

universe w

variable {k : Type w} [Field k] {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]

variable (k C) in
/-- Copowers of the objects of a linear category by vector spaces. -/
structure Copower where
  /-- The bifunctor `(V, X) ↦ V ⊙ X`. -/
  act : (code k).Obj ⥤ C ⥤ C
  /-- The morphism into the copower given by an element. -/
  ι : ∀ (V : (code k).Obj) (X : C), Elem V →ₗ[k] (X ⟶ (act.obj V).obj X)
  /-- It is natural in the vector space. -/
  ι_left : ∀ {V W : (code k).Obj} (f : V ⟶ W) (X : C) (v : Elem V),
    ι V X v ≫ (act.map f).app X = ι W X (v ≫ f)
  /-- It is natural in the object. -/
  ι_right : ∀ (V : (code k).Obj) {X Y : C} (g : X ⟶ Y) (v : Elem V),
    ι V X v ≫ (act.obj V).map g = g ≫ ι V Y v
  /-- It is universal. -/
  bijective : ∀ (V : (code k).Obj) (X Z : C),
    Function.Bijective fun g : (act.obj V).obj X ⟶ Z ↦ Linear.rightComp k X g ∘ₗ ι V X

attribute [reassoc] Copower.ι_left Copower.ι_right

namespace Copower

variable (c : Copower k C)

/-- The copower of an object by a space. -/
abbrev obj (V : (code k).Obj) (X : C) : C :=
  (c.act.obj V).obj X

/-- The morphism out of a copower given by a linear family. -/
def desc {V : (code k).Obj} {X Z : C} (l : Elem V →ₗ[k] (X ⟶ Z)) : c.obj V X ⟶ Z :=
  ((c.bijective V X Z).2 l).choose

/-- The defining property of a morphism out of a copower. -/
@[reassoc (attr := simp)]
theorem ι_desc {V : (code k).Obj} {X Z : C} (l : Elem V →ₗ[k] (X ⟶ Z)) (v : Elem V) :
    c.ι V X v ≫ c.desc l = l v :=
  LinearMap.congr_fun ((c.bijective V X Z).2 l).choose_spec v

/-- Morphisms out of a copower are known on the members of its family. -/
theorem hom_ext {V : (code k).Obj} {X Z : C} {g g' : c.obj V X ⟶ Z}
    (h : ∀ v, c.ι V X v ≫ g = c.ι V X v ≫ g') : g = g' :=
  (c.bijective V X Z).1 (LinearMap.ext h)

/-- Copowers by a fixed space are additive. -/
instance (V : (code k).Obj) : (c.act.obj V).Additive where
  map_add := c.hom_ext fun v ↦ by simp [c.ι_right]

/-- Copowers by a fixed space are linear. -/
instance (V : (code k).Obj) : (c.act.obj V).Linear k where
  map_smul g r := c.hom_ext fun v ↦ by simp [c.ι_right]

/-- Copowers of a fixed object are additive. -/
instance (X : C) : (c.act.flip.obj X).Additive where
  map_add := c.hom_ext fun v ↦ by simp [c.ι_left]

/-- Copowers of a fixed object are linear. -/
instance (X : C) : (c.act.flip.obj X).Linear k where
  map_smul g r := c.hom_ext fun v ↦ by simp [c.ι_left]

/-- Copowers by a fixed space are right exact linear. -/
theorem rightExactLinear_left (V : (code k).Obj) : IsRightExactLinear k (c.act.obj V) := by
  refine ⟨inferInstance, inferInstance,
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦ ?_⟩
  have := hS.epi_g
  have he : Epi ((c.act.obj V).map S.g) :=
    Preadditive.epi_of_cancel_zero _ fun h e ↦ c.hom_ext fun v ↦ by
      rw [comp_zero, ← cancel_epi S.g, comp_zero, ← reassoc_of% (c.ι_right V S.g v), e, comp_zero]
  refine ⟨ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ _ _ (fun {Z} g eq ↦ ?_) (fun {Z} g eq ↦ ?_)
      (fun {Z} g eq m hm ↦ ?_)), he⟩
  all_goals change c.obj V S.X₂ ⟶ Z at g
  all_goals change (c.act.obj V).map S.f ≫ g = 0 at eq
  · refine c.desc
      { toFun := fun v ↦ hS.exact.desc (c.ι V S.X₂ v ≫ g)
          (by rw [← Category.assoc, ← c.ι_right, Category.assoc, eq, comp_zero])
        map_add' := fun v v' ↦ by rw [← cancel_epi S.g]; simp [Preadditive.add_comp]
        map_smul' := fun r v ↦ by rw [← cancel_epi S.g]; simp [Linear.smul_comp] }
  · refine c.hom_ext fun v ↦ ?_
    change c.ι V S.X₂ v ≫ (c.act.obj V).map S.g ≫ c.desc _ = _
    rw [c.ι_right_assoc, ι_desc]
    simp
  · change c.obj V S.X₃ ⟶ Z at m
    change (c.act.obj V).map S.g ≫ m = g at hm
    refine c.hom_ext fun v ↦ ?_
    refine Eq.trans ?_ (c.ι_desc _ v).symm
    rw [← cancel_epi S.g]
    change _ = S.g ≫ hS.exact.desc _ _
    rw [ShortComplex.Exact.g_desc, ← Category.assoc, ← c.ι_right, Category.assoc, hm]

end Copower

/-- Every object of the code of vector spaces is projective. -/
theorem projective (V : (code k).Obj) : Projective V :=
  have := FGModuleCat.projective k ((decode k).obj V)
  ((decode k).asEquivalence.map_projective_iff V).1 this

namespace Copower

/-- Copowers of a fixed object are right exact linear. -/
theorem rightExactLinear_right (c : Copower k C) (X : C) :
    IsRightExactLinear k (c.act.flip.obj X) :=
  ⟨inferInstance, inferInstance,
    preservesFiniteColimits_of_forall_projective projective _⟩

/-- Copowers from a choice of universal families. -/
@[simps]
def ofFamily (obj : (code k).Obj → C → C) (ι : ∀ V X, Elem V →ₗ[k] (X ⟶ obj V X))
    (h : ∀ V X Z, Function.Bijective fun g : obj V X ⟶ Z ↦ Linear.rightComp k X g ∘ₗ ι V X) :
    Copower k C where
  act :=
    { obj := fun V ↦
        { obj := obj V
          map := fun {X Y} g ↦
            ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose
          map_id := fun X ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ (𝟙 X) ∘ₗ ι V X)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e ⊢
            rw [e]; simp)
          map_comp := fun {X Y Z} f g ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ (f ≫ g) ∘ₗ ι V Z)).choose_spec v
            have e₁ := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ f ∘ₗ ι V Y)).choose_spec v
            have e₂ := LinearMap.congr_fun
              ((h V Y _).2 (Linear.leftComp k _ g ∘ₗ ι V Z)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e e₁ e₂ ⊢
            rw [e, reassoc_of% e₁, e₂, Category.assoc]) }
      map := fun {V W} f ↦
        { app := fun X ↦ ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose
          naturality := fun X Y g ↦ (h V X _).1 (LinearMap.ext fun v ↦ by
            have e := LinearMap.congr_fun
              ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose_spec v
            have e' := LinearMap.congr_fun
              ((h W X _).2 (Linear.leftComp k _ g ∘ₗ ι W Y)).choose_spec (v ≫ f)
            have e₁ := LinearMap.congr_fun
              ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose_spec v
            have e₂ := LinearMap.congr_fun
              ((h V Y _).2 (ι W Y ∘ₗ Linear.rightComp k _ f)).choose_spec v
            simp only [LinearMap.comp_apply, Linear.rightComp_apply,
              Linear.leftComp_apply] at e e' e₁ e₂ ⊢
            rw [reassoc_of% e, e₂, reassoc_of% e₁, e']) }
      map_id := fun V ↦ by
        refine NatTrans.ext (funext fun X ↦ (h V X _).1 (LinearMap.ext fun v ↦ ?_))
        have e := LinearMap.congr_fun
          ((h V X _).2 (ι V X ∘ₗ Linear.rightComp k _ (𝟙 V))).choose_spec v
        simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.comp_id] at e ⊢
        rw [e]
        exact (Category.comp_id _).symm
      map_comp := fun {U V W} f g ↦ by
        refine NatTrans.ext (funext fun X ↦ (h U X _).1 (LinearMap.ext fun v ↦ ?_))
        have e := LinearMap.congr_fun
          ((h U X _).2 (ι W X ∘ₗ Linear.rightComp k _ (f ≫ g))).choose_spec v
        have e₁ := LinearMap.congr_fun
          ((h U X _).2 (ι V X ∘ₗ Linear.rightComp k _ f)).choose_spec v
        have e₂ := LinearMap.congr_fun
          ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ g)).choose_spec (v ≫ f)
        simp only [LinearMap.comp_apply, Linear.rightComp_apply, NatTrans.comp_app] at e e₁ e₂ ⊢
        rw [e, reassoc_of% e₁, e₂, Category.assoc] }
  ι := ι
  ι_left {V W} f X v :=
    LinearMap.congr_fun ((h V X _).2 (ι W X ∘ₗ Linear.rightComp k _ f)).choose_spec v
  ι_right V {X Y} g v :=
    LinearMap.congr_fun ((h V X _).2 (Linear.leftComp k _ g ∘ₗ ι V Y)).choose_spec v
  bijective := h

/-- An abelian category has copowers by vector spaces: finite biproducts of copies. -/
theorem exists_copower : Nonempty (Copower k C) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  let b := fun V : (code k).Obj ↦ Module.finBasis k (Elem V)
  refine ⟨ofFamily (fun V X ↦ ⨁ fun _ : Fin (Module.finrank k (Elem V)) ↦ X)
    (fun V X ↦ (b V).constr k fun s ↦
      biproduct.ι (fun _ : Fin (Module.finrank k (Elem V)) ↦ X) s)
    fun V X Z ↦ ⟨fun g g' e ↦ biproduct.hom_ext' _ _ fun s ↦ ?_, fun l ↦ ?_⟩⟩
  · simpa using LinearMap.congr_fun e (b V s)
  · exact ⟨biproduct.desc fun s ↦ l (b V s), (b V).ext fun s ↦ by simp⟩

end Copower

/-- An element into a tensor product from the left. -/
def leftElem (V X : (code k).Obj) : Elem V →ₗ[k] (X ⟶ V ⊗ X) where
  toFun v := (λ_ X).inv ≫ v ▷ X
  map_add' v v' := by simp [MonoidalPreadditive.add_whiskerRight]
  map_smul' r v := by simp [MonoidalLinear.smul_whiskerRight]

/-- An element into a tensor product from the right. -/
def rightElem (V X : (code k).Obj) : Elem V →ₗ[k] (X ⟶ X ⊗ V) where
  toFun v := (ρ_ X).inv ≫ X ◁ v
  map_add' v v' := by simp [MonoidalPreadditive.whiskerLeft_add]
  map_smul' r v := by simp [MonoidalLinear.whiskerLeft_smul]

/-- An element put in from the left, on an element. -/
@[simp]
theorem comp_leftElem {V X : (code k).Obj} (v : Elem V) (x : Elem X) :
    x ≫ leftElem V X v = pair v x := by
  change x ≫ (λ_ X).inv ≫ v ▷ X = (λ_ (𝟙_ _)).inv ≫ (v ⊗ₘ x)
  rw [tensorHom_def', ← Category.assoc x, MonoidalCategory.leftUnitor_inv_naturality,
    Category.assoc]

/-- An element put in from the right, on an element. -/
@[simp]
theorem comp_rightElem {V X : (code k).Obj} (v : Elem V) (x : Elem X) :
    x ≫ rightElem V X v = pair x v := by
  change x ≫ (ρ_ X).inv ≫ X ◁ v = (λ_ (𝟙_ _)).inv ≫ (x ⊗ₘ v)
  rw [tensorHom_def, ← Category.assoc x, MonoidalCategory.rightUnitor_inv_naturality,
    Category.assoc, unitors_inv_equal]

/-- An element put in from the left, on an element, with a further morphism. -/
@[simp]
theorem comp_leftElem_assoc {V X Z : (code k).Obj} (v : Elem V) (x : Elem X) (g : V ⊗ X ⟶ Z) :
    x ≫ leftElem V X v ≫ g = pair v x ≫ g := by
  rw [← Category.assoc, comp_leftElem]

/-- An element put in from the right, on an element, with a further morphism. -/
@[simp]
theorem comp_rightElem_assoc {V X Z : (code k).Obj} (v : Elem V) (x : Elem X) (g : X ⊗ V ⟶ Z) :
    x ≫ rightElem V X v ≫ g = pair x v ≫ g := by
  rw [← Category.assoc, comp_rightElem]

/-- Every element is a combination of finitely many with scalar coefficient maps. -/
theorem exists_sum_elem (V : (code k).Obj) :
    ∃ (n : ℕ) (f : Fin n → (V ⟶ 𝟙_ _)) (g : Fin n → Elem V),
      ∑ i, f i ≫ g i = 𝟙 V ∧
        ∀ {M : Type w} [AddCommGroup M] [Module k M] (l : Elem V →ₗ[k] M) (v : Elem V),
          l v = ∑ i, unitScalar k (code k).Obj bijective_smul_id (v ≫ f i) • l (g i) := by
  obtain ⟨n, f, g, h⟩ := exists_sum_unit V
  refine ⟨n, f, g, h, fun l v ↦ ?_⟩
  conv_lhs => rw [section_eq_sum bijective_smul_id h v, map_sum]
  simp

/-- The tensor product from the left as copower. -/
def tensorCopower : Copower k (code k).Obj where
  act := curriedTensor _
  ι := leftElem
  ι_left f X v := hom_ext fun x ↦ by
    rw [comp_leftElem, comp_leftElem_assoc]
    exact pair_whiskerRight v x f
  ι_right V X Y g v := hom_ext fun x ↦ by
    rw [comp_leftElem_assoc, ← Category.assoc, comp_leftElem]
    exact pair_whiskerLeft v x g
  bijective V X Z := by
    refine ⟨fun g g' e ↦ tensor_hom_ext fun v x ↦ ?_, fun l ↦ ?_⟩
    · simpa using congrArg (x ≫ ·) (LinearMap.congr_fun e v)
    · obtain ⟨n, f, g, h, hl⟩ := exists_sum_elem V
      refine ⟨∑ i, (f i ▷ X) ≫ (λ_ X).hom ≫ l (g i), LinearMap.ext fun v ↦ ?_⟩
      change leftElem V X v ≫ _ = l v
      rw [hl l v, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [leftElem, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]
      rw [← comp_whiskerRight_assoc]
      conv_lhs => rw [← unitScalar_smul_id bijective_smul_id (v ≫ f i)]
      simp [MonoidalLinear.smul_whiskerRight]

/-- The tensor product from the right as copower. -/
def tensorRightCopower : Copower k (code k).Obj where
  act := (curriedTensor _).flip
  ι := rightElem
  ι_left f X v := hom_ext fun x ↦ by
    rw [comp_rightElem, comp_rightElem_assoc]
    exact pair_whiskerLeft x v f
  ι_right V X Y g v := hom_ext fun x ↦ by
    rw [comp_rightElem_assoc, ← Category.assoc, comp_rightElem]
    exact pair_whiskerRight x v g
  bijective V X Z := by
    refine ⟨fun g g' e ↦ tensor_hom_ext fun x v ↦ ?_, fun l ↦ ?_⟩
    · simpa using congrArg (x ≫ ·) (LinearMap.congr_fun e v)
    · refine ⟨(β_ X V).hom ≫ tensorCopower.desc l, LinearMap.ext fun v ↦ hom_ext fun x ↦ ?_⟩
      let g : V ⊗ X ⟶ Z := tensorCopower.desc l
      change x ≫ rightElem V X v ≫ (β_ X V).hom ≫ g = x ≫ l v
      rw [comp_rightElem_assoc, ← Category.assoc, pair_braiding, ← comp_leftElem_assoc]
      exact congrArg (x ≫ ·) (tensorCopower.ι_desc l v)

open scoped Classical in
/-- A choice of copowers for a coded category, the tensor product from the left on the code of
vector spaces. -/
def copower (A : FiniteCode k) : Copower k A.Obj :=
  if h : A = code k then h ▸ tensorCopower else Copower.exists_copower.some

open scoped Classical in
/-- A second choice of copowers for a coded category, the tensor product from the right on the
code of vector spaces. -/
def rightCopower (A : FiniteCode k) : Copower k A.Obj :=
  if h : A = code k then h ▸ tensorRightCopower else Copower.exists_copower.some

/-- The chosen copower of the code of vector spaces is the tensor product from the left. -/
theorem copower_code : copower (code k) = tensorCopower := by
  simp [copower]

/-- The second copower of the code of vector spaces is the tensor product from the right. -/
theorem rightCopower_code : rightCopower (code k) = tensorRightCopower := by
  simp [rightCopower]

end Canon.UnitVect

end
