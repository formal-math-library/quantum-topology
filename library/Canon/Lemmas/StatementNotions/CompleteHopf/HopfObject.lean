/-
Complete Hopf algebras are the Hopf algebra objects among complete filtered modules.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.SquareModel
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Complete Hopf algebras as Hopf algebra objects

A complete Hopf algebra (`StatementNotions.CompleteHopfAlgebra`) is a Hopf algebra object in the
symmetric monoidal category of complete filtered modules with the completed tensor product.

## Main definitions

* `StatementNotions.SquareModel.IsCompatible e D`: the Hopf algebra object `X` is the algebra `A` with
  the comultiplication `D`.
* `StatementNotions.SquareModel.IsCompatible.toCompleteHopfAlgebra`: the complete Hopf algebra of a
  Hopf algebra object.
* `StatementNotions.CompleteHopfAlgebra.hopfObj`: the Hopf algebra object of a complete Hopf algebra.

## Main results

* `StatementNotions.nonempty_completeHopfAlgebra_iff`: the complete Hopf algebras are the Hopf algebra
  objects.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj

namespace StatementNotions

open CompleteFilteredModule

variable {k : Type u} [CommRing k] {A A₂ : Type*} [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r D : A →ₐ[k] A₂}
  {X : CompleteFilteredModule k}

/-- The Hopf algebra object `X` is the algebra `A` with the comultiplication `D`: the products of
`X` and of its tensor square are those of `A` and of `A₂`, and the comultiplication of `X` is `D`.
-/
structure SquareModel.IsCompatible (e : SquareModel F F₂ l r X) (D : A →ₐ[k] A₂) [HopfObj X] :
    Prop where
  /-- The products are equal. -/
  mul : ∀ x y, e.toObject (x * y) = app μ[X] (pure (e.toObject x) (e.toObject y))
  /-- The products of the tensor squares are equal. -/
  square_mul : ∀ s t, e.toSquare (s * t) = app μ[X ⊗ X] (pure (e.toSquare s) (e.toSquare t))
  /-- The comultiplications are equal. -/
  comul : ∀ x, e.toSquare (D x) = app ComonObj.comul (e.toObject x)

/-! ### The complete Hopf algebra of a Hopf algebra object -/

namespace SquareModel.IsCompatible

variable [HopfObj X] {e : SquareModel F F₂ l r X} (h : e.IsCompatible D)

include h

/-- The units are equal. -/
theorem one (c : k) : e.toObject (algebraMap k A c) = app η[X] (unitIso k c) := by
  obtain ⟨x, hx⟩ := e.toObject.surjective (app η[X] (unitIso k 1))
  have h1 : e.toObject x = e.toObject 1 := by
    have h2 := LinearMap.congr_fun (congrArg app (MonObj.one_mul X))
      (pure (unitIso k 1) (e.toObject 1))
    rw [app_comp, app_whiskerRight, app_leftUnitor_hom, one_smul, ← hx, ← h.mul, mul_one] at h2
    exact h2
  rw [Algebra.algebraMap_eq_smul_one, unitIso_eq_smul, map_smul, map_smul, ← h1, hx]

/-- The products of tensors. -/
theorem app_mul (a b c d : A) :
    app μ[X ⊗ X] (pure (pure (e.toObject a) (e.toObject b)) (pure (e.toObject c) (e.toObject d))) =
      pure (e.toObject (a * c)) (e.toObject (b * d)) := by
  rw [h.mul, h.mul]
  change app (tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) _ = _
  simp

/-- The counit of the algebra. -/
def counit : A →ₐ[k] k :=
  AlgHom.ofLinearMap ((unitIso k).symm.toLinearMap ∘ₗ app ComonObj.counit ∘ₗ e.toObject.toLinearMap)
    (by
      have h1 := h.one 1
      rw [map_one] at h1
      have h2 := LinearMap.congr_fun (congrArg app (BimonObj.one_counit X)) (unitIso k 1)
      rw [app_comp, ← h1] at h2
      exact (LinearEquiv.symm_apply_eq _).2 h2)
    fun x y => by
      have h2 := LinearMap.congr_fun (congrArg app (BimonObj.mul_counit X))
        (pure (e.toObject x) (e.toObject y))
      obtain ⟨a, ha⟩ := (unitIso k).surjective (app ComonObj.counit (e.toObject x))
      obtain ⟨b, hb⟩ := (unitIso k).surjective (app ComonObj.counit (e.toObject y))
      rw [Comon.tensorObj_counit, app_comp, app_comp, ← h.mul, app_tensorHom, ← ha, ← hb,
        app_leftUnitor_hom, ← map_smul] at h2
      simp [h2, ← ha, ← hb]

theorem app_counit (x : A) : app ComonObj.counit (e.toObject x) = unitIso k (h.counit x) :=
  ((unitIso k).apply_symm_apply _).symm

/-- The antipode of the algebra. -/
def antipode (_ : e.IsCompatible D) : A →ₗ[k] A :=
  e.toObject.symm.toLinearMap ∘ₗ app HopfObj.antipode ∘ₗ e.toObject.toLinearMap

theorem app_antipode (x : A) : app HopfObj.antipode (e.toObject x) = e.toObject (h.antipode x) :=
  (e.toObject.apply_symm_apply _).symm

/-- The complete Hopf algebra of a Hopf algebra object. -/
def toCompleteHopfAlgebra : CompleteHopfAlgebra F F₂ l r D where
  counit := h.counit
  antipode := h.antipode
  filtration_zero := eq_top_iff.2 fun _ _ => e.toObject_mem_iff.1 (mem_filtration_zero _)
  antitone := fun m m' hm x hx => e.toObject_mem_iff.1 (X.antitone hm (e.toObject_mem_iff.2 hx))
  mul_mem := fun {i j x y} hx hy => by
    rw [← e.toObject_mem_iff, h.mul]
    exact app_mem _ (pure_mem rfl (e.toObject_mem_iff.2 hx) (e.toObject_mem_iff.2 hy))
  complete := isCompletion_id_iff.1 e.isCompletion_id
  commute := fun x y => e.toSquare.injective <| by
    rw [e.toSquare_mul, h.square_mul, e.toSquare_left, e.toSquare_right, h.app_mul, one_mul,
      mul_one]
  square_mul_mem := fun {i j x y} hx hy => by
    rw [← e.toSquare_mem_iff, h.square_mul]
    exact app_mem _ (pure_mem rfl (e.toSquare_mem_iff.2 hx) (e.toSquare_mem_iff.2 hy))
  square := e.isCompletion
  comul_mem := fun {m x} hx => by
    rw [← e.toSquare_mem_iff, h.comul]
    exact app_mem _ (e.toObject_mem_iff.2 hx)
  counit_eq_zero := fun {x} hx =>
    unitEquiv_symm_eq_zero one_ne_zero (app_mem ComonObj.counit (e.toObject_mem_iff.2 hx))
  antipode_mem := fun {m x} hx => by
    rw [← e.toObject_mem_iff, ← h.app_antipode]
    exact app_mem _ (e.toObject_mem_iff.2 hx)
  coassoc := fun m x => (e.coassoc_iff fun x => (h.comul x).symm).1 (by
    rw [h.comul, ← app_comp, ← app_comp, ComonObj.comul_assoc]) m
  counit_left := fun m x => (e.counit_left_iff h.app_counit).1 (by
    rw [h.comul, ← app_comp, ComonObj.counit_comul_assoc, Iso.inv_hom_id, app_id]) m
  counit_right := fun m x => (e.counit_right_iff h.app_counit).1 (by
    rw [h.comul, ← app_comp, ComonObj.comul_counit_assoc, Iso.inv_hom_id, app_id]) m
  antipode_left := fun m x => (e.antipode_left_iff h.app_antipode fun x y => (h.mul x y).symm).1 (by
    rw [h.comul, h.one, ← app_comp, HopfObj.antipode_left, app_comp, h.app_counit]) m
  antipode_right := fun m x =>
    (e.antipode_right_iff h.app_antipode fun x y => (h.mul x y).symm).1 (by
      rw [h.comul, h.one, ← app_comp, HopfObj.antipode_right, app_comp, h.app_counit]) m

end SquareModel.IsCompatible

/-! ### The Hopf algebra object of a complete Hopf algebra -/

/-- The multiplication of a filtered algebra as a morphism. -/
def CompleteFilteredModule.mulHom {B : Type*} [Ring B] [Algebra k B] {G : ℕ → Submodule k B}
    (i : B ≃ₗ[k] X) (hi : ∀ m x, i x ∈ X.filtration m ↔ x ∈ G m)
    (hG : ∀ {a b x y}, x ∈ G a → y ∈ G b → x * y ∈ G (a + b)) : X ⊗ X ⟶ X :=
  lift (X := X) (Y := X) (i.toLinearMap ∘ₗ LinearMap.mul' k B ∘ₗ
    (TensorProduct.congr i i).symm.toLinearMap) fun _ =>
      tensorFiltration_le.2 fun _ _ h u hu v hv => by
        obtain ⟨x, rfl⟩ := i.surjective u
        obtain ⟨y, rfl⟩ := i.surjective v
        simpa [hi] using h ▸ hG ((hi _ _).1 hu) ((hi _ _).1 hv)

@[simp]
theorem CompleteFilteredModule.app_mulHom {B : Type*} [Ring B] [Algebra k B]
    {G : ℕ → Submodule k B} (i : B ≃ₗ[k] X) (hi : ∀ m x, i x ∈ X.filtration m ↔ x ∈ G m)
    (hG : ∀ {a b x y}, x ∈ G a → y ∈ G b → x * y ∈ G (a + b)) (x y : B) :
    app (mulHom i hi hG) (pure (i x) (i y)) = i (x * y) :=
  (app_lift ..).trans (by simp)

/-- The unit as a morphism. -/
def SquareModel.oneHom (e : SquareModel F F₂ l r X) : 𝟙_ (CompleteFilteredModule k) ⟶ X :=
  ⟨e.toObject.toLinearMap ∘ₗ Algebra.linearMap k A ∘ₗ (unitIso k).symm.toLinearMap, fun m c hc => by
    rcases eq_or_ne m 0 with rfl | hm
    · exact mem_filtration_zero (X := X) _
    · change e.toObject (algebraMap k A ((unitEquiv k).symm c)) ∈ X.filtration m
      rw [unitEquiv_symm_eq_zero hm hc, map_zero, map_zero]
      exact zero_mem _⟩

@[simp]
theorem SquareModel.app_oneHom (e : SquareModel F F₂ l r X) (c : k) :
    app e.oneHom (unitIso k c) = e.toObject (algebraMap k A c) := rfl

namespace CompleteHopfAlgebra

variable (H : CompleteHopfAlgebra F F₂ l r D) (e : SquareModel F F₂ l r X)

/-- The multiplication as a morphism. -/
def mulHom : X ⊗ X ⟶ X := CompleteFilteredModule.mulHom e.toObject e.toObject_mem_iff' H.mul_mem

@[simp]
theorem app_mulHom (x y : A) :
    app (H.mulHom e) (pure (e.toObject x) (e.toObject y)) = e.toObject (x * y) :=
  CompleteFilteredModule.app_mulHom ..

/-- The counit as a morphism. -/
def counitHom : X ⟶ 𝟙_ (CompleteFilteredModule k) :=
  ⟨(unitIso k).toLinearMap ∘ₗ H.counit.toLinearMap ∘ₗ e.toObject.symm.toLinearMap, fun m x hx => by
    rcases eq_or_ne m 0 with rfl | hm
    · exact mem_filtration_zero (X := unit k) (unitIso k (H.counit (e.toObject.symm x)))
    · obtain ⟨x, rfl⟩ := e.toObject.surjective x
      have h := H.counit_eq_zero <|
        H.antitone (Nat.one_le_iff_ne_zero.2 hm) (e.toObject_mem_iff.1 hx)
      simp [h]⟩

@[simp]
theorem app_counitHom (x : A) : app (H.counitHom e) (e.toObject x) = unitIso k (H.counit x) :=
  congrArg (fun x => unitIso k (H.counit x)) (e.toObject.symm_apply_apply x)

/-- The comultiplication as a morphism. -/
def comulHom : X ⟶ X ⊗ X :=
  ⟨e.toSquare.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.toObject.symm.toLinearMap, fun m x hx => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    simpa [e.toSquare_mem_iff] using H.comul_mem (e.toObject_mem_iff.1 hx)⟩

@[simp]
theorem app_comulHom (x : A) : app (H.comulHom e) (e.toObject x) = e.toSquare (D x) :=
  congrArg (fun x => e.toSquare (D x)) (e.toObject.symm_apply_apply x)

/-- The antipode as a morphism. -/
def antipodeHom : X ⟶ X :=
  ⟨e.toObject.toLinearMap ∘ₗ H.antipode ∘ₗ e.toObject.symm.toLinearMap, fun m x hx => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    simpa [e.toObject_mem_iff] using H.antipode_mem (e.toObject_mem_iff.1 hx)⟩

@[simp]
theorem app_antipodeHom (x : A) :
    app (H.antipodeHom e) (e.toObject x) = e.toObject (H.antipode x) :=
  congrArg (fun x => e.toObject (H.antipode x)) (e.toObject.symm_apply_apply x)

/-- The products of the completed tensor square. -/
theorem app_squareMul (s t : A₂) :
    app (tensorμ X X X X ≫ (H.mulHom e ⊗ₘ H.mulHom e)) (pure (e.toSquare s) (e.toSquare t)) =
      e.toSquare (s * t) := by
  have h : tensorμ X X X X ≫ (H.mulHom e ⊗ₘ H.mulHom e) =
      CompleteFilteredModule.mulHom e.toSquare e.toSquare_mem_iff' H.square_mul_mem :=
    hom_ext_pure₄ fun a b c d => by
      obtain ⟨a, rfl⟩ := e.toObject.surjective a
      obtain ⟨b, rfl⟩ := e.toObject.surjective b
      obtain ⟨c, rfl⟩ := e.toObject.surjective c
      obtain ⟨d, rfl⟩ := e.toObject.surjective d
      rw [app_comp, app_tensorμ, app_tensorHom, app_mulHom, app_mulHom, ← e.toSquare_mul,
        ← e.toSquare_mul, ← e.toSquare_mul, CompleteFilteredModule.app_mulHom]
      refine congrArg e.toSquare ?_
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (r b), ← H.commute, mul_assoc (l c)]
  rw [h, CompleteFilteredModule.app_mulHom]

/-- The multiplication and the unit of the Hopf algebra object. -/
abbrev monObj : MonObj X where
  one := e.oneHom
  mul := H.mulHom e
  one_mul := by
    ext r x
    obtain ⟨r, rfl⟩ := (unitIso k).surjective r
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    simp [← Algebra.smul_def]
  mul_one := by
    ext x r
    obtain ⟨r, rfl⟩ := (unitIso k).surjective r
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    simp [← Algebra.commutes, ← Algebra.smul_def]
  mul_assoc := hom_ext_pure₃ fun x y z => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    obtain ⟨y, rfl⟩ := e.toObject.surjective y
    obtain ⟨z, rfl⟩ := e.toObject.surjective z
    simp [mul_assoc]

/-- The comultiplication and the counit of the Hopf algebra object. -/
abbrev comonObj : ComonObj X where
  counit := H.counitHom e
  comul := H.comulHom e
  counit_comul := (Iso.comp_hom_eq_id _).1 <| hom_ext fun x => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    rw [Category.assoc, app_comp, app_comulHom, app_id]
    exact (e.counit_left_iff (H.app_counitHom e)).2 fun m => H.counit_left m x
  comul_counit := (Iso.comp_hom_eq_id _).1 <| hom_ext fun x => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    rw [Category.assoc, app_comp, app_comulHom, app_id]
    exact (e.counit_right_iff (H.app_counitHom e)).2 fun m => H.counit_right m x
  comul_assoc := hom_ext fun x => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    rw [app_comp, app_comp, app_comulHom]
    exact (e.coassoc_iff (H.app_comulHom e)).2 fun m => H.coassoc m x

/-- The **Hopf algebra object** of a complete Hopf algebra. -/
abbrev hopfObj : HopfObj X where
  __ := H.monObj e
  __ := H.comonObj e
  mul_comul := by
    ext x y
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    obtain ⟨y, rfl⟩ := e.toObject.surjective y
    change app (H.mulHom e ≫ H.comulHom e) _ = app ((H.comulHom e ⊗ₘ H.comulHom e) ≫
      tensorμ X X X X ≫ (H.mulHom e ⊗ₘ H.mulHom e)) _
    rw [app_comp, app_mulHom, app_comulHom, map_mul, ← app_squareMul, app_comp _ (tensorμ .. ≫ _),
      app_tensorHom, app_comulHom, app_comulHom]
  one_comul := hom_ext fun c => by
    obtain ⟨c, rfl⟩ := (unitIso k).surjective c
    change app (H.comulHom e) (e.toObject (algebraMap k A c)) = app (e.oneHom ⊗ₘ e.oneHom)
      (pure (unitIso k 1) (unitIso k c))
    rw [app_tensorHom, SquareModel.app_oneHom, SquareModel.app_oneHom, ← e.toSquare_mul, map_one,
      map_one, one_mul, app_comulHom, AlgHom.commutes, AlgHom.commutes]
  mul_counit := by
    ext x y
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    obtain ⟨y, rfl⟩ := e.toObject.surjective y
    change app (H.counitHom e) (app (H.mulHom e) _) =
      app (λ_ _).hom (app (H.counitHom e ⊗ₘ H.counitHom e) _)
    rw [app_mulHom, app_counitHom, map_mul, app_tensorHom, app_counitHom, app_counitHom,
      app_leftUnitor_hom]
    exact map_smul (unitIso k) (H.counit x) (H.counit y)
  one_counit := hom_ext fun c => by
    obtain ⟨c, rfl⟩ := (unitIso k).surjective c
    change app (H.counitHom e) (e.toObject (algebraMap k A c)) = unitIso k c
    rw [app_counitHom, AlgHom.commutes]
    rfl
  antipode := H.antipodeHom e
  antipode_left := hom_ext fun x => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    change app (H.antipodeHom e ▷ X ≫ H.mulHom e) (app (H.comulHom e) (e.toObject x)) =
      app e.oneHom (app (H.counitHom e) (e.toObject x))
    rw [app_comulHom, app_counitHom, SquareModel.app_oneHom]
    exact (e.antipode_left_iff (H.app_antipodeHom e) (H.app_mulHom e)).2 fun m =>
      H.antipode_left m x
  antipode_right := hom_ext fun x => by
    obtain ⟨x, rfl⟩ := e.toObject.surjective x
    change app (X ◁ H.antipodeHom e ≫ H.mulHom e) (app (H.comulHom e) (e.toObject x)) =
      app e.oneHom (app (H.counitHom e) (e.toObject x))
    rw [app_comulHom, app_counitHom, SquareModel.app_oneHom]
    exact (e.antipode_right_iff (H.app_antipodeHom e) (H.app_mulHom e)).2 fun m =>
      H.antipode_right m x

/-- The Hopf algebra object of a complete Hopf algebra is its algebra with its comultiplication. -/
theorem isCompatible : letI := H.hopfObj e; e.IsCompatible D :=
  letI := H.hopfObj e
  ⟨fun x y => (H.app_mulHom e x y).symm, fun s t => (H.app_squareMul e s t).symm, fun x =>
    (H.app_comulHom e x).symm⟩

end CompleteHopfAlgebra

section Universe

variable {A A₂ : Type u} [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r D : A →ₐ[k] A₂}

/-! ### The comparison -/

/-- The complete filtered module of a complete Hopf algebra. -/
def CompleteHopfAlgebra.object (H : CompleteHopfAlgebra F F₂ l r D) : CompleteFilteredModule k :=
  ⟨A, F, H.filtration_zero, H.antitone, H.complete⟩

/-- The complete filtered module of a complete Hopf algebra and its tensor square. -/
def CompleteHopfAlgebra.squareModel (H : CompleteHopfAlgebra F F₂ l r D) :
    SquareModel F F₂ l r H.object where
  toObject := .refl k A
  toSquare := H.square.choose
  toObject_mem_iff' _ _ := Iff.rfl
  toSquare_mem_iff' m t := by
    have h : (F₂ m).map H.square.choose.toLinearMap = (H.object ⊗ H.object).filtration m :=
      H.square.choose_spec.2 m
    rw [← h]
    exact ⟨fun ⟨s, hs, hst⟩ => H.square.choose.injective hst ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
  toSquare_mul x y := H.square.choose_spec.1 (x ⊗ₜ y)

/-- The complete Hopf algebras are the **Hopf algebra objects** in the category of complete filtered
modules with the completed tensor product. -/
theorem nonempty_completeHopfAlgebra_iff : Nonempty (CompleteHopfAlgebra F F₂ l r D) ↔
    ∃ (X : CompleteFilteredModule k) (_ : HopfObj X) (e : SquareModel F F₂ l r X),
      e.IsCompatible D :=
  ⟨fun ⟨H⟩ => ⟨H.object, H.hopfObj H.squareModel, H.squareModel, H.isCompatible _⟩,
    fun ⟨_, _, _, h⟩ => ⟨h.toCompleteHopfAlgebra⟩⟩

end Universe

end StatementNotions
