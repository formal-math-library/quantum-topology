import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Equivalence

/-!
# Cylinders and strict functors to categories

Let `Φ` be a contravariant functor from spaces to categories, such as that of sheaves.  A cylinder
on a space `A` is a space `C` with the same objects of `Φ`, with two inclusions of `A`.  So the two
restrictions of objects on `C` to `A` are isomorphic, in a unique way that is the identity on the
constant ones.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Cylinder`: cylinders.
* `SatakeTheory.MainEquivalence.Cylinder.transport`: the isomorphism of the restrictions.
* `SatakeTheory.MainEquivalence.Cylinder.map_transport`: maps of cylinders.
* `SatakeTheory.MainEquivalence.Cylinder.IsConstant`: objects with trivial transport.
-/

universe v u w

open CategoryTheory Opposite

namespace SatakeTheory.MainEquivalence

/-- Functors that agree after an equivalence are isomorphic. -/
theorem exists_natIso_of_comp_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} [P.IsEquivalence] {F G : D ⥤ E} (h : P ⋙ F = P ⋙ G) :
    ∃ χ : F ≅ G, ∀ X, χ.hom.app (P.obj X) = eqToHom (congrArg (·.obj X) h) := by
  let W := (Functor.whiskeringLeft C D E).obj P
  refine ⟨W.preimageIso (eqToIso h), fun X => ?_⟩
  have := congrArg (·.app X) (W.map_preimage (eqToIso h).hom)
  simpa [W, eqToHom_app] using this

theorem app_eq_of_obj_eq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ : F ⟶ G)
    {X Y : C} (h : X = Y) : τ.app X = eqToHom (congrArg F.obj h) ≫ τ.app Y ≫
      eqToHom (congrArg G.obj h).symm := by
  subst h
  simp

theorem app_eq_of_essSurj {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : C ⥤ D) [P.EssSurj] {F G : D ⥤ E} {τ σ : F ⟶ G} (h : ∀ X, τ.app (P.obj X) = σ.app (P.obj X))
    (Y : D) : τ.app Y = σ.app Y := by
  rw [← cancel_epi (F.map (P.objObjPreimageIso Y).hom), τ.naturality, σ.naturality, h]

variable {O : Type*} [Category* O] (Φ : Oᵒᵖ ⥤ Cat.{v, u})

/-- The functor of a map. -/
abbrev pull {A B : O} (f : A ⟶ B) : Φ.obj (op B) ⥤ Φ.obj (op A) := (Φ.map f.op).toFunctor

theorem pull_comp {A B C : O} (f : A ⟶ B) (g : B ⟶ C) : pull Φ (f ≫ g) = pull Φ g ⋙ pull Φ f :=
  congrArg (·.toFunctor) (Φ.map_comp g.op f.op)

theorem pull_id (A : O) : pull Φ (𝟙 A) = 𝟭 _ :=
  congrArg (·.toFunctor) (Φ.map_id (op A))

/-- A cylinder `C` on `A`. -/
structure Cylinder (A C : O) where
  (i₀ i₁ : A ⟶ C)
  (p : C ⟶ A)
  i₀_p : i₀ ≫ p = 𝟙 A
  i₁_p : i₁ ≫ p = 𝟙 A
  isEquivalence : (pull Φ p).IsEquivalence

namespace Cylinder

variable {Φ} {A C A' C' : O} (Y : Cylinder Φ A C)

theorem comp_i₀ : pull Φ Y.p ⋙ pull Φ Y.i₀ = 𝟭 _ := by
  rw [← pull_comp, Y.i₀_p, pull_id]

theorem comp_i₁ : pull Φ Y.p ⋙ pull Φ Y.i₁ = 𝟭 _ := by
  rw [← pull_comp, Y.i₁_p, pull_id]

theorem exists_transport : ∃ χ : pull Φ Y.i₀ ≅ pull Φ Y.i₁, ∀ E, χ.hom.app ((pull Φ Y.p).obj E) =
    eqToHom (congrArg (·.obj E) (Y.comp_i₀.trans Y.comp_i₁.symm)) :=
  have := Y.isEquivalence
  exists_natIso_of_comp_eq (P := pull Φ Y.p) (Y.comp_i₀.trans Y.comp_i₁.symm)

/-- The isomorphism of the restrictions to the ends. -/
noncomputable def transport : pull Φ Y.i₀ ≅ pull Φ Y.i₁ :=
  Y.exists_transport.choose

theorem transport_app (E) : Y.transport.hom.app ((pull Φ Y.p).obj E) =
    eqToHom (congrArg (·.obj E) (Y.comp_i₀.trans Y.comp_i₁.symm)) :=
  Y.exists_transport.choose_spec E

/-- The restriction to an end of an object on a space that the cylinder maps to. -/
theorem pull_square {A B C D : O} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D}
    (h : f ≫ g = f' ≫ g') (N) : (pull Φ f).obj ((pull Φ g).obj N) =
      (pull Φ f').obj ((pull Φ g').obj N) := by
  have := congrArg (pull Φ) h
  rw [pull_comp, pull_comp] at this
  exact congrArg (·.obj N) this

/-- Maps of cylinders respect the isomorphisms. -/
theorem map_transport {Y' : Cylinder Φ A' C'} {f : A ⟶ A'} {g : C ⟶ C'}
    (h₀ : Y.i₀ ≫ g = f ≫ Y'.i₀) (h₁ : Y.i₁ ≫ g = f ≫ Y'.i₁) (h : g ≫ Y'.p = Y.p ≫ f) (N) :
    (pull Φ f).map (Y'.transport.hom.app N) = eqToHom (pull_square h₀.symm N) ≫
      Y.transport.hom.app ((pull Φ g).obj N) ≫ eqToHom (pull_square h₁ N) := by
  have e₀ : pull Φ Y'.i₀ ⋙ pull Φ f = pull Φ g ⋙ pull Φ Y.i₀ := by
    rw [← pull_comp, ← pull_comp, h₀]
  have e₁ : pull Φ Y'.i₁ ⋙ pull Φ f = pull Φ g ⋙ pull Φ Y.i₁ := by
    rw [← pull_comp, ← pull_comp, h₁]
  have := Y'.isEquivalence
  have key := app_eq_of_essSurj (pull Φ Y'.p)
    (τ := Functor.whiskerRight Y'.transport.hom (pull Φ f))
    (σ := eqToHom e₀ ≫ Functor.whiskerLeft (pull Φ g) Y.transport.hom ≫ eqToHom e₁.symm)
    (fun E => ?_) N
  · simpa [eqToHom_app] using key
  · simp [eqToHom_app, transport_app, app_eq_of_obj_eq _ (pull_square h E), eqToHom_map]

/-- An object on the cylinder is *constant* if its restrictions to the ends are equal and the
transport between them is the identity. -/
def IsConstant (N : Φ.obj (op C)) : Prop :=
  ∃ h, Y.transport.hom.app N = eqToHom h

theorem isConstant_pull (E : Φ.obj (op A)) : Y.IsConstant ((pull Φ Y.p).obj E) :=
  ⟨_, Y.transport_app E⟩

variable {Y}

/-- An isomorphism from a space on which the ends agree keeps constant objects. -/
theorem IsConstant.of_iso {D : O} {u : C ⟶ D} (hu : Y.i₀ ≫ u = Y.i₁ ≫ u) {N N' : Φ.obj (op D)}
    (e : N ≅ N') (h : Y.IsConstant ((pull Φ u).obj N')) : Y.IsConstant ((pull Φ u).obj N) := by
  obtain ⟨h', h⟩ := h
  have h₁ : pull Φ u ⋙ pull Φ Y.i₀ = pull Φ u ⋙ pull Φ Y.i₁ := by
    rw [← pull_comp, ← pull_comp, hu]
  refine ⟨pull_square hu N, ?_⟩
  have h₂ := Y.transport.hom.naturality ((pull Φ u).map e.hom)
  rw [h] at h₂
  have h₃ := (eqToHom h₁).naturality e.hom
  rw [eqToHom_app, eqToHom_app] at h₃
  rw [← cancel_mono ((pull Φ Y.i₁).map ((pull Φ u).map e.hom))]
  exact h₂.symm.trans h₃

/-- Inverse images of constant objects are constant. -/
theorem IsConstant.map {Y' : Cylinder Φ A' C'} {f : A ⟶ A'} {g : C ⟶ C'}
    (h₀ : Y.i₀ ≫ g = f ≫ Y'.i₀) (h₁ : Y.i₁ ≫ g = f ≫ Y'.i₁) (h₂ : g ≫ Y'.p = Y.p ≫ f) {N}
    (h : Y'.IsConstant N) : Y.IsConstant ((pull Φ g).obj N) := by
  obtain ⟨h, h'⟩ := h
  have key := Y.map_transport h₀ h₁ h₂ N
  rw [h', eqToHom_map] at key
  refine ⟨(pull_square h₀ N).trans ((congrArg _ h).trans (pull_square h₁ N).symm), ?_⟩
  rw [← cancel_epi (eqToHom (pull_square h₀.symm N)), ← cancel_mono (eqToHom (pull_square h₁ N)),
    Category.assoc, ← key]
  simp

/-- An object is constant if an inverse image along a map with a faithful functor is. -/
theorem IsConstant.of_pull {Y' : Cylinder Φ A' C'} {f : A ⟶ A'} {g : C ⟶ C'}
    (h₀ : Y.i₀ ≫ g = f ≫ Y'.i₀) (h₁ : Y.i₁ ≫ g = f ≫ Y'.i₁) (h₂ : g ≫ Y'.p = Y.p ≫ f)
    [(pull Φ f).Faithful] {N} (hN : (pull Φ Y'.i₀).obj N = (pull Φ Y'.i₁).obj N)
    (h : Y.IsConstant ((pull Φ g).obj N)) : Y'.IsConstant N := by
  obtain ⟨h, h'⟩ := h
  refine ⟨hN, (pull Φ f).map_injective ?_⟩
  rw [Y.map_transport h₀ h₁ h₂ N, h', eqToHom_map]
  simp

end Cylinder

end SatakeTheory.MainEquivalence
