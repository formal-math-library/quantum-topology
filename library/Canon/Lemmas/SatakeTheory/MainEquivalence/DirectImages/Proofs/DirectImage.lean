import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.HomotopicPullbacks

/-!
# Direct images of structure sheaves

The direct image of the structure sheaf along a map of prestacks represents the maps from pullbacks
to the structure sheaf. It is a functor of the map: maps over the target give maps of direct images,
and homotopic ones give the same.

## Main definitions and results

* `SatakeTheory.MainEquivalence.DirectImage`: direct images, with `DirectImage.restrict` for maps over
  the target and `DirectImage.scalar` for the action of functions.
* `SatakeTheory.MainEquivalence.DirectImage.restrict_comp`
* `SatakeTheory.MainEquivalence.DirectImage.restrict_eq_of_homotopy`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S S' S'' Z : Prestack k} {p : S ⟶ Z} {p' : S' ⟶ Z}
  {p'' : S'' ⟶ Z}

/-- Pullback along a composite. -/
theorem hoPull_obj_of_comp {t : S' ⟶ S} (w : t ≫ p = p')
    (M : StableHomotopy (isStableCategory_qcoh Z)) :
    (hoPull p').obj M = (hoPull t).obj ((hoPull p).obj M) := by
  subst w
  exact Functor.congr_obj ((congrArg (StableHomotopy.map _ _) (underlyingPullback_comp t p)).trans
    (StableHomotopy.map_comp _ _)) M

/-- Pullback along a composite. -/
theorem hoPull_map_of_comp {t : S' ⟶ S} (w : t ≫ p = p')
    {M N : StableHomotopy (isStableCategory_qcoh Z)} (f : M ⟶ N) :
    (hoPull p').map f = eqToHom (hoPull_obj_of_comp w M) ≫ (hoPull t).map ((hoPull p).map f) ≫
      eqToHom (hoPull_obj_of_comp w N).symm := by
  subst w
  exact Functor.congr_hom ((congrArg (StableHomotopy.map _ _) (underlyingPullback_comp t p)).trans
    (StableHomotopy.map_comp _ _)) f

section Functionals

variable {M N : StableHomotopy (isStableCategory_qcoh Z)}

/-- The pullback of a map from the pullback of a sheaf to the structure sheaf. -/
def restrictFunctional (t : S' ⟶ S) (w : t ≫ p = p') (f : (hoPull p).obj M ⟶ unitObject S) :
    (hoPull p').obj M ⟶ unitObject S' :=
  eqToHom (hoPull_obj_of_comp w M) ≫ (hoPull t).map f ≫ eqToHom (hoPull_obj_unitObject t)

/-- Pullbacks compose. -/
theorem restrictFunctional_comp (t : S' ⟶ S) (w : t ≫ p = p') (t' : S'' ⟶ S') (w' : t' ≫ p' = p'')
    (f : (hoPull p).obj M ⟶ unitObject S) :
    restrictFunctional t' w' (restrictFunctional t w f) =
      restrictFunctional (t' ≫ t) (by rw [Category.assoc, w, w']) f := by
  rw [restrictFunctional, restrictFunctional, restrictFunctional,
    hoPull_map_of_comp (p := t) (t := t') rfl]
  simp [eqToHom_map]

/-- Pullbacks along the identity. -/
theorem restrictFunctional_id (f : (hoPull p).obj M ⟶ unitObject S) :
    restrictFunctional (𝟙 S) (Category.id_comp p) f = f := by
  have h : hoPull (𝟙 S) = 𝟭 _ := (congrArg (StableHomotopy.map _ _) (underlyingPullback_id S)).trans
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
  rw [restrictFunctional, Functor.congr_hom h]
  simp

/-- Pullbacks are natural in the sheaf. -/
theorem restrictFunctional_map_comp (t : S' ⟶ S) (w : t ≫ p = p') (g : N ⟶ M)
    (f : (hoPull p).obj M ⟶ unitObject S) :
    restrictFunctional t w ((hoPull p).map g ≫ f) =
      (hoPull p').map g ≫ restrictFunctional t w f := by
  rw [restrictFunctional, restrictFunctional, hoPull_map_of_comp w]
  simp

/-- Pullbacks of products with functions. -/
theorem restrictFunctional_comp_function (t : S' ⟶ S) (w : t ≫ p = p')
    (f : (hoPull p).obj M ⟶ unitObject S) (a : End (unitObject S)) :
    restrictFunctional t w (f ≫ a) = restrictFunctional t w f ≫ pullFunction t a := by
  simp [restrictFunctional, pullFunction, pullSection]

/-- **Pullbacks along homotopic maps** over `Z` are the same. -/
theorem restrictFunctional_eq_of_homotopy {t t' : S' ⟶ S} (w : t ≫ p = p') (w' : t' ≫ p = p')
    {h : S'.points ⊗ Δ[1] ⟶ S.points} (hp : h ≫ Hom.points p = fst _ _ ≫ Hom.points p')
    (h₀ : ι₀ ≫ h = Hom.points t) (h₁ : ι₁ ≫ h = Hom.points t')
    (f : (hoPull p).obj M ⟶ unitObject S) :
    restrictFunctional t w f = restrictFunctional t' w' f := by
  have hh : h ≫ S.proj = fst _ _ ≫ S'.proj := by
    rw [← Hom.points_proj p, ← Category.assoc, hp, Category.assoc, Hom.points_proj]
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_eq hh h₀ h₁
  obtain ⟨e, he⟩ := hθ p p' hp M
  obtain ⟨e', he'⟩ := hθ (toPoint S) (toPoint S') hh (unitObject (point k))
  have key : ∀ {U : StableHomotopy (isStableCategory_qcoh S)}
      (hU : (hoPull (toPoint S)).obj (unitObject (point k)) = U),
      ∃ e, θ.app U = eqToHom e := by
    rintro _ rfl
    exact ⟨e', he'⟩
  obtain ⟨e₂, he₂⟩ := key (hoPull_obj_unitObject (toPoint S))
  have h₂ := θ.naturality f
  rw [he, he₂] at h₂
  have h₃ : (hoPull t).map f = eqToHom e ≫ (hoPull t').map f ≫ eqToHom e₂.symm := by
    rw [← Category.assoc, ← h₂]
    simp
  rw [restrictFunctional, restrictFunctional, h₃]
  simp

end Functionals

/-- A *direct image of the structure sheaf* along a map of prestacks: a sheaf with a couniversal map
from its pullback to the structure sheaf. -/
structure DirectImage (p : S ⟶ Z) where
  /-- The direct image. -/
  sheaf : StableHomotopy (isStableCategory_qcoh Z)
  /-- The couniversal map. -/
  counit : (hoPull p).obj sheaf ⟶ unitObject S
  bijective (M) : Function.Bijective fun f : M ⟶ sheaf => (hoPull p).map f ≫ counit

namespace DirectImage

/-- Right adjoints of pullback give direct images. -/
def ofAdjunction {T : StableHomotopy (isStableCategory_qcoh S) ⥤ _} (adj : hoPull p ⊣ T) :
    DirectImage p where
  sheaf := T.obj (unitObject S)
  counit := adj.counit.app _
  bijective M := by
    simpa only [← adj.homEquiv_counit] using (adj.homEquiv M (unitObject S)).symm.bijective

variable (D : DirectImage p) (D' : DirectImage p') (D'' : DirectImage p'')
  {M : StableHomotopy (isStableCategory_qcoh Z)}

theorem hom_ext {f g : M ⟶ D.sheaf}
    (h : (hoPull p).map f ≫ D.counit = (hoPull p).map g ≫ D.counit) : f = g :=
  (D.bijective M).1 h

/-- The map to the direct image given by a map from the pullback. -/
def lift (f : (hoPull p).obj M ⟶ unitObject S) : M ⟶ D.sheaf :=
  ((D.bijective M).2 f).choose

@[simp]
theorem map_lift (f : (hoPull p).obj M ⟶ unitObject S) :
    (hoPull p).map (D.lift f) ≫ D.counit = f :=
  ((D.bijective M).2 f).choose_spec

/-- The map of direct images of a map over `Z`. -/
def restrict (t : S' ⟶ S) (w : t ≫ p = p') : D.sheaf ⟶ D'.sheaf :=
  D'.lift (restrictFunctional t w D.counit)

@[simp]
theorem map_restrict (t : S' ⟶ S) (w : t ≫ p = p') :
    (hoPull p').map (D.restrict D' t w) ≫ D'.counit = restrictFunctional t w D.counit :=
  D'.map_lift _

theorem restrict_comp (t : S' ⟶ S) (w : t ≫ p = p') (t' : S'' ⟶ S') (w' : t' ≫ p' = p'') :
    D.restrict D' t w ≫ D'.restrict D'' t' w' =
      D.restrict D'' (t' ≫ t) (by rw [Category.assoc, w, w']) := by
  refine D''.hom_ext ?_
  rw [Functor.map_comp, Category.assoc, map_restrict, ← restrictFunctional_map_comp, map_restrict,
    restrictFunctional_comp, map_restrict]

@[simp]
theorem restrict_id : D.restrict D (𝟙 S) (Category.id_comp p) = 𝟙 _ :=
  D.hom_ext (by
    rw [map_restrict, restrictFunctional_id, CategoryTheory.Functor.map_id, Category.id_comp])

/-- **Homotopic maps over `Z`** have the same maps of direct images. -/
theorem restrict_eq_of_homotopy {t t' : S' ⟶ S} (w : t ≫ p = p') (w' : t' ≫ p = p')
    {h : S'.points ⊗ Δ[1] ⟶ S.points} (hp : h ≫ Hom.points p = fst _ _ ≫ Hom.points p')
    (h₀ : ι₀ ≫ h = Hom.points t) (h₁ : ι₁ ≫ h = Hom.points t') :
    D.restrict D' t w = D.restrict D' t' w' :=
  congrArg D'.lift (restrictFunctional_eq_of_homotopy w w' hp h₀ h₁ _)

/-- Functions act on the direct image. -/
def scalar : End (unitObject S) →ₐ[k] End D.sheaf where
  toFun a := D.lift (D.counit ≫ a)
  map_one' := D.hom_ext (by
    rw [map_lift]
    exact (Category.comp_id _).trans (by simp))
  map_mul' a b := D.hom_ext (by
    rw [map_lift, End.mul_def, End.mul_def, Functor.map_comp, Category.assoc, map_lift,
      ← Category.assoc, ← Category.assoc, map_lift])
  map_zero' := D.hom_ext (by rw [map_lift]; simp)
  map_add' a b := D.hom_ext (by
    rw [map_lift, Functor.map_add, Preadditive.add_comp, map_lift, map_lift, Preadditive.comp_add])
  commutes' c := D.hom_ext (by
    rw [map_lift, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change D.counit ≫ (c • 𝟙 (unitObject S)) = (hoPull p).map (c • 𝟙 D.sheaf) ≫ D.counit
    rw [Functor.map_smul, Linear.comp_smul, Linear.smul_comp]
    simp)

theorem map_scalar (a : End (unitObject S)) :
    (hoPull p).map (D.scalar a).asHom ≫ D.counit = D.counit ≫ a :=
  D.map_lift _

/-- The map of direct images is semilinear over the functions. -/
theorem scalar_comp_restrict (t : S' ⟶ S) (w : t ≫ p = p') (a : End (unitObject S)) :
    (D.scalar a).asHom ≫ D.restrict D' t w =
      D.restrict D' t w ≫ (D'.scalar (pullFunction t a)).asHom := by
  refine D'.hom_ext ?_
  rw [Functor.map_comp, Category.assoc, map_restrict, ← restrictFunctional_map_comp, map_scalar,
    restrictFunctional_comp_function, Functor.map_comp, Category.assoc, map_scalar,
    ← Category.assoc, map_restrict]

end DirectImage

end SatakeTheory.MainEquivalence
