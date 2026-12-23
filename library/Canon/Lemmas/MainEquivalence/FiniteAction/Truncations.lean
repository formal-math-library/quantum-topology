import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness by truncations

A noetherian ring acts on an object of a triangulated category with a t-structure. A homological
functor that vanishes on the objects in very low and in very high degrees has a finitely generated
value at the object, if it has finitely generated values at the cohomology of the object.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueModule`: the values of a functor as modules.
* `SatakeTheory.MainEquivalence.finite_valueModule`: finiteness.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] {A : Type*} [CommRing A] {F : C}

/-- A ring that acts on an object acts on its group under an additive functor. -/
def valueModuleHom (H : C ⥤ AddCommGrpCat.{w}) [H.Additive] (α : A →+* End F) :
    A →+* End (H.obj F) where
  toFun a := H.map (α a)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := (congrArg H.map (map_add α a b)).trans H.map_add

/-- The group of an object under an additive functor, as a module over a ring that acts. -/
abbrev valueModule (H : C ⥤ AddCommGrpCat.{w}) [H.Additive] (α : A →+* End F) : ModuleCat A :=
  ModuleCat.mkOfSMul (valueModuleHom H α)

variable (α : A →+* End F)

/-- Natural transformations are linear. -/
def valueModuleMap {H H' : C ⥤ AddCommGrpCat.{w}} [H.Additive] [H'.Additive] (η : H ⟶ H') :
    valueModule H α →ₗ[A] valueModule H' α where
  toFun x := η.app F x
  map_add' x y := map_add (η.app F).hom x y
  map_smul' a x := ConcreteCategory.congr_hom (η.naturality (α a)) x

/-- **Finite values** at isomorphic objects and for isomorphic functors. -/
theorem finite_valueModule_of_iso {H H' : C ⥤ AddCommGrpCat.{w}} [H.Additive] [H'.Additive]
    (e : H ≅ H') {F' : C} (i : F ≅ F') {α : A →+* End F} {α' : A →+* End F'}
    (h : ∀ a, α a ≫ i.hom = i.hom ≫ α' a) (hf : Module.Finite A (valueModule H α)) :
    Module.Finite A (valueModule H' α') := by
  let φ : valueModule H α →ₗ[A] valueModule H' α' :=
    { toFun := fun x => H'.map i.hom (e.hom.app F x)
      map_add' := fun x y => map_add ((e.hom.app F) ≫ H'.map i.hom).hom x y
      map_smul' := fun a x => by
        have h1 : H.map (α a) ≫ e.hom.app F ≫ H'.map i.hom =
            (e.hom.app F ≫ H'.map i.hom) ≫ H'.map (α' a) := by
          rw [Category.assoc, ← H'.map_comp, ← h, H'.map_comp, e.hom.naturality_assoc]
        exact ConcreteCategory.congr_hom h1 x }
  refine Module.Finite.of_surjective φ fun y => ⟨e.inv.app F (H'.map i.inv y), ?_⟩
  have h1 : (H'.map i.inv ≫ e.inv.app F) ≫ e.hom.app F ≫ H'.map i.hom = 𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← H'.map_comp, i.inv_hom_id, H'.map_id]
  exact ConcreteCategory.congr_hom h1 y

/-- **Finite values** of composites of functors. -/
theorem finite_valueModule_comp {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D)
    [G.Additive] (H : D ⥤ AddCommGrpCat.{w}) [H.Additive] {F' : D} (i : F' ≅ G.obj F)
    {α' : A →+* End F'} {α : A →+* End F} (h : ∀ a, α' a ≫ i.hom = i.hom ≫ G.map (α a))
    (hf : Module.Finite A (valueModule H α')) : Module.Finite A (valueModule (G ⋙ H) α) := by
  let φ : valueModule H α' →ₗ[A] valueModule (G ⋙ H) α :=
    { toFun := fun x => H.map i.hom x
      map_add' := fun x y => map_add (H.map i.hom).hom x y
      map_smul' := fun a x => by
        have h1 : H.map (α' a) ≫ H.map i.hom = H.map i.hom ≫ H.map (G.map (α a)) := by
          rw [← H.map_comp, h, H.map_comp]
        exact ConcreteCategory.congr_hom h1 x }
  refine Module.Finite.of_surjective φ fun y => ⟨H.map i.inv y, ?_⟩
  have h1 : H.map i.inv ≫ H.map i.hom = 𝟙 _ := by rw [← H.map_comp, i.inv_hom_id, H.map_id]
  exact ConcreteCategory.congr_hom h1 y

/-- Exact sequences of groups give noetherian modules. -/
theorem isNoetherian_valueModule {H₁ H₂ H₃ : C ⥤ AddCommGrpCat.{w}} [H₁.Additive] [H₂.Additive]
    [H₃.Additive] (η : H₁ ⟶ H₂) (θ : H₂ ⟶ H₃)
    (h : ∀ x : H₂.obj F, θ.app F x = 0 ↔ ∃ y, η.app F y = x)
    (h₁ : IsNoetherian A (valueModule H₁ α)) (h₃ : IsNoetherian A (valueModule H₃ α)) :
    IsNoetherian A (valueModule H₂ α) :=
  isNoetherian_of_range_eq_ker (valueModuleMap α η) (valueModuleMap α θ)
    (SetLike.ext fun x => (h x).symm)

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C) (H : C ⥤ AddCommGrpCat.{w}) [H.IsHomological]

/-- A homological functor is exact at the second object of a triangle. -/
theorem exists_map_eq_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C) (x : H.obj T.obj₂) :
    H.map T.mor₂ x = 0 ↔ ∃ y, H.map T.mor₁ y = x := by
  have h := (ShortComplex.ab_exact_iff _).1 (H.map_distinguished_exact T hT)
  refine ⟨h x, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← ConcreteCategory.comp_apply, ← H.map_comp, comp_distTriang_mor_zero₁₂ T hT, H.map_zero]
  rfl

/-- **Finiteness by truncations.** -/
theorem finite_valueModule [H.Additive] [IsNoetherianRing A] {a b : ℤ}
    (ha : ∀ X, t.IsLE X a → IsZero (H.obj X)) (hb : ∀ X, t.IsGE X b → IsZero (H.obj X))
    (h : ∀ n, Module.Finite A (valueModule (t.truncGELE n n ⋙ H) α)) :
    Module.Finite A (valueModule H α) := by
  have hz : ∀ (G : C ⥤ AddCommGrpCat.{w}) [G.Additive], IsZero (G.obj F) →
      IsNoetherian A (valueModule G α) := fun G _ hG => by
    have : Subsingleton (valueModule G α) := AddCommGrpCat.subsingleton_of_isZero hG
    infer_instance
  have hle : ∀ n, a ≤ n → IsNoetherian A (valueModule (t.truncLE n ⋙ H) α) := by
    refine fun n hn => Int.leInduction (m := a)
      (motive := fun n _ => IsNoetherian A (valueModule (t.truncLE n ⋙ H) α))
      (hz _ (ha _ (t.isLE_truncLE_obj F a a))) (fun n _ ih => ?_) n hn
    have h3 : IsNoetherian A (valueModule (t.truncGELE (n + 1) (n + 1) ⋙ H) α) :=
      have := h (n + 1)
      isNoetherian_of_isNoetherianRing_of_finite A _
    refine isNoetherian_valueModule α
      (Functor.whiskerRight (t.natTransTruncLEOfLE n (n + 1) (by lia)) H)
      (Functor.whiskerRight (Functor.whiskerLeft (t.truncLE (n + 1)) (t.truncGTπ n)) H)
      (fun x => ?_) ih h3
    have h4 : (t.truncLE n).map ((t.truncLEι (n + 1)).app F) ≫
        (t.natTransTruncLEOfLE n (n + 1) (by lia)).app F =
          (t.truncLEι n).app ((t.truncLE (n + 1)).obj F) := by
      have := t.isLE_truncLE_obj ((t.truncLE (n + 1)).obj F) n (n + 1)
      refine t.to_truncLE_obj_ext ?_
      rw [Category.assoc, t.natTransTruncLEOfLE_ι_app]
      exact (t.truncLEι n).naturality _
    have h5 := t.liftTruncLE_ι ((t.natTransTruncLEOfLE n (n + 1) (by lia)).app F) n
    refine (exists_map_eq_of_distTriang H _
      (t.triangleLEGT_distinguished n ((t.truncLE (n + 1)).obj F)) x).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨H.map ((t.truncLE n).map ((t.truncLEι (n + 1)).app F)) y,
        (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom ((H.map_comp _ _).symm.trans (congrArg H.map h4)) y)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨H.map (t.liftTruncLE ((t.natTransTruncLEOfLE n (n + 1) (by lia)).app F) n) y,
        (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom ((H.map_comp _ _).symm.trans (congrArg H.map h5)) y)⟩
  have h0 := hle (max a b) (le_max_left _ _)
  have h1 : IsNoetherian A (valueModule (t.truncGT (max a b) ⋙ H) α) :=
    hz _ (hb _ (t.isGE_truncGT_obj F (max a b) b (by lia)))
  have := isNoetherian_valueModule (H₂ := H) α (Functor.whiskerRight (t.truncLEι (max a b)) H)
    (Functor.whiskerRight (t.truncGTπ (max a b)) H)
    (exists_map_eq_of_distTriang H _ (t.triangleLEGT_distinguished (max a b) F)) h0 h1
  infer_instance

end SatakeTheory.MainEquivalence
