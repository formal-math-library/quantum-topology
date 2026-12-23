import Canon.Lemmas.MainEquivalence.Kernels.PointValues
import Canon.Lemmas.MainEquivalence.Kernels.ValueTensors
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Existence of values at points

Let `G` be a monoidal functor on a semisimple category with duals.  If the maps from the unit to its
values are combinations of values of maps with endomorphisms of the unit, and these are the
functions on a set `B`, then the maps from `G X` to `G Y` are the families of maps from `X` to `Y`
over `B`.

## Main definitions

* `CategoryTheory.unitScale`: the action of the endomorphisms of the unit on an object.

## Main results

* `CategoryTheory.exists_pointValues`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat

namespace CategoryTheory

section Scale

variable {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]

/-- The action of an endomorphism of the unit on an object. -/
def unitScale (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (X : 𝒜) : X ⟶ X := (λ_ X).inv ≫ r ▷ X ≫ (λ_ X).hom

/-- The endomorphisms of the unit commute with all maps. -/
@[reassoc]
theorem unitScale_naturality (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) {X Y : 𝒜} (f : X ⟶ Y) :
    unitScale r X ≫ f = f ≫ unitScale r Y := by
  rw [unitScale, unitScale, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- The action of a composition. -/
theorem unitScale_comp (r s : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (X : 𝒜) :
    unitScale (r ≫ s) X = unitScale r X ≫ unitScale s X := by
  simp [unitScale]

/-- The action on a product. -/
theorem unitScale_whiskerRight (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (X Z : 𝒜) :
    unitScale r X ▷ Z = unitScale r (X ⊗ Z) := by
  simp [unitScale]

/-- The action on the unit. -/
theorem unitScale_unit (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) : unitScale r (𝟙_ 𝒜) = r := by
  rw [unitScale, unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Monoidal functors respect the action. -/
theorem map_unitScale {C : Type*} [Category* C] [MonoidalCategory C] (G : C ⥤ 𝒜) [G.Monoidal]
    (r : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    G.map (unitScale r X) = unitScale (ε G ≫ G.map r ≫ η G) (G.obj X) := by
  simp only [unitScale, Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

/-- The action is additive. -/
theorem unitScale_add [Preadditive 𝒜] [MonoidalPreadditive 𝒜] (r s : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (X : 𝒜) :
    unitScale (r + s) X = unitScale r X + unitScale s X := by
  simp only [unitScale, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add]

/-- The action of a negative. -/
theorem unitScale_neg [Preadditive 𝒜] [MonoidalPreadditive 𝒜] (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (X : 𝒜) :
    unitScale (-r) X = -unitScale r X := by
  rw [eq_neg_iff_add_eq_zero, ← unitScale_add, neg_add_cancel]
  simp [unitScale]

/-- Zero acts by zero. -/
theorem unitScale_zero [Preadditive 𝒜] [MonoidalPreadditive 𝒜] (X : 𝒜) :
    unitScale (0 : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) X = 0 := by
  simp [unitScale]

end Scale

/-- A non-zero map from a simple object in a semisimple category has a retraction. -/
theorem exists_comp_eq_id_of_isSemisimple {C : Type*} [Category* C] [Abelian C] [IsSemisimple C]
    {A Y : C} [Simple A] {g : A ⟶ Y} (hg : g ≠ 0) : ∃ p : Y ⟶ A, g ≫ p = 𝟙 A := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y
  obtain ⟨j, hj⟩ : ∃ j, g ≫ e.hom ≫ b.π j ≠ 0 := by
    by_contra! h0
    refine hg ?_
    rw [← cancel_mono e.hom, Limits.zero_comp, ← Category.comp_id (g ≫ e.hom),
      ← Limits.IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc, Category.assoc g, h0, Limits.zero_comp]
  have := hS j
  have := isIso_of_hom_simple hj
  exact ⟨e.hom ≫ b.π j ≫ inv (g ≫ e.hom ≫ b.π j), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (g ≫ e.hom ≫ b.π j)⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] {𝒜 : Type u₂}
  [Category.{v₂} 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜]
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [Simple (𝟙_ C)] [MonoidalPreadditive 𝒜] {G : C ⥤ 𝒜}
  [G.Monoidal] [G.Additive] {B : Type*}

/-- **Existence of values at points**: the maps from the unit to values are combinations of values
of maps with endomorphisms of the unit, and these are the functions on `B`. -/
theorem exists_pointValues (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X'))
    (hG : ∀ (X : C) (g : 𝟙_ 𝒜 ⟶ G.obj X), g ∈ AddSubgroup.closure
      {g | ∃ (r : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) (x : 𝟙_ C ⟶ X), r ≫ ε G ≫ G.map x = g})
    (φ : End (𝟙_ 𝒜) ≃+* (B → k))
    (hφ : ∀ (c : k) (b : B), φ (ε G ≫ G.map (c • 𝟙 (𝟙_ C)) ≫ η G) b = c) :
    Nonempty (PointValues G B) := by
  classical
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  -- constants
  have hconst (c : k) : φ.symm (fun _ => c) = ε G ≫ G.map (c • 𝟙 (𝟙_ C)) ≫ η G :=
    φ.symm_apply_eq.2 (funext fun b => (hφ c b).symm)
  have hc (c : k) (X : C) : unitScale (φ.symm fun _ => c : End (𝟙_ 𝒜)) (G.obj X) =
      G.map (c • 𝟙 X) := by
    rw [hconst, ← map_unitScale]
    congr 1
    simp [unitScale]
  -- the idempotents
  let e (b : B) : End (𝟙_ 𝒜) := φ.symm (Pi.single b 1)
  have he (b : B) (r : End (𝟙_ 𝒜)) (X : C) :
      unitScale (e b) (G.obj X) ≫ unitScale r (G.obj X) =
        unitScale (e b) (G.obj X) ≫ G.map (φ r b • 𝟙 X) := by
    rw [← hc, ← unitScale_comp, ← unitScale_comp]
    congr 1
    have h : (φ.symm fun _ => φ r b) * e b = r * e b := φ.injective (by
      simp only [e, map_mul, φ.apply_symm_apply]
      ext b'
      rcases eq_or_ne b' b with rfl | h
      · simp
      · simp [h])
    exact h.symm
  -- products with a fixed map
  have hsc (b : B) (r : End (𝟙_ 𝒜)) {X Y : C} (a : X ⟶ Y) :
      unitScale (e b) (G.obj X) ≫ unitScale r (G.obj X) ≫ G.map a =
        unitScale (e b) (G.obj X) ≫ G.map (φ r b • a) := by
    rw [reassoc_of% he, ← G.map_comp, Linear.smul_comp, Category.id_comp]
  -- uniqueness of values
  have huniq (b : B) {X Y : C} (a : X ⟶ Y) (h : unitScale (e b) (G.obj X) ≫ G.map a = 0) :
      a = 0 := by
    by_contra ha
    obtain ⟨X', ⟨_⟩⟩ := hC X
    have hg : η_ X X' ≫ a ▷ X' ≠ 0 := fun h0 => ha <| by
      have h1 := tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := X') a
      rw [h0, ← Iso.inv_comp_eq] at h1
      rw [← h1]
      simp [tensorRightHomEquiv]
    obtain ⟨p, hp⟩ := exists_comp_eq_id_of_isSemisimple hg
    have h1 : unitScale (e b) (G.obj (X ⊗ X')) ≫ G.map (a ▷ X') = 0 := by
      rw [Functor.Monoidal.map_whiskerRight, unitScale_naturality_assoc, ← unitScale_whiskerRight,
        ← comp_whiskerRight_assoc, h]
      simp
    have h2 : unitScale (e b) (G.obj (𝟙_ C)) = 0 := by
      rw [← Category.comp_id (unitScale _ _), ← G.map_id, ← hp, G.map_comp, G.map_comp,
        Category.assoc, unitScale_naturality_assoc, reassoc_of% h1]
      simp
    have h3 : e b = (0 : 𝟙_ 𝒜 ⟶ 𝟙_ 𝒜) := by
      rw [← cancel_mono (ε G), Limits.zero_comp, ← unitScale_unit (e b), unitScale_naturality, h2,
        Limits.comp_zero]
    have h4 : φ (e b) b = 0 := by
      rw [show e b = (0 : End (𝟙_ 𝒜)) from h3, map_zero, Pi.zero_apply]
    simp [e] at h4
  have heq (b : B) {X Y : C} {a a' : X ⟶ Y} (h : unitScale (e b) (G.obj X) ≫ G.map a =
      unitScale (e b) (G.obj X) ≫ G.map a') : a = a' :=
    sub_eq_zero.1 (huniq b _ (by rw [G.map_sub, Preadditive.comp_sub, h, sub_self]))
  -- coordinates
  have hrep {X Y : C} (f : G.obj X ⟶ G.obj Y) :
      ∃ r : Fin (Module.finrank k (X ⟶ Y)) → End (𝟙_ 𝒜),
        ∑ i, unitScale (r i) (G.obj X) ≫ G.map (Module.finBasis k (X ⟶ Y) i) = f := by
    obtain ⟨X', ⟨_⟩⟩ := hC X
    have h := G.mem_closure_scaled (A' := X') (hG _) f
    induction h using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨r, a, rfl⟩ := hf
      refine ⟨fun i => r ≫ φ.symm (fun _ => (Module.finBasis k (X ⟶ Y)).repr a i), ?_⟩
      have h (i) : unitScale (r ≫ φ.symm (fun _ => (Module.finBasis k (X ⟶ Y)).repr a i))
          (G.obj X) ≫ G.map (Module.finBasis k (X ⟶ Y) i) = unitScale r (G.obj X) ≫
            G.map ((Module.finBasis k (X ⟶ Y)).repr a i • Module.finBasis k (X ⟶ Y) i) := by
        rw [unitScale_comp, Category.assoc, hc, ← G.map_comp, Linear.smul_comp, Category.id_comp]
      rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← G.map_sum,
        Module.Basis.sum_repr]
      simp [unitScale]
    | zero => exact ⟨0, by simp [unitScale_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      refine ⟨r + s, (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib⟩
      exact (congrArg (· ≫ _) (unitScale_add (r i) (s i) _)).trans (Preadditive.add_comp ..)
    | neg x _ hx =>
      obtain ⟨r, rfl⟩ := hx
      refine ⟨-r, (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_neg_distrib _)⟩
      exact (congrArg (· ≫ _) (unitScale_neg (r i) _)).trans (Preadditive.neg_comp ..)
  choose r hr using @hrep
  let val {X Y : C} (f : G.obj X ⟶ G.obj Y) (b : B) : X ⟶ Y :=
    ∑ i, φ (r f i) b • Module.finBasis k (X ⟶ Y) i
  have hval {X Y : C} (f : G.obj X ⟶ G.obj Y) (b : B) :
      unitScale (e b) (G.obj X) ≫ f = unitScale (e b) (G.obj X) ≫ G.map (val f b) := by
    conv_lhs => rw [← hr f]
    rw [Preadditive.comp_sum, G.map_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => hsc b _ _
  have hval' {X Y : C} {f : G.obj X ⟶ G.obj Y} {b : B} {a : X ⟶ Y}
      (h : unitScale (e b) (G.obj X) ≫ f = unitScale (e b) (G.obj X) ≫ G.map a) : val f b = a :=
    heq b ((hval f b).symm.trans h)
  let v (X Y : C) : (G.obj X ⟶ G.obj Y) →+ (B → (X ⟶ Y)) := .mk' val fun f g => funext fun b =>
    hval' (by
      rw [Preadditive.comp_add, hval, hval g, Pi.add_apply, G.map_add, Preadditive.comp_add])
  have hv (X Y : C) : Function.Bijective (v X Y) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun h => ?_⟩
    · have h0 (i) : r f i = 0 := (map_eq_zero_iff φ φ.injective).1 <| funext fun b =>
        Fintype.linearIndependent_iff.1 (Module.finBasis k (X ⟶ Y)).linearIndependent _
          (congrFun hf b) i
      rw [← hr f]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h0]
      exact (congrArg (· ≫ _) (unitScale_zero _)).trans Limits.zero_comp
    · refine ⟨∑ i, unitScale (φ.symm fun b => (Module.finBasis k (X ⟶ Y)).repr (h b) i)
        (G.obj X) ≫ G.map (Module.finBasis k (X ⟶ Y) i), funext fun b => hval' ?_⟩
      rw [Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => hsc b _ _, ← Preadditive.comp_sum,
        ← G.map_sum]
      simp only [φ.apply_symm_apply, Module.Basis.sum_repr]
  exact ⟨{
    values := fun X Y => .ofBijective (v X Y) (hv X Y)
    values_map := fun f b => hval' rfl
    values_comp := fun f g b => hval' (by
      change _ = _ ≫ G.map (val f b ≫ val g b)
      rw [reassoc_of% hval f b, unitScale_naturality_assoc, hval g b,
        ← unitScale_naturality_assoc, G.map_comp])
    values_whiskerRight := fun f Z b => hval' (by
      change _ = _ ≫ G.map (val f b ▷ Z)
      rw [Functor.Monoidal.map_whiskerRight, unitScale_naturality_assoc, ← unitScale_whiskerRight,
        ← comp_whiskerRight_assoc, hval f b, comp_whiskerRight_assoc, unitScale_whiskerRight,
        ← unitScale_naturality_assoc]) }⟩

end CategoryTheory
