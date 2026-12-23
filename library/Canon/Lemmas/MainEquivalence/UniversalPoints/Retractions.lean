import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Elements

/-!
# Opfibrations in sets from a left adjoint

Let `q` be a functor whose source has, up to isomorphism, one lift of every map with a given source.
If `q` has a left adjoint, then its source is the category of elements of a functor to sets: an
element over `v` is a retraction of the unit at `v`.

## Main definitions and results

* `CategoryTheory.Adjunction.retractions`: the functor to sets.
* `CategoryTheory.Adjunction.isEquivalence_toRetractions`: its elements.
* `CategoryTheory.Adjunction.existsUnique_retractions_map_eq`: a universal element over each object.
-/

universe w v u₁ u₂

open CategoryTheory

noncomputable section

namespace CategoryTheory.Adjunction

variable {E : Type u₁} [Category.{w} E] {V : Type u₂} [Category.{v} V] {q : E ⥤ V} {L : V ⥤ E}
  (adj : L ⊣ q)
  (hq : ∀ {a a' c : E} (h : a ⟶ a') (g : a ⟶ c) (m : q.obj a' ⟶ q.obj c),
    q.map h ≫ m = q.map g → ∃! χ : a' ⟶ c, h ≫ χ = g ∧ q.map χ = m)
  (hq' : ∀ (a : E) {x : V} (α : q.obj a ⟶ x),
    ∃ (a' : E) (h : a ⟶ a') (θ : q.obj a' ≅ x), q.map h ≫ θ.hom = α)

include hq hq' in
/-- Retractions of the unit have unique images. -/
theorem existsUnique_retraction {v w : V} (f : v ⟶ w) (t : q.obj (L.obj v) ⟶ v)
    (ht : adj.unit.app v ≫ t = 𝟙 v) : ∃! t' : q.obj (L.obj w) ⟶ w,
      adj.unit.app w ≫ t' = 𝟙 w ∧ q.map (L.map f) ≫ t' = t ≫ f := by
  obtain ⟨a, h, θ, hθ⟩ := hq' (L.obj v) (t ≫ f)
  have hu (x : V) (b : E) (m m' : L.obj x ⟶ b)
      (e : adj.unit.app x ≫ q.map m = adj.unit.app x ≫ q.map m') : m = m' :=
    (adj.homEquiv x b).injective (by simpa [adj.homEquiv_unit] using e)
  have hθ' : adj.unit.app v ≫ q.map h = f ≫ θ.inv := by
    rw [← cancel_mono θ.hom, Category.assoc, hθ, reassoc_of% ht]
    simp
  let g := (adj.homEquiv w a).symm θ.inv
  have hg : adj.unit.app w ≫ q.map g = θ.inv :=
    (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply ..)
  have hn : adj.unit.app v ≫ q.map (L.map f) = f ≫ adj.unit.app w := (adj.unit.naturality f).symm
  have hh : L.map f ≫ g = h := hu _ _ _ _ (by rw [q.map_comp, reassoc_of% hn, hg, hθ'])
  refine ⟨q.map g ≫ θ.hom, ⟨by rw [reassoc_of% hg, Iso.inv_hom_id], ?_⟩, ?_⟩
  · rw [← Category.assoc, ← q.map_comp, hh, hθ]
  · rintro t' ⟨ht', h'⟩
    obtain ⟨a', k, θ', hk⟩ := hq' (L.obj w) t'
    obtain ⟨χ, ⟨-, hχ⟩, -⟩ := hq h (L.map f ≫ k) (θ.hom ≫ θ'.inv) (by
      rw [reassoc_of% hθ, ← reassoc_of% h', ← hk]
      simp)
    have hk' : g ≫ χ = k := hu _ _ _ _ (by
      rw [q.map_comp, reassoc_of% hg, hχ, Iso.inv_hom_id_assoc, ← cancel_mono θ'.hom,
        Category.assoc, hk, ht', Iso.inv_hom_id])
    rw [← hk, ← hk', q.map_comp, hχ]
    simp

/-- **The functor of retractions** of the unit. -/
def retractions : V ⥤ Type v where
  obj v := {t : q.obj (L.obj v) ⟶ v // adj.unit.app v ≫ t = 𝟙 v}
  map f := ↾fun t => ⟨(adj.existsUnique_retraction hq hq' f t.1 t.2).choose,
    (adj.existsUnique_retraction hq hq' f t.1 t.2).choose_spec.1.1⟩
  map_id v := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext
    ((adj.existsUnique_retraction hq hq' (𝟙 v) t.1 t.2).choose_spec.2 t.1
      ⟨t.2, by simp⟩).symm
  map_comp f g := ConcreteCategory.hom_ext _ _ fun t => by
    let s := adj.existsUnique_retraction hq hq' f t.1 t.2
    let r := adj.existsUnique_retraction hq hq' g s.choose s.choose_spec.1.1
    exact Subtype.ext ((adj.existsUnique_retraction hq hq' (f ≫ g) t.1 t.2).choose_spec.2
      r.choose ⟨r.choose_spec.1.1, by
        rw [L.map_comp, q.map_comp, Category.assoc, r.choose_spec.1.2,
          reassoc_of% s.choose_spec.1.2]⟩).symm

theorem retractions_map_eq_iff {v w : V} (f : v ⟶ w) (t : (adj.retractions hq hq').obj v)
    (t' : (adj.retractions hq hq').obj w) :
    (adj.retractions hq hq').map f t = t' ↔ q.map (L.map f) ≫ t'.1 = t.1 ≫ f := by
  let s := adj.existsUnique_retraction hq hq' f t.1 t.2
  refine ⟨?_, fun h => Subtype.ext (s.choose_spec.2 _ ⟨t'.2, h⟩).symm⟩
  rintro rfl
  exact s.choose_spec.1.2

/-- Objects of the source as elements. -/
def toRetractions : E ⥤ (adj.retractions hq hq').Elements where
  obj a := ⟨q.obj a, ⟨q.map (adj.counit.app a), adj.right_triangle_components a⟩⟩
  map h := CategoryOfElements.homMk _ _ (q.map h)
    ((adj.retractions_map_eq_iff hq hq' _ _ _).2 ((q.map_comp _ _).symm.trans
      ((congrArg q.map (adj.counit_naturality h)).trans (q.map_comp _ _))))
  map_id a := CategoryOfElements.ext _ _ _ (q.map_id a)
  map_comp h h' := CategoryOfElements.ext _ _ _ (q.map_comp h h')

/-- **The source is the category of elements.** -/
theorem isEquivalence_toRetractions : (adj.toRetractions hq hq').IsEquivalence where
  faithful := ⟨fun {a a'} h h' e =>
    (hq (adj.counit.app a) (adj.counit.app a ≫ h) (q.map h) (q.map_comp _ _).symm).unique ⟨rfl, rfl⟩
      ⟨(adj.counit_naturality h').symm.trans
        ((congrArg (L.map · ≫ adj.counit.app a') (congrArg Subtype.val e).symm).trans
          (adj.counit_naturality h)), (congrArg Subtype.val e).symm⟩⟩
  full := ⟨fun {a a'} m => by
    obtain ⟨χ, ⟨-, hχ⟩, -⟩ := hq (adj.counit.app a) (L.map m.1 ≫ adj.counit.app a') m.1
      (((adj.retractions_map_eq_iff hq hq' _ _ _).1 m.2).symm.trans (q.map_comp _ _).symm)
    exact ⟨χ, CategoryOfElements.ext _ _ _ hχ⟩⟩
  essSurj := ⟨fun ⟨v, t⟩ => by
    obtain ⟨a, h, θ, hθ⟩ := hq' (L.obj v) t.1
    have ht : adj.unit.app v ≫ t.1 = 𝟙 v := t.2
    have hn : adj.unit.app v ≫ q.map h = θ.inv := by
      rw [← cancel_mono θ.hom, Category.assoc, hθ, ht, Iso.inv_hom_id]
      rfl
    have e : L.map θ.hom ≫ h = adj.counit.app a := (adj.homEquiv _ _).injective (by
      rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.right_triangle_components, q.map_comp]
      exact (adj.unit.naturality_assoc θ.hom (q.map h)).symm.trans
        ((congrArg (θ.hom ≫ ·) hn).trans θ.hom_inv_id))
    exact ⟨a, ⟨CategoryOfElements.isoMk _ _ θ ((adj.retractions_map_eq_iff hq hq' _ _ _).2 (by
      rw [← hθ, ← Category.assoc, ← q.map_comp]
      exact congrArg (q.map · ≫ θ.hom) e))⟩⟩⟩

include hq' in
/-- A map and a retraction at its target determine a map from the free object. -/
theorem existsUnique_comp_eq {v w : V} (f : v ⟶ w) (x : q.obj (L.obj w) ⟶ w)
    (hx : adj.unit.app w ≫ x = 𝟙 w) : ∃! g : q.obj (L.obj v) ⟶ w,
      adj.unit.app v ≫ g = f ∧ q.map (L.map g) ≫ x = q.map (adj.counit.app (L.obj v)) ≫ g := by
  obtain ⟨a, h, θ, rfl⟩ := hq' (L.obj w) x
  have hn : adj.unit.app w ≫ q.map h = θ.inv := by
    rw [← cancel_mono θ.hom, Category.assoc, hx, Iso.inv_hom_id]
    rfl
  obtain ⟨m, hm⟩ : ∃ m, m = L.map f ≫ h := ⟨_, rfl⟩
  have hf : adj.unit.app v ≫ q.map m = f ≫ θ.inv := by
    rw [hm, q.map_comp]
    exact (adj.unit.naturality_assoc f (q.map h)).symm.trans (congrArg (f ≫ ·) hn)
  have e : L.map (q.map m ≫ θ.hom) ≫ h = adj.counit.app (L.obj v) ≫ m :=
    (adj.homEquiv _ _).injective (by
      rw [adj.homEquiv_unit, adj.homEquiv_unit, q.map_comp, q.map_comp,
        adj.right_triangle_components_assoc]
      exact (adj.unit.naturality_assoc _ (q.map h)).symm.trans
        ((congrArg ((q.map m ≫ θ.hom) ≫ ·) hn).trans (by simp)))
  refine ⟨q.map m ≫ θ.hom, ⟨?_, ?_⟩, fun g ⟨hg, hg'⟩ => ?_⟩
  · rw [reassoc_of% hf, θ.inv_hom_id]
    exact Category.comp_id f
  · rw [← Category.assoc, ← q.map_comp, e, q.map_comp, Category.assoc]
  · have h' := congrArg (q.map (L.map (adj.unit.app v)) ≫ ·) hg'
    simp only [← Category.assoc, ← q.map_comp, ← L.map_comp, hg] at h'
    rw [hm, h']
    exact ((congrArg (q.map · ≫ g) (adj.left_triangle_components v)).trans
      ((congrArg (· ≫ g) (q.map_id _)).trans (Category.id_comp g))).symm

/-- **Universal elements.** The free object on `v` gives the universal element over `v`. -/
theorem existsUnique_retractions_map_eq (v : V) {w : V} (f : v ⟶ w)
    (x : (adj.retractions hq hq').obj w) : ∃! g : q.obj (L.obj v) ⟶ w,
      adj.unit.app v ≫ g = f ∧ (adj.retractions hq hq').map g
        ((adj.toRetractions hq hq').obj (L.obj v)).2 = x := by
  obtain ⟨g, ⟨h₁, h₂⟩, hu⟩ := adj.existsUnique_comp_eq hq' f x.1 x.2
  exact ⟨g, ⟨h₁, (adj.retractions_map_eq_iff hq hq' _ _ _).2 h₂⟩, fun g' h =>
    hu g' ⟨h.1, (adj.retractions_map_eq_iff hq hq' _ _ _).1 h.2⟩⟩

end CategoryTheory.Adjunction

end
