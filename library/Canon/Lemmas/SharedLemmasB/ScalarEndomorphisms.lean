import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.ModifiedTrace
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Simple objects and objects with scalar endomorphisms

In the theory of modified traces an object of a linear category is called simple when its
endomorphisms are the scalars, `ModifiedTrace.IsSimple`; over a field this is
`CategoryTheory.IsScalarSimple`, the notion of the theory of spherical categories.  The absolutely
simple objects over a field, `CategoryTheory.IsAbsolutelySimple`, are the simple ones, without
proper subobjects, with this property.  They are exactly the objects with scalar endomorphisms all
of whose non-zero subobjects are direct summands.  In a semisimple category the two notions agree;
in general the first one is weaker, as for the representation `k ⟶ k` of the quiver with one arrow.

## Main results

* `SharedLemmasB.isSimple_iff_isScalarSimple`: the two names of the objects with scalar endomorphisms.
* `SharedLemmasB.isSimple_iff_finrank`: they are the objects whose endomorphisms form a line.
* `SharedLemmasB.isAbsolutelySimple_iff`: absolutely simple objects among those with scalar
  endomorphisms.
* `SharedLemmasB.exists_isSimple_not_simple`: an object with scalar endomorphisms which has a proper
  subobject.
-/

universe u

open CategoryTheory

namespace SharedLemmasB

/-- Over a field the simple objects of the theory of modified traces are those of the theory of
spherical categories: in both the endomorphisms are the scalars. -/
theorem isSimple_iff_isScalarSimple (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (X : C) : ModifiedTrace.IsSimple k X ↔ IsScalarSimple k X :=
  Iff.rfl

/-- The endomorphisms of an object are the scalars exactly when they form a space of dimension
one. -/
theorem isSimple_iff_finrank (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (X : C) : ModifiedTrace.IsSimple k X ↔ Module.finrank k (X ⟶ X) = 1 := by
  constructor
  · intro h
    have e := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X)) h).finrank_eq
    exact e.symm.trans (Module.finrank_self k)
  · intro h
    have : Nontrivial (X ⟶ X) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    have h0 : 𝟙 X ≠ 0 := fun h0 => by
      obtain ⟨f, hf⟩ := exists_ne (0 : X ⟶ X)
      exact hf (by rw [← Category.id_comp f, h0, Limits.zero_comp])
    exact ⟨smul_left_injective k h0, fun f => (finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).1 h f⟩

/-- An object is absolutely simple over a field exactly when its endomorphisms are the scalars and
every non-zero monomorphism to it splits. -/
theorem isAbsolutelySimple_iff (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (X : C) :
    IsAbsolutelySimple k X ↔ ModifiedTrace.IsSimple k X ∧
      ∀ (Y : C) (f : Y ⟶ X) [Mono f], f ≠ 0 → IsSplitMono f := by
  constructor
  · intro h
    have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩
    refine ⟨⟨(algebraMap k (End X)).injective, h.surjective_algebraMap⟩, fun Y f _ hf => ?_⟩
    have := isIso_of_mono_of_nonzero hf
    infer_instance
  · rintro ⟨h, hs⟩
    refine { mono_isIso_iff_nonzero := fun {Y} f _ => ⟨?_, fun hf => ?_⟩
             surjective_algebraMap := h.2 }
    · rintro _ rfl
      have h0 : 𝟙 X = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
      exact one_ne_zero (h.1 (show (1 : k) • 𝟙 X = (0 : k) • 𝟙 X by rw [h0, smul_zero, smul_zero]))
    · have := hs Y f hf
      obtain ⟨a, ha : a • 𝟙 X = retraction f ≫ f⟩ := h.2 (retraction f ≫ f)
      have e : a • f = f := by
        have := congrArg (f ≫ ·) ha
        simpa using this
      have h1 : a = 1 := by
        by_contra hne
        refine hf ((smul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 ?_)
        rw [sub_smul, e, one_smul, sub_self]
      exact ⟨retraction f, IsSplitMono.id f, by rw [← ha, h1, one_smul]⟩

/-- The endomorphisms of the representation `k ⟶ k` of the quiver with one arrow, given by the
identity, are the scalars, but it has the subrepresentation `0 ⟶ k`. -/
theorem exists_isSimple_not_simple (k : Type u) [Field k] :
    ∃ X : ComposableArrows (ModuleCat.{u} k) 1, ModifiedTrace.IsSimple k X ∧ ¬ Simple X := by
  let K : ModuleCat.{u} k := ModuleCat.of k k
  let X : ComposableArrows (ModuleCat.{u} k) 1 := .mk₁ (𝟙 K)
  refine ⟨X, ⟨fun a b h => ?_, fun f => ?_⟩, fun h => ?_⟩
  · have e : a • (1 : k) = b • (1 : k) := congrArg (fun g : X ⟶ X => (g.app 0).hom (1 : k)) h
    simpa using e
  · let φ : K ⟶ K := f.app 0
    let c : k := φ.hom (1 : k)
    have h0 : c • 𝟙 K = φ := ModuleCat.hom_ext (LinearMap.ext_ring (mul_one c))
    have h1 : f.app 1 = φ := by
      have := f.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))
    exact ⟨c, ComposableArrows.hom_ext₁ h0 (h0.trans h1.symm)⟩
  · let Z : ModuleCat.{u} k := ModuleCat.of k PUnit
    let i : ComposableArrows.mk₁ (0 : Z ⟶ K) ⟶ X :=
      ComposableArrows.homMk₁ (0 : Z ⟶ K) (𝟙 K) (show (0 : Z ⟶ K) ≫ 𝟙 K = 0 ≫ 𝟙 K from rfl)
    have hm : ∀ j, Mono (i.app j) := by
      intro j
      fin_cases j
      · exact (ModuleCat.mono_iff_injective (0 : Z ⟶ K)).2 fun _ _ _ => rfl
      · exact inferInstanceAs (Mono (𝟙 K))
    have : Mono i := NatTrans.mono_of_mono_app i
    have hi : i ≠ 0 := fun h0 =>
      one_ne_zero (congrArg (fun g : _ ⟶ X => (g.app 1).hom (1 : k)) h0 : (1 : k) = 0)
    have := isIso_of_mono_of_nonzero hi
    have : IsIso (0 : Z ⟶ K) := inferInstanceAs (IsIso (i.app 0))
    exact one_ne_zero (congrArg (fun g : K ⟶ K => g.hom (1 : k))
      (IsIso.inv_hom_id (0 : Z ⟶ K)).symm : (1 : k) = 0)

end SharedLemmasB
