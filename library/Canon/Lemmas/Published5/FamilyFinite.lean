/-
Finite products of finite abelian categories are finite abelian categories.
-/
import Canon.Lemmas.CategoryTheory.Abelian.Pi
import Canon.Lemmas.Published5.Single
import Canon.Lemmas.TensorCat.FiniteLength
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Families of objects of finite abelian categories

* `Published5.piLinear`: the componentwise linear structure.
* `Published5.simple_pi`, `Published5.exists_iso_single_of_simple`: the simple families are those
  that are simple in one degree and zero in the others.
* `Published5.isFiniteAbelian_pi`: a product of finitely many finite abelian categories is one.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits TensorCat

universe w t v u

attribute [local instance] PiAbelian.preadditive

/-- The componentwise linear structure on a product of linear categories. -/
@[implicit_reducible]
def piLinear (k : Type w) [Field k] {G : Type t} (M : G → Type u) [∀ g, Category.{v} (M g)]
    [∀ g, Preadditive (M g)] [∀ g, Linear k (M g)] : Linear k (∀ g, M g) where
  homModule X Y := inferInstanceAs (Module k (∀ g, X g ⟶ Y g))
  smul_comp _ _ _ a f f' := funext fun g => Linear.smul_comp _ _ _ a (f g) (f' g)
  comp_smul _ _ _ f a f' := funext fun g => Linear.comp_smul _ _ _ (f g) a (f' g)

section Linear

variable {k : Type w} [Field k] {G : Type t} {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] [∀ g, Linear k (M g)] [∀ g, HasZeroObject (M g)]

attribute [local instance] piLinear

instance additive_single (g : G) : (single M g).Additive where
  map_add {x y f f'} := single_hom_ext <| by
    rw [single_map_apply, Preadditive.add_comp, Preadditive.comp_add, ← single_map_apply,
      ← single_map_apply]
    rfl

instance linear_single (g : G) : (single M g).Linear k where
  map_smul {x y} f a := single_hom_ext <| by
    rw [single_map_apply, Linear.smul_comp, Linear.comp_smul, ← single_map_apply]
    rfl

end Linear

section Abelian

variable {G : Type t} {M : G → Type u} [∀ g, Category.{v} (M g)] [∀ g, Abelian (M g)]

attribute [local instance] PiAbelian.abelian

/-- A family with a simple object in one degree and zero objects in the others is simple. -/
theorem simple_pi {X : ∀ g, M g} (g : G) [Simple (X g)] (hX : ∀ h, g ≠ h → IsZero (X h)) :
    Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    have hf := PiAbelian.mono_apply f
    have hY (h : G) (p : g ≠ h) : IsZero (Y h) := (hX h p).of_mono (f h)
    rw [isIso_pi_iff]
    refine ⟨fun H e => ?_, fun e h => ?_⟩
    · exact (Simple.mono_isIso_iff_nonzero (f g)).1 (H g) (congrFun e g)
    · by_cases p : g = h
      · subst p
        refine (Simple.mono_isIso_iff_nonzero (f g)).2 fun e' => e (funext fun h => ?_)
        by_cases p : g = h
        · subst p
          exact e'
        · exact (hX h p).eq_of_tgt _ _
      · exact ⟨0, (hY h p).eq_of_src _ _, (hX h p).eq_of_src _ _⟩

/-- A simple family is a simple object placed in one degree. -/
theorem exists_iso_single_of_simple (X : ∀ g, M g) [Simple X] :
    ∃ (g : G) (x : M g), Simple x ∧ Nonempty (X ≅ (single M g).obj x) := by
  obtain ⟨g, hg⟩ : ∃ g, ¬ IsZero (X g) := by
    by_contra! h
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).2 (funext fun g => (h g).eq_of_src _ _))
  have hX (h : G) (p : g ≠ h) : IsZero (X h) := by
    classical
    let e : X ⟶ X := fun l => if l = h then 0 else 𝟙 (X l)
    have he : IsIso e := isIso_of_hom_simple fun w => hg ((IsZero.iff_id_eq_zero _).2
      ((if_neg p).symm.trans (congrFun w g)))
    have he' : IsIso (0 : X h ⟶ X h) := by
      have := (isIso_pi_iff e).1 he h
      rwa [show e h = 0 from if_pos rfl] at this
    exact (IsZero.iff_id_eq_zero _).2 ((cancel_epi (0 : X h ⟶ X h)).1 (by simp))
  refine ⟨g, X g, ⟨fun {y} f _ => ?_⟩, ⟨isoSingle (Iso.refl _) hX⟩⟩
  have : Simple ((single M g).obj (X g)) := Simple.of_iso (isoSingle (Iso.refl _) hX).symm
  have hF := singleFullyFaithful M g
  have := hF.full
  have := hF.faithful
  rw [← isIso_iff_of_reflects_iso f (single M g), Simple.mono_isIso_iff_nonzero, Ne, Ne,
    Functor.map_eq_zero_iff]

/-- The subobjects of a family are ordered as families of subobjects. -/
def subobjectEmbedding (X : ∀ g, M g) : Subobject X ↪o ∀ g, Subobject (X g) :=
  OrderEmbedding.ofMapLEIff
    (fun A g =>
      have := PiAbelian.mono_apply A.arrow g
      Subobject.mk (A.arrow g))
    fun A B =>
      have := PiAbelian.mono_apply A.arrow
      have := PiAbelian.mono_apply B.arrow
      ⟨fun h => Subobject.le_of_comm (fun g => Subobject.ofMkLEMk _ _ (h g)) (funext fun g =>
          Subobject.ofMkLEMk_comp (h g)),
        fun h g => Subobject.mk_le_mk_of_comm (Subobject.ofLE A B h g)
          (congrFun (Subobject.ofLE_arrow h) g)⟩

/-- A family of finitely many objects of finite length has finite length. -/
theorem hasFiniteLength_pi [Finite G] {X : ∀ g, M g} (hX : ∀ g, HasFiniteLength (X g)) :
    HasFiniteLength X := by
  have h g := (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (X g)).1 (hX g)
  have (g : G) : WellFoundedLT (Subobject (X g)) := (h g).1.1
  have (g : G) : WellFoundedGT (Subobject (X g)) := (h g).2.1
  have : WellFoundedGT (∀ g, Subobject (X g)) :=
    inferInstanceAs (WellFoundedLT (∀ g, (Subobject (X g))ᵒᵈ))
  exact (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
    ⟨⟨(subobjectEmbedding X).wellFoundedLT⟩, ⟨(subobjectEmbedding X).wellFoundedGT⟩⟩

end Abelian

/-- A product of finitely many finite abelian categories is a finite abelian category. -/
theorem isFiniteAbelian_pi (k : Type w) [Field k] {G : Type t} [Finite G] (M : G → Type u)
    [∀ g, Category.{v} (M g)] [p : ∀ g, Preadditive (M g)] [∀ g, Linear k (M g)]
    (h : ∀ g, IsFiniteAbelian k (M g)) :
    @IsFiniteAbelian k _ (∀ g, M g) _ PiAbelian.preadditive (piLinear k M) := by
  let _ := piLinear k M
  choose a ha using fun g => (h g).abelian
  obtain rfl : (fun g => (a g).toPreadditive) = p := funext ha
  have := fun g => (h g).enoughProjectives
  choose n S hS hS' using fun g => (h g).finite_simples
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ g, Fin (n g))
  exact
    { abelian := ⟨PiAbelian.abelian, rfl⟩
      finite_hom := fun X Y =>
        have := fun g => (h g).finite_hom (X g) (Y g)
        inferInstanceAs (Module.Finite k (∀ g, X g ⟶ Y g))
      hasFiniteLength := fun X => hasFiniteLength_pi fun g => (h g).hasFiniteLength (X g)
      enoughProjectives := inferInstance
      finite_simples := by
        refine ⟨N, fun j => (single M (e.symm j).1).obj (S _ (e.symm j).2), fun j => ?_,
          fun X hX => ?_⟩
        · have := hS (e.symm j).1 (e.symm j).2
          have := Simple.of_iso (singleSelf (S _ (e.symm j).2))
          exact simple_pi _ fun h p => isZero_single p _
        · obtain ⟨g, x, hx, ⟨i⟩⟩ := exists_iso_single_of_simple X
          obtain ⟨j, ⟨l⟩⟩ := hS' g x hx
          refine ⟨e ⟨g, j⟩, ⟨i ≪≫ ?_⟩⟩
          beta_reduce
          rw [Equiv.symm_apply_apply]
          exact (single M g).mapIso l }

end Published5

end
