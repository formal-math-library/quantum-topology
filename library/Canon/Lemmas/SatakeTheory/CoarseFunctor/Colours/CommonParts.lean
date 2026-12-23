import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Common parts of two objects

An arrow `a : F E ⟶ V` is couniversal if every arrow from a value of `F` to `V` factors through it
in one way; then `E` is the part of `V` for `F`.  Two objects may have the same part, compatibly
with given maps to one object after a change of base.  Such common parts pass to further changes of
base and to direct summands of the functor.

## Main definitions

* `SatakeTheory.CoarseFunctor.HaveCommonPart`: two objects with one part.

## Main results

* `SatakeTheory.CoarseFunctor.HaveCommonPart.map`: change of base.
* `SatakeTheory.CoarseFunctor.HaveCommonPart.of_retract`: direct summands of the functor.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {C D C' D' D'' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Category* D''] {F F₀ : C ⥤ D} {V G : D}

/-- Two objects `V` and `G` **have one part** for a functor: couniversal arrows from one value,
which agree after a change of base, up to given arrows `q` and `q'` to one object. -/
def HaveCommonPart (F : C ⥤ D) (V G : D) (t : D ⥤ D') (q q' : Arrow D') : Prop :=
  ∃ (E : C) (a : F.obj E ⟶ V) (a' : F.obj E ⟶ G) (Q : D') (p : t.obj V ⟶ Q) (p' : t.obj G ⟶ Q),
    (∀ Z, Function.Bijective fun g : Z ⟶ E => F.map g ≫ a) ∧
    (∀ Z, Function.Bijective fun g : Z ⟶ E => F.map g ≫ a') ∧ Arrow.mk p = q ∧ Arrow.mk p' = q' ∧
    t.map a ≫ p = t.map a' ≫ p'

/-- **Common parts change base** along squares that keep couniversal arrows. -/
theorem HaveCommonPart.map {t : D ⥤ D'} {s : C ⥤ C'} {F' : C' ⥤ D'} {θ : F ⋙ t ≅ s ⋙ F'}
    (hV : KeepsCounits θ V) (hG : KeepsCounits θ G) {t' : D' ⥤ D''} {q q' : Arrow D''}
    (h : HaveCommonPart F V G (t ⋙ t') q q') :
    HaveCommonPart F' (t.obj V) (t.obj G) t' q q' := by
  obtain ⟨E, a, a', Q, p, p', ha, ha', hp, hp', h⟩ := h
  refine ⟨s.obj E, θ.inv.app E ≫ t.map a, θ.inv.app E ≫ t.map a', Q, p, p', hV a ha, hG a' ha', hp,
    hp', ?_⟩
  rw [t'.map_comp, t'.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h

section Retract

variable (h : Retract F F₀) {E₀ : C} {a : F₀.obj E₀ ⟶ V}
  (ha : ∀ Z, Function.Bijective fun g : Z ⟶ E₀ => F₀.map g ≫ a)

include ha

/-- **Couniversal arrows for a direct summand** of a functor. -/
theorem couniversal_of_retract {e : E₀ ⟶ E₀}
    (he : F₀.map e ≫ a = h.r.app E₀ ≫ h.i.app E₀ ≫ a) {E : C} {q : E₀ ⟶ E} {j : E ⟶ E₀}
    (hjq : j ≫ q = 𝟙 E) (hqj : q ≫ j = e) (Z : C) :
    Function.Bijective fun g : Z ⟶ E => F.map g ≫ h.i.app E ≫ F₀.map j ≫ a := by
  have h₁ (g : Z ⟶ E) : F.map g ≫ h.i.app E ≫ F₀.map j ≫ a =
      h.i.app Z ≫ F₀.map (g ≫ j) ≫ a := by
    rw [h.i.naturality_assoc, F₀.map_comp, Category.assoc]
  have h₂ (g : Z ⟶ E₀) : F₀.map (g ≫ e) ≫ a = h.r.app Z ≫ h.i.app Z ≫ F₀.map g ≫ a := by
    rw [F₀.map_comp, Category.assoc, he, h.r.naturality_assoc, h.i.naturality_assoc]
  have h₃ : h.i.app Z ≫ h.r.app Z = 𝟙 _ := NatTrans.congr_app h.retract Z
  constructor
  · intro g g' hg
    have hj : j ≫ e = j := by rw [← hqj, reassoc_of% hjq]
    have h₄ (g : Z ⟶ E) : F₀.map (g ≫ j) ≫ a = h.r.app Z ≫ h.i.app Z ≫ F₀.map (g ≫ j) ≫ a := by
      rw [← h₂, Category.assoc, hj]
    have h₅ : g ≫ j = g' ≫ j := (ha Z).1 (by
      beta_reduce at hg ⊢
      rw [h₄, h₄ g', ← h₁, hg, h₁])
    have := congrArg (· ≫ q) h₅
    simpa [hjq] using this
  · intro f
    obtain ⟨g, hg⟩ := (ha Z).2 (h.r.app Z ≫ f)
    beta_reduce at hg
    refine ⟨g ≫ q, (h₁ _).trans ?_⟩
    rw [Category.assoc, hqj, h₂, hg, reassoc_of% h₃, reassoc_of% h₃]

/-- The endomorphism of the part of an object given by an idempotent of the functor. -/
theorem exists_idempotent_of_retract :
    ∃ e : E₀ ⟶ E₀, F₀.map e ≫ a = h.r.app E₀ ≫ h.i.app E₀ ≫ a ∧ e ≫ e = e := by
  obtain ⟨e, he⟩ := (ha E₀).2 (h.r.app E₀ ≫ h.i.app E₀ ≫ a)
  beta_reduce at he
  refine ⟨e, he, (ha E₀).1 ?_⟩
  have h₃ : h.i.app E₀ ≫ h.r.app E₀ = 𝟙 _ := NatTrans.congr_app h.retract E₀
  beta_reduce
  rw [F₀.map_comp, Category.assoc, he, h.r.naturality_assoc, h.i.naturality_assoc, he,
    reassoc_of% h₃]

/-- **Objects with one part for a functor** have one part for its direct summands, if the
endomorphisms of the part given by the summand agree. -/
theorem exists_couniversal_of_retract [IsIdempotentComplete C] {b : F₀.obj E₀ ⟶ G}
    (hb : ∀ Z, Function.Bijective fun g : Z ⟶ E₀ => F₀.map g ≫ b)
    (hab : ∀ e : E₀ ⟶ E₀, F₀.map e ≫ a = h.r.app E₀ ≫ h.i.app E₀ ≫ a →
      F₀.map e ≫ b = h.r.app E₀ ≫ h.i.app E₀ ≫ b) :
    ∃ (E : C) (j : E ⟶ E₀),
      (∀ Z, Function.Bijective fun g : Z ⟶ E => F.map g ≫ h.i.app E ≫ F₀.map j ≫ a) ∧
        ∀ Z, Function.Bijective fun g : Z ⟶ E => F.map g ≫ h.i.app E ≫ F₀.map j ≫ b := by
  obtain ⟨e, he, he'⟩ := exists_idempotent_of_retract h ha
  obtain ⟨E, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split E₀ e he'
  exact ⟨E, j, couniversal_of_retract h ha he hjq hqj,
    couniversal_of_retract h hb (hab e he) hjq hqj⟩

end Retract

/-- **Direct summands of a functor** have common parts, if endomorphisms of the part are determined
after the change of base. -/
theorem HaveCommonPart.of_retract [IsIdempotentComplete C] (h : Retract F F₀) {t : D ⥤ D'}
    {s : C ⥤ C'} {F' : C' ⥤ D'} {θ : F₀ ⋙ t ≅ s ⋙ F'} (hθ : KeepsCounits θ V)
    (hs : ∀ {E₀ : C} (a : F₀.obj E₀ ⟶ V),
      (∀ Z, Function.Bijective fun g : Z ⟶ E₀ => F₀.map g ≫ a) →
        ∀ e e' : E₀ ⟶ E₀, s.map e = s.map e' → e = e') {t' : D' ⥤ D''} {q q' : Arrow D''}
    (hq : ∀ {Q : D''} (p : t'.obj (t.obj V) ⟶ Q), Arrow.mk p = q →
      ∀ Z : D', Function.Injective fun g : Z ⟶ t.obj V => t'.map g ≫ p)
    (hV : HaveCommonPart F₀ V G (t ⋙ t') q q') : HaveCommonPart F V G (t ⋙ t') q q' := by
  obtain ⟨E₀, a, a', Q, p, p', ha, ha', hp, hp', hab⟩ := hV
  have hab' {Y : D} (g : Y ⟶ F₀.obj E₀) :
      t'.map (t.map (g ≫ a)) ≫ p = t'.map (t.map (g ≫ a')) ≫ p' := by
    have := congrArg (t'.map (t.map g) ≫ ·) hab
    simpa using this
  obtain ⟨E, j, h₁, h₂⟩ := exists_couniversal_of_retract h ha ha' fun e he => by
    obtain ⟨e', he'⟩ := (ha' E₀).2 (h.r.app E₀ ≫ h.i.app E₀ ≫ a')
    beta_reduce at he'
    rw [← he', hs a ha e e' ((hθ a ha _).1 ?_)]
    have hn (e : E₀ ⟶ E₀) : F'.map (s.map e) ≫ θ.inv.app E₀ ≫ t.map a =
        θ.inv.app E₀ ≫ t.map (F₀.map e ≫ a) := by
      have hn := θ.inv.naturality e
      simp only [Functor.comp_map] at hn
      rw [reassoc_of% hn, t.map_comp]
    beta_reduce
    rw [hn e, hn e']
    congr 1
    refine hq p hp _ ?_
    beta_reduce
    rw [hab' (F₀.map e'), he', he, ← Category.assoc, hab' (h.r.app E₀ ≫ h.i.app E₀), Category.assoc]
  exact ⟨E, h.i.app E ≫ F₀.map j ≫ a, h.i.app E ≫ F₀.map j ≫ a', Q, p, p', h₁, h₂, hp, hp', by
    have := hab' (h.i.app E ≫ F₀.map j)
    simpa using this⟩

end SatakeTheory.CoarseFunctor
