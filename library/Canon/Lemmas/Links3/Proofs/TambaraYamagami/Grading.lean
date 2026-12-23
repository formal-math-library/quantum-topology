/-
The grading of the Tambara–Yamagami categories, by simple objects and by labels.
-/
import Canon.Lemmas.TambaraYamagami.ModelGrading
import Canon.Published3.TambaraYamagami.Grading

/-!
# The grading of the Tambara–Yamagami categories and the degrees of the labels

* `Published3.Links.TambaraYamagami.grading_ext`: two gradings of a fusion category are equal when
  every simple object has the same degrees for both.
* `Published3.Links.TambaraYamagami.deg_mk_simpleObj`: the degree of a simple object of
  `TY(A, χ, τ)` is the degree of its label.
* `Published3.Links.TambaraYamagami.grading_eq`: the grading by the degrees of the simple summands
  is the grading by the labels of the summands.
-/

namespace Published3.Links.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY isFusion)
open Published3.TambaraYamagami (simpleObj exists_mk_eq mk_simpleObj_injective)

universe u v w w'

attribute [local instance] isFusion

section General

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k in
/-- Two gradings of a fusion category are equal when every simple object has the same degrees for
both. -/
theorem grading_ext {γ γ' : Grading G C}
    (h : ∀ (g : G) (X : C), Simple X → (γ.component g X ↔ γ'.component g X)) : γ = γ' := by
  have := IsLocallyFinite.hasKernels k C
  have key : ∀ {δ δ' : Grading G C},
      (∀ (g : G) (X : C), Simple X → (δ.component g X ↔ δ'.component g X)) →
      ∀ (g : G) (X : C), δ.component g X → δ'.component g X := by
    intro δ δ' hδ g X hX
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    refine δ'.of_iso e.symm (δ'.biproduct_mem g b hb fun i => (hδ g _ (hS i)).1 ?_)
    exact δ.of_retract (b.ι i ≫ e.inv) (e.hom ≫ b.π i) (by simp) hX
  have hc : γ.component = γ'.component := by
    funext g
    ext X
    exact ⟨key h g X, key (fun g X hX => (h g X hX).symm) g X⟩
  cases γ
  cases γ'
  cases hc
  rfl

end General

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The degree of a simple object of `TY(A, χ, τ)` is the degree of its label. -/
theorem deg_mk_simpleObj (d : Datum k A) (s : Option A) :
    (Published3.TambaraYamagami.degree d).deg (SimpleClass.mk (simpleObj d s)) =
      _root_.TambaraYamagami.degree s := by
  rcases s with _ | a
  · exact if_pos rfl
  · exact if_neg fun h => Option.some_ne_none a (mk_simpleObj_injective d h)

/-- The grading of `TY(A, χ, τ)` by the degrees of the simple summands is the grading by the labels
of the summands. -/
theorem grading_eq (d : Datum k A) :
    Published3.TambaraYamagami.grading d = _root_.TambaraYamagami.grading d := by
  have := IsLocallyFinite.hasKernels k (TY d).1
  refine grading_ext k fun g X hX => ?_
  obtain ⟨s, hs⟩ := exists_mk_eq d X
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hs
  have h1 : (_root_.TambaraYamagami.grading d).component g X ↔
      _root_.TambaraYamagami.degree s = g :=
    ⟨fun h => (_root_.TambaraYamagami.grading_component_X_iff d s g).1
        ((_root_.TambaraYamagami.grading d).of_iso e h),
      fun h => (_root_.TambaraYamagami.grading d).of_iso e.symm
        ((_root_.TambaraYamagami.grading_component_X_iff d s g).2 h)⟩
  rw [h1, ← deg_mk_simpleObj d s, ← hs]
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso X
  constructor
  · intro h
    exact h _ ⟨e'.hom, fun h0 => id_nonzero X (by rw [← e'.inv_hom_id, h0, comp_zero])⟩
  · rintro h a ⟨f, hf⟩
    have : IsIso f := isIso_of_hom_simple hf
    rwa [← (SimpleClass.mk_eq_mk_iff a.out X).2 ⟨asIso f⟩, SimpleClass.mk_out] at h

end Published3.Links.TambaraYamagami
