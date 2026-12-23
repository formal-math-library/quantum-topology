import Canon.Lemmas.TambaraYamagami.Model
import Canon.TensorCat.Simples
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The simple objects of a Tambara–Yamagami category

* `Published3.TambaraYamagami.simpleObj d s`: the simple objects `a` and `m` of `TY(A, χ, τ)`.
* `Published3.TambaraYamagami.degree_mul`: a function on the isomorphism classes of simple objects
  that is trivial on all classes but that of `m`, where it has order at most two, is multiplicative
  on the fusion rules.
-/

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY fusion realization simple_X exists_iso_X_of_simple)

universe u v w

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The simple objects of `TY(A, χ, τ)`, with one summand each: the object `a` for the label
`some a` and the object `m` for the label `none`. -/
def simpleObj (d : Datum k A) (s : Option A) : (TY d).1 :=
  FusionMat.unitObj (k := k) s

instance simple_simpleObj (d : Datum k A) (s : Option A) : Simple (simpleObj d s) :=
  simple_X d s

/-- Every simple object is isomorphic to one of the objects `a` or to `m`. -/
theorem exists_mk_eq (d : Datum k A) (X : (TY d).1) [Simple X] :
    ∃ s, SimpleClass.mk X = SimpleClass.mk (simpleObj d s) := by
  obtain ⟨s, ⟨e⟩⟩ := exists_iso_X_of_simple d X
  exact ⟨s, (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩⟩

/-- The objects `a` and `m` are pairwise non-isomorphic. -/
theorem mk_simpleObj_injective (d : Datum k A) {s t : Option A}
    (h : SimpleClass.mk (simpleObj d s) = SimpleClass.mk (simpleObj d t)) : s = t :=
  (realization d).eq_of_iso s t
    ((SimpleClass.mk_eq_mk_iff (simpleObj d s) (simpleObj d t)).1 h)

/-- A non-zero morphism from the simple object `u` to `s ⊗ t` exists only when `u` occurs in
`s ⊗ t`. -/
theorem fusion_of_hom_ne_zero (d : Datum k A) {s t u : Option A}
    (f : simpleObj d u ⟶ simpleObj d s ⊗ simpleObj d t) (hf : f ≠ 0) : fusion s t u := by
  by_contra h
  apply hf
  have h1 := (realization d).eq_coeff_smul_v (s := s) (t := t) (v := u) f
  rw [(realization d).v_eq_zero s t u h, smul_zero] at h1
  exact h1

/-- A function on the isomorphism classes of simple objects that is trivial on all classes but that
of `m`, where it has order at most two, is multiplicative on the fusion rules. -/
theorem degree_mul (d : Datum k A) {G : Type w} [Group G] (deg : SimpleClass (TY d).1 → G)
    (h1 : ∀ x, x ≠ SimpleClass.mk (simpleObj d none) → deg x = 1)
    (h2 : deg (SimpleClass.mk (simpleObj d none)) * deg (SimpleClass.mk (simpleObj d none)) = 1)
    {X Y Z : (TY d).1} [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    deg (SimpleClass.mk Z) = deg (SimpleClass.mk X) * deg (SimpleClass.mk Y) := by
  obtain ⟨s, hs⟩ := exists_mk_eq d X
  obtain ⟨t, ht⟩ := exists_mk_eq d Y
  obtain ⟨u, hu⟩ := exists_mk_eq d Z
  obtain ⟨eX⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hs
  obtain ⟨eY⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 ht
  obtain ⟨eZ⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hu
  have h := fusion_of_hom_ne_zero d (eZ.inv ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) fun h0 => hf <| by
    have h1 : f = eZ.hom ≫ (eZ.inv ≫ f ≫ (eX.hom ⊗ₘ eY.hom)) ≫ (eX.inv ⊗ₘ eY.inv) := by
      simp
    rw [h1, h0, Limits.zero_comp, Limits.comp_zero]
  have ha : ∀ a, deg (SimpleClass.mk (simpleObj d (some a))) = 1 := fun a =>
    h1 _ fun h => Option.some_ne_none a (mk_simpleObj_injective d h)
  rw [hs, ht, hu]
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;>
    simp_all [fusion]

end Published3.TambaraYamagami
