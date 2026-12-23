/-
Embedded circles and the classes of the fundamental group that they carry.
-/
import Canon.Lemmas.Manifold3.SlopeCurve.Basic
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Surface.Circle

/-!
# Embedded circles carrying a class of the fundamental group

A simple closed curve `c` of a space `T` carries the elements `α` of the fundamental group for
which some embedding `γ` of the circle with image `c` has `FundamentalGroup.RepresentsLoop α γ`.
This file proves the facts on this relation that the tests of `Manifold3.IsCurveOfSlope` use, with
the relation written out.

* `FundamentalGroup.exists_embedding_representsLoop_inv`: the relation is invariant under
  inversion of the class.
* `Torus.representsLoop_iff_torusEquiv`, `Torus.loopClass_eq_or_eq_neg_of_range_eq`,
  `Torus.exists_embedding_range_slopeMap_iff`: on the torus, the classes carried by the curve
  `z ↦ (z ^ p, z ^ q)`, `p` and `q` coprime, are `(p, q)` and `(-p, -q)`.
-/

open Topology

namespace FundamentalGroup

variable {T : Type*} [TopologicalSpace T]

/-- The inversion of the circle, as a continuous map. -/
noncomputable def circleInv : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩

/-- If an embedded circle with image `c` represents `α`, then the same circle run backwards
represents `α⁻¹`. -/
theorem exists_embedding_representsLoop_inv {b : T} {α : FundamentalGroup T b} {c : Set T}
    (h : ∃ γ : C(Circle, T), IsEmbedding γ ∧ Set.range γ = c ∧ RepresentsLoop α γ) :
    ∃ γ : C(Circle, T), IsEmbedding γ ∧ Set.range γ = c ∧ RepresentsLoop α⁻¹ γ := by
  obtain ⟨γ, hγ, hr, hα⟩ := h
  refine ⟨γ.comp circleInv, hγ.comp (Homeomorph.inv Circle).isEmbedding, ?_, hα.inv fun _ => rfl⟩
  rw [← hr]
  exact (Homeomorph.inv Circle).surjective.range_comp γ

end FundamentalGroup

namespace Torus

open FundamentalGroup

/-- On the torus, an element of the fundamental group represents a free loop `γ` exactly when its
pair of winding numbers is the class of `γ`. -/
theorem representsLoop_iff_torusEquiv (γ : C(Circle, Circle × Circle)) {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    RepresentsLoop α γ ↔ torusEquiv z w α =
      (Multiplicative.ofAdd (loopClass γ 0), Multiplicative.ofAdd (loopClass γ 1)) := by
  rw [representsLoop_iff, Prod.ext_iff]
  rfl

/-- Two embeddings of the circle into the torus with the same image have equal or opposite
classes. -/
theorem loopClass_eq_or_eq_neg_of_range_eq {γ γ' : C(Circle, Circle × Circle)}
    (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ') (h : Set.range γ = Set.range γ') :
    loopClass γ' = loopClass γ ∨ loopClass γ' = -loopClass γ := by
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hγ hγ' h
  have e : γ' = γ.comp (s : C(Circle, Circle)) := by
    ext z : 1
    exact hs z
  rw [e]
  exact loopClass_comp_homeomorph γ s

/-- On the torus, the elements of the fundamental group represented by an embedded circle whose
image is the curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, are the two elements with
winding numbers `(p, q)` and `(-p, -q)`. -/
theorem exists_embedding_range_slopeMap_iff {p q : ℤ} (hpq : IsCoprime p q) {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    (∃ γ : C(Circle, Circle × Circle), IsEmbedding γ ∧
        Set.range γ = Set.range (fun u : Circle => (u ^ p, u ^ q)) ∧ RepresentsLoop α γ) ↔
      torusEquiv z w α = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) ∨
        torusEquiv z w α = (Multiplicative.ofAdd (-p), Multiplicative.ofAdd (-q)) := by
  set σ : C(Circle, Circle × Circle) := ⟨fun u : Circle => (u ^ p, u ^ q), continuous_slopeMap p q⟩
    with hσ
  have hσe : IsEmbedding σ := isEmbedding_slopeMap hpq
  have hσc : loopClass σ = ![p, q] := loopClass_slopeMap p q
  constructor
  · rintro ⟨γ, hγ, hr, hα⟩
    rw [representsLoop_iff_torusEquiv] at hα
    rw [hα]
    rcases loopClass_eq_or_eq_neg_of_range_eq hσe hγ hr.symm with h | h
    · left
      rw [h, hσc]
      rfl
    · right
      rw [h, hσc]
      rfl
  · rintro (h | h)
    · refine ⟨σ, hσe, rfl, ?_⟩
      rw [representsLoop_iff_torusEquiv, h, hσc]
      rfl
    · refine ⟨σ.comp circleInv, hσe.comp (Homeomorph.inv Circle).isEmbedding,
        (Homeomorph.inv Circle).surjective.range_comp σ, ?_⟩
      have h' : RepresentsLoop α⁻¹ σ := by
        rw [representsLoop_iff_torusEquiv, map_inv, h, hσc]
        refine Prod.ext ?_ ?_
        · show (Multiplicative.ofAdd (-p))⁻¹ = Multiplicative.ofAdd p
          rw [← ofAdd_neg, neg_neg]
        · show (Multiplicative.ofAdd (-q))⁻¹ = Multiplicative.ofAdd q
          rw [← ofAdd_neg, neg_neg]
      have := h'.inv (γ' := σ.comp circleInv) fun _ => rfl
      rwa [inv_inv] at this

end Torus
