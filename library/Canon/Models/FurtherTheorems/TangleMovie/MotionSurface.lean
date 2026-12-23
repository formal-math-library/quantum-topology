/-
The surface swept out by a motion of a tangle.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Models.FurtherTheorems.TangleMovie.Surface
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Surfaces of motions

The surface swept out by a motion of a tangle is a disjoint union of a square for every arc and an
annulus for every circle.  So its Euler characteristic is the number of arcs, and the parity and
the degree of the cobordism vanish.

## Main results

* `FurtherTheorems.TangleMovie.nonempty_homeomorph_of_range_eq`: surfaces from parametrizations.
* `FurtherTheorems.TangleMovie.TangleCobordism.nonempty_homeomorph_ofMotion`: the surface of a motion.
* `FurtherTheorems.TangleMovie.TangleCobordism.degreeShift_ofMotion`: its degree.
-/

open Set AlgebraicTopology
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- A set that a continuous map parametrizes bijectively by a compact space is homeomorphic to this
space. -/
theorem nonempty_homeomorph_of_range_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    {A : Set Y} (hA : range f = A) : Nonempty (X ≃ₜ A) :=
  ⟨(hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hA)⟩

variable {k l : ℕ}

/-- Finitely many squares and annuli. -/
abbrev Sheets (k l : ℕ) : Type :=
  (Fin k × Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ⊕ (Fin l × AddCircle (1 : ℝ) × Icc (0 : ℝ) 1)

/-- The Euler characteristic of finitely many squares and annuli is the number of squares. -/
theorem eulerCharacteristic_sheets (k l : ℕ) :
    (∃ N, IsHomologyFinite (Sheets k l) N) ∧ eulerCharacteristic (Sheets k l) = k := by
  have hI : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 := (isHomologyFinite_of_contractibleSpace (X := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)).fin_prod k
  have h2 := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Icc (0 : ℝ) 1))
  let e : AddCircle (1 : ℝ) × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl _)
  have h3 := (h2.1.of_homeomorph e.symm).fin_prod l
  obtain ⟨h4, h5⟩ := (h1.1.mono (Nat.le_max_left _ _)).sum (h3.1.mono (Nat.le_max_right _ _))
  refine ⟨⟨_, h4⟩, ?_⟩
  rw [h5, h1.2, h3.2, eulerCharacteristic_eq_of_homeomorph e, h2.2,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
  simp

namespace TangleCobordism

variable {T₀ T₁ : TangleB k l} {Φ : ℝ → TangleB k l} {δ : ℝ} (h : IsMotion T₀ T₁ Φ δ)

/-- The surface swept out by a motion consists of the tangles of all times of `[0, 1]`. -/
theorem mem_surface_ofMotion {p : (ℝ × ℝ × ℝ) × ℝ} :
    p ∈ (ofMotion h).surface ↔ p.1 ∈ (Φ p.2).carrier ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rw [(h.straight p.2).mem_carrier_iff, h.width_eq, h.height_eq, and_assoc]
  exact Iff.rfl

/-- The surface swept out by a motion consists of squares and annuli. -/
theorem nonempty_homeomorph_ofMotion : Nonempty (Sheets k l ≃ₜ (ofMotion h).surface) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let f : Sheets k l → (ℝ × ℝ × ℝ) × ℝ := Sum.elim
    (fun q => ((Φ q.2.2).arc q.1 q.2.1, q.2.2))
    (fun q => (((Φ q.2.2).circle_periodic q.1).lift q.2.1, q.2.2))
  have hsm := h.isSmoothFamily
  have hrep : ∀ x : AddCircle (1 : ℝ), ∃ u : ℝ, (u : AddCircle (1 : ℝ)) = x :=
    QuotientAddGroup.mk_surjective
  refine nonempty_homeomorph_of_range_eq (f := f) (Continuous.sumElim ?_ ?_) ?_ ?_
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact ((contDiff_family hsm (Sum.inl i)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · refine continuous_prod_of_discrete_left.2 fun j => ?_
    rw [← (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact ((contDiff_family hsm (Sum.inr j)).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · have key : ∀ {i i' : Fin k ⊕ Fin l} {s s' : ℝ} {t t' : Icc (0 : ℝ) 1},
        ((Φ t).curve i s, (t : ℝ)) = ((Φ t').curve i' s', (t' : ℝ)) →
        t = t' ∧ i = i' ∧ TangleB.SameParam i s s' := by
      intro i i' s s' t t' h'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      obtain rfl : t = t' := Subtype.ext h2
      exact ⟨rfl, (h.straight t).curve_injective h1⟩
    rintro (⟨i, s, t⟩ | ⟨j, x, t⟩) (⟨i', s', t'⟩ | ⟨j', x', t'⟩) e
    · obtain ⟨ht, hi, hs⟩ := key (i := Sum.inl i) (i' := Sum.inl i') e
      exact congrArg Sum.inl (Prod.ext (Sum.inl_injective hi) (Prod.ext (Subtype.ext hs) ht))
    · obtain ⟨u, rfl⟩ := hrep x'
      exact absurd (key (i := Sum.inl i) (i' := Sum.inr j') e).2.1 Sum.inl_ne_inr
    · obtain ⟨u, rfl⟩ := hrep x
      exact absurd (key (i := Sum.inr j) (i' := Sum.inl i') e).2.1 Sum.inr_ne_inl
    · obtain ⟨u, rfl⟩ := hrep x
      obtain ⟨u', rfl⟩ := hrep x'
      obtain ⟨ht, hj, z, hz⟩ := key (i := Sum.inr j) (i' := Sum.inr j') e
      refine congrArg Sum.inr (Prod.ext (Sum.inr_injective hj) (Prod.ext ?_ ht))
      rw [sub_eq_iff_eq_add.1 hz]
      simp
  · ext p
    rw [mem_surface_ofMotion, Sum.elim_range]
    constructor
    · rintro (⟨⟨i, s, t⟩, rfl⟩ | ⟨⟨j, x, t⟩, rfl⟩)
      · exact ⟨Or.inl (mem_iUnion.2 ⟨i, s, s.2, rfl⟩), t.2⟩
      · obtain ⟨u, rfl⟩ := hrep x
        exact ⟨Or.inr (mem_iUnion.2 ⟨j, u, rfl⟩), t.2⟩
    · rintro ⟨hp | hp, ht⟩
      · obtain ⟨i, s, hs, hi⟩ := mem_iUnion.1 hp
        exact Or.inl ⟨(i, ⟨s, hs⟩, ⟨p.2, ht⟩), Prod.ext hi rfl⟩
      · obtain ⟨j, s, hj⟩ := mem_iUnion.1 hp
        exact Or.inr ⟨(j, (s : AddCircle (1 : ℝ)), ⟨p.2, ht⟩), Prod.ext hj rfl⟩

/-- The Euler characteristic of the surface swept out by a motion is the number of arcs. -/
theorem eulerCharacteristic_ofMotion : eulerCharacteristic (ofMotion h).surface = k := by
  obtain ⟨e⟩ := nonempty_homeomorph_ofMotion h
  rw [← eulerCharacteristic_eq_of_homeomorph e, (eulerCharacteristic_sheets k l).2]

/-- The degree of a cobordism swept out by a motion vanishes. -/
theorem degreeShift_ofMotion (n : ℕ) : (ofMotion h).degreeShift n = 0 := by
  rw [degreeShift, eulerCharacteristic_ofMotion, sub_self, mul_zero]

/-- The parity of a cobordism swept out by a motion vanishes. -/
theorem parityShift_ofMotion : (ofMotion h).parityShift = 0 := by
  have hδ := h.pos
  rw [parityShift_eq _ fun i => ?_, CharTwo.add_self_eq_zero]
  rw [← h.after 1 (by linarith)]
  exact ⟨h.ends 1 i 0 (Or.inl hδ), h.ends 1 i 1 (Or.inr (by linarith))⟩

end TangleCobordism

end FurtherTheorems.TangleMovie
