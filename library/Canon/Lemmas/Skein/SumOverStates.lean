/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.FamilySum
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.GluingFinite
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# Summing a tangle over its states

A boundary tangle without labels carries finitely many states with labels in a finite type `L`.
The sum, over the states that satisfy a condition, of the classes of the labelled tangles is a
linear function of the class of the tangle, as soon as the condition is invariant under isotopy
and depends on the labelled ends alone: the skein relation and the trivial loop relation do not
touch the ends, so they hold state by state.

## Main statements

* `Skein.StatedTangle.exists_bijOn_states_of_isotopicB`: the states of two isotopic tangles
  correspond to each other, and corresponding labelled tangles are isotopic.
* `Skein.StatedTangle.exists_bijOn_states_of_ends_eq`: two tangles with the same ends have the
  same states.
* `Skein.TangleSkein.exists_linearMap_sum_states`: the sum over the states as a linear map.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {L L' : Type*}

/-- **The states of isotopic tangles correspond to each other**: an isotopy carries every state
of the first tangle along, and the labelled tangles are isotopic. -/
theorem StatedTangle.exists_bijOn_states_of_isotopicB {T T' : StatedTangle I X L'}
    (h : T.IsotopicB T') :
    ∃ e : StatedTangle I X L → StatedTangle I X L,
      BijOn e {U | U.1.1 = T.1.1} {U | U.1.1 = T'.1.1} ∧
      ∀ U : StatedTangle I X L, U.1.1 = T.1.1 → U.IsotopicB (e U) := by
  classical
  obtain ⟨n, m, c, a, σ₀, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst hT
  have hB' : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst hT'
  have hlab : ∀ U : StatedTangle I X L, U.1.1 = T.1.1 →
      ∃ σ : Fin m → Bool → L, U.1.2 = bandEnds (a 0) σ := fun U hU =>
    U.exists_labels_of_bands_eq (hpar 0 h0) (hU.trans hB)
  choose lab hlab using hlab
  let e : StatedTangle I X L → StatedTangle I X L := fun U =>
    if hU : U.1.1 = T.1.1 then StatedTangle.ofParam (hpar 1 h1) (lab U hU) else U
  have he : ∀ (U : StatedTangle I X L) (hU : U.1.1 = T.1.1),
      e U = StatedTangle.ofParam (hpar 1 h1) (lab U hU) := fun U hU => dif_pos hU
  refine ⟨e, ⟨fun U hU => ?_, fun U hU V hV hUV => ?_, fun V hV => ?_⟩, fun U hU => ?_⟩
  · rw [mem_ofPred_eq] at hU ⊢
    rw [he U hU, hB']
    rfl
  · rw [mem_ofPred_eq] at hU hV
    rw [he U hU, he V hV] at hUV
    have h2 : lab U hU = lab V hV :=
      (hpar 1 h1).bandEnds_injective (congrArg (fun W : StatedTangle I X L => W.1.2) hUV)
    exact Subtype.ext (Prod.ext (hU.trans hV.symm) (by rw [hlab U hU, hlab V hV, h2]))
  · rw [mem_ofPred_eq] at hV
    obtain ⟨σ, hσ⟩ := V.exists_labels_of_bands_eq (hpar 1 h1) (hV.trans hB')
    have hU : (StatedTangle.ofParam (hpar 0 h0) σ : StatedTangle I X L).1.1 = T.1.1 := hB.symm
    refine ⟨StatedTangle.ofParam (hpar 0 h0) σ, hU, ?_⟩
    rw [he _ hU]
    have h2 : lab _ hU = σ := (hpar 0 h0).bandEnds_injective (hlab _ hU).symm
    rw [h2]
    exact Subtype.ext (Prod.ext (hB'.symm.trans hV.symm) hσ.symm)
  · rw [he U hU]
    exact ⟨n, m, c, a, lab U hU, hsm, hpar, Prod.ext (hU.trans hB) (hlab U hU), rfl⟩

/-- **Tangles with the same ends have the same states.** -/
theorem StatedTangle.exists_bijOn_states_of_ends_eq {T T' : StatedTangle I X L'}
    (h : T.1.2 = T'.1.2) :
    ∃ e : StatedTangle I X L → StatedTangle I X L,
      BijOn e {U | U.1.1 = T.1.1} {U | U.1.1 = T'.1.1} ∧
      ∀ U : StatedTangle I X L, U.1.1 = T.1.1 → (e U).1.2 = U.1.2 := by
  classical
  -- a state of a tangle is a state of every tangle with the same ends
  have key : ∀ {T T' : StatedTangle I X L'}, T.1.2 = T'.1.2 → ∀ U : StatedTangle I X L,
      U.1.1 = T.1.1 → ∃ U' : StatedTangle I X L, U'.1.1 = T'.1.1 ∧ U'.1.2 = U.1.2 := by
    intro T T' h U hU
    obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := U.2
    obtain ⟨n', m', c', a', σ', hpar', hB', -⟩ := T'.2
    have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
        bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [← hB, hU, ← hB', ← T.iUnion_ends_eq_inter_boundary, ← T'.iUnion_ends_eq_inter_boundary,
        h]
    obtain ⟨g, hg⟩ := hpar.exists_endEquiv hpar' hE
    refine ⟨StatedTangle.ofParam hpar' fun j b => σ (g.symm (j, b)).1 (g.symm (j, b)).2,
      hB'.symm, ?_⟩
    rw [he]
    funext l
    ext p
    simp only [StatedTangle.ofParam_val, mem_bandEnds_iff]
    constructor
    · rintro ⟨e, hl, hp⟩
      refine ⟨g.symm e, hl, ?_⟩
      have h1 : p ∈ endSegment a' (g (g.symm e)) := by rwa [g.apply_symm_apply]
      rwa [← hg] at h1
    · rintro ⟨e, hl, hp⟩
      refine ⟨g e, by rw [Prod.mk.eta, g.symm_apply_apply]; exact hl, ?_⟩
      have h1 : p ∈ endSegment a e := hp
      rwa [hg] at h1
  choose f hf using fun (U : StatedTangle I X L) (hU : U.1.1 = T.1.1) => key h U hU
  let e : StatedTangle I X L → StatedTangle I X L := fun U =>
    if hU : U.1.1 = T.1.1 then f U hU else U
  have he : ∀ (U : StatedTangle I X L) (hU : U.1.1 = T.1.1), e U = f U hU := fun U hU =>
    dif_pos hU
  refine ⟨e, ⟨fun U hU => ?_, fun U hU V hV hUV => ?_, fun V hV => ?_⟩, fun U hU => ?_⟩
  · rw [mem_ofPred_eq] at hU ⊢
    rw [he U hU]
    exact (hf U hU).1
  · rw [mem_ofPred_eq] at hU hV
    rw [he U hU, he V hV] at hUV
    refine Subtype.ext (Prod.ext (hU.trans hV.symm) ?_)
    rw [← (hf U hU).2, ← (hf V hV).2, hUV]
  · rw [mem_ofPred_eq] at hV
    obtain ⟨U, hU, hUV⟩ := key h.symm V hV
    refine ⟨U, hU, ?_⟩
    rw [he U hU]
    exact Subtype.ext (Prod.ext ((hf U hU).1.trans hV.symm) ((hf U hU).2.trans hUV))
  · rw [he U hU]
    exact (hf U hU).2

/-- A bijection between two sets which respects a condition is a bijection between the parts of
the two sets on which the condition holds. -/
theorem bijOn_setOf_and {α β : Type*} {f : α → β} {s : Set α} {t : Set β} (h : BijOn f s t)
    {P : α → Prop} {Q : β → Prop} (hPQ : ∀ x ∈ s, P x ↔ Q (f x)) :
    BijOn f {x | x ∈ s ∧ P x} {y | y ∈ t ∧ Q y} := by
  refine ⟨fun x hx => ⟨h.mapsTo hx.1, (hPQ x hx.1).1 hx.2⟩,
    h.injOn.mono fun x hx => hx.1, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.surjOn hy.1
  exact ⟨x, ⟨hx, (hPQ x hx).2 hy.2⟩, rfl⟩

/-- **The sum over the states is linear.**  Let `P` be a condition on tangles with labels in a
finite type, invariant under isotopy and dependent on the labelled ends alone.  There is a linear
map of skein modules which sends the class of a tangle without labels to the sum of the classes
of the tangles with the same bands and labels for which `P` holds. -/
theorem TangleSkein.exists_linearMap_sum_states [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    [Finite L] (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)
    {P : StatedTangle I X L → Prop}
    (hiso : ∀ U U' : StatedTangle I X L, U.IsotopicB U' → (P U ↔ P U'))
    (hends : ∀ U U' : StatedTangle I X L, U.1.2 = U'.1.2 → (P U ↔ P U')) :
    ∃ F : TangleSkein o X L' R A →ₗ[R] TangleSkein o X L R A, ∀ T : StatedTangle I X L',
      F (TangleSkein.mk o X L' R A T) =
        ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = T.1.1 ∧ P U}, TangleSkein.mk o X L R A U := by
  have hfin : ∀ T : StatedTangle I X L',
      {U : StatedTangle I X L | U.1.1 = T.1.1 ∧ P U}.Finite := fun T =>
    (StatedTangle.finite_setOf_fst_eq T.1.1).subset fun U hU => hU.1
  refine TangleSkein.exists_linearMap_of_relations o X L' R A _ (fun T T' h => ?_)
    (fun Tp TA TB h => ?_) fun T T' h => ?_
  · obtain ⟨e, he, hiso'⟩ := StatedTangle.exists_bijOn_states_of_isotopicB (L := L) h
    exact finsum_mem_eq_of_bijOn e (bijOn_setOf_and he fun U hU => hiso _ _ (hiso' U hU))
      fun U hU => TangleSkein.mk_eq_of_isotopicB o X L R A (hiso' U hU.1)
  · obtain ⟨φ, hφ, hpar, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨e, he, hee⟩ := StatedTangle.exists_bijOn_states_of_ends_eq (L := L) h6
    obtain ⟨f, hf, hfe⟩ := StatedTangle.exists_bijOn_states_of_ends_eq (L := L) h7
    have hsA : ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = Tp.1.1 ∧ P U},
        TangleSkein.mk o X L R A (e U) =
        ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = TA.1.1 ∧ P U}, TangleSkein.mk o X L R A U :=
      finsum_mem_eq_of_bijOn e
        (bijOn_setOf_and he fun U hU => hends _ _ (hee U hU).symm) fun U _ => rfl
    have hsB : ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = Tp.1.1 ∧ P U},
        TangleSkein.mk o X L R A (f U) =
        ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = TB.1.1 ∧ P U}, TangleSkein.mk o X L R A U :=
      finsum_mem_eq_of_bijOn f
        (bijOn_setOf_and hf fun U hU => hends _ _ (hfe U hU).symm) fun U _ => rfl
    rw [← hsA, ← hsB, smul_finsum_mem (hfin Tp), smul_finsum_mem (hfin Tp),
      ← finsum_mem_add_distrib (hfin Tp)]
    refine finsum_mem_congr rfl fun U hU => TangleSkein.mk_of_isSkeinTriple o X L R A ?_
    have hU1 : U.1.1 = Tp.1.1 := hU.1
    have hA : (e U).1.1 = TA.1.1 := he.mapsTo hU.1
    have hB : (f U).1.1 = TB.1.1 := hf.mapsTo hU.1
    refine ⟨φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, (hee U hU.1).symm, (hfe U hU.1).symm⟩
    · rw [hU1]; exact hpar
    · rw [hU1]; exact h1
    · rw [hA]; exact h2
    · rw [hB]; exact h3
    · rw [hU1, hA]; exact h4
    · rw [hU1, hB]; exact h5
  · obtain ⟨φ, hφ, h1, h2, h3⟩ := h
    obtain ⟨e, he, hee⟩ := StatedTangle.exists_bijOn_states_of_ends_eq (L := L) h3.symm
    have hs : ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = T.1.1 ∧ P U},
        TangleSkein.mk o X L R A (e U) =
        ∑ᶠ U ∈ {U : StatedTangle I X L | U.1.1 = T'.1.1 ∧ P U}, TangleSkein.mk o X L R A U :=
      finsum_mem_eq_of_bijOn e
        (bijOn_setOf_and he fun U hU => hends _ _ (hee U hU).symm) fun U _ => rfl
    rw [← hs, smul_finsum_mem (hfin T), ← finsum_mem_neg_distrib _ (hfin T)]
    refine finsum_mem_congr rfl fun U hU => TangleSkein.mk_of_isTrivialLoopUnion o X L R A ?_
    have hU1 : U.1.1 = T.1.1 := hU.1
    have hU' : (e U).1.1 = T'.1.1 := he.mapsTo hU.1
    exact ⟨φ, hφ, by rw [hU1]; exact h1, by rw [hU1, hU']; exact h2, hee U hU.1⟩

end Skein
