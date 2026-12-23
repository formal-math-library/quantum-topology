/-
A pair of residual coordinates across the parts split off a crossed pairing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ListSplit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossedGraphs

/-!
# A pair of residual coordinates split off a crossed pairing

A crossed pairing on a list of variables that joins two residual coordinates of different parts is a
crossed pairing on the other variables with this pair added.  Its weight is the value of the pair,
one power of `ħ` lower, times the weight on the other variables, times the Koszul sign of the
variables strictly between the two.

## Main results

* `QuantisationTheory.BVBFV.dataSign_remove_pair`: the sign of a pair of parameters.
* `QuantisationTheory.BVBFV.IsEndPairing.insertPair`: pairings with a given pair.
* `QuantisationTheory.BVBFV.crossedWeight_insertPair`: **the weight with a pair added**.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Signs

/-- The degrees below a key and above it. -/
theorem degreeTotal_filter_add (a : ℕ) :
    ∀ I : List (ℤ × ℕ), (∀ p ∈ I, p.2 ≠ a) →
      degreeTotal (I.filter fun p => a < p.2) + degreeTotal (I.filter fun p => p.2 < a) =
        degreeTotal I
  | [], _ => by simp [degreeTotal]
  | p :: I, h => by
    have ih := degreeTotal_filter_add a I fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [degreeTotal] at ih ⊢
    rcases lt_or_gt_of_ne (h p List.mem_cons_self) with hlt | hlt
    · simp [hlt, hlt.not_gt]; linarith
    · simp [hlt, hlt.not_gt]; linarith

/-- Exchanges with one item behind. -/
theorem crossParity_singleton_right (t : ℤ) (a : ℕ) :
    ∀ I : List (ℤ × ℕ), crossParity I [(t, a)] = t * degreeTotal (I.filter fun p => a < p.2)
  | [] => by simp [crossParity, degreeTotal]
  | p :: I => by
    have ih := crossParity_singleton_right t a I
    simp only [crossParity, degreeTotal] at ih ⊢
    by_cases h : a < p.2 <;> simp [h] at ih ⊢ <;> rw [ih]; ring

/-- **A pair of parameters of total degree zero** between two groups of factors is taken out at the
cost of the parameters strictly between the two keys. -/
theorem dataSign_remove_pair (dim : ℤ) (A B : List (ℤ × Option (ℤ × ℕ))) (t t' : ℤ) (a b : ℕ)
    (htt : t + t' = 0) (h : ∀ p ∈ dataItems (A ++ B), p.2 ≠ a ∧ p.2 ≠ b) :
    dataSign dim (A ++ ([((0 : ℤ), some (t, a)), ((0 : ℤ), some (t', b))] ++ B)) =
      (t * (degreeTotal ((dataItems (A ++ B)).filter fun p => p.2 < a) +
            degreeTotal ((dataItems (A ++ B)).filter fun p => p.2 < b)) +
          if b < a then t * t' else 0).negOnePow * dataSign dim (A ++ B) := by
  obtain rfl : t' = -t := by linarith
  set P : List (ℤ × Option (ℤ × ℕ)) := [((0 : ℤ), some (t, a)), ((0 : ℤ), some (-t, b))] with hP
  have hitems : dataItems P = [(t, a)] ++ [(-t, b)] := by simp [hP, dataItems]
  have hdeg : degreeTotal (dataItems P) = 0 := by simp [hitems, degreeTotal]
  have hsum : (P.map Prod.fst).sum = 0 := by simp [hP]
  have hsign : dataSign dim P = (if b < a then t * -t else 0).negOnePow := by
    have key : ∀ d s : ZMod 2, d * s + s * -s + d * -s = s * -s := by decide
    by_cases hba : b < a
    · simp only [hP, dataSign, dataItems, crossParity, degreeTotal, hba, if_true,
        Option.toList_some, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.filter_cons, List.filter_nil, decide_true,
        mul_one, add_zero, zero_mul, zero_add, mul_zero, ← Int.negOnePow_add]
      refine negOnePow_congr_cast ?_
      push_cast
      exact key _ _
    · simp [hP, dataSign, dataItems, crossParity, degreeTotal, hba]
  have hA : ∀ p ∈ dataItems A, p.2 ≠ a ∧ p.2 ≠ b := fun p hp =>
    h p (by rw [dataItems_append]; exact List.mem_append_left _ hp)
  rw [dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul dim P B,
    dataSign_append_eq_sign_mul dim A B, hsign, hsum, dataItems_append P B, degreeTotal_append,
    hdeg, crossParity_append_right _ (dataItems P) (dataItems B), hitems,
    crossParity_append_left [(t, a)] [(-t, b)], crossParity_append_right _ [(t, a)] [(-t, b)],
    crossParity_singleton_right, crossParity_singleton_right, dataItems_append,
    List.filter_append, List.filter_append, degreeTotal_append, degreeTotal_append]
  have eA := degreeTotal_filter_add a (dataItems A) fun p hp => (hA p hp).1
  have eB := degreeTotal_filter_add b (dataItems A) fun p hp => (hA p hp).2
  have c1 : ∀ (s : ℤ) (c : ℕ) (I : List (ℤ × ℕ)),
      crossParity [(s, c)] I = s * degreeTotal (I.filter fun p => p.2 < c) := fun s c I => by
    simp [crossParity, degreeTotal]
  rw [c1, c1]
  simp only [← mul_assoc, ← Int.negOnePow_add]
  simp only [mul_comm _ (dataSign dim B), mul_assoc]
  simp only [mul_comm _ (dataSign dim A), mul_left_comm _ (dataSign dim A),
    ← Int.negOnePow_add]
  refine congrArg _ (congrArg _ ((Int.negOnePow_eq_iff _ _).2 ?_))
  exact ⟨-(t * degreeTotal ((dataItems A).filter fun p => p.2 < a)) -
    t * degreeTotal ((dataItems B).filter fun p => p.2 < b), by linear_combination t * eA - t * eB⟩

end Signs

section Pairing

variable {E E' ι : Type*} {g : E' → E} {f : E → ι ⊕ ι} {f' : E' → ι ⊕ ι}
  {ok : E → E → Prop} {ok' : E' → E' → Prop} {a b : E}

open Classical in
/-- The pairing on a larger set of ends with a pair added. -/
def pairExtend (g : E' → E) (a b : E) (p : E' → E') : E → E :=
  extend g (g ∘ p) fun z => if z = a then b else a

/-- The pairing on an old end. -/
theorem pairExtend_apply (hg : Injective g) (p : E' → E') (e : E') :
    pairExtend g a b p (g e) = g (p e) :=
  hg.extend_apply _ _ e

/-- The pairing on the first new end. -/
theorem pairExtend_left (hr : ∀ z, (∃ e, g e = z) ↔ z ≠ a ∧ z ≠ b) (p : E' → E') :
    pairExtend g a b p a = b := by
  rw [pairExtend, extend_apply' _ _ _ fun h => ((hr a).1 h).1 rfl, if_pos rfl]

/-- The pairing on the second new end. -/
theorem pairExtend_right (hr : ∀ z, (∃ e, g e = z) ↔ z ≠ a ∧ z ≠ b) (hab : a ≠ b)
    (p : E' → E') : pairExtend g a b p b = a := by
  rw [pairExtend, extend_apply' _ _ _ fun h => ((hr b).1 h).2 rfl, if_neg hab.symm]

/-- A pairing with a pair added is a pairing. -/
theorem IsEndPairing.insertPair (hg : Injective g)
    (hr : ∀ z, (∃ e, g e = z) ↔ z ≠ a ∧ z ≠ b) (hab : a ≠ b) (hf : ∀ e, f (g e) = f' e)
    (hok : ∀ e e', ok (g e) (g e') ↔ ok' e e') (hswap : f b = (f a).swap)
    (hoka : ok a b) (hokb : ok b a) {p : E' → E'} (hp : IsEndPairing f' ok' p) :
    IsEndPairing f ok (pairExtend g a b p) := by
  intro z
  by_cases ha : z = a
  · subst ha
    rw [pairExtend_left hr, pairExtend_right hr hab]
    exact ⟨rfl, hswap, hoka⟩
  by_cases hb : z = b
  · subst hb
    rw [pairExtend_right hr hab, pairExtend_left hr, hswap, Sum.swap_swap]
    exact ⟨rfl, rfl, hokb⟩
  obtain ⟨e, rfl⟩ := (hr z).2 ⟨ha, hb⟩
  obtain ⟨h1, h2, h3⟩ := hp e
  rw [pairExtend_apply hg, pairExtend_apply hg, h1, hf, hf, hok]
  exact ⟨rfl, h2, h3⟩

/-- **A pairing with the pair is one of these.** -/
theorem IsEndPairing.exists_eq_pairExtend (hg : Injective g)
    (hr : ∀ z, (∃ e, g e = z) ↔ z ≠ a ∧ z ≠ b) (hf : ∀ e, f (g e) = f' e)
    (hok : ∀ e e', ok (g e) (g e') ↔ ok' e e') {p : E → E} (hp : IsEndPairing f ok p)
    (hpa : p a = b) : ∃ q, IsEndPairing f' ok' q ∧ p = pairExtend g a b q := by
  have hpb : p b = a := hpa ▸ (hp a).1
  have hmem : ∀ e, ∃ e', g e' = p (g e) := fun e => by
    refine (hr _).2 ⟨fun h => ((hr _).1 ⟨e, rfl⟩).2 ?_, fun h => ((hr _).1 ⟨e, rfl⟩).1 ?_⟩
    · rw [← (hp (g e)).1, h, hpa]
    · rw [← (hp (g e)).1, h, hpb]
  choose q hq using hmem
  refine ⟨q, fun e => ⟨hg ?_, ?_, ?_⟩, funext fun z => ?_⟩
  · rw [hq, hq, (hp (g e)).1]
  · rw [← hf, ← hf, hq, (hp (g e)).2.1]
  · rw [← hok, hq]
    exact (hp (g e)).2.2
  by_cases ha : z = a
  · subst ha
    rw [pairExtend_left hr, hpa]
  by_cases hb : z = b
  · subst hb
    rw [pairExtend_right hr (fun h => ha h.symm), hpb]
  obtain ⟨e, rfl⟩ := (hr z).2 ⟨ha, hb⟩
  rw [pairExtend_apply hg, hq]

/-- Adding the pair is injective. -/
theorem pairExtend_injective (hg : Injective g) :
    Injective (pairExtend g a b : (E' → E') → E → E) := fun p q h => funext fun e => hg <| by
  rw [← pairExtend_apply (a := a) (b := b) hg p e, h, pairExtend_apply hg q e]

end Pairing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {side : G.Res → Bool} {S L : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An end of a crossed pairing in the second part paired with a residual coordinate pairs it with
one of the first. -/
theorem variablePart_of_isCrossedPairing {part : Fin k ⊕ Fin (boundaryCount G L) → Bool}
    {p : GraphEnd V G τ L → GraphEnd V G τ L} (hp : IsCrossedPairing side part p)
    {a b : ResidualPosition L} (h : p (Sum.inr a) = Sum.inr b) :
    variablePart side (L.get b.1).1 = !variablePart side (L.get a.1).1 := by
  have h3 := (hp (Sum.inr a)).2.2
  rw [h] at h3
  by_contra hne
  rw [Bool.eq_not, not_not] at hne
  exact Eq.mp (if_pos hne.symm) h3

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The pairs of residual coordinates of a pairing. -/
theorem mem_crossedPairs {p : GraphEnd V G τ L → GraphEnd V G τ L}
    {ab : Fin L.length × Fin L.length} :
    ab ∈ crossedPairs side p ↔ ∃ (a b : ResidualPosition L),
      variablePart side (L.get a.1).1 = true ∧ p (Sum.inr a) = Sum.inr b ∧ ab = (a.1, b.1) := by
  simp only [crossedPairs, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, ha⟩
    split_ifs at ha with h hs
    rcases hp : p (Sum.inr ⟨a, h⟩) with g | b <;> rw [hp] at ha <;> simp at ha
    exact ⟨⟨a, h⟩, b, hs, hp, ha.symm⟩
  · rintro ⟨a, b, hs, hp, rfl⟩
    refine ⟨a.1, ?_⟩
    rw [dif_pos a.2, if_pos hs, hp]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The pairs are listed by their end in the second part. -/
theorem pairwise_crossedPairs (p : GraphEnd V G τ L → GraphEnd V G τ L) :
    (crossedPairs side p).Pairwise fun ab cd => ab.1 < cd.1 := by
  refine List.pairwise_filterMap.2 ((List.pairwise_lt_finRange _).imp ?_)
  intro a a' hlt b hb c hc
  split_ifs at hb hc with h hs h' hs'
  all_goals simp only [Option.map_eq_some_iff] at hb hc
  obtain ⟨_, _, rfl⟩ := hb
  obtain ⟨_, _, rfl⟩ := hc
  exact hlt

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A crossed pairing leaves an insertion at a residual coordinate or joins it to another. -/
theorem block_pairingGraph (p : GraphEnd V G τ L → GraphEnd V G τ L) (h : HalfEdge V G τ L)
    (a : Fin L.length) (e : pairingGraph p h = Sum.inr a) :
    CompositeIndex.block? (L.get a).1 = none := by
  rcases e' : p (Sum.inl h) with g | b <;> simp [pairingGraph, e'] at e
  exact e ▸ b.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The parameters of a crossed pairing** are those of all variables, once each. -/
theorem perm_dataItems_crossedData {part : Fin k ⊕ Fin (boundaryCount G L) → Bool}
    {p : GraphEnd V G τ L → GraphEnd V G τ L} (hp : IsCrossedPairing side part p) :
    (dataItems (crossedData V G τ L side p)).Perm
      ((List.finRange L.length).map fun a => (parameterDegree L (some a), a.1)) := by
  set P := pairingGraph p
  have hitems : dataItems (crossedData V G τ L side p) =
      ((graphSlots V G τ L P).filterMap (slotPosition P) ++
        (crossedPairs side p).flatMap fun ab => [ab.1, ab.2]).map
        fun a => (parameterDegree L (some a), a.1) := by
    simp only [crossedData, dataItems, List.filterMap_append, List.map_append,
      List.filterMap_map, List.map_filterMap, P]
    refine congrArg₂ (· ++ ·) rfl ?_
    induction crossedPairs side p with
    | nil => rfl
    | cons ab l ih => simp [ih]
  have hleaf : ∀ {h a}, slotPosition P (Sum.inr h) = some a →
      ∃ b : ResidualPosition L, b.1 = a ∧ p (Sum.inl h) = Sum.inr b := by
    intro h a e
    rcases e' : p (Sum.inl h) with g | b <;> simp [slotPosition, P, pairingGraph, e'] at e
    exact ⟨b, e, rfl⟩
  have hboth : ∀ a : ResidualPosition L,
      a.1 ∈ (crossedPairs side p).flatMap (fun ab => [ab.1, ab.2]) ↔
        (p (Sum.inr a)).isRight = true := by
    intro a
    simp only [List.mem_flatMap, mem_crossedPairs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨ab, ⟨c, d, -, hcd, rfl⟩, e | e⟩
      · obtain rfl : a = c := Subtype.ext e
        simp [hcd]
      · obtain rfl : a = d := Subtype.ext e
        have h1 := (hp (Sum.inr c)).1
        rw [hcd] at h1
        simp [h1]
    · intro h
      rcases e : p (Sum.inr a) with g | b
      · simp [e] at h
      cases hs : variablePart side (L.get a.1).1
      · have h1 := (hp (Sum.inr a)).1
        rw [e] at h1
        exact ⟨_, ⟨b, a, by rw [variablePart_of_isCrossedPairing hp e, hs]; rfl, h1, rfl⟩,
          Or.inr rfl⟩
      · exact ⟨_, ⟨a, b, hs, e, rfl⟩, Or.inl rfl⟩
  rw [hitems]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun a =>
    ⟨fun _ => List.mem_finRange a, fun _ => ?_⟩)
  · refine List.Nodup.append ?_ ?_ ?_
    · have hv : (List.finRange k).filterMap
          (slotPosition P ∘ fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ L)) = [] :=
        List.filterMap_eq_nil_iff.2 fun _ _ => rfl
      simp only [graphSlots, List.filterMap_append, List.filterMap_map, hv, List.nil_append]
      refine List.Nodup.append ?_ ?_ ?_
      · refine (List.nodup_finRange _).filterMap fun b b' a ha ha' => ?_
        exact List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
          ((Option.some.inj (Option.mem_def.1 ha)).trans
            (Option.some.inj (Option.mem_def.1 ha')).symm)
      · refine (nodup_insertionList.filter _).filterMap fun h h' a ha ha' => ?_
        obtain ⟨b, rfl, hb⟩ := hleaf (Option.mem_def.1 ha)
        obtain ⟨b', e, hb'⟩ := hleaf (Option.mem_def.1 ha')
        obtain rfl : b' = b := Subtype.ext e
        have h1 := (hp (Sum.inl h)).1
        have h1' := (hp (Sum.inl h')).1
        rw [hb] at h1
        rw [hb', h1] at h1'
        exact Sum.inl_injective h1'
      · intro a ha ha'
        obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 ha'
        obtain ⟨b, rfl, -⟩ := hleaf hh
        obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 ha
        have h2 := isSome_block_boundaryPositions (G := G) (l := L) c
        rw [show (boundaryPositions G L).get c = b.1 from Option.some.inj hc, b.2] at h2
        simp at h2
    · refine List.nodup_flatMap.2 ⟨fun ab hab => ?_, ?_⟩
      · obtain ⟨c, d, hs, hcd, rfl⟩ := mem_crossedPairs.1 hab
        have h2 := variablePart_of_isCrossedPairing hp hcd
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, and_true]
        intro e
        rw [← e, hs] at h2
        simp at h2
      · refine (pairwise_crossedPairs p).imp_of_mem fun {ab cd} hab hcd hlt => ?_
        obtain ⟨c, d, hs, e1, rfl⟩ := mem_crossedPairs.1 hab
        obtain ⟨c', d', hs', e2, rfl⟩ := mem_crossedPairs.1 hcd
        have hne : c ≠ c' := fun e => absurd (congrArg Subtype.val e) (ne_of_lt hlt)
        have h1 := (hp (Sum.inr c)).1
        have h2 := (hp (Sum.inr c')).1
        rw [e1] at h1
        rw [e2] at h2
        have key : ∀ {u v : ResidualPosition L}, u.1 = v.1 → u = v := fun e => Subtype.ext e
        simp only [onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl) (e | e)
        · exact hne (key e)
        · have := variablePart_of_isCrossedPairing hp e2
          rw [← key e, hs, hs'] at this
          simp at this
        · have := variablePart_of_isCrossedPairing hp e1
          rw [key e, hs, hs'] at this
          simp at this
        · obtain rfl := key e
          rw [h1] at h2
          exact hne (Sum.inr_injective h2)
    · intro a ha ha'
      obtain ⟨s, -, hs⟩ := List.mem_filterMap.1 ha
      obtain ⟨ab, hab, hm⟩ := List.mem_flatMap.1 ha'
      obtain ⟨b, rfl⟩ : ∃ b : ResidualPosition L, b.1 = a := by
        obtain ⟨c, d, -, -, rfl⟩ := mem_crossedPairs.1 hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e
        · exact ⟨c, e.symm⟩
        · exact ⟨d, e.symm⟩
      have hr := (hboth b).1 ha'
      rcases s with (v | c) | h
      · cases hs
      · have h2 := isSome_block_boundaryPositions (G := G) (l := L) c
        rw [show (boundaryPositions G L).get c = b.1 from Option.some.inj hs, b.2] at h2
        simp at h2
      · obtain ⟨b', e, hb'⟩ := hleaf hs
        obtain rfl : b' = b := Subtype.ext e
        have h1 := (hp (Sum.inl h)).1
        rw [hb'] at h1
        simp [h1] at hr
  · rw [List.mem_append]
    cases hb : CompositeIndex.block? (L.get a).1 with
    | none =>
      rcases e : p (Sum.inr ⟨a, hb⟩) with g | b
      · refine Or.inl (List.mem_filterMap.2 ⟨Sum.inr g, ?_, ?_⟩)
        · have h1 := (hp (Sum.inr ⟨a, hb⟩)).1
          rw [e] at h1
          exact List.mem_append_right _ (List.mem_map.2 ⟨g, List.mem_filter.2
            ⟨mem_insertionList g, by simp [HalfEdge.hasFactor, P, pairingGraph, h1]⟩, rfl⟩)
        · have h1 := (hp (Sum.inr ⟨a, hb⟩)).1
          rw [e] at h1
          simp [slotPosition, P, pairingGraph, h1]
      · exact Or.inr ((hboth ⟨a, hb⟩).2 (by simp [e]))
    | some z =>
      have hmem : a ∈ boundaryPositions G L :=
        List.mem_filter.mpr ⟨List.mem_finRange a, by rw [hb]; rfl⟩
      obtain ⟨b, hb'⟩ := List.get_of_mem hmem
      exact Or.inl (List.mem_filterMap.2 ⟨Sum.inl (Sum.inr b), List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)),
        congrArg some hb'⟩)

/-! ### The other variables among all -/

section Embedding

variable (f : VariableEmbedding S L) {u v : ResidualPosition L}
  (hc : ∀ a, (∃ c, f.position c = a) ↔ a ≠ u.1 ∧ a ≠ v.1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The kinds of corresponding positions. -/
theorem block_position (a : Fin S.length) :
    CompositeIndex.block? (L.get (f.position a)).1 = CompositeIndex.block? (S.get a).1 := by
  rw [f.get_position]

include hc

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices are those of the other variables. -/
theorem boundaryPositions_eq_map :
    boundaryPositions G L = (boundaryPositions G S).map f.position := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h1 h2 => absurd h2 h1.not_gt)
    ((List.pairwise_lt_finRange _).filter _)
    (List.pairwise_map.2 (((List.pairwise_lt_finRange _).filter _).imp fun h => f.strictMono h))
    ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (((List.nodup_finRange _).filter _).map f.strictMono.injective)).2 fun a => ?_)
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map]
  refine ⟨fun h => ?_, fun ⟨b, hb, e⟩ => by rw [← e, block_position f]; exact hb⟩
  obtain ⟨b, rfl⟩ := (hc a).2 ⟨fun e => by rw [e, u.2] at h; simp at h,
    fun e => by rw [e, v.2] at h; simp at h⟩
  exact ⟨b, by rwa [← block_position f b], rfl⟩

variable (V τ) in
/-- An end of the other variables among all. -/
def restEnd : GraphEnd V G τ S → GraphEnd V G τ L :=
  Sum.map (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ) fun a =>
    ⟨f.position a.1, (block_position f a.1).trans a.2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Different ends stay different. -/
theorem injective_restEnd : Injective (restEnd V τ f hc) :=
  (Equiv.injective _).sumMap fun _ _ e =>
    Subtype.ext (f.strictMono.injective (congrArg Subtype.val e))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The ends of all variables are these and the two of the pair. -/
theorem range_restEnd (z : GraphEnd V G τ L) :
    (∃ e, restEnd V τ f hc e = z) ↔ z ≠ Sum.inr u ∧ z ≠ Sum.inr v := by
  constructor
  · rintro ⟨h | a, rfl⟩ <;> simp only [restEnd, Sum.map_inl, Sum.map_inr, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, Sum.inr.injEq]
    have h := (hc (f.position a.1)).1 ⟨a.1, rfl⟩
    exact ⟨fun e => h.1 (congrArg Subtype.val e), fun e => h.2 (congrArg Subtype.val e)⟩
  · rintro ⟨h1, h2⟩
    rcases z with h | a
    · exact ⟨Sum.inl ((relabel V (boundaryPositions_eq_map f hc) (block_position f) τ).symm h),
        congrArg Sum.inl (Equiv.apply_symm_apply _ h)⟩
    · obtain ⟨b, hb⟩ := (hc a.1).2 ⟨fun e => h1 (congrArg Sum.inr (Subtype.ext e)),
        fun e => h2 (congrArg Sum.inr (Subtype.ext e))⟩
      exact ⟨Sum.inr ⟨b, by rw [← block_position f b, hb]; exact a.2⟩,
        congrArg Sum.inr (Subtype.ext hb)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of such an end. -/
theorem endField_restEnd (e : GraphEnd V G τ S) :
    endField (restEnd V τ f hc e) = endField e := by
  rcases e with h | a
  · exact field_relabel _ _ h
  · show residualEndField (L.get (f.position a.1)).1 = _
    rw [f.get_position]
    rfl

/-- The parts of the vertices seen from the other variables. -/
def restPart (part : Fin k ⊕ Fin (boundaryCount G L) → Bool) :
    Fin k ⊕ Fin (boundaryCount G S) → Bool :=
  part ∘ Sum.map id (Fin.cast (boundaryCount_relabel (boundaryPositions_eq_map f hc)).symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parts of the vertices are those seen from the other variables. -/
theorem restPart_bijective : Bijective (restPart (k := k) f hc) :=
  (Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl (Fin k))
    (finCongr (boundaryCount_relabel (boundaryPositions_eq_map f hc)))) (Equiv.refl Bool)).bijective

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The part of such an end. -/
theorem endPart_restEnd (part : Fin k ⊕ Fin (boundaryCount G L) → Bool) (e : GraphEnd V G τ S) :
    endPart side part (restEnd V τ f hc e) = endPart side (restPart f hc part) e := by
  rcases e with (h | h) | a
  · rfl
  · rfl
  · show variablePart side (L.get (f.position a.1)).1 = _
    rw [f.get_position]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Such ends may be paired alike. -/
theorem crossedOk_restEnd (part : Fin k ⊕ Fin (boundaryCount G L) → Bool)
    (e e' : GraphEnd V G τ S) :
    crossedOk side part (restEnd V τ f hc e) (restEnd V τ f hc e') ↔
      crossedOk side (restPart f hc part) e e' := by
  simp only [crossedOk, endPart_restEnd]
  split_ifs
  · rcases e with h | a <;> rcases e' with h' | a'
    · refine ⟨fun H g g' eh eh' => H g g' ?_ ?_, fun H g g' eh eh' => H g g' ?_ ?_⟩
      · rw [eh, relabel_inl]
      · rw [eh', relabel_inl]
      · exact (Equiv.injective _) (eh.trans (relabel_inl _ _ g).symm)
      · exact (Equiv.injective _) (eh'.trans (relabel_inl _ _ g').symm)
    all_goals exact Iff.rfl
  · rw [endField_restEnd]
  · rw [endField_restEnd]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The joins with the pair added. -/
theorem pairingGraph_pairExtend (q : GraphEnd V G τ S → GraphEnd V G τ S) (h : HalfEdge V G τ S) :
    pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)
        (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ h) =
      (pairingGraph q h).map (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ)
        f.position := by
  show Sum.map id Subtype.val (pairExtend _ _ _ q (restEnd V τ f hc (Sum.inl h))) = _
  rw [pairExtend_apply (injective_restEnd f hc)]
  simp only [pairingGraph]
  rcases q (Sum.inl h) with g | a <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The pairs with the pair added. -/
theorem crossedPairs_pairExtend (hsu : variablePart side (L.get u.1).1 = true)
    (hsv : variablePart side (L.get v.1).1 = false) (q : GraphEnd V G τ S → GraphEnd V G τ S) :
    ∃ P₁ P₂, (crossedPairs side q).map (Prod.map f.position f.position) = P₁ ++ P₂ ∧
      crossedPairs side (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q) =
        P₁ ++ (u.1, v.1) :: P₂ := by
  have huv : (Sum.inr u : GraphEnd V G τ L) ≠ Sum.inr v := fun e => by
    rw [Sum.inr_injective e, hsv] at hsu
    simp at hsu
  have hr := range_restEnd (V := V) (τ := τ) f hc
  set p := pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q with hp
  have hmem : (u.1, v.1) ∈ crossedPairs side p :=
    mem_crossedPairs.2 ⟨u, v, hsu, pairExtend_left hr q, rfl⟩
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hmem
  refine ⟨P₁, P₂, ?_, hP⟩
  have hpw := pairwise_crossedPairs (side := side) p
  rw [hP, List.pairwise_append, List.pairwise_cons] at hpw
  have hpw' : (P₁ ++ P₂).Pairwise fun ab cd => ab.1 < cd.1 := List.pairwise_append.2
    ⟨hpw.1, hpw.2.1.2, fun a ha b hb => hpw.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
  refine List.Perm.eq_of_pairwise (le := fun ab cd => ab.1 < cd.1)
    (fun _ _ _ _ h1 h2 => absurd h2 h1.not_gt)
    (List.pairwise_map.2 ((pairwise_crossedPairs q).imp fun h => f.strictMono h)) hpw' ?_
  refine (List.perm_ext_iff_of_nodup ?_ (hpw'.imp fun h e => absurd (congrArg Prod.fst e) h.ne)).2
    fun ab => ?_
  · refine (List.pairwise_map.2 ((pairwise_crossedPairs q).imp fun h e => ?_))
    exact absurd (congrArg Prod.fst e) (f.strictMono h).ne
  · have hiff : ab ∈ P₁ ++ P₂ ↔ ab ∈ crossedPairs side p ∧ ab.1 ≠ u.1 := by
      rw [hP]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h, (hpw.2.2 _ h _ List.mem_cons_self).ne⟩
        · exact ⟨Or.inr (Or.inr h), (hpw.2.1.1 _ h).ne'⟩
      · rintro ⟨h | rfl | h, hne⟩
        · exact Or.inl h
        · exact absurd rfl hne
        · exact Or.inr h
    rw [hiff, List.mem_map]
    constructor
    · rintro ⟨cd, hcd, rfl⟩
      obtain ⟨a, b, hs, e, rfl⟩ := mem_crossedPairs.1 hcd
      refine ⟨mem_crossedPairs.2 ⟨⟨f.position a.1, (block_position f a.1).trans a.2⟩,
        ⟨f.position b.1, (block_position f b.1).trans b.2⟩, ?_, ?_, rfl⟩,
        ((hc _).1 ⟨a.1, rfl⟩).1⟩
      · show variablePart side (L.get (f.position a.1)).1 = true
        rw [f.get_position]
        exact hs
      · show p (restEnd V τ f hc (Sum.inr a)) = _
        rw [hp, pairExtend_apply (injective_restEnd f hc), e]
        rfl
    · rintro ⟨h, hne⟩
      obtain ⟨a, b, hs, e, rfl⟩ := mem_crossedPairs.1 h
      have hav : a ≠ v := fun e' => by rw [e', hsv] at hs; simp at hs
      obtain ⟨c, hc'⟩ := (hr (Sum.inr a)).2
        ⟨fun e' => hne (congrArg Subtype.val (Sum.inr_injective e')),
          fun e' => hav (Sum.inr_injective e')⟩
      rcases c with c | c
      · cases hc'
      obtain rfl := Sum.inr_injective hc'
      rw [hp, ← hc', pairExtend_apply (injective_restEnd f hc)] at e
      rcases hd : q (Sum.inr c) with d | d <;> rw [hd] at e
      · cases e
      obtain rfl := Sum.inr_injective e
      refine ⟨(c.1, d.1), mem_crossedPairs.2 ⟨c, d, ?_, hd, rfl⟩, rfl⟩
      rw [← f.get_position c.1]
      exact hs

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Crossed pairings with the pair are the crossed pairings on the others.** -/
theorem isCrossedPairing_pairExtend {part : Fin k ⊕ Fin (boundaryCount G L) → Bool}
    (hsu : variablePart side (L.get u.1).1 = true) (hsv : variablePart side (L.get v.1).1 = false)
    (hright : (residualEndField (L.get v.1).1).isRight = true)
    (hswap : residualEndField (L.get v.1).1 = (residualEndField (L.get u.1).1).swap)
    {q : GraphEnd V G τ S → GraphEnd V G τ S}
    (hq : IsCrossedPairing side (restPart f hc part) q) :
    IsCrossedPairing side part (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q) := by
  refine IsEndPairing.insertPair (injective_restEnd f hc) (range_restEnd f hc) ?_
    (endField_restEnd f hc) (crossedOk_restEnd f hc part) hswap ?_ ?_ hq
  · intro e
    rw [Sum.inr_injective e, hsv] at hsu
    simp at hsu
  · simp only [crossedOk, endPart, hsu, hsv, endField, Sum.elim_inr, Bool.true_eq_false, if_false,
      if_true, hright]
  · simp only [crossedOk, endPart, hsu, hsv, endField, Sum.elim_inr, Bool.false_eq_true, if_false,
      hright]

end Embedding

/-! ### The weight with the pair added -/

section Weight

variable (f : VariableEmbedding S L) {u v : ResidualPosition L}
  (hc : ∀ a, (∃ c, f.position c = a) ↔ a ≠ u.1 ∧ a ≠ v.1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hc in
/-- The numbers of boundary vertices agree. -/
theorem boundaryCount_eq_of_complement : boundaryCount G L = boundaryCount G S :=
  boundaryCount_relabel (boundaryPositions_eq_map f hc)

variable (V τ) in
/-- A slot of the other variables among all. -/
def relabelSlot : GraphSlot V G τ S → GraphSlot V G τ L :=
  Sum.map (Sum.map id (Fin.cast (boundaryCount_eq_of_complement f hc).symm))
    (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ)

/-- The sign of taking out the pair: each of the two coordinates passes the other parameters below
it, and they are exchanged when `b` is below `a`. -/
def pairSplitSign (f : VariableEmbedding S L) (a b : Fin L.length) : ℤˣ :=
  (parameterDegree L (some a) *
        (∑ c, if f.position c < a then parameterDegree S (some c) else 0) +
      parameterDegree L (some b) *
        (∑ c, if f.position c < b then parameterDegree S (some c) else 0) +
    if b < a then parameterDegree L (some a) * parameterDegree L (some b) else 0).negOnePow

variable (q : GraphEnd V G τ S → GraphEnd V G τ S)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots with the pair added. -/
theorem graphSlots_pairExtend :
    graphSlots V G τ L
        (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) =
      (graphSlots V G τ S (pairingGraph q)).map (relabelSlot V τ f hc) := by
  have hfin : List.finRange (boundaryCount G L) = (List.finRange (boundaryCount G S)).map
      (Fin.cast (boundaryCount_eq_of_complement f hc).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_eq_of_complement f hc]
  have hfac : ∀ g, HalfEdge.hasFactor
      (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q))
      (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ g) =
        HalfEdge.hasFactor (pairingGraph q) g := fun g => by
    simp only [HalfEdge.hasFactor, pairingGraph_pairExtend, field_relabel]
    rcases pairingGraph q g with h | a <;> rfl
  simp only [graphSlots, List.map_append, List.map_map, hfin]
  refine congrArg₂ (· ++ ·) rfl ?_
  rw [insertionList_relabel (boundaryPositions_eq_map f hc) (block_position f), List.filter_map,
    List.map_map]
  simp only [Function.comp_def, hfac]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data at a slot. -/
theorem slotData_relabelSlot (φ : ℕ → ℕ) (hφ : ∀ c, φ c.1 = (f.position c).1)
    (s : GraphSlot V G τ S) :
    slotData (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q))
        (relabelSlot V τ f hc s) =
      ((slotData (pairingGraph q) s).1,
        (slotData (pairingGraph q) s).2.map fun p => (p.1, φ p.2)) := by
  rcases s with (w | b) | g
  · rfl
  · have hb : (boundaryPositions G L).get (Fin.cast (boundaryCount_eq_of_complement f hc).symm b) =
        f.position ((boundaryPositions G S).get b) :=
      boundaryPositions_get_relabel (boundaryPositions_eq_map f hc) b
    refine (congrArg (fun a => ((variableFormDegree G (L.get a).1 : ℤ),
      some (parameterDegree L (some a), a.1))) hb).trans ?_
    simp only [parameterDegree, f.get_position, ← hφ]
    rfl
  · rcases hu : pairingGraph q g with h | a
    · simp [slotData, slotDegree, slotPosition, insertionDegree, relabelSlot,
        pairingGraph_pairExtend, hu]
    · simp only [slotData, slotDegree, slotPosition, insertionDegree, relabelSlot, Sum.map_inr,
        pairingGraph_pairExtend, hu, Option.map_some, parameterDegree, f.get_position, hφ]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form at a slot. -/
theorem slotHom_relabelSlot (x : Fin k → M) (y : Fin (boundaryCount G L) → N)
    (s : GraphSlot V G τ S) :
    slotHom (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) x y
        (relabelSlot V τ f hc s) =
      (slotHom (pairingGraph q) x
          (y ∘ Fin.cast (boundaryCount_eq_of_complement f hc).symm) s).comp
        (configurationCast n k (boundaryCount_eq_of_complement f hc)) := by
  rcases s with (w | b) | g
  · rfl
  · show slotHom _ x y (Sum.inl (Sum.inr _)) = _
    rw [slotHom_boundary, slotHom_boundary]
    refine (congrArg (fun c => (boundaryForm c _).comp _)
      (boundaryPositions_get_relabel (boundaryPositions_eq_map f hc) b)).trans ?_
    rw [boundaryForm_congr (f.get_position _)]
    rfl
  · show slotHom _ x y (Sum.inr (relabel V _ _ τ g)) = _
    rcases hu : pairingGraph q g with h | a
    · show (⟨insertionDegree (pairingGraph _ (relabel V _ _ τ g)),
          insertionFormAt x y _ (pairingGraph _ (relabel V _ _ τ g))⟩ : HomForm _) =
          HomForm.comp ⟨insertionDegree (pairingGraph q g),
            insertionFormAt x _ g (pairingGraph q g)⟩ _
      rw [pairingGraph_pairExtend, hu, Sum.map_inl]
      show HalfEdge.edgeForm x y _ _ = (HalfEdge.edgeForm x _ g h).comp _
      unfold HalfEdge.edgeForm
      rw [point_relabel, point_relabel, pointDeriv_relabel, pointDeriv_relabel]
      rfl
    · have hb := block_pairingGraph q g a hu
      have hu' : pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)
          (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ g) =
            Sum.inr (f.position a) := by
        rw [pairingGraph_pairExtend, hu]
        rfl
      rw [slotHom_leaf hu' ((block_position f a).trans hb), slotHom_leaf hu hb,
        residualForm_congr (f.get_position a), point_relabel, pointDeriv_relabel]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The ranks. -/
theorem rank_pairExtend :
    HalfEdge.rank (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) ∘
        relabel V (boundaryPositions_eq_map f hc) (block_position f) τ =
      HalfEdge.rank (pairingGraph q) := by
  funext g
  simp only [Function.comp_apply, HalfEdge.rank, pairingGraph_pairExtend, field_relabel,
    position_relabel, boundaryCount_eq_of_complement f hc]
  rcases pairingGraph q g with h | a <;> rcases g.field with i | i <;>
    simp [position_relabel]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The edges. -/
theorem edgeCount_pairExtend :
    edgeCount V G τ L (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) =
      edgeCount V G τ S (pairingGraph q) := by
  refine congrArg (· / 2) (Finset.card_equiv
    (relabel V (boundaryPositions_eq_map f hc) (block_position f) τ) fun g => ?_).symm
  simp [pairingGraph_pairExtend]

variable {q} {part : Fin k ⊕ Fin (boundaryCount G L) → Bool}
  (hq : IsCrossedPairing side (restPart f hc part) q)
  (hsu : variablePart side (L.get u.1).1 = true) (hsv : variablePart side (L.get v.1).1 = false)
  (hzero : parameterDegree L (some u.1) + parameterDegree L (some v.1) = 0)

include hq hsu hsv hzero

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the parameters with the pair added.** -/
theorem dataSign_crossedData_pairExtend (dim : ℤ) :
    dataSign dim
        (crossedData V G τ L side (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) =
      pairSplitSign f u.1 v.1 * dataSign dim (crossedData V G τ S side q) := by
  set φ : ℕ → ℕ := fun c => if h : c < S.length then (f.position ⟨c, h⟩).1 else L.length + c
    with hφdef
  have hφ : ∀ c : Fin S.length, φ c.1 = (f.position c).1 := fun c => by simp [hφdef, c.2]
  have hmono : StrictMono φ := fun a b h => by
    simp only [hφdef]
    split_ifs with ha hb hb
    · exact f.strictMono h
    · have := (f.position ⟨a, ha⟩).2
      omega
    · omega
    · omega
  set p := pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q
  obtain ⟨P₁, P₂, hP, hp⟩ := crossedPairs_pairExtend f hc hsu hsv q
  let ren : ℤ × Option (ℤ × ℕ) → ℤ × Option (ℤ × ℕ) :=
    fun d => (d.1, d.2.map fun z => (z.1, φ z.2))
  let pd : Fin L.length × Fin L.length → List (ℤ × Option (ℤ × ℕ)) := fun ab =>
    [((0 : ℤ), some (parameterDegree L (some ab.1), ab.1.1)),
      ((0 : ℤ), some (parameterDegree L (some ab.2), ab.2.1))]
  set A := ((graphSlots V G τ L (pairingGraph p)).map (slotData (pairingGraph p))) ++ P₁.flatMap pd
  set B := P₂.flatMap pd
  have hdata : crossedData V G τ L side p =
      A ++ ([((0 : ℤ), some (parameterDegree L (some u.1), u.1.1)),
        ((0 : ℤ), some (parameterDegree L (some v.1), v.1.1))] ++ B) := by
    rw [crossedData, show crossedPairs side p = _ from hp]
    simp only [A, B, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rfl
  have hold : A ++ B = (crossedData V G τ S side q).map ren := by
    simp only [A, B, List.append_assoc, ← List.flatMap_append, ← hP, crossedData, List.map_append,
      List.map_map, List.flatMap_map, List.map_flatMap, graphSlots_pairExtend, p]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_)
      (List.flatMap_congr fun ab _ => ?_)
    · exact slotData_relabelSlot f hc q φ hφ s
    · simp only [pd, ren, List.map_cons, List.map_nil, Option.map_some, Prod.map_fst,
        Prod.map_snd, parameterDegree, f.get_position, hφ]
  have hperm : (dataItems (A ++ B)).Perm
      ((List.finRange S.length).map fun c => (parameterDegree S (some c), (f.position c).1)) := by
    rw [hold]
    have h := (perm_dataItems_crossedData hq).map fun z : ℤ × ℕ => (z.1, φ z.2)
    simp only [List.map_map, Function.comp_def, hφ] at h
    refine (List.Perm.of_eq ?_).trans h
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  have hmem : ∀ z ∈ dataItems (A ++ B), z.2 ≠ u.1.1 ∧ z.2 ≠ v.1.1 := fun z hz => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hz)
    exact ⟨fun e => ((hc _).1 ⟨c, rfl⟩).1 (Fin.ext e), fun e => ((hc _).1 ⟨c, rfl⟩).2 (Fin.ext e)⟩
  have hsum : ∀ a : Fin L.length, degreeTotal ((dataItems (A ++ B)).filter fun z => z.2 < a.1) =
      ∑ c, if f.position c < a then parameterDegree S (some c) else 0 := fun a => by
    rw [degreeTotal, ((hperm.filter _).map Prod.fst).sum_eq, Fin.sum_univ_def]
    induction List.finRange S.length with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      by_cases h : f.position c < a
      · simp [h]
      · simp [h]
  rw [hdata, dataSign_remove_pair dim A B _ _ _ _ hzero hmem, hsum, hsum, hold,
    dataSign_map_key dim φ hmono, pairSplitSign, eq_neg_of_add_eq_zero_right hzero]
  refine congrArg (· * _) ((Int.negOnePow_eq_iff _ _).2 ?_)
  exact ⟨parameterDegree L (some u.1) *
    ∑ c, (if f.position c < v.1 then parameterDegree S (some c) else 0), by
      simp only [Fin.lt_def]; ring⟩

variable (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)
  (bulk : Bool → Set M) (bdry : Bool → Set N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand with the pair added.** -/
theorem crossedIntegrand_pairExtend (x : Fin k → M) (y : Fin (boundaryCount G L) → N)
    (w : Fin (k * (n + 1) + boundaryCount G L * n) →
      ConfigurationVector n k (boundaryCount G L)) :
    crossedIntegrand V G τ L bulk bdry side part
        (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q) x y w =
      (((pairSplitSign f u.1 v.1 : ℤˣ) : ℤ) : ℂ) *
        crossedIntegrand V G τ S bulk bdry side (restPart f hc part) q x
          (y ∘ Fin.cast (boundaryCount_eq_of_complement f hc).symm)
          (configurationCast n k (boundaryCount_eq_of_complement f hc) ∘ w ∘
            Fin.cast (by rw [boundaryCount_eq_of_complement f hc])) := by
  have hcnt := boundaryCount_eq_of_complement f hc
  set e := finCongr hcnt.symm
  have hcond : ((∀ a, x a ∈ bulk (part (Sum.inl a))) ∧ ∀ b, y b ∈ bdry (part (Sum.inr b))) ↔
      ((∀ a, x a ∈ bulk (restPart f hc part (Sum.inl a))) ∧
        ∀ b, (y ∘ Fin.cast hcnt.symm) b ∈ bdry (restPart f hc part (Sum.inr b))) :=
    and_congr Iff.rfl e.forall_congr_right.symm
  unfold crossedIntegrand
  by_cases h : (∀ a, x a ∈ bulk (part (Sum.inl a))) ∧ ∀ b, y b ∈ bdry (part (Sum.inr b))
  swap
  · rw [if_neg h, if_neg (mt hcond.2 h), mul_zero]
  rw [if_pos h, if_pos (hcond.1 h), actionOrder_relabel (boundaryPositions_eq_map f hc)
    (block_position f), rank_pairExtend, dataSign_crossedData_pairExtend f hc hq hsu hsv hzero,
    graphFactors_eq_map_slots _ (block_pairingGraph _) x y,
    graphFactors_eq_map_slots _ (block_pairingGraph _) x _, List.map_map, List.map_map,
    graphSlots_pairExtend, List.map_map]
  have hw : wedgeValue ((graphSlots V G τ S (pairingGraph q)).map (((Prod.fst ∘ slotFactor
      (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) x y) ∘
        relabelSlot V τ f hc))) w =
      wedgeValue ((graphSlots V G τ S (pairingGraph q)).map (Prod.fst ∘ slotFactor (pairingGraph q)
        x (y ∘ Fin.cast hcnt.symm)))
        (configurationCast n k hcnt ∘ w ∘ Fin.cast (by rw [hcnt])) := by
    rw [show (((Prod.fst ∘ slotFactor
        (pairingGraph (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) x y) ∘
          relabelSlot V τ f hc)) = (fun f => f.comp (configurationCast n k hcnt)) ∘
        (Prod.fst ∘ slotFactor (pairingGraph q) x (y ∘ Fin.cast hcnt.symm)) from
      funext fun s => slotHom_relabelSlot f hc q x y s, ← List.map_map, wedgeValue_map_comp,
      wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G S * n =
        k * (n + 1) + boundaryCount G L * n by rw [hcnt])]
    rfl
  have hdim : ((k * (n + 1) + boundaryCount G L * n : ℕ) : ℤ) =
      ((k * (n + 1) + boundaryCount G S * n : ℕ) : ℤ) := by rw [hcnt]
  rw [hw, hdim]
  push_cast
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (value : (G.variables ι).Point → (G.variables ι).Point → ℂ)

/-- **The weight with the pair added**: the value of the pair and the sign times the weight on the
other variables. -/
theorem crossedWeight_insertPair :
    crossedWeight V G τ L oM oN bulk bdry side value part
        (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q) =
      hbarMonomial ((((pairSplitSign f u.1 v.1 : ℤˣ) : ℤ) : ℂ) *
          value (L.get u.1) (L.get v.1)) (-1) *
        crossedWeight V G τ S oM oN bulk bdry side value (restPart f hc part) q := by
  have hcnt := boundaryCount_eq_of_complement f hc
  have hint : configurationIntegral oM oN (crossedIntegrand V G τ L bulk bdry side part
        (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)) =
      (((pairSplitSign f u.1 v.1 : ℤˣ) : ℤ) : ℂ) * configurationIntegral oM oN
        (crossedIntegrand V G τ S bulk bdry side (restPart f hc part) q) := by
    rw [← BVBFV.configurationIntegral_mul_left, ← configurationIntegral_cast oM oN hcnt]
    exact congrArg _ (funext fun x => funext fun y => funext fun w =>
      crossedIntegrand_pairExtend f hc hq hsu hsv hzero bulk bdry x y w)
  have hblk : ∀ b : Fin (boundaryCount G S),
      blockAt G L (finCongr hcnt.symm b) = blockAt G S b :=
    blockAt_relabel (boundaryPositions_eq_map f hc) (block_position f)
  obtain ⟨P₁, P₂, hP, hp⟩ := crossedPairs_pairExtend f hc hsu hsv q
  have hval : ((crossedPairs side (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)).map
        fun ab => value (L.get ab.1) (L.get ab.2)).prod =
      value (L.get u.1) (L.get v.1) *
        ((crossedPairs side q).map fun ab => value (S.get ab.1) (S.get ab.2)).prod := by
    rw [hp, ((List.perm_middle (a := (u.1, v.1)) (l₁ := P₁) (l₂ := P₂)).map
        fun ab => value (L.get ab.1) (L.get ab.2)).prod_eq, List.map_cons, ← hP,
      List.prod_cons, List.map_map]
    refine congrArg _ (congrArg List.prod (List.map_congr_left fun ab _ => ?_))
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, f.get_position]
  have hlen : ((crossedPairs side (pairExtend (restEnd V τ f hc) (Sum.inr u) (Sum.inr v) q)).length
      : ℤ) = (crossedPairs side q).length + 1 := by
    have := congrArg List.length hP
    simp only [List.length_map, List.length_append] at this
    simp only [hp, List.length_append, List.length_cons, this, Nat.cast_add, Nat.cast_one]
    ring
  have hprod : (∏ b, blockConstant n (blockAt G L b).1 (blockAt G L b).2.length) =
      ∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length := by
    refine ((finCongr hcnt.symm).prod_comp _).symm.trans (Finset.prod_congr rfl fun b _ => ?_)
    rw [hblk]
  have hsum : (∑ b, ((blockAt G L b).2.length : ℤ)) = ∑ b, ((blockAt G S b).2.length : ℤ) := by
    refine ((finCongr hcnt.symm).sum_comp _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [hblk]
  simp only [crossedWeight, hint, hval, hlen, hprod, hsum, edgeCount_pairExtend, hbarMonomial_mul]
  congr 1 <;> ring

end Weight

end QuantisationTheory.BVBFV
