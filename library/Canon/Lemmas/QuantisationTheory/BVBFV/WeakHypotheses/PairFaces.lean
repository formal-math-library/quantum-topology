/-
Two collapsing points joined by several edges contribute nothing in total.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairJoins
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.TwoVertexTotal

/-!
# The hidden faces of two points

For `n ≥ 1` the faces where two interior points joined by two or more edges meet vanish in total;
for `n = 2` this uses the master equation and unimodularity.  Three edges give zero by their
degree or by a repeated one-form.  Two edges in opposite directions cancel when points and edges
exchange their roles, and two edges in the same direction give zero for odd `n` by themselves, do
not occur for `n ≥ 4`, where no vertex has two `B`-fields, and for `n = 2` give zero by the sum of
parallel pairs.

## Main results

* `QuantisationTheory.BVBFV.hiddenFaceTotal_zero_eq_zero`: **two points give nothing.**
* `QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData`: **so for the data of a gauge fixing.**
* `QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData_of_four_le`: from dimension five on by
  the master equation alone.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n r : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

open Classical in
/-- Three or more edges give no integral. -/
theorem hiddenFaceIntegral_eq_zero_of_three_le (hn : 1 ≤ n) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsEdgeLimit G p α) {τ : Fin (0 + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q)
    (h3 : 3 ≤ internalEdgeCount V G τ [] Q) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceIntegral V G τ Q p v = 0 := by
  rw [hiddenFaceIntegral_eq_edgeForms hp hα edgeEnds (edgeEnds_spec hQ) v]
  rw [internalEdgeCount_eq_countP hQ] at h3
  set heads := (insertionList V G τ ([] : List (G.variables ι).Point)).filter (isInternalHead Q)
    with hheads
  have key : ∀ (ε : ℝ) (u : ConfigurationVector n 0 1) (M : ℕ) (z : Fin M → InteriorSpace n 0),
      wedgeValue (heads.map fun g => interiorEdgeForm α ε u (edgeEnds g)) z = 0 := by
    intro ε u M z
    by_cases hodd : Odd n
    · have hnd : heads.Nodup := nodup_insertionList.filter _
      obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin heads.length => slotVertex (heads.get k))
        (by simp only [Fintype.card_fin]; omega)
      exact wedgeValue_eq_zero_of_repeated _ hnd (heads.get_mem a) (heads.get_mem b)
        (fun h => hne (hnd.injective_get h)) (by simp only [edgeEnds, hab]) hodd z
    · have hn2 : 2 ≤ n := by
        rcases Nat.eq_or_lt_of_le hn with h | h
        · exact absurd (h ▸ odd_one) hodd
        · exact h
      refine wedgeValue_eq_zero_of_finrank_lt ?_ z
      have hdeg : degreeSum (heads.map fun g => interiorEdgeForm α ε u (edgeEnds g)) =
          heads.length * n := by
        induction heads with
        | nil => simp [degreeSum]
        | cons a l ih =>
          simp only [List.map_cons, degreeSum, List.length_cons] at ih ⊢
          rw [ih]
          show n + l.length * n = _
          ring
      rw [finrank_interiorSpace_zero, hdeg]
      nlinarith
  simp only [wedgeValue_append_eq_zero _ (key 1 _), wedgeValue_append_eq_zero _ (key (-1) _),
    integral_zero, sub_zero]

variable [Fintype ι] [DecidableEq ι]

/-- The patterns of two pairs that join different vertices. -/
def facePattern (z : Fin (0 + 2) × Fin (0 + 2)) : Fin 4 → Fin (0 + 2) :=
  ![z.1, z.1.rev, z.2, z.2.rev]

/-- The ends of the edges of a pattern. -/
def patternEdges (z : Fin (0 + 2) × Fin (0 + 2)) : List (Fin (0 + 2) × Fin (0 + 2)) :=
  [(z.1, z.1.rev), (z.2, z.2.rev)]

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The numberings of two points with two edges, by their patterns. -/
theorem sum_isFaceNumbering_eq (w : Fin r → ι ⊕ ι) (x : P.M)
    (Φ : List (Fin (0 + 2) × Fin (0 + 2)) → HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) :
    (∑ τ : Fin (0 + 2) → V.Monomial, ∑ π : PairSlot V G τ ≃ Fin (4 + r),
      if IsFaceNumbering w π ∧ IsOrdered π then
        signValue (pairNumberingSign π) * Φ [edgeEnds (π.symm (Fin.castAdd r 0)),
          edgeEnds (π.symm (Fin.castAdd r 2))] (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x)
      else 0) =
      ∑ z : Fin (0 + 2) × Fin (0 + 2), pairSum V G w x (Φ (patternEdges z))
        (fun {_} π => HasPattern (facePattern z) π ∧ IsOrdered π) := by
  simp only [pairSum]
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) Finset.sum_comm
  by_cases h : IsFaceNumbering w π ∧ IsOrdered π
  · rw [if_pos h, Finset.sum_eq_single (slotVertex (π.symm (Fin.castAdd r 0)),
      slotVertex (π.symm (Fin.castAdd r 2))), if_pos ⟨h.1.1, fun k => by
        fin_cases k <;> simp [facePattern, h.1.2.1, h.1.2.2], h.2⟩]
    · rfl
    · exact fun z _ hz => if_neg fun h' => hz (Prod.ext (h'.2.1 0).symm (h'.2.1 2).symm)
    · simp
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun z _ => if_neg fun h' => h ⟨⟨h'.1,
      by rw [h'.2.1 1, h'.2.1 0]; rfl, by rw [h'.2.1 3, h'.2.1 2]; rfl⟩, h'.2.2⟩).symm

omit [Fintype ι] [DecidableEq ι] in
/-- Fields with the same position are the same. -/
theorem position_injective {τ : Fin (0 + 2) → V.Monomial} :
    Function.Injective (HalfEdge.position : PairSlot V G τ → ℕ) := by
  intro a b hab
  by_contra hne
  have hp := (pairwise_position_insertionList (V := V) (G := G) (τ := τ)
    (l := ([] : List (G.variables ι).Point))).imp (S := fun c d => c.position ≠ d.position)
      fun h => h.ne
  have : Std.Symm fun c d : PairSlot V G τ => c.position ≠ d.position := ⟨fun _ _ h => h.symm⟩
  exact hp.forall (mem_insertionList a) (mem_insertionList b) hne hab

open Classical in
omit [Fintype ι] [DecidableEq ι] in
/-- Parallel pairs in one order give zero for even `n` if in both orders they do. -/
theorem pairSum_ordered_parallel_eq_zero (hn : Even n) (w : Fin r → ι ⊕ ι) (x : P.M)
    {Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ} (d : Fin (0 + 2))
    (hall : pairSum V G w x Φ (fun {_} π => HasPattern (facePattern (d, d)) π) = 0) :
    pairSum V G w x Φ (fun {_} π => HasPattern (facePattern (d, d)) π ∧ IsOrdered π) = 0 := by
  have hexch := pairSum_exchange w x (Φ := Φ)
    (C := fun {_} π => HasPattern (facePattern (d, d)) π ∧ IsOrdered π)
    (C' := fun {_} π => HasPattern (facePattern (d, d)) π ∧
      (π.symm (Fin.castAdd _ 2)).position < (π.symm (Fin.castAdd _ 0)).position)
    fun (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + r)) _ => by
      rw [hasPattern_exchange, show facePattern (d, d) ∘ ![2, 3, 0, 1] = facePattern (d, d) from
        funext fun k => by fin_cases k <;> rfl]
      simp [IsOrdered, pairExchange_symm, pairExchange_castAdd]
  rw [hn.neg_one_pow, one_mul] at hexch
  have hsplit : pairSum V G w x Φ
        (fun {_} π => HasPattern (facePattern (d, d)) π ∧ IsOrdered π) +
      pairSum V G w x Φ (fun {_} π => HasPattern (facePattern (d, d)) π ∧
        (π.symm (Fin.castAdd _ 2)).position < (π.symm (Fin.castAdd _ 0)).position) = 0 := by
    refine Eq.trans ?_ hall
    simp only [pairSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
    by_cases h : IsPairNumbering w π ∧ HasPattern (facePattern (d, d)) π
    · have hne : (π.symm (Fin.castAdd _ 0)).position ≠ (π.symm (Fin.castAdd _ 2)).position :=
        fun he => by
          have := π.symm.injective (position_injective he)
          simp [Fin.ext_iff] at this
      rcases hne.lt_or_gt with ho | ho
      · rw [if_pos ⟨h.1, h.2, ho⟩, if_neg fun h' => ho.not_gt h'.2.2, if_pos h, add_zero]
      · rw [if_neg fun h' => ho.not_gt h'.2.2, if_pos ⟨h.1, h.2, ho⟩, if_pos h, zero_add]
    · rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩, if_neg fun h' => h ⟨h'.1, h'.2.1⟩, if_neg h,
        add_zero]
  linarith

open Classical in
omit [Fintype ι] [DecidableEq ι] in
/-- Two pairs in opposite directions cancel, for any graded symmetric value. -/
theorem pairSum_ordered_antiparallel_eq_zero (w : Fin r → ι ⊕ ι) (x : P.M)
    {Φ : HomForm (EuclideanSpace ℝ (Fin (n + 1))) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    (hΦ : ∀ a b, Φ b a = (-1) ^ (a.1 * b.1) * Φ a b) {d e : Fin (0 + 2)} (hde : d ≠ e) :
    pairSum V G w x Φ (fun {_} π => HasPattern (facePattern (d, e)) π ∧ IsOrdered π) = 0 := by
  obtain rfl := eq_rev_of_ne e d (Ne.symm hde)
  have hord : ∀ (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + r)),
      HasPattern (facePattern (d, d.rev)) π → (IsOrdered π ↔ d = 0) := by
    intro τ π h
    obtain ⟨a, ha⟩ := exists_eq_slotVertex (π.symm (Fin.castAdd _ 0))
    obtain ⟨b, hb⟩ := exists_eq_slotVertex (π.symm (Fin.castAdd _ 2))
    have h0 : slotVertex (π.symm (Fin.castAdd _ 0)) = d := h 0
    have h2 : slotVertex (π.symm (Fin.castAdd _ 2)) = d.rev := h 2
    rw [IsOrdered, ha, hb]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · refine iff_of_true (position_inl_lt_of_lt ?_ _ _) rfl
      rw [h0, h2]; decide
    · refine iff_of_false (not_lt.2 (position_inl_lt_of_lt ?_ _ _).le) (by decide)
      rw [h0, h2]; decide
  by_cases hd : d = 0
  · subst hd
    have h := pairSum_relabel w x hΦ
      (C := fun {_} π => HasPattern (facePattern (0, Fin.rev 0)) π)
      (C' := fun {_} π => HasPattern (facePattern (0, Fin.rev 0)) π)
      fun (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + r)) _ => by
        rw [hasPattern_relabel, show (fun k => (facePattern (0, Fin.rev 0)
          (![2, 3, 0, 1] k)).rev) = facePattern (0, Fin.rev 0) from funext (by decide)]
    refine Eq.trans ?_ (show pairSum V G w x Φ
        (fun {_} π => HasPattern (facePattern (0, Fin.rev 0)) π) = 0 by linarith)
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
    by_cases h' : IsPairNumbering w π ∧ HasPattern (facePattern (0, Fin.rev 0)) π
    · rw [if_pos h', if_pos ⟨h'.1, h'.2, (hord τ π h'.2).2 rfl⟩]
    · rw [if_neg h', if_neg fun hh => h' ⟨hh.1, hh.2.1⟩]
  · refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun π _ => if_neg fun h' => hd ?_
    exact (hord τ π h'.2.1).1 h'.2.2

open Classical in
/-- Two edges in the same direction with even `n`: all numberings of a pattern sum to zero. -/
theorem pairSum_edgePairFace_eq_zero (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsEdgeLimit G p α) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (d : Fin (0 + 2)) :
    pairSum V G w.get p (edgePairFace α (patternEdges (d, d)) v)
      (fun {_} π => HasPattern (facePattern (d, d)) π) = 0 := by
  set es := patternEdges (d, d)
  let C : ∀ {τ : Fin (0 + 2) → V.Monomial}, (PairSlot V G τ ≃ Fin (4 + w.length)) → Prop :=
    fun {_} π => HasPattern (facePattern (d, d)) π
  have hpoint : ∀ ε u, pairSum V G w.get p (edgePairValue α es v ε u) C = 0 := by
    intro ε u
    have h0 := pairSum_edgePairValue_parallel_eq_zero (G := G) (α := α) (v := v) hcme hV w p es ε u
    obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    · refine Eq.trans ?_ h0
      simp only [C, show facePattern (0, 0) = ![0, 1, 0, 1] from funext (by decide)]
    · have h := pairSum_relabel w.get p (fun a b => edgePairValue_comm (α := α) (v := v) es ε u a b)
        (C := fun {_} π => HasPattern ![0, 1, 0, 1] π) (C' := C)
        fun (τ : Fin (0 + 2) → V.Monomial) (π : PairSlot V G τ ≃ Fin (4 + w.length)) _ => by
          simp only [C]
          rw [hasPattern_relabel, show (fun k => (facePattern (1, 1) (![2, 3, 0, 1] k)).rev) =
            ![0, 1, 0, 1] from funext (by decide)]
      rw [h, h0, neg_zero]
  let F : ∀ τ : Fin (0 + 2) → V.Monomial, (PairSlot V G τ ≃ Fin (4 + w.length)) → ℝ →
      ConfigurationVector n 0 1 → ℝ := fun τ π ε u =>
    if IsPairNumbering w.get π ∧ C π then
      signValue (pairNumberingSign π) *
        edgePairValue α es v ε u (V.coeffAt (τ 0) p) (V.coeffAt (τ 1) p)
    else 0
  have hint : ∀ τ π ε, ε ≠ 0 → Integrable fun u => F τ π ε u := by
    intro τ π ε hε
    simp only [F]
    by_cases h : IsPairNumbering w.get π ∧ C π
    swap
    · simp only [if_neg h]
      exact integrable_const_iff.2 (Or.inl rfl)
    simp only [if_pos h]
    refine Integrable.const_mul ?_ _
    have hf : IsFaceNumbering w.get π := ⟨h.1, by rw [h.2 1, h.2 0]; rfl, by rw [h.2 3, h.2 2]; rfl⟩
    have hQ := isJoining_numberingJoins hf
    have hi := integrable_edgePairValue hincl heta hp hα hQ edgeEnds (edgeEnds_spec hQ) v hε
    have he : ((insertionList V G τ ([] : List (G.variables ι).Point)).filter
        (isInternalHead (numberingJoins π))).map edgeEnds = List.replicate 2 (d, d.rev) := by
      refine List.perm_replicate.1 ?_
      refine ((heads_numberingJoins_perm hf).map edgeEnds).trans (List.Perm.of_eq ?_)
      simp [edgeEnds, h.2 0, h.2 2, facePattern, List.replicate]
    rw [he] at hi
    exact hi
  have hswap : ∀ ε : ℝ, ε ≠ 0 → (∑ τ, ∑ π, ∫ u, F τ π ε u) = 0 := by
    intro ε hε
    have h1 : ∀ τ, Integrable fun u => ∑ π, F τ π ε u := fun τ =>
      integrable_finsetSum Finset.univ fun π _ => hint τ π ε hε
    calc (∑ τ, ∑ π, ∫ u, F τ π ε u) = ∑ τ, ∫ u, ∑ π, F τ π ε u :=
          Finset.sum_congr rfl fun τ _ =>
            (integral_finsetSum Finset.univ fun π _ => hint τ π ε hε).symm
      _ = ∫ u, ∑ τ, ∑ π, F τ π ε u := (integral_finsetSum Finset.univ fun τ _ => h1 τ).symm
      _ = ∫ _u : ConfigurationVector n 0 1, (0 : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun u => hpoint ε u)
      _ = 0 := integral_zero _ _
  rw [pairSum]
  refine Eq.trans ?_ (sub_eq_zero.2 ((hswap 1 one_ne_zero).trans
    (hswap (-1) (neg_ne_zero.2 one_ne_zero)).symm))
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
  simp only [F, C]
  by_cases h : IsPairNumbering w.get π ∧ HasPattern (facePattern (d, d)) π
  · simp only [if_pos h, integral_const_mul, ← mul_sub]
    rfl
  · simp only [if_neg h, integral_zero, sub_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- From dimension five on no vertex has two `B`-fields, so no two edges run in the same
direction. -/
theorem not_isPairNumbering_parallel (hn : 4 ≤ n) {w : Fin r → ι ⊕ ι}
    {τ : Fin (0 + 2) → V.Monomial} {π : PairSlot V G τ ≃ Fin (4 + r)} (d : Fin (0 + 2))
    (hp : HasPattern (facePattern (d, d)) π) : ¬IsPairNumbering w π := by
  rintro ⟨⟨c, -, h1⟩, ⟨c', -, h3⟩, -⟩
  have hne : π.symm (Fin.castAdd r 1) ≠ π.symm (Fin.castAdd r 3) := by
    simp [Fin.ext_iff]
  have hv : slotVertex (π.symm (Fin.castAdd r 1)) = slotVertex (π.symm (Fin.castAdd r 3)) := by
    rw [hp 1, hp 3]
    rfl
  rcases ha : π.symm (Fin.castAdd r 1) with ⟨u, p⟩ | ⟨b, -⟩
  swap; · exact b.elim0
  rcases hb : π.symm (Fin.castAdd r 3) with ⟨u', p'⟩ | ⟨b, -⟩
  swap; · exact b.elim0
  rw [ha, hb] at hv hne
  rw [ha] at h1
  rw [hb] at h3
  simp only [slotVertex, Sum.elim_inl] at hv
  subst hv
  have hpp : p ≠ p' := fun h => hne (by rw [h])
  simp only [HalfEdge.field] at h1 h3
  have hnonneg : ∀ f, 0 ≤ fieldDegree (ι := ι) n f := by
    rintro (i | i) <;> simp only [fieldDegree] <;> omega
  have hle : ∑ q ∈ ({p, p'} : Finset (Fin (V.arity (τ u)))), fieldDegree n (V.field (τ u) q) ≤
      ∑ q, fieldDegree n (V.field (τ u) q) :=
    Finset.sum_le_univ_sum_of_nonneg fun q => hnonneg _
  rw [Finset.sum_pair hpp, h1, h3] at hle
  have := V.degree_eq (τ u)
  simp only [fieldDegree] at hle this
  omega

open Classical in
/-- Two points joined by several edges give nothing in total; the master equation and unimodularity
are needed only in dimension three. -/
theorem hiddenFaceTotal_zero_eq_zero_of_dimension (hn : 1 ≤ n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta)
    (hV : Even n → n < 4 → V.SatisfiesCME ∧ V.IsUnimodular) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceTotal V G 0 w x v = 0 := by
  obtain ⟨α, -, hlim⟩ := exists_interiorEdgeLimit P heta hx
  have hα : IsEdgeLimit G x α := hlim 0
  let Φ := fun es => edgePairFace α es v
  have hzero : ∀ z, pairSum V G w.get x (Φ (patternEdges z))
      (fun {_} π => HasPattern (facePattern z) π ∧ IsOrdered π) = 0 := by
    rintro ⟨d, e⟩
    by_cases hde : d = e
    · subst hde
      by_cases hodd : Odd n
      · refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun π _ => ?_
        simp only [Φ, edgePairFace, patternEdges, edgePairValue_replicate_eq_zero hodd,
          integral_zero, sub_zero, mul_zero, ite_self]
      obtain h4 | h4 := le_or_gt 4 n
      · exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun π _ =>
          if_neg fun h => not_isPairNumbering_parallel h4 d h.2.1 h.1
      -- the pairs may be exchanged
      obtain ⟨hcme, hU⟩ := hV (Nat.not_odd_iff_even.1 hodd) h4
      exact pairSum_ordered_parallel_eq_zero (Nat.not_odd_iff_even.1 hodd) w.get x d
        (pairSum_edgePairFace_eq_zero hincl heta hcme hU hx hα w v d)
    · exact pairSum_ordered_antiparallel_eq_zero w.get x
        (fun a b => edgePairFace_comm (α := α) (v := v) _ a b) hde
  have htotal : ∀ τ : Fin (0 + 2) → V.Monomial,
      (∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
          (1 ≤ 0 ∨ 2 ≤ internalEdgeCount V G τ [] Q)),
        ∑ σ : {h // Q h = none} → Fin w.length,
          if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
            hbarMonomial
              (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
                (((sortingSign (actionOrder V G τ []
                  (collapsedRank V G τ [] Q fun h =>
                    if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (hiddenFaceIntegral V G τ Q x v : ℂ))
              (internalEdgeCount V G τ [] Q)
          else 0) = hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ 2 *
        ((∑ π : PairSlot V G τ ≃ Fin (4 + w.length),
          if IsFaceNumbering w.get π ∧ IsOrdered π then
            signValue (pairNumberingSign π) * edgePairFace α
              [edgeEnds (π.symm (Fin.castAdd _ 0)), edgeEnds (π.symm (Fin.castAdd _ 2))] v
              (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x)
          else 0 : ℝ) : ℂ)) 2 := fun τ => by
    rw [← Finset.sum_filter_add_sum_filter_not _ fun Q => internalEdgeCount V G τ [] Q = 2,
      Finset.filter_filter, Finset.filter_filter,
      Finset.sum_eq_zero (s := Finset.univ.filter fun Q => (IsJoining V G τ
        ([] : List (G.variables ι).Point) Q ∧ (1 ≤ 0 ∨ 2 ≤ internalEdgeCount V G τ [] Q)) ∧
          ¬internalEdgeCount V G τ [] Q = 2) fun Q hQ => ?_, add_zero,
      Finset.filter_congr (q := fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        internalEdgeCount V G τ [] Q = 2) fun Q _ => ?_]
    · exact sum_doubleEdge_eq w x v hx hα τ
    · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr h.2.ge⟩, h.2⟩⟩
    · obtain ⟨⟨hJ, hE⟩, hne⟩ := (Finset.mem_filter.1 hQ).2
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs
      · rw [hiddenFaceIntegral_eq_zero_of_three_le hn hx hα hJ
          (by rcases hE with h | h <;> omega) v]
        simp [hbarMonomial_zero]
      · rfl
  rw [hiddenFaceTotal]
  refine (Finset.sum_congr rfl fun τ _ => htotal τ).trans ?_
  rw [← hbarMonomial_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_isFaceNumbering_eq w.get x Φ, Finset.sum_eq_zero fun z _ => hzero z, Complex.ofReal_zero,
    mul_zero, hbarMonomial_zero]

/-- **Two points joined by several edges give nothing in total.** -/
theorem hiddenFaceTotal_zero_eq_zero (hn : 1 ≤ n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hV : Even n → V.SatisfiesCME ∧ V.IsUnimodular) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceTotal V G 0 w x v = 0 :=
  hiddenFaceTotal_zero_eq_zero_of_dimension hn hincl heta (fun he _ => hV he) hx w v

/-- In dimension five and above the master equation alone cancels the faces of two points, for
every gauge fixing: no two of their edges run in the same direction. -/
theorem twoVertexFacesVanish_gaugeData_of_four_le (hn : 4 ≤ n) {gf : GaugeFixing P}
    (c : ResidualBases gf) (hcme : V.SatisfiesCME) : TwoVertexFacesVanish V c.gaugeData :=
  (twoVertexFacesVanish_iff gf.isPropagator.1 hcme).2 fun w _ hx _ v =>
    hiddenFaceTotal_zero_eq_zero_of_dimension (by omega) rfl gf.isPropagator.1
      (fun _ h => absurd h (by omega)) hx w v

/-- For the gauge data of a gauge fixing and `n ≥ 1`, the faces of two points cancel over all
their joinings by the master equation, for even `n` with unimodularity. -/
theorem twoVertexFacesVanish_gaugeData (hn : 1 ≤ n) {gf : GaugeFixing P} (c : ResidualBases gf)
    (hcme : V.SatisfiesCME) (hV : Even n → V.IsUnimodular) : TwoVertexFacesVanish V c.gaugeData :=
  (twoVertexFacesVanish_iff gf.isPropagator.1 hcme).2 fun w _ hx _ v =>
    hiddenFaceTotal_zero_eq_zero hn rfl gf.isPropagator.1 (fun he => ⟨hcme, hV he⟩) hx w v

end QuantisationTheory.BVBFV
