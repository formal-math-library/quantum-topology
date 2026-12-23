/-
Two collapsing points joined by two edges as numberings of their fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.EdgePairForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder

/-!
# Two edges between two collapsing points

A subgraph of two points with two edges, with its external fields placed at the letters of a word,
is the same as a numbering of all its fields whose pairs join different points, the pair that
comes first being numbered first.  Its sign is the sign of the numbering.

## Main definitions

* `QuantisationTheory.BVBFV.numberingJoins`: the joins of a numbering.
* `QuantisationTheory.BVBFV.IsFaceNumbering`: the numberings of such subgraphs.

## Main results

* `QuantisationTheory.BVBFV.sum_doubleEdge_numberings`: **these subgraphs are summed by numberings.**
* `QuantisationTheory.BVBFV.sum_doubleEdge_eq`: the same for the forms of the edges.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n r : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ : Fin (0 + 2) → V.Monomial}

/-- Different vertices of two are exchanged. -/
theorem eq_rev_of_ne : ∀ a b : Fin (0 + 2), a ≠ b → a = b.rev := by decide

/-- A field is one of the fields at its vertex. -/
theorem exists_eq_slotVertex (h : PairSlot V G τ) : ∃ p, h = Sum.inl ⟨slotVertex h, p⟩ := by
  rcases h with ⟨d, p⟩ | g
  · exact ⟨p, rfl⟩
  · exact g.1.elim0

/-- The vertices of an edge, its head first. -/
def edgeEnds (h : PairSlot V G τ) : Fin (0 + 2) × Fin (0 + 2) :=
  (slotVertex h, (slotVertex h).rev)

/-- The ends of the edges of a subgraph of two points. -/
theorem edgeEnds_spec
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) :
    ∀ g ∈ (insertionList V G τ ([] : List (G.variables ι).Point)).filter (isInternalHead Q),
      (edgeEnds g).1 ≠ (edgeEnds g).2 ∧ ∃ a b, g = Sum.inl ⟨(edgeEnds g).1, a⟩ ∧
        Q g = some (Sum.inl ⟨(edgeEnds g).2, b⟩) := by
  intro g hg
  have hs := (List.mem_filter.1 hg).2
  simp only [isInternalHead, Bool.and_eq_true] at hs
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hs.1
  have hv := (hQ g g' hg').2.2
  rcases g with ⟨d, a⟩ | g
  swap
  · exact g.1.elim0
  rcases g' with ⟨d', b⟩ | g'
  swap
  · exact g'.1.elim0
  obtain rfl := eq_rev_of_ne d' d (hv _ _ rfl rfl).symm
  exact ⟨hv _ _ rfl rfl, a, b, rfl, hg'⟩

/-- A numbering of pairs that join different vertices. -/
def IsFaceNumbering (w : Fin r → ι ⊕ ι) (π : PairSlot V G τ ≃ Fin (4 + r)) : Prop :=
  IsPairNumbering w π ∧
    slotVertex (π.symm (Fin.castAdd r 1)) = (slotVertex (π.symm (Fin.castAdd r 0))).rev ∧
    slotVertex (π.symm (Fin.castAdd r 3)) = (slotVertex (π.symm (Fin.castAdd r 2))).rev

/-- The pair that stands first is numbered first. -/
def IsOrdered (π : PairSlot V G τ ≃ Fin (4 + r)) : Prop :=
  (π.symm (Fin.castAdd r 0)).position < (π.symm (Fin.castAdd r 2)).position

/-- The joins of a numbering. -/
def numberingJoins (π : PairSlot V G τ ≃ Fin (4 + r)) (h : PairSlot V G τ) :
    Option (PairSlot V G τ) :=
  Sum.elim (fun k => some (π.symm (Fin.castAdd r (![1, 0, 3, 2] k)))) (fun _ => none)
    (finSumFinEquiv.symm (π h))

theorem numberingJoins_pair (π : PairSlot V G τ ≃ Fin (4 + r)) (k : Fin 4) :
    numberingJoins π (π.symm (Fin.castAdd r k)) =
      some (π.symm (Fin.castAdd r (![1, 0, 3, 2] k))) := by
  simp [numberingJoins]

theorem numberingJoins_external (π : PairSlot V G τ ≃ Fin (4 + r)) (k : Fin r) :
    numberingJoins π (π.symm (Fin.natAdd 4 k)) = none := by
  simp [numberingJoins]

/-- The external fields are those numbered from four on. -/
theorem numberingJoins_eq_none_iff (π : PairSlot V G τ ≃ Fin (4 + r)) (h : PairSlot V G τ) :
    numberingJoins π h = none ↔ 4 ≤ (π h).1 := by
  obtain ⟨k, rfl⟩ := π.symm.surjective h
  induction k using Fin.addCases with
  | left k => simp [numberingJoins_pair]
  | right k => simp [numberingJoins_external]

variable {w : Fin r → ι ⊕ ι} {π : PairSlot V G τ ≃ Fin (4 + r)}

/-- They are a joining. -/
theorem isJoining_numberingJoins (hπ : IsFaceNumbering w π) :
    IsJoining V G τ ([] : List (G.variables ι).Point) (numberingJoins π) := by
  intro h h' hh
  obtain ⟨k, rfl⟩ := π.symm.surjective h
  induction k using Fin.addCases with
  | right k => rw [numberingJoins_external] at hh; cases hh
  | left k =>
    rw [numberingJoins_pair, Option.some.injEq] at hh
    subst hh
    refine ⟨?_, ?_, fun g g' hg hg' => ?_⟩
    · rw [numberingJoins_pair]
      fin_cases k <;> rfl
    · obtain ⟨⟨⟨i, h0, h1⟩, ⟨c, h2, h3⟩, -⟩, -⟩ := hπ
      fin_cases k
      · exact Or.inl ⟨i, h0, h1⟩
      · exact Or.inr ⟨i, h1, h0⟩
      · exact Or.inl ⟨c, h2, h3⟩
      · exact Or.inr ⟨c, h3, h2⟩
    · have e := congrArg slotVertex hg
      have e' := congrArg slotVertex hg'
      have hne : ∀ a : Fin (0 + 2), a ≠ a.rev := by decide
      have h01 := hπ.2.1
      have h23 := hπ.2.2
      intro he
      have e2 : slotVertex (π.symm (Fin.castAdd r k)) =
          slotVertex (π.symm (Fin.castAdd r (![1, 0, 3, 2] k))) := (e.trans he).trans e'.symm
      fin_cases k
      · exact hne _ (e2.trans h01)
      · exact hne _ (e2.symm.trans h01)
      · exact hne _ (e2.trans h23)
      · exact hne _ (e2.symm.trans h23)

/-- Their heads are the first fields of the two pairs. -/
theorem heads_numberingJoins_perm (hπ : IsFaceNumbering w π) :
    ((insertionList V G τ ([] : List (G.variables ι).Point)).filter
      (isInternalHead (numberingJoins π))).Perm
        [π.symm (Fin.castAdd r 0), π.symm (Fin.castAdd r 2)] := by
  obtain ⟨⟨i, h0, h1⟩, ⟨c, h2, h3⟩, -⟩ := hπ.1
  refine (List.perm_ext_iff_of_nodup (nodup_insertionList.filter _) ?_).2 fun h => ?_
  · simp [Fin.ext_iff]
  obtain ⟨k, rfl⟩ := π.symm.surjective h
  simp only [List.mem_filter, mem_insertionList, true_and, isInternalHead, Bool.and_eq_true,
    List.mem_cons, List.not_mem_nil, or_false, EmbeddingLike.apply_eq_iff_eq]
  induction k using Fin.addCases with
  | left k => fin_cases k <;> simp [numberingJoins_pair, h0, h1, h2, h3, Fin.ext_iff]
  | right k => simp [numberingJoins_external, Fin.ext_iff]; omega

/-- In order, if the pairs are. -/
theorem heads_numberingJoins (hπ : IsFaceNumbering w π) (ho : IsOrdered π) :
    (insertionList V G τ ([] : List (G.variables ι).Point)).filter
      (isInternalHead (numberingJoins π)) =
        [π.symm (Fin.castAdd r 0), π.symm (Fin.castAdd r 2)] :=
  List.Perm.eq_of_pairwise (le := fun a b : PairSlot V G τ => a.position < b.position)
    (fun _ _ _ _ h h' => absurd h' h.not_gt)
    (pairwise_position_insertionList.filter _) (List.pairwise_pair.2 ho)
    (heads_numberingJoins_perm hπ)

/-- The sign of the subgraph is the sign of the numbering. -/
theorem sortingSign_numberingJoins (hπ : IsFaceNumbering w π) (ho : IsOrdered π)
    {key : PairSlot V G τ → ℕ} (hkey : ∀ k, key (π.symm (Fin.natAdd 4 k)) = k.1) :
    sortingSign (actionOrder V G τ []
      (collapsedRank V G τ [] (numberingJoins π) key)) = pairNumberingSign π := by
  obtain ⟨⟨i, h0, h1⟩, ⟨c, h2, h3⟩, -⟩ := hπ.1
  set p0 := (π.symm (Fin.castAdd r 0)).position
  set p2 := (π.symm (Fin.castAdd r 2)).position
  set A := ∑ v, V.arity (τ v)
  have hA : p2 < A := by
    obtain ⟨a, ha⟩ := exists_eq_slotVertex (π.symm (Fin.castAdd r 2))
    simp only [p2, A]
    rw [ha]
    exact position_inl_lt_sum _
  let F : Fin (4 + r) → ℕ := Fin.append
    ![2 + 2 * p0, 2 + (2 * p0 + 1), 2 + 2 * p2, 2 + (2 * p2 + 1)] fun k => 2 + (2 * A + k.1)
  have hrank : ∀ h, collapsedRank V G τ [] (numberingJoins π) key h = F (π h) := by
    intro h
    obtain ⟨k, rfl⟩ := π.symm.surjective h
    rw [Equiv.apply_symm_apply]
    induction k using Fin.addCases with
    | left k =>
      simp only [collapsedRank, F, Fin.append_left]
      rw [numberingJoins_pair]
      fin_cases k <;> simp [h0, h1, h2, h3, p0, p2] <;> rfl
    | right k =>
      simp only [collapsedRank, F, Fin.append_right]
      rw [numberingJoins_external, hkey]
      show (0 + 2) + 0 + (2 * (A + 0) + k.1) = _
      omega
  have hord : p0 < p2 := ho
  have hmono : StrictMono F := by
    intro k l hkl
    induction k using Fin.addCases with
    | left k =>
      induction l using Fin.addCases with
      | left l =>
        simp only [F, Fin.append_left]
        have : k < l := hkl
        fin_cases k <;> fin_cases l <;> simp at this ⊢ <;> omega
      | right l =>
        simp only [F, Fin.append_left, Fin.append_right]
        fin_cases k <;> simp <;> omega
    | right k =>
      induction l using Fin.addCases with
      | left l =>
        have : 4 + k.1 < l.1 := hkl
        omega
      | right l =>
        simp only [F, Fin.append_right]
        have : 4 + k.1 < 4 + l.1 := hkl
        omega
  have h2le : ∀ k, 2 ≤ F k := fun k => by
    induction k using Fin.addCases with
    | left k => fin_cases k <;> simp [F]
    | right k => simp [F]
  rw [actionOrder_eq_keyed, pairNumberingSign_eq]
  refine sortingSign_congr_key _ _ fun a _ b _ => ?_
  rcases a with d | h <;> rcases b with d' | h' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, itemKey, hrank]
  · exact iff_of_true (by have := h2le (π h'); have := d.2; omega)
      (by have := d.2; omega)
  · exact iff_of_false (by have := h2le (π h); have := d'.2; omega)
      (by have := d'.2; omega)
  · rw [hmono.lt_iff_lt, Fin.lt_def]
    omega

variable [DecidableEq ι]

open Classical in
/-- **The subgraphs of two points with two edges, summed by numberings**, with any value `I` of
a subgraph. -/
theorem sum_doubleEdge_numberings (w : Fin r → ι ⊕ ι) (τ : Fin (0 + 2) → V.Monomial)
    (I : (PairSlot V G τ → Option (PairSlot V G τ)) → ℝ) :
    (∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        internalEdgeCount V G τ [] Q = 2),
      ∑ σ : {h // Q h = none} → Fin r,
        if Function.Bijective σ ∧ ∀ h, w (σ h) = h.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
              (((sortingSign (actionOrder V G τ []
                (collapsedRank V G τ [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (I Q : ℂ))
            (internalEdgeCount V G τ [] Q)
        else 0) =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ 2 *
        ((∑ π : PairSlot V G τ ≃ Fin (4 + r),
          if IsFaceNumbering w π ∧ IsOrdered π then
            signValue (pairNumberingSign π) * I (numberingJoins π)
          else 0 : ℝ) : ℂ)) 2 := by
  rw [← Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  symm
  let ext : ∀ π : PairSlot V G τ ≃ Fin (4 + r),
      {h // numberingJoins π h = none} → Fin r := fun π h =>
    ⟨(π h.1).1 - 4, by
      have := (numberingJoins_eq_none_iff π h.1).1 h.2
      have := (π h.1).2
      omega⟩
  have hext : ∀ (π : PairSlot V G τ ≃ Fin (4 + r)) k,
      ext π ⟨π.symm (Fin.natAdd 4 k), numberingJoins_external π k⟩ = k := fun π k =>
    Fin.ext (by simp [ext])
  have hext' : ∀ (π : PairSlot V G τ ≃ Fin (4 + r)) h,
      Fin.natAdd 4 (ext π h) = π h.1 := fun π h => Fin.ext (by
    have := (numberingJoins_eq_none_iff π h.1).1 h.2
    simp [ext]
    omega)
  refine Finset.sum_bij (fun π _ => (⟨numberingJoins π, ext π⟩ :
      Σ Q : PairSlot V G τ → Option (PairSlot V G τ), {h // Q h = none} → Fin r))
    (fun π hπ => ?_) (fun π hπ π' hπ' he => ?_) (fun z hz => ?_) fun π hπ => ?_
  · obtain ⟨hf, ho⟩ := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isJoining_numberingJoins hf, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨fun a b h => ?_, fun k => ⟨_, hext π k⟩⟩, fun h => ?_⟩⟩
    · rw [internalEdgeCount_eq_countP (isJoining_numberingJoins hf), heads_numberingJoins hf ho]
      rfl
    · exact Subtype.ext (π.injective ((hext' π a).symm.trans
        ((congrArg _ h).trans (hext' π b))))
    · rw [← hf.1.2.2 (ext π h), hext' π h, Equiv.symm_apply_apply]
  · obtain ⟨hf, ho⟩ := (Finset.mem_filter.1 hπ).2
    obtain ⟨hf', ho'⟩ := (Finset.mem_filter.1 hπ').2
    obtain ⟨hQ, hσ⟩ := Sigma.mk.inj he
    have hheads := congrArg (fun Q => (insertionList V G τ
      ([] : List (G.variables ι).Point)).filter (isInternalHead Q)) hQ
    simp only [heads_numberingJoins hf ho, heads_numberingJoins hf' ho', List.cons.injEq,
      and_true] at hheads
    refine Equiv.symm_bijective.injective (Equiv.ext fun k => ?_)
    induction k using Fin.addCases with
    | left k =>
      have hp := numberingJoins_pair π
      have hp' := numberingJoins_pair π'
      have h1 := (hp 0).symm.trans ((congrFun hQ _).trans (hheads.1 ▸ hp' 0))
      have h3 := (hp 2).symm.trans ((congrFun hQ _).trans (hheads.2 ▸ hp' 2))
      fin_cases k
      · exact hheads.1
      · exact Option.some.inj h1
      · exact hheads.2
      · exact Option.some.inj h3
    | right k =>
      have key : ∀ (Q' : PairSlot V G τ → Option (PairSlot V G τ))
          (σ' : {h // Q' h = none} → Fin r), numberingJoins π = Q' → HEq (ext π) σ' →
          ∀ h hh hh', ext π ⟨h, hh⟩ = σ' ⟨h, hh'⟩ := by
        rintro _ _ rfl hh h hh' hh''
        rw [eq_of_heq hh]
      have hnone := numberingJoins_external π' k
      have hnone' : numberingJoins π (π'.symm (Fin.natAdd 4 k)) = none :=
        (congrFun hQ _).trans hnone
      have h := hext' π ⟨_, hnone'⟩
      rw [key _ _ hQ hσ _ hnone' hnone, hext] at h
      exact (Equiv.symm_apply_eq _).2 h
  · obtain ⟨Q, σ⟩ := z
    obtain ⟨hQ, hσ⟩ := Finset.mem_sigma.1 hz
    simp only at hQ hσ
    obtain ⟨hj, hcount⟩ := (Finset.mem_filter.1 hQ).2
    obtain ⟨hbij, hfield⟩ := (Finset.mem_filter.1 hσ).2
    obtain ⟨g1, g2, hheads⟩ := List.length_eq_two.1
      ((internalEdgeCount_eq_countP hj).symm.trans hcount)
    have hmem : ∀ g, isInternalHead Q g = true ↔ g = g1 ∨ g = g2 := fun g => by
      have : g ∈ (insertionList V G τ ([] : List (G.variables ι).Point)).filter
          (isInternalHead Q) ↔ g = g1 ∨ g = g2 := by rw [hheads]; simp
      simpa [mem_insertionList] using this
    have hpos : g1.position < g2.position := by
      have hp := (pairwise_position_insertionList (V := V) (G := G) (τ := τ)
        (l := ([] : List (G.variables ι).Point))).filter (isInternalHead Q)
      rw [hheads] at hp
      exact List.rel_of_pairwise_cons hp (List.mem_singleton_self _)
    have hh1 := (hmem g1).2 (Or.inl rfl)
    have hh2 := (hmem g2).2 (Or.inr rfl)
    simp only [isInternalHead, Bool.and_eq_true] at hh1 hh2
    obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.1 hh1.1
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.1 hh2.1
    have hflip : ∀ {g g'}, Q g = some g' → g.field.isLeft = true → g'.field.isLeft = false ∧
        ∃ i, g.field = Sum.inl i ∧ g'.field = Sum.inr i := fun {g g'} h hl => by
      rcases (hj g g' h).2.1 with ⟨i, e, e'⟩ | ⟨i, e, e'⟩
      · exact ⟨by simp [e'], i, e, e'⟩
      · simp [e] at hl
    obtain ⟨hr1, i, hi, hi'⟩ := hflip hk1 hh1.2
    obtain ⟨hr2, c, hc, hc'⟩ := hflip hk2 hh2.2
    set e := Equiv.ofBijective σ hbij
    have hk1' := (hj _ _ hk1).1
    have hk2' := (hj _ _ hk2).1
    have hne12 : g1 ≠ g2 := fun h => lt_irrefl _ (h ▸ hpos)
    have hnek : k1 ≠ k2 := fun h => hne12 (Option.some.inj ((hk1'.symm.trans (h ▸ hk2'))))
    have hgk : ∀ {g k : PairSlot V G τ}, g.field.isLeft = true → k.field.isLeft = false → g ≠ k :=
      fun {g k} h h' he => by rw [he, h'] at h; cases h
    let f : Fin 4 ⊕ Fin r → PairSlot V G τ :=
      Sum.elim ![g1, k1, g2, k2] fun k => (e.symm k).1
    have hf : Function.Bijective f := by
      refine ⟨Function.Injective.sumElim (fun a b h => ?_)
        (Subtype.val_injective.comp e.symm.injective) fun a k h => ?_, fun h => ?_⟩
      · fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> exfalso <;> first
          | exact hne12 h
          | exact hne12 h.symm
          | exact hnek h
          | exact hnek h.symm
          | exact hgk hh1.2 hr1 h
          | exact hgk hh1.2 hr2 h
          | exact hgk hh2.2 hr1 h
          | exact hgk hh2.2 hr2 h
          | exact hgk hh1.2 hr1 h.symm
          | exact hgk hh1.2 hr2 h.symm
          | exact hgk hh2.2 hr1 h.symm
          | exact hgk hh2.2 hr2 h.symm
      · have hn := (e.symm k).2
        rw [← h] at hn
        fin_cases a <;> simp [hk1, hk2, hk1', hk2'] at hn
      · cases hh : Q h with
        | none => exact ⟨Sum.inr (e ⟨h, hh⟩), by simp [f]⟩
        | some h' =>
          rcases (hj h h' hh).2.1 with ⟨a, ea, ea'⟩ | ⟨a, ea, ea'⟩
          · rcases (hmem h).1 (by simp [isInternalHead, hh, ea]) with rfl | rfl
            · exact ⟨Sum.inl 0, rfl⟩
            · exact ⟨Sum.inl 2, rfl⟩
          · have hb := (hj h h' hh).1
            rcases (hmem h').1 (by simp [isInternalHead, hb, ea']) with rfl | rfl
            · exact ⟨Sum.inl 1, Option.some.inj (hk1.symm.trans hb)⟩
            · exact ⟨Sum.inl 3, Option.some.inj (hk2.symm.trans hb)⟩
    let π : PairSlot V G τ ≃ Fin (4 + r) :=
      (Equiv.ofBijective f hf).symm.trans finSumFinEquiv
    have hπp : ∀ k, π.symm (Fin.castAdd _ k) = ![g1, k1, g2, k2] k := fun k => by simp [π, f]
    have hπe : ∀ k, π.symm (Fin.natAdd 4 k) = (e.symm k).1 := fun k => by simp [π, f]
    have hvert : ∀ {g k}, Q g = some k → slotVertex k = (slotVertex g).rev := fun {g k} h => by
      obtain ⟨a, ha⟩ := exists_eq_slotVertex g
      obtain ⟨b, hb⟩ := exists_eq_slotVertex k
      exact eq_rev_of_ne _ _ fun he => (hj g k h).2.2 _ _ ha hb he.symm
    have hface : IsFaceNumbering w π := by
      refine ⟨⟨⟨i, ?_, ?_⟩, ⟨c, ?_, ?_⟩, fun k => ?_⟩, ?_, ?_⟩ <;>
        simp only [hπp, hπe, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hi
      · exact hi'
      · exact hc
      · exact hc'
      · rw [← hfield, show σ (e.symm k) = k from e.apply_symm_apply k]
      · exact hvert hk1
      · exact hvert hk2
    have hord : IsOrdered π := by
      simpa [IsOrdered, hπp] using hpos
    have hQeq : numberingJoins π = Q := by
      funext h
      obtain ⟨k, rfl⟩ := π.symm.surjective h
      induction k using Fin.addCases with
      | left k =>
        rw [numberingJoins_pair, hπp, hπp]
        fin_cases k <;> simp [hk1, hk2, hk1', hk2']
      | right k => rw [numberingJoins_external, hπe, (e.symm k).2]
    have heq : ∀ (Q' : PairSlot V G τ → Option (PairSlot V G τ))
        (σ' : {h // Q' h = none} → Fin r), numberingJoins π = Q' →
        (∀ h hh hh', ext π ⟨h, hh⟩ = σ' ⟨h, hh'⟩) →
        (⟨numberingJoins π, ext π⟩ :
          Σ Q : PairSlot V G τ → Option (PairSlot V G τ), {h // Q h = none} → Fin r) =
            ⟨Q', σ'⟩ := by
      rintro _ σ' rfl he
      exact Sigma.ext rfl (heq_of_eq (funext fun h => he h.1 h.2 h.2))
    refine ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, hface, hord⟩,
      heq Q σ hQeq fun h hh hh' => ?_⟩
    have hπh : π h = Fin.natAdd 4 (e ⟨h, hh'⟩) := by
      rw [← Equiv.eq_symm_apply, hπe, Equiv.symm_apply_apply]
    exact Fin.ext (by simp [ext, hπh, e])
  · obtain ⟨hf, ho⟩ := (Finset.mem_filter.1 hπ).2
    have hE : internalEdgeCount V G τ [] (numberingJoins π) = 2 := by
      rw [internalEdgeCount_eq_countP (isJoining_numberingJoins hf), heads_numberingJoins hf ho]
      rfl
    simp only [hE]
    rw [sortingSign_numberingJoins hf ho (fun k => by
      rw [dif_pos (numberingJoins_external π k), hext])]
    simp only [signValue]
    push_cast
    ring_nf

open Classical in
/-- The subgraphs of two points with two edges and the forms of their edges, by numberings. -/
theorem sum_doubleEdge_eq (w : List (ι ⊕ ι)) (x : P.M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (hα : IsEdgeLimit G x α)
    (τ : Fin (0 + 2) → V.Monomial) :
    (∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ ([] : List (G.variables ι).Point) Q ∧
        internalEdgeCount V G τ [] Q = 2),
      ∑ σ : {h // Q h = none} → Fin w.length,
        if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
          hbarMonomial
            (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
              (((sortingSign (actionOrder V G τ []
                (collapsedRank V G τ [] Q fun h =>
                  if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
              (hiddenFaceIntegral V G τ Q x v : ℂ))
            (internalEdgeCount V G τ [] Q)
        else 0) =
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ 2 *
        ((∑ π : PairSlot V G τ ≃ Fin (4 + w.length),
          if IsFaceNumbering w.get π ∧ IsOrdered π then
            signValue (pairNumberingSign π) * edgePairFace α
              [edgeEnds (π.symm (Fin.castAdd _ 0)), edgeEnds (π.symm (Fin.castAdd _ 2))] v
              (V.coeffAt (τ 0) x) (V.coeffAt (τ 1) x)
          else 0 : ℝ) : ℂ)) 2 := by
  rw [sum_doubleEdge_numberings w.get τ fun Q => hiddenFaceIntegral V G τ Q x v]
  refine congrArg (fun z : ℝ => hbarMonomial (_ * (z : ℂ)) 2) (Finset.sum_congr rfl fun π _ => ?_)
  split_ifs with h
  · rw [hiddenFaceIntegral_eq_edgeForms hx hα edgeEnds
      (edgeEnds_spec (isJoining_numberingJoins h.1)) v, heads_numberingJoins h.1 h.2]
    simp only [edgePairFace, edgePairValue, List.map_cons, List.map_nil]
  · rfl

end QuantisationTheory.BVBFV
