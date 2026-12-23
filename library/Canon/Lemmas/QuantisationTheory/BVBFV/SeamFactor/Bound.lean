/-
Variables outside the components of one boundary vertex and its leaf are boundedly many.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.LeafPairs

/-!
# The bound on variables in no component

A residual coordinate in no component is carried at a bulk vertex or at a composite field of
another length than one, and the insertion of a field of one letter in no component is joined to
a bulk vertex or to a field of the other part of the boundary.  Hence, at each order in the
vertices, sums over such graphs vanish as soon as there are too many of these variables.

## Main definitions

* `QuantisationTheory.BVBFV.isResidualVariable`, `QuantisationTheory.BVBFV.isLetterVariable`
* `QuantisationTheory.BVBFV.compositeWeight`, `QuantisationTheory.BVBFV.sideWeight`
* `QuantisationTheory.BVBFV.maxArity`: the largest number of fields in a monomial.

## Main results

* `QuantisationTheory.BVBFV.coeff_markedSum_eq_zero_of_residual`
* `QuantisationTheory.BVBFV.coeff_markedSum_eq_zero_of_letter`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The variable is a residual coordinate. -/
def isResidualVariable (x : (G.variables ι).Point) : Bool :=
  (CompositeIndex.block? x.1).isNone

/-- The variable is a field of one letter in the given part of the boundary. -/
def isLetterVariable (inA : Bool) (x : (G.variables ι).Point) : Bool :=
  match CompositeIndex.block? x.1 with
  | some (b, I) => decide (b = inA ∧ I.length = 1)
  | none => false

/-- The number of letters of a composite field of another length than one. -/
def compositeWeight (x : (G.variables ι).Point) : ℕ :=
  match CompositeIndex.block? x.1 with
  | some (_, I) => if I.length = 1 then 0 else I.length
  | none => 0

/-- The number of letters of a field in the given part of the boundary. -/
def sideWeight (inA : Bool) (x : (G.variables ι).Point) : ℕ :=
  match CompositeIndex.block? x.1 with
  | some (b, I) => if b = inA then I.length else 0
  | none => 0

variable (V) in
/-- The largest number of fields in a monomial. -/
def maxArity : ℕ :=
  Finset.univ.sup V.arity

/-- The vertices of a graph of order `K` have at most `K` times as many fields. -/
theorem sum_arity_le {K : ℕ} (τ : Fin K → V.Monomial) :
    ∑ v, V.arity (τ v) ≤ K * maxArity V :=
  (Finset.sum_le_card_nsmul _ _ _ fun v _ =>
    Finset.le_sup (f := V.arity) (Finset.mem_univ (τ v))).trans (by simp [maxArity])

/-- A sum over the boundary vertices is at most the sum over the variables. -/
theorem sum_boundaryPositions_le (l : List (G.variables ι).Point)
    (f : (G.variables ι).Point → ℕ) :
    ∑ b : Fin (boundaryCount G l), f (l.get ((boundaryPositions G l).get b)) ≤ (l.map f).sum := by
  classical
  have hinj : Injective (boundaryPositions G l).get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
  refine le_of_eq_of_le (Finset.sum_image (f := fun a => f (l.get a)) fun b _ b' _ h => hinj h).symm
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq ?_)
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun j h1 h2 => by simp)

/-- The number of positions with a property is a count. -/
theorem card_filter_get {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun a : Fin l.length => p (l.get a)).card = l.countP p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show (Finset.univ.filter fun a : Fin (l.length + 1) => p ((x :: l).get a) = true).card = _
    rw [Fin.card_filter_univ_succ']
    simp only [List.get_eq_getElem, List.countP_cons, Fin.val_succ,
      List.getElem_cons_succ, Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih, add_comm]
    exact congrArg _ (ite_congr rfl (fun _ => rfl) fun _ => rfl)

section Count

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {m : Fin l.length → PairMark}

/-- The block of a boundary variable in the list of vertices. -/
theorem exists_vertex {a : Fin l.length} {b : Bool} {I : List ι}
    (h : CompositeIndex.block? (l.get a).1 = some (b, I)) :
    ∃ v, (boundaryPositions G l).get v = a ∧ blockAt G l v = (b, I) := by
  have hmem : a ∈ boundaryPositions G l := List.mem_filter.2 ⟨List.mem_finRange a, by
    show (CompositeIndex.block? (l.get a).1).isSome = true
    rw [h]
    rfl⟩
  obtain ⟨v, hv⟩ := List.mem_iff_get.1 hmem
  refine ⟨v, hv, ?_⟩
  unfold blockAt
  rw [hv, h]
  rfl

/-- **The residual coordinates in no component** are at most as many as the fields at bulk
vertices and the letters of composite fields of other lengths. -/
theorem card_single_residual_le (hP : IsGraph V G τ l P) (hR : RespectsMarks m P) :
    (Finset.univ.filter fun a => m a = PairMark.single ∧ isResidualVariable (l.get a)).card ≤
      ∑ v, V.arity (τ v) + (l.map compositeWeight).sum := by
  classical
  set S : Finset (HalfEdge V G τ l) := (Finset.univ : Finset (Σ v : Fin k, Fin (V.arity (τ v)))).disjSum
    ((Finset.univ.filter fun b => (blockAt G l b).2.length ≠ 1).sigma fun _ => Finset.univ)
    with hS
  set f : Fin l.length → Option (HalfEdge V G τ l) := fun a =>
    if h : ∃ g, P g = Sum.inr a then some h.choose else none with hf
  have hmem : ∀ a, m a = PairMark.single → isResidualVariable (l.get a) →
      ∃ g ∈ S, P g = Sum.inr a ∧ f a = some g := fun a ha hres => by
    have hex : ∃ g, P g = Sum.inr a :=
      (hP.2.2 a (by simpa [isResidualVariable, Option.isNone_iff_eq_none] using hres)).exists
    refine ⟨hex.choose, ?_, hex.choose_spec, dif_pos hex⟩
    rcases hg : hex.choose with g | ⟨b, p⟩
    · simp [hS]
    · simp only [hS, Finset.inr_mem_disjSum, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
      intro h1
      exact (hR a).1 ha ((boundaryPositions G l).get b)
        (Or.inl ⟨b, p, h1, hg ▸ hex.choose_spec, rfl⟩)
  have hcard : S.card ≤ ∑ v, V.arity (τ v) + (l.map compositeWeight).sum := by
    rw [hS, Finset.card_disjSum, Finset.card_sigma, Finset.card_univ, Fintype.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    refine Nat.add_le_add_left (le_of_eq_of_le ?_ (sum_boundaryPositions_le l compositeWeight)) _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨⟨c, I⟩, hI⟩ := Option.isSome_iff_exists.1 (isSome_block_boundaryPositions b)
    unfold blockAt compositeWeight
    rw [hI]
    simp [ite_not]
  refine le_trans ((Finset.card_le_card_of_injOn f (fun a ha => ?_) fun a ha a' ha' h => ?_).trans_eq
    (Finset.card_map ⟨some, Option.some_injective _⟩)) hcard
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨g, hg, -, he⟩ := hmem a h1 h2
    exact Finset.mem_map.2 ⟨g, hg, he.symm⟩
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 ha').2
    obtain ⟨g, -, hg, he⟩ := hmem a h1 h2
    obtain ⟨g', -, hg', he'⟩ := hmem a' h1' h2'
    rw [he, he', Option.some_inj] at h
    subst h
    exact Sum.inr_injective (hg.symm.trans hg')

/-- **The fields of one letter in no component** are at most as many as the fields at bulk
vertices and the letters in the other part of the boundary. -/
theorem card_single_letter_le (hP : IsGraph V G τ l P) (hR : RespectsMarks m P) (inA : Bool) :
    (Finset.univ.filter fun a => m a = PairMark.single ∧ isLetterVariable inA (l.get a)).card ≤
      ∑ v, V.arity (τ v) + (l.map (sideWeight (!inA))).sum := by
  classical
  set S : Finset (HalfEdge V G τ l) := (Finset.univ : Finset (Σ v : Fin k, Fin (V.arity (τ v)))).disjSum
    ((Finset.univ.filter fun b => (blockAt G l b).1 = !inA).sigma fun _ => Finset.univ) with hS
  set f : Fin l.length → Option (HalfEdge V G τ l) := fun a =>
    if h : ∃ (b : _) (p : Fin (blockAt G l b).2.length) (g : HalfEdge V G τ l),
        (boundaryPositions G l).get b = a ∧ P (Sum.inr ⟨b, p⟩) = Sum.inl g then
      some h.choose_spec.choose_spec.choose else none with hf
  have hmem : ∀ a, m a = PairMark.single → isLetterVariable inA (l.get a) →
      ∃ b, ∃ p : Fin (blockAt G l b).2.length, ∃ g ∈ S, (boundaryPositions G l).get b = a ∧
        P (Sum.inr ⟨b, p⟩) = Sum.inl g ∧ f a = some g ∧ (blockAt G l b).2.length = 1 := by
    intro a ha hlet
    obtain ⟨c, I, hI, rfl, hlen⟩ :
        ∃ c I, CompositeIndex.block? (l.get a).1 = some (c, I) ∧ c = inA ∧ I.length = 1 := by
      unfold isLetterVariable at hlet
      split at hlet
      next c I h => exact ⟨c, I, h, of_decide_eq_true hlet⟩
      next => simp at hlet
    obtain ⟨v, hv, hblk⟩ := exists_vertex hI
    have hv1 : (blockAt G l v).2.length = 1 := by rw [hblk]; exact hlen
    have p0 : Fin (blockAt G l v).2.length := ⟨0, by omega⟩
    have hex : ∃ (b : _) (p : Fin (blockAt G l b).2.length) (g : HalfEdge V G τ l),
        (boundaryPositions G l).get b = a ∧ P (Sum.inr ⟨b, p⟩) = Sum.inl g := by
      rcases hu : P (Sum.inr ⟨v, p0⟩) with u | u
      · exact ⟨v, p0, u, hv, hu⟩
      · exact absurd (Or.inr ⟨v, p0, hv1, hu, hv⟩) ((hR a).1 ha u)
    have hinj : Injective (boundaryPositions G l).get :=
      List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
    have hprop : ∀ b (p : Fin (blockAt G l b).2.length) g, (boundaryPositions G l).get b = a →
        P (Sum.inr ⟨b, p⟩) = Sum.inl g → g ∈ S ∧ (blockAt G l b).2.length = 1 := fun b p g hb hg => by
      obtain rfl : b = v := hinj (hb.trans hv.symm)
      refine ⟨?_, hv1⟩
      rcases g with g | ⟨b', p'⟩
      · simp [hS]
      · simp only [hS, Finset.inr_mem_disjSum, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true]
        have hc1 : (blockAt G l b).1 = c := congrArg Prod.fst hblk
        obtain ⟨⟨i, e1, e2⟩ | ⟨i, e1, e2⟩, -⟩ := (hP.1 _ _ hg).2 <;>
          simp only [HalfEdge.field, hc1] at e1 e2 <;>
          cases hc : (blockAt G l b').1 <;> rw [hc] at e2 <;> cases c <;>
          first | rfl | (simp at e1; done) | simp at e2
    obtain ⟨hb, hg⟩ := hex.choose_spec.choose_spec.choose_spec
    obtain ⟨hgS, h1⟩ := hprop _ _ _ hb hg
    exact ⟨_, _, _, hgS, hb, hg, dif_pos hex, h1⟩
  have hcard : S.card ≤ ∑ v, V.arity (τ v) + (l.map (sideWeight (!inA))).sum := by
    rw [hS, Finset.card_disjSum, Finset.card_sigma, Finset.card_univ, Fintype.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    refine Nat.add_le_add_left (le_of_eq_of_le ?_ (sum_boundaryPositions_le l _)) _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨⟨c, I⟩, hI⟩ := Option.isSome_iff_exists.1 (isSome_block_boundaryPositions b)
    unfold blockAt sideWeight
    rw [hI]
    simp
  refine le_trans ((Finset.card_le_card_of_injOn f (fun a ha => ?_) fun a ha a' ha' h => ?_).trans_eq
    (Finset.card_map ⟨some, Option.some_injective _⟩)) hcard
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨b, p, g, hg, -, -, he, -⟩ := hmem a h1 h2
    exact Finset.mem_map.2 ⟨g, hg, he.symm⟩
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 ha').2
    obtain ⟨b, p, g, -, hb, hg, he, -⟩ := hmem a h1 h2
    obtain ⟨b', p', g', -, hb', hg', he', -⟩ := hmem a' h1' h2'
    rw [he, he', Option.some_inj] at h
    subst h
    have e := (hP.1 _ _ hg).1.symm.trans (hP.1 _ _ hg').1
    simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq] at e
    rw [← hb, ← hb', e.1]

end Count

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- A marked sum vanishes at an order when no graph respects its marks. -/
theorem coeff_markedSum_eq_zero {K : ℕ} (ys l : List (G.variables ι).Point)
    (p : (G.variables ι).Point → Bool) (w : (G.variables ι).Point → ℕ)
    (hle : ∀ {k : ℕ} {τ : Fin k → V.Monomial} {L : List (G.variables ι).Point}
      {P : HalfEdge V G τ L → HalfEdge V G τ L ⊕ Fin L.length} {m : Fin L.length → PairMark},
      IsGraph V G τ L P → RespectsMarks m P →
        (Finset.univ.filter fun a => m a = PairMark.single ∧ p (L.get a)).card ≤
          ∑ v, V.arity (τ v) + (L.map w).sum)
    (h : K * maxArity V + ((ys ++ l).map w).sum < ys.countP p) :
    PowerSeries.coeff K (markedSum oM oN V ys l) = 0 := by
  classical
  set L := ys.map (·, PairMark.single) ++ l.map (·, PairMark.free) with hL
  rw [markedSum, ← hL, seamMarked, markedState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  exfalso
  obtain ⟨hP, hR⟩ := (Finset.mem_filter.1 hP).2
  have h1 := hle hP hR
  have h2 := sum_arity_le (V := V) τ
  have hmap : L.map Prod.fst = ys ++ l := by simp [hL, Function.comp_def]
  have hw : ((L.map Prod.fst).map w).sum = ((ys ++ l).map w).sum := by rw [hmap]
  have h3 : ys.countP p ≤ (Finset.univ.filter fun a : Fin (L.map Prod.fst).length =>
      (L.get (Fin.cast (List.length_map _) a)).2 = PairMark.single ∧
        p ((L.map Prod.fst).get a)).card := by
    rw [← card_filter_get]
    refine Finset.card_le_card_of_injOn
      (fun a => ⟨a.1, by simp [hL]; omega⟩) (fun a ha => ?_) fun a _ a' _ e => Fin.ext (by simpa using e)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [hL]
    · simpa [hL] using (Finset.mem_filter.1 ha).2
  omega

/-- **Too many single residual coordinates.** -/
theorem coeff_markedSum_eq_zero_of_residual {K : ℕ} (ys l : List (G.variables ι).Point)
    (h : K * maxArity V + ((ys ++ l).map compositeWeight).sum < ys.countP isResidualVariable) :
    PowerSeries.coeff K (markedSum oM oN V ys l) = 0 :=
  coeff_markedSum_eq_zero ys l _ _ card_single_residual_le h

/-- **Too many single fields of one letter in one part of the boundary.** -/
theorem coeff_markedSum_eq_zero_of_letter {K : ℕ} (inA : Bool)
    (ys l : List (G.variables ι).Point)
    (h : K * maxArity V + ((ys ++ l).map (sideWeight (!inA))).sum <
      ys.countP (isLetterVariable inA)) :
    PowerSeries.coeff K (markedSum oM oN V ys l) = 0 :=
  coeff_markedSum_eq_zero ys l _ _ (fun hP hR => card_single_letter_le hP hR inA) h

end QuantisationTheory.BVBFV
