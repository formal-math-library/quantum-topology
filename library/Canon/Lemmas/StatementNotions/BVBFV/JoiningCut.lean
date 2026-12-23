/-
An edge struck out of the joinings of trivalent vertices.
-/
import Canon.Lemmas.StatementNotions.BVBFV.LabelledJoinings

/-!
# Striking out an edge

For split Chern-Simons theory with a unimodular pairing the sum over the joinings of trivalent
vertices with one of their edges struck out is, up to the factor `-i ħ`, the sum over the joinings
with two more external fields `A^i` and `B_i`.  The joinings with these two fields at one vertex
cancel in the sum over `i`.

## Main definitions

* `StatementNotions.BVBFV.putPair`: the fields `A^i` and `B_i` put at two places of a vertex.

## Main results

* `StatementNotions.BVBFV.sum_loops_eq_zero`: the two external fields at one vertex.
* `StatementNotions.BVBFV.joiningSum_sum_eraseIdx`: **the formula.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- A sum over the pairs `(s, i)` with `i` put into `s` vanishes if for each `s` the terms with
all `i` put into it add up to zero. -/
theorem sum_insert_eq_zero {S ι A : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    [AddCommMonoid A] (p : S → ι → S) (hp : ∀ s i j, p (p s i) j = p s j) (f : S → A)
    (hf : ∀ s, ∑ i, f (p s i) = 0) : ∑ i, ∑ s, (if p s i = s then f s else 0) = 0 := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · simp
  have h : ∀ i, ∑ s, (if p s i = s then f s else 0) =
      ∑ s, if p s i₀ = s then f (p s i) else 0 := fun i => by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun s => p s i₀) (fun s => p s i) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [hp]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : p s i₀ = s
  · simp only [hs, if_true, hf]
  · simp only [hs, if_false, Finset.sum_const_zero]

section Letters

/-- The three letters of a monomial. -/
def letters {X : Type} (t : X × X × X) : Fin 3 → X := ![t.1, t.2.1, t.2.2]

/-- The monomial with the given letters. -/
def ofLetters {X : Type} (f : Fin 3 → X) : X × X × X := (f 0, f 1, f 2)

/-- The letters of the monomial with the given letters. -/
theorem letters_ofLetters {X : Type} (f : Fin 3 → X) : letters (ofLetters f) = f := by
  funext r
  fin_cases r <;> rfl

variable {ι : Type} {k : ℕ} {v : Fin k} {p p' : Fin 3} {τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)}

/-- The monomials with `A^i` and `B_i` put at the places `p` and `p'` of the vertex `v`. -/
def putPair (v : Fin k) (p p' : Fin 3) (τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)) (i : ι) :
    Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι) :=
  update τ v (ofLetters (update (update (letters (τ v)) p (Sum.inl i)) p' (Sum.inr i)))

/-- The letters after the change. -/
theorem letters_putPair (i : ι) (u : Fin k) :
    letters (putPair v p p' τ i u) = if u = v then
      update (update (letters (τ v)) p (Sum.inl i)) p' (Sum.inr i) else letters (τ u) := by
  by_cases h : u = v
  · rw [if_pos h, putPair, h, update_self, letters_ofLetters]
  · rw [if_neg h, putPair, update_of_ne h]

/-- A second change undoes the first one. -/
theorem putPair_putPair (hp : p ≠ p') (i j : ι) :
    putPair v p p' (putPair v p p' τ i) j = putPair v p p' τ j := by
  rw [putPair, putPair, putPair, update_self, letters_ofLetters, update_idem]
  congr 2
  funext r
  by_cases h' : r = p'
  · rw [h', update_self, update_self]
  by_cases h : r = p
  · rw [h, update_of_ne hp, update_self, update_of_ne hp, update_self]
  rw [update_of_ne h', update_of_ne h, update_of_ne h', update_of_ne h, update_of_ne h',
    update_of_ne h]

/-- The monomials that have these fields already. -/
theorem putPair_eq_iff (hp : p ≠ p') (i : ι) : putPair v p p' τ i = τ ↔
    letters (τ v) p = Sum.inl i ∧ letters (τ v) p' = Sum.inr i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := letters_putPair (τ := τ) (v := v) (p := p) (p' := p') i v
    rw [h, if_pos rfl] at this
    rw [this, update_of_ne hp, update_self, update_self]
    exact ⟨rfl, rfl⟩
  · rw [putPair, ← h.1, update_eq_self, ← h.2, update_eq_self]
    exact update_eq_self v τ

end Letters

section Pairing

variable {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {B : LinearMap.BilinForm ℝ 𝔤} {e : Basis (ι ⊕ ι) ℝ 𝔤} {k : ℕ} {v : Fin k} {p p' : Fin 3}
  {τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)}

/-- **A unimodular pairing has no loops.** -/
theorem sum_pairing_eq_zero (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0) (hp : p ≠ p')
    (f : Fin 3 → ι ⊕ ι) :
    ∑ i, B (e (update (update f p (Sum.inl i)) p' (Sum.inr i) 0))
      ⁅e (update (update f p (Sum.inl i)) p' (Sum.inr i) 1),
        e (update (update f p (Sum.inl i)) p' (Sum.inr i) 2)⁆ = 0 := by
  have h1 : ∀ x y z : 𝔤, B x ⁅y, z⁆ = -B y ⁅x, z⁆ := fun x y z => by
    rw [← (hB x y z).2, ← lie_skew, map_neg, LinearMap.neg_apply, (hB y x z).2]
  have h2 : ∀ x y z : 𝔤, B x ⁅y, z⁆ = -B x ⁅z, y⁆ := fun x y z => by
    rw [← lie_skew, map_neg]
  fin_cases p <;> fin_cases p' <;> simp [update] at hp ⊢
  · exact hU _
  · simp only [fun x => h2 x (e (f 1)), Finset.sum_neg_distrib, hU, neg_zero]
  · simp only [fun i => h1 (e (Sum.inr i)), Finset.sum_neg_distrib, hU, neg_zero]
  · simp only [h1 (e (f 0)), fun x => h2 x (e (f 0)), neg_neg, hU]
  · simp only [fun x => h2 x (e (f 1)), fun i => h1 (e (Sum.inr i)), neg_neg, hU]
  · simp only [fun i => h2 (e (f 0)) (e (Sum.inr i)), h1 (e (f 0)), fun x => h2 x (e (f 0)),
      neg_neg, Finset.sum_neg_distrib, hU, neg_zero]

/-- The constants of trivalent vertices with a loop add up to zero. -/
theorem sum_prod_putPair_eq_zero
    (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0) (hp : p ≠ p') :
    ∑ i, ((List.finRange k).map fun u => 6⁻¹ * B (e (putPair v p p' τ i u).1)
      ⁅e (putPair v p p' τ i u).2.1, e (putPair v p p' τ i u).2.2⁆).prod = 0 := by
  simp only [← Fin.prod_univ_def]
  have h : ∀ i, ∏ u, 6⁻¹ * B (e (putPair v p p' τ i u).1)
      ⁅e (putPair v p p' τ i u).2.1, e (putPair v p p' τ i u).2.2⁆ =
      B (e (update (update (letters (τ v)) p (Sum.inl i)) p' (Sum.inr i) 0))
        ⁅e (update (update (letters (τ v)) p (Sum.inl i)) p' (Sum.inr i) 1),
          e (update (update (letters (τ v)) p (Sum.inl i)) p' (Sum.inr i) 2)⁆ *
        (6⁻¹ * ∏ u ∈ Finset.univ.erase v,
          6⁻¹ * B (e (τ u).1) ⁅e (τ u).2.1, e (τ u).2.2⁆) := fun i => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Finset.prod_congr rfl fun u hu => by
      rw [putPair, update_of_ne (Finset.ne_of_mem_erase hu)], putPair, update_self]
    simp only [ofLetters]
    ring
  simp only [h]
  rw [← Finset.sum_mul, sum_pairing_eq_zero hB hU hp, zero_mul]

end Pairing

section Trivalent

variable {P : PolarisedManifold 2} {ι : Type} {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤) (G : GaugeData 2 P.M P.N) {k N : ℕ}

/-- The insertions at `k` trivalent vertices. -/
abbrev TrivalentInsertion (ι : Type) (G : GaugeData 2 P.M P.N) (k : ℕ) : Type :=
  (Σ _ : Fin k, Fin 3) ⊕ (Σ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
    Fin (blockAt G ([] : List (G.variables ι).Point) b).2.length)

variable [Fintype ι]

/-- The fields at trivalent vertices. -/
def trivalentField (τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)) (g : TrivalentInsertion ι G k) :
    ι ⊕ ι :=
  HalfEdge.field (V := Interaction.splitChernSimons P.M B e) (G := G) (τ := τ) (l := []) g

variable {B e G} {τ τ' : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)} {v : Fin k} {p p' : Fin 3}
  {Q : TrivalentInsertion ι G k → Option (TrivalentInsertion ι G k)}

/-- The field at a place of a vertex. -/
theorem trivalentField_inl (u : Fin k) (r : Fin 3) :
    trivalentField B e G τ (Sum.inl ⟨u, r⟩) = letters (τ u) r :=
  rfl

/-- The fields at the other places are kept. -/
theorem trivalentField_putPair {i : ι} {g : TrivalentInsertion ι G k}
    (h : g ≠ Sum.inl ⟨v, p⟩) (h' : g ≠ Sum.inl ⟨v, p'⟩) :
    trivalentField B e G (putPair v p p' τ i) g = trivalentField B e G τ g := by
  rcases g with ⟨u, r⟩ | g
  · rw [trivalentField_inl, trivalentField_inl, letters_putPair]
    split_ifs with hu
    · subst hu
      rw [update_of_ne fun e => h' (by rw [e]), update_of_ne fun e => h (by rw [e])]
    · rfl
  · exact (g.1 : Fin 0).elim0

/-- Whether insertions form a joining depends on the joined fields alone. -/
theorem isJoining_congr
    (h : ∀ g, Q g ≠ none → trivalentField B e G τ g = trivalentField B e G τ' g)
    (hQ : IsJoining (Interaction.splitChernSimons P.M B e) G τ [] Q) :
    IsJoining (Interaction.splitChernSimons P.M B e) G τ' [] Q := fun g g' hg => by
  obtain ⟨hg', hf, hv⟩ := hQ g g' hg
  have h1 := h g fun h => Option.some_ne_none _ (hg.symm.trans h)
  have h2 := h g' fun h => Option.some_ne_none _ (hg'.symm.trans h)
  exact ⟨hg', hf.imp (fun ⟨i, hi⟩ => ⟨i, h1.symm.trans hi.1, h2.symm.trans hi.2⟩)
    fun ⟨i, hi⟩ => ⟨i, h1.symm.trans hi.1, h2.symm.trans hi.2⟩, hv⟩

/-- The edges depend on the joined fields alone. -/
theorem joinEdges_congr
    (h : ∀ g, Q g ≠ none → trivalentField B e G τ g = trivalentField B e G τ' g) :
    joinEdges (V := Interaction.splitChernSimons P.M B e) (G := G) τ Q =
      joinEdges (V := Interaction.splitChernSimons P.M B e) (G := G) τ' Q := by
  have h1 := joinEdges_eq (V := Interaction.splitChernSimons P.M B e) (τ := τ) (Q := Q)
  have h2 := joinEdges_eq (V := Interaction.splitChernSimons P.M B e) (τ := τ') (Q := Q)
  refine h1.trans (Eq.trans (List.filterMap_congr fun g _ => ?_) h2.symm)
  change (if (trivalentField B e G τ g).isLeft then (Q g).map _ else none) =
    (if (trivalentField B e G τ' g).isLeft then (Q g).map _ else none)
  cases hg : Q g with
  | none => exact (ite_self none).trans (ite_self none).symm
  | some g' =>
    exact congrArg (fun u : ι ⊕ ι => if u.isLeft then _ else none)
      (h g fun h => Option.some_ne_none _ (hg.symm.trans h))

/-- The weight depends on the joined fields alone. -/
theorem joiningWeight_congr {x : Fin N → TrivalentInsertion ι G k}
    (h : ∀ g, Q g ≠ none → trivalentField B e G τ g = trivalentField B e G τ' g) (r : ℝ) :
    joiningWeight (V := Interaction.splitChernSimons P.M B e) (τ := τ) Q x r =
      joiningWeight (V := Interaction.splitChernSimons P.M B e) (τ := τ') Q x r := by
  have hdeg : ∀ a : ι ⊕ ι, fieldDegree 2 a = 1 := by rintro (_ | _) <;> rfl
  have hpos : ∀ g : TrivalentInsertion ι G k,
      HalfEdge.position (V := Interaction.splitChernSimons P.M B e) (τ := τ) (l := []) g =
        HalfEdge.position (V := Interaction.splitChernSimons P.M B e) (τ := τ') (l := []) g := by
    rintro (g | g) <;> rfl
  have hrank : ∀ g,
      collapsedRank (Interaction.splitChernSimons P.M B e) G τ [] Q
          (extend x (fun c => c.1) 0) g =
        collapsedRank (Interaction.splitChernSimons P.M B e) G τ' [] Q
          (extend x (fun c => c.1) 0) g := fun g => by
    refine (collapsedRank_eq _ _ _).trans (Eq.trans ?_ (collapsedRank_eq _ _ _).symm)
    refine congrArg (k + _ + ·) ?_
    cases hg : Q g with
    | none => rfl
    | some g' =>
      have := congr (congr (congrArg
        (fun (u : ι ⊕ ι) a b => if u.isLeft then 2 * a else 2 * b + 1)
        (h g fun h => Option.some_ne_none _ (hg.symm.trans h))) (hpos g)) (hpos g')
      exact this
  have horder :
      actionOrder (Interaction.splitChernSimons P.M B e) G τ [] (collapsedRank
          (Interaction.splitChernSimons P.M B e) G τ [] Q (extend x (fun c => c.1) 0)) =
        actionOrder (Interaction.splitChernSimons P.M B e) G τ' [] (collapsedRank
          (Interaction.splitChernSimons P.M B e) G τ' [] Q (extend x (fun c => c.1) 0)) := by
    refine congrArg (· ++ _) (List.flatMap_congr fun v _ =>
      congrArg (List.cons _) (List.map_congr_left fun g _ => ?_))
    exact Prod.ext ((hdeg _).trans (hdeg _).symm) (hrank g)
  exact congrArg (fun s : ℤˣ => hbarMonomial (_ ^ _ * (((s : ℤˣ) : ℤ) : ℂ) * (r : ℂ)) _)
    (congrArg sortingSign horder)

open Classical in
/-- **Joinings with the last two external insertions at one vertex** cancel. -/
theorem sum_loops_eq_zero (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0) (w : Fin N → ι ⊕ ι)
    (F : List (Fin k × Fin k) → ℝ) :
    ∑ i, ∑ τ : Fin k → (Interaction.splitChernSimons P.M B e).Monomial,
      ∑ q ∈ Finset.univ.filter (fun q :
        (BulkInsertion (Interaction.splitChernSimons P.M B e) G τ →
          Option (BulkInsertion (Interaction.splitChernSimons P.M B e) G τ)) ×
            (Fin (N + 2) → BulkInsertion (Interaction.splitChernSimons P.M B e) G τ) =>
        IsLabelled (Fin.append w ![Sum.inl i, Sum.inr i]) q ∧
          insertionVertex (q.2 (Fin.natAdd N 0)) = insertionVertex (q.2 (Fin.natAdd N 1))),
        joiningWeight q.1 q.2 (((List.finRange k).map fun v =>
          6⁻¹ * B (e (τ v).1) ⁅e (τ v).2.1, e (τ v).2.2⁆).prod * F (joinEdges τ q.1)) = 0 := by
  let vertex (τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)) (g : TrivalentInsertion ι G k) : Fin k :=
    insertionVertex (V := Interaction.splitChernSimons P.M B e) (τ := τ) g
  let c (τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)) : ℝ := ((List.finRange k).map fun v =>
    6⁻¹ * B (e (τ v).1) ⁅e (τ v).2.1, e (τ v).2.2⁆).prod
  let T (τ : Fin k → (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι)) (i : ι)
      (q : (TrivalentInsertion ι G k → Option (TrivalentInsertion ι G k)) ×
        (Fin (N + 2) → TrivalentInsertion ι G k)) : LaurentPolynomial ℂ :=
    if IsLabelled (V := Interaction.splitChernSimons P.M B e) (τ := τ)
        (Fin.append w ![Sum.inl i, Sum.inr i]) q ∧
        vertex τ (q.2 (Fin.natAdd N 0)) = vertex τ (q.2 (Fin.natAdd N 1)) then
      joiningWeight (V := Interaction.splitChernSimons P.M B e) (τ := τ) q.1 q.2
        (c τ * F (joinEdges (V := Interaction.splitChernSimons P.M B e) τ q.1)) else 0
  suffices h : ∀ q, ∑ i, ∑ τ, T τ i q = 0 by
    simp only [Finset.sum_filter]
    change ∑ i, ∑ τ, ∑ q, T τ i q = 0
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_eq_zero fun q _ => h q
  rintro ⟨Q, x⟩
  have hinl : ∀ g : TrivalentInsertion ι G k, ∃ u r, g = Sum.inl ⟨u, r⟩ := by
    rintro (g | g)
    · exact ⟨g.1, g.2, rfl⟩
    · exact (g.1 : Fin 0).elim0
  obtain ⟨v, p, ha⟩ := hinl (x (Fin.natAdd N 0))
  obtain ⟨v', p', hb⟩ := hinl (x (Fin.natAdd N 1))
  by_cases hq : Enumerates x (fun g => Q g = none) ∧ v = v'
  swap
  · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun τ _ => if_neg fun h =>
      hq ⟨h.1.2.1, (congrArg (vertex τ) ha).symm.trans (h.2.trans (congrArg (vertex τ) hb))⟩
  obtain ⟨hx, rfl⟩ := hq
  have hp : p ≠ p' := fun h => absurd (hx.1 (ha.trans (by rw [h, hb]))) (by simp)
  have hfield : ∀ τ i g, g ≠ x (Fin.natAdd N 0) → g ≠ x (Fin.natAdd N 1) →
      trivalentField B e G (putPair v p p' τ i) g = trivalentField B e G τ g :=
    fun τ i g h h' => trivalentField_putPair (by rwa [← ha]) (by rwa [← hb])
  have hQ : ∀ τ i g, Q g ≠ none →
      trivalentField B e G (putPair v p p' τ i) g = trivalentField B e G τ g := fun τ i g hg =>
    hfield τ i g (fun h => hg ((hx.2 g).2 ⟨_, h.symm⟩)) fun h => hg ((hx.2 g).2 ⟨_, h.symm⟩)
  have hold : ∀ τ i a, trivalentField B e G (putPair v p p' τ i) (x (Fin.castAdd 2 a)) =
      trivalentField B e G τ (x (Fin.castAdd 2 a)) := fun τ i a => by
    refine hfield τ i _ (hx.1.ne fun h => ?_) (hx.1.ne fun h => ?_) <;>
      · have := congrArg Fin.val h
        have := a.2
        simp only [Fin.val_castAdd, Fin.val_natAdd] at *
        omega
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_)
    (sum_insert_eq_zero (putPair v p p') (fun τ i j => putPair_putPair hp i j) (fun τ =>
      if IsJoining (Interaction.splitChernSimons P.M B e) G τ [] Q ∧
          ∀ a : Fin N, trivalentField B e G τ (x (Fin.castAdd 2 a)) = w a then
        joiningWeight (V := Interaction.splitChernSimons P.M B e) (τ := τ) Q x
          (c τ * F (joinEdges (V := Interaction.splitChernSimons P.M B e) τ Q)) else 0)
      fun τ => ?_)
  · rw [← ite_and]
    refine if_congr ?_ rfl rfl
    rw [putPair_eq_iff hp]
    constructor
    · rintro ⟨⟨hJ, -, hw⟩, -⟩
      exact ⟨⟨(congrArg (trivalentField B e G τ) ha).symm.trans
          ((hw (Fin.natAdd N 0)).trans (Fin.append_right _ _ 0)),
        (congrArg (trivalentField B e G τ) hb).symm.trans
          ((hw (Fin.natAdd N 1)).trans (Fin.append_right _ _ 1))⟩, hJ,
        fun a => (hw (Fin.castAdd 2 a)).trans (Fin.append_left _ _ a)⟩
    · rintro ⟨⟨h0, h1⟩, hJ, hw⟩
      refine ⟨⟨hJ, hx, fun a => Fin.addCases (fun a => ?_) (fun a => ?_) a⟩,
        (congrArg (vertex τ) ha).trans (congrArg (vertex τ) hb).symm⟩
      · exact (hw a).trans (Fin.append_left _ _ a).symm
      · refine Eq.trans ?_ (Fin.append_right _ _ a).symm
        fin_cases a
        · exact (congrArg (trivalentField B e G τ) ha).trans h0
        · exact (congrArg (trivalentField B e G τ) hb).trans h1
  · by_cases h : IsJoining (Interaction.splitChernSimons P.M B e) G τ [] Q ∧
        ∀ a : Fin N, trivalentField B e G τ (x (Fin.castAdd 2 a)) = w a
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => (if_pos ⟨isJoining_congr
        (fun g hg => (hQ τ i g hg).symm) h.1, fun a => (hold τ i a).trans (h.2 a)⟩).trans
          ((joiningWeight_congr (hQ τ i) _).trans (congrArg (fun es => joiningWeight
            (V := Interaction.splitChernSimons P.M B e) (τ := τ) Q x
              (c (putPair v p p' τ i) * F es)) (joinEdges_congr (hQ τ i)))))
        ((joiningWeight_sum _ _).symm.trans ?_)
      rw [← Finset.sum_mul, sum_prod_putPair_eq_zero hB hU hp, zero_mul]
      exact joiningWeight_zero
    · exact Finset.sum_eq_zero fun i _ => if_neg fun h' =>
        h ⟨isJoining_congr (hQ τ i) h'.1, fun a => (hold τ i a).symm.trans (h'.2 a)⟩

end Trivalent

/-- **Striking out an edge makes two external fields.** -/
theorem joiningSum_sum_eraseIdx {j : ℕ} {P : PolarisedManifold 2} {ι : Type} [Fintype ι]
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : ∀ z : 𝔤, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0) (G : GaugeData 2 P.M P.N)
    (w : List (ι ⊕ ι)) (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    joiningSum (Interaction.splitChernSimons P.M B e) G
        (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) j w
        (fun es => ∑ k : Fin es.length, F (es.eraseIdx k)) =
      hbarMonomial (-Complex.I) 1 *
        ∑ i, joiningSum (Interaction.splitChernSimons P.M B e) G
          (fun t => 6⁻¹ * B (e t.1) ⁅e t.2.1, e t.2.2⁆) j (w ++ [Sum.inl i, Sum.inr i]) F := by
  classical
  have hw : ∀ (i : ι) (a : Fin (w ++ [Sum.inl i, Sum.inr i]).length),
      (w ++ [Sum.inl i, Sum.inr i]).get a =
        Fin.append w.get ![Sum.inl i, Sum.inr i] (Fin.cast (by simp) a) := fun i a => by
    have h : ∀ a : Fin (w.length + 2), Fin.append w.get ![Sum.inl i, Sum.inr i] a =
        (w ++ [Sum.inl i, Sum.inr i])[a.1]'(by simp) := fun a => by
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · rw [Fin.append_left]
        exact (List.getElem_append_left a.2).symm
      · rw [Fin.append_right]
        fin_cases a <;> simp
    exact (h (Fin.cast (by simp) a)).symm
  rw [joiningSum_eq _ rfl fun _ => rfl, Finset.sum_congr rfl fun i _ =>
    joiningSum_eq _ (by simp) (hw i) F]
  simp only [sum_labelled_eraseIdx]
  have hloop := sum_loops_eq_zero (G := G) hB hU w.get F
  have hsplit := fun (i : ι) (τ : Fin (j + 2) → (Interaction.splitChernSimons P.M B e).Monomial) =>
    Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun q :
      (BulkInsertion (Interaction.splitChernSimons P.M B e) G τ →
        Option (BulkInsertion (Interaction.splitChernSimons P.M B e) G τ)) ×
          (Fin (w.length + 2) → BulkInsertion (Interaction.splitChernSimons P.M B e) G τ) =>
        IsLabelled (Fin.append w.get ![Sum.inl i, Sum.inr i]) q)
      (fun q => insertionVertex (q.2 (Fin.natAdd w.length 0)) ≠
        insertionVertex (q.2 (Fin.natAdd w.length 1)))
      fun q => joiningWeight q.1 q.2 (((List.finRange (j + 2)).map fun v =>
        6⁻¹ * B (e (τ v).1) ⁅e (τ v).2.1, e (τ v).2.2⁆).prod * F (joinEdges τ q.1))
  simp only [Finset.filter_filter, not_not] at hsplit
  simp only [← hsplit, Finset.sum_add_distrib, hloop, add_zero, Finset.mul_sum]
  exact Finset.sum_comm

end StatementNotions.BVBFV

end
