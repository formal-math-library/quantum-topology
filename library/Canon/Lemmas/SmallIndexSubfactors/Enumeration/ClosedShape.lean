import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Closed
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.Subfactor.Gap.Graded

/-!
# Closed states and the shapes of uniqueness

A closed state gives the two principal graphs, their weights and the matching of duality, and
through the matching the twisted edges. So a labelling of two given shapes by the labels of the
state, which respects depths, stored edges and vertical edges, matches the lattice with the
shapes when their weights are eigenvectors, and gives the modulus.

## Main results

* `SmallIndexSubfactors.Enumeration.IsTruncationFrom.exists_isShapeMatching`: the matching.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap LambdaLattice

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {D : DepthMatching G G'}
  {lv : ℕ → List V} {lv' : ℕ → List V'} {s : List LevelUnits}

/-- The positions exchanged by units stay within the points written out. -/
theorem partner_lt {β : Type*} : ∀ (l : List (β ⊕ β × β)) (p : ℕ),
    p < (l.flatMap unitRows).length → partner l p < (l.flatMap unitRows).length
  | [], p, h => by simp at h
  | Sum.inl _ :: l, 0, _ => by simp [partner, unitRows]
  | Sum.inl _ :: l, p + 1, h => by
    simp only [List.flatMap_cons, unitRows, List.length_append, List.length_singleton] at h ⊢
    have := partner_lt l p (by omega)
    simp only [partner]
    omega
  | Sum.inr _ :: l, 0, _ => by simp [partner, unitRows]
  | Sum.inr _ :: l, 1, _ => by simp [partner, unitRows]
  | Sum.inr _ :: l, p + 2, h => by
    simp only [List.flatMap_cons, unitRows, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    have := partner_lt l p (by omega)
    simp only [partner]
    omega

/-- The image of a label under the involution of the state is a label, at the same depth. -/
theorem dualLabel_mem {units : LevelUnits → List (List ℕ ⊕ List ℕ × List ℕ)}
    {rows : LevelUnits → List (List ℕ)} {s : List LevelUnits}
    (h : ∀ u, units u = [] ∨ rows u = (units u).flatMap unitRows) {a : ℕ × ℕ}
    (ha : a ∈ pieceLabels (s.map rows)) :
    dualLabel units s a ∈ pieceLabels (s.map rows) := by
  obtain ⟨n, q⟩ := a
  cases n with
  | zero => exact ha
  | succ n =>
    obtain ⟨-, h2⟩ := mem_labelsFrom ha
    refine mem_labelsFrom_of_lt (Nat.zero_le _) ?_
    simp only [Nat.sub_zero, List.getD_cons_succ, dualLabel] at h2 ⊢
    have hn : n < s.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (by simp; omega)] at h2
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hn)] at h2 ⊢
    simp only [List.getElem_map] at h2 ⊢
    simp only [List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]
    rcases h s[n] with h0 | h0
    · rw [h0]
      exact h2
    · rw [h0] at h2 ⊢
      exact partner_lt _ _ h2

/-- The two graphs have the same labels at an odd depth. -/
theorem IsTruncationFrom.mem_pieceLabels_iff_of_odd (h : IsTruncationFrom D 0 lv lv' s)
    {a : ℕ × ℕ} (ha : Odd a.1) :
    a ∈ pieceLabels (s.map LevelUnits.rightRows) ↔
      a ∈ pieceLabels (s.map LevelUnits.leftRows) := by
  have key : ∀ (g g' : LevelUnits → List (List ℕ)),
      (∀ u : List (List ℕ × List ℕ), (g (.odd u)).length = (g' (.odd u)).length) →
      a ∈ pieceLabels (s.map g) → a ∈ pieceLabels (s.map g') := by
    intro g g' hgg hmem
    obtain ⟨-, h2⟩ := mem_labelsFrom hmem
    refine mem_labelsFrom_of_lt (Nat.zero_le _) ?_
    rw [Nat.sub_zero] at h2 ⊢
    obtain ⟨n, hn⟩ : ∃ n, a.1 = n + 1 := ⟨a.1 - 1, by obtain ⟨j, hj⟩ := ha; omega⟩
    rw [hn, List.getD_cons_succ] at h2 ⊢
    have hlt : n < s.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (by simp; omega)] at h2
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)] at h2 ⊢
    simp only [List.getElem_map] at h2 ⊢
    have hdesc := h.describes n hlt
    cases hu : s[n] with
    | odd u => rwa [hu, hgg u] at h2
    | even l r =>
      rw [hu] at hdesc
      obtain ⟨hev, -⟩ := hdesc
      rw [Nat.zero_add, ← hn] at hev
      exact absurd hev (Nat.not_even_iff_odd.2 ha)
  exact ⟨key _ _ fun u => by simp [LevelUnits.leftRows, LevelUnits.rightRows],
    key _ _ fun u => by simp [LevelUnits.leftRows, LevelUnits.rightRows]⟩

/-- The number of twisted edges between two labels that a state gives: from an odd depth of the
second graph the edges of the first graph between the matched labels, from an even one those of
the second. -/
def vertEntry (s : List LevelUnits) (w v : ℕ × ℕ) : ℕ :=
  if v.1 % 2 = 1 then
    if w.1 % 2 = 0 then
      pieceEntry (s.map LevelUnits.leftRows) v (dualLabel LevelUnits.leftUnits s w)
    else 0
  else
    if w.1 % 2 = 1 then
      pieceEntry (s.map LevelUnits.rightRows) (dualLabel LevelUnits.rightUnits s v) w
    else 0

/-- Outside consecutive depths there are no edges. -/
theorem wgraph_adj_eq_nearAdj {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (v w : L.PrincipalVertex) :
    L.wgraph.adj v w = nearAdj L.wgraph v w := by
  by_cases h : L.wgraph.depth w = L.wgraph.depth v + 1 ∨ L.wgraph.depth v = L.wgraph.depth w + 1
  · rw [nearAdj, if_pos h]
  · rw [nearAdj, if_neg h]
    rw [not_or] at h
    change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) = 0
    rw [if_neg (show ¬ w.1 = v.1 + 1 from h.1), if_neg (show ¬ v.1 = w.1 + 1 from h.2)]

/-- A labelling of a finite type by labels of a list without repetition, with as many elements,
is a bijection onto the positions. -/
theorem exists_equiv_getElem {α : Type*} [Fintype α] {l : List (ℕ × ℕ)} (σ : α → ℕ × ℕ)
    (hσ : Function.Injective σ) (hmem : ∀ a, σ a ∈ l) (hcard : Fintype.card α = l.length) :
    ∃ e : α ≃ Fin l.length, ∀ a, l[(e a : ℕ)] = σ a := by
  let e : α → Fin l.length := fun a => ⟨l.idxOf (σ a), List.idxOf_lt_length_of_mem (hmem a)⟩
  have he : ∀ a, l[(e a : ℕ)] = σ a := fun a => List.getElem_idxOf _
  have hinj : Function.Injective e := fun a b hab => hσ (by
    rw [← he a, ← he b]
    simp [hab])
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2
    ⟨hinj, by rw [hcard, Fintype.card_fin]⟩), he⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **A closed state gives a matching with given shapes.** Let a closed state be a truncation for
the matching that duality gives, and let the weights of two shapes, `1` at the bases, be
eigenvectors for `c`. Two labellings of the shapes by the labels of the state that respect depths,
stored edges and vertical edges give the modulus `c` and a matching of the lattice with the
shapes. -/
theorem IsTruncationFrom.exists_isShapeMatching (hst : L.IsStandard)
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (hT : endsEmpty (s.map LevelUnits.leftRows) = true)
    (hT' : endsEmpty (s.map LevelUnits.rightRows) = true)
    {A B : GradedShape} {R : VertShape A B} (σ : A.V → ℕ × ℕ) (τ : B.V → ℕ × ℕ)
    (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (hσmem : ∀ a, σ a ∈ pieceLabels (s.map LevelUnits.leftRows))
    (hτmem : ∀ c, τ c ∈ pieceLabels (s.map LevelUnits.rightRows))
    (hσcard : Fintype.card A.V = (pieceLabels (s.map LevelUnits.leftRows)).length)
    (hτcard : Fintype.card B.V = (pieceLabels (s.map LevelUnits.rightRows)).length)
    (hdepth : ∀ a, A.depth a = (σ a).1) (hdepth' : ∀ c, B.depth c = (τ c).1)
    (hadj : ∀ a b, pieceEntry (s.map LevelUnits.leftRows) (σ a) (σ b) =
      if A.adj a b then 1 else 0)
    (hadj' : ∀ c e, pieceEntry (s.map LevelUnits.rightRows) (τ c) (τ e) =
      if B.adj c e then 1 else 0)
    (hvert : ∀ a c, vertEntry s (σ a) (τ c) = if R.vadj a c then 1 else 0)
    {c₀ : ℝ} (hbase : A.weight A.base = 1) (hbase' : B.weight B.base = 1)
    (hsum : ∀ a, ∑ b, (if A.adj a b then A.weight b else 0) = c₀ * A.weight a)
    (hsum' : ∀ a, ∑ b, (if B.adj a b then B.weight b else 0) = c₀ * B.weight a) :
    L.modulus = c₀ ∧ ∃ f g, IsShapeMatching L A B R f g := by
  classical
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨f₀, f₀', hf, hf', hfd, hfd', hleft, hright, hacross⟩ :=
    h.exists_identification hG hG' hT hT'
  obtain ⟨e, he⟩ := exists_equiv_getElem σ hσ hσmem hσcard
  obtain ⟨e', he'⟩ := exists_equiv_getElem τ hτ hτmem hτcard
  have hweights : ∀ {V : Type _} {G : WGraph V}, G.IsGraded L.modulus → ∀ (S : GradedShape)
      (g : S.V ≃ V), (∀ a b, nearAdj G (g a) (g b) = if S.adj a b then 1 else 0) →
      (∀ a, G.depth (g a) = S.depth a) → S.weight S.base = 1 →
      (∀ a, ∑ b, (if S.adj a b then S.weight b else 0) = c₀ * S.weight a) →
      L.modulus = c₀ ∧ ∀ a, G.wt (g a) = S.weight a := by
    intro V G hGr S g hnear hdep hone heig
    refine eq_and_wt_eq_of_eigen hGr g S.weight_pos ?_ fun a => ?_
    · rw [show g.symm G.base = S.base from (Equiv.symm_apply_eq g).2
        (hGr.eq_base _ (by rw [hdep]; exact S.depth_base)).symm, hone]
    · refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (heig a)
      rw [hnear]
      split_ifs <;> simp
  have hn : ∀ a b, nearAdj L.wgraph (f₀ (e a)) (f₀ (e b)) = if A.adj a b then 1 else 0 :=
    fun a b => by rw [← hadj, hf, he, he]
  have hn' : ∀ a b, nearAdj L.dual.wgraph (f₀' (e' a)) (f₀' (e' b)) =
      if B.adj a b then 1 else 0 := fun a b => by rw [← hadj', hf', he', he']
  obtain ⟨hmod, hwt⟩ := hweights hG A (e.trans f₀) hn
    (fun a => by rw [Equiv.trans_apply, hfd, he, hdepth]) hbase hsum
  obtain ⟨-, hwt'⟩ := hweights hG' B (e'.trans f₀') hn'
    (fun a => by rw [Equiv.trans_apply, hfd', he', hdepth']) hbase' hsum'
  refine ⟨hmod, e.trans f₀, e'.trans f₀', ?_, ?_, hwt, ?_, ?_, hwt', ?_⟩
  · intro a
    rw [Equiv.trans_apply, hdepth, ← he a]
    exact hfd _
  · intro a b
    rw [wgraph_adj_eq_nearAdj]
    exact hn a b
  · intro c
    rw [Equiv.trans_apply, hdepth', ← he' c]
    exact hfd' _
  · intro c b
    rw [wgraph_adj_eq_nearAdj]
    exact hn' c b
  intro a c
  rw [← hvert]
  simp only [Equiv.trans_apply]
  -- the twisted edges through the matching
  have hw := hfd (e a)
  have hv := hfd' (e' c)
  rw [he] at hw
  rw [he'] at hv
  by_cases hodd : (τ c).1 % 2 = 1
  · rw [vertEntry, if_pos hodd]
    by_cases hev : (σ a).1 % 2 = 0
    · rw [if_pos hev]
      have hO : Odd (τ c).1 := Nat.odd_iff.2 hodd
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1
        ((h.mem_pieceLabels_iff_of_odd hO).1 (hτmem c))
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 (dualLabel_mem
        (units := LevelUnits.leftUnits) (rows := LevelUnits.leftRows)
        (fun u => by cases u <;> simp [LevelUnits.leftUnits, LevelUnits.leftRows]) (hσmem a))
      have h1 := hleft (e a) ⟨i, hi⟩ _ ⟨_, hw⟩ (Nat.even_iff.2 hev) rfl (by rw [he, hiv])
      have hj0 : L.wgraph.depth (f₀ ⟨j, hj⟩) = (τ c).1 := by
        rw [hfd]
        exact congrArg Prod.fst hjv
      have h2 := hacross ⟨j, hj⟩ (e' c) _ hO ⟨_, hj0⟩ rfl (by rw [he']; exact hjv)
      have h3 : ((depthMatching L hst).across _ hO).symm ⟨_, hv⟩ = ⟨_, hj0⟩ :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext h2.symm)
      rw [twistedAdj_eq_adj_matching hst hO (Nat.even_iff.2 hev) ⟨_, hv⟩ ⟨_, hw⟩, h3,
        h1, wgraph_adj_eq_nearAdj, hf, hjv, hiv]
    · rw [if_neg hev]
      exact twistedAdj_eq_zero L (by
        change ¬ L.wgraph.depth (f₀ (e a)) = L.dual.wgraph.depth (f₀' (e' c)) + 1; omega)
        (by change ¬ L.dual.wgraph.depth (f₀' (e' c)) = L.wgraph.depth (f₀ (e a)) + 1; omega)
  · rw [vertEntry, if_neg hodd]
    by_cases hwo : (σ a).1 % 2 = 1
    · rw [if_pos hwo]
      have hO : Odd (σ a).1 := Nat.odd_iff.2 hwo
      have hE : Even (τ c).1 := Nat.even_iff.2 (by omega)
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 (dualLabel_mem
        (units := LevelUnits.rightUnits) (rows := LevelUnits.rightRows)
        (fun u => by cases u <;> simp [LevelUnits.rightUnits, LevelUnits.rightRows]) (hτmem c))
      have h1 := hright (e' c) ⟨i, hi⟩ _ ⟨_, hv⟩ hE rfl (by rw [he', hiv])
      have hσ' : σ a ∈ pieceLabels (s.map LevelUnits.rightRows) :=
        (h.mem_pieceLabels_iff_of_odd hO).2 (hσmem a)
      obtain ⟨j', hj', hjv'⟩ := List.mem_iff_getElem.1 hσ'
      have h2 := hacross (e a) ⟨j', hj'⟩ _ hO ⟨_, hw⟩ rfl (by rw [he]; exact hjv'.symm)
      rw [twistedAdj_eq_dual_adj_matching hst hE hO ⟨_, hv⟩ ⟨_, hw⟩, h1, h2,
        wgraph_adj_eq_nearAdj, hf', hiv, hjv']
    · rw [if_neg hwo]
      exact twistedAdj_eq_zero L (by
        change ¬ L.wgraph.depth (f₀ (e a)) = L.dual.wgraph.depth (f₀' (e' c)) + 1; omega)
        (by change ¬ L.dual.wgraph.depth (f₀' (e' c)) = L.wgraph.depth (f₀ (e a)) + 1; omega)

end SmallIndexSubfactors.Enumeration
