import Canon.Other.Proofs.Lemmas.Combinatorics.MapUnivEquiv
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Diagrams read off from their labellings

A labelling of the ends of a diagram which is constant on edges and different on different edges
leaves behind the multiset of label triples at the internal vertices, the words of labels along the
skeleton and the multiset of coloured labels at the legs. These data give back the diagram up to
isomorphism, and they are the exponent of one monomial of the universal weight system. The class
of the diagram, weighted by the number of such labellings, is the functional that inverts the
weight system.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

/-- Three labels at each internal vertex, a word of labels on each component of the skeleton and
coloured labels at the legs. -/
structure LabelKey (X : Skeleton) (C β : Type*) where
  /-- The triples of labels at the internal vertices. -/
  triples : Multiset (β × β × β)
  /-- The labels along each component of the skeleton. -/
  words : X.Component → List β
  /-- The colours and labels of the legs. -/
  legs : Multiset (C × β)

variable {X : Skeleton} {C : Type*} {β : Type*}

/-- The three labels of a triple. -/
def endLabels (t : β × β × β) : Multiset β := {t.1, t.2.1, t.2.2}

namespace LabelKey

/-- All the labels, one for each end. -/
def labels (K : LabelKey X C β) : Multiset β :=
  (K.triples.map endLabels).sum + ∑ x, (K.words x : Multiset β) + K.legs.map Prod.snd

/-- The number of vertices of all kinds. -/
def size (K : LabelKey X C β) : ℕ :=
  K.triples.card + ∑ x, (K.words x).length + K.legs.card

open scoped Classical in
/-- Every label that occurs does so twice and there are `2 d` vertices. -/
structure IsValid (K : LabelKey X C β) (d : ℕ) : Prop where
  size_eq : K.size = 2 * d
  count_eq : ∀ a ∈ K.labels, K.labels.count a = 2

end LabelKey

namespace JacobiDiagram

/-- The labels at the three ends of an internal vertex. -/
def tripleAt {D : JacobiDiagram X C} (ℓ : D.Ends → β) (w : Fin D.numVertices) : β × β × β :=
  (ℓ (vertexEnd w 0), ℓ (vertexEnd w 1), ℓ (vertexEnd w 2))

/-- The labelling `ℓ` of `D` gives distinct labels to the edges and leaves the data `K`. -/
structure HasLabelKey (D : JacobiDiagram X C) (ℓ : D.Ends → β) (K : LabelKey X C β) : Prop where
  eq_iff : ∀ a b, ℓ a = ℓ b ↔ a = b ∨ D.mate a = b
  triples_eq : K.triples = Finset.univ.val.map (tripleAt ℓ)
  words_eq : ∀ x, K.words x = List.ofFn fun p => ℓ (pointEnd x p)
  legs_eq : K.legs = Finset.univ.val.map fun j => (D.colour j, ℓ (legEnd j))

end JacobiDiagram

/-- The multiset of values of a family is the sum of their singletons. -/
theorem map_univ_eq_sum {ι γ : Type*} [Fintype ι] (f : ι → γ) :
    Finset.univ.val.map f = ∑ i, ({f i} : Multiset γ) := by
  rw [← Finset.sum_map_val]
  exact ((Multiset.map_map (fun c : γ => ({c} : Multiset γ)) f _).symm ▸
    Multiset.sum_map_singleton (Finset.univ.val.map f)).symm

/-- An index for each of two values in the multiset of values of a family. -/
theorem exists_of_map_univ_eq_cons {ι γ : Type*} [Fintype ι] {f : ι → γ} {a : γ}
    {s : Multiset γ} (h : Finset.univ.val.map f = a ::ₘ s) :
    ∃ i, f i = a ∧ ∀ t, Finset.univ.val = i ::ₘ t → t.map f = s := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (h ▸ Multiset.mem_cons_self a s)
  refine ⟨i, hi, fun t ht => ?_⟩
  rwa [ht, Multiset.map_cons, hi, Multiset.cons_inj_right] at h

namespace JacobiDiagram

/-- The data that a labelling leaves. -/
def labelKey (D : JacobiDiagram X C) (ℓ : D.Ends → β) : LabelKey X C β where
  triples := Finset.univ.val.map (tripleAt ℓ)
  words x := List.ofFn fun p => ℓ (pointEnd x p)
  legs := Finset.univ.val.map fun j => (D.colour j, ℓ (legEnd j))

/-- The labels of the data of a labelling are those of all ends. -/
theorem labels_labelKey (D : JacobiDiagram X C) (ℓ : D.Ends → β) :
    (D.labelKey ℓ).labels = Finset.univ.val.map ℓ := by
  rw [map_univ_eq_sum ℓ, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma, ← add_assoc, LabelKey.labels, labelKey, Multiset.map_map,
    Multiset.map_map, Finset.sum_map_val]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
    (Finset.sum_congr rfl fun x _ => ?_)) (map_univ_eq_sum _)
  · rw [Fin.sum_univ_three]
    simp [endLabels, tripleAt]
  · rw [← Fin.univ_val_map, map_univ_eq_sum]

/-- The number of vertices is twice the degree. -/
theorem size_labelKey (D : JacobiDiagram X C) (ℓ : D.Ends → β) :
    (D.labelKey ℓ).size = 2 * D.degree := by
  rw [LabelKey.size, two_mul_degree]
  simp [labelKey]

end JacobiDiagram

namespace JacobiDiagram.HasLabelKey

variable {D D' : JacobiDiagram X C} {ℓ : D.Ends → β} {ℓ' : D'.Ends → β} {K : LabelKey X C β}

/-- The data are those of the labelling. -/
theorem eq_labelKey (h : D.HasLabelKey ℓ K) : K = D.labelKey ℓ := by
  obtain ⟨ts, ws, ls⟩ := K
  obtain ⟨-, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h3
  rw [funext h2]
  rfl

/-- The labels are those of all ends. -/
theorem labels_eq (h : D.HasLabelKey ℓ K) : K.labels = Finset.univ.val.map ℓ := by
  rw [h.eq_labelKey, labels_labelKey]

/-- The number of vertices is twice the degree. -/
theorem size_eq (h : D.HasLabelKey ℓ K) : K.size = 2 * D.degree := by
  rw [h.eq_labelKey, size_labelKey]

open scoped Classical in
/-- Each label that occurs does so at the two ends of one edge. -/
theorem count_eq (h : D.HasLabelKey ℓ K) : ∀ a ∈ K.labels, K.labels.count a = 2 := by
  rw [h.labels_eq]
  intro a ha
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 ha
  rw [Multiset.count_map]
  show (Finset.univ.filter fun b => ℓ e = ℓ b).card = 2
  have : (Finset.univ.filter fun b => ℓ e = ℓ b) = {e, D.mate e} := by
    ext b
    simp [h.eq_iff, eq_comm]
  exact (congrArg Finset.card this).trans (Finset.card_pair (D.mate_ne e).symm)

/-- The data of a labelling are valid in the degree of the diagram. -/
theorem isValid (h : D.HasLabelKey ℓ K) {d : ℕ} (hd : D.degree = d) : K.IsValid d :=
  ⟨hd ▸ h.size_eq, h.count_eq⟩

/-- The data determine the diagram. -/
theorem nonempty_iso (h : D.HasLabelKey ℓ K) (h' : D'.HasLabelKey ℓ' K) :
    Nonempty (D.Iso D') := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq (h.triples_eq.symm.trans h'.triples_eq)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_map_univ_eq (h.legs_eq.symm.trans h'.legs_eq)
  have hk : D.numPoints = D'.numPoints := funext fun x => by
    simpa [h.words_eq x] using congrArg List.length (h'.words_eq x)
  have key : ∀ a : D.Ends, ℓ' (relabelEnd σ 0 hk
      (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) τ a) = ℓ a := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · have hw := hσ w
      simp only [tripleAt, Prod.mk.injEq] at hw
      simp only [relabelEnd, Sum.map_inl, Pi.zero_apply, add_zero]
      fin_cases i
      exacts [hw.1, hw.2.1, hw.2.2]
    · simp only [relabelEnd, Sum.map_inr, Sum.map_inl, Equiv.Perm.coe_one, id_eq]
      have hx := h.words_eq x ▸ h'.words_eq x
      have := List.getElem_of_eq hx (i := p) (by simp)
      simp only [List.getElem_ofFn] at this
      exact this.symm
    · exact (Prod.mk.injEq _ _ _ _ ▸ hτ j).2
  have inj : Function.Injective (relabelEnd σ 0 hk
      (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) τ) := by
    intro a b hab
    rcases a with ⟨w, i⟩ | ⟨x, p⟩ | j <;> rcases b with ⟨w', i'⟩ | ⟨x', p'⟩ | j' <;>
      simp [relabelEnd, Sigma.ext_iff] at hab ⊢
    · exact hab
    · obtain ⟨rfl, hab⟩ := hab
      simpa using hab
    · exact hab
  refine ⟨⟨σ, 0, hk, fun x => 1, X.isRenumbering_one, τ, fun j => (Prod.mk.injEq _ _ _ _ ▸ hτ j).1,
    fun a => ?_⟩⟩
  have hl : ℓ a = ℓ (D.mate a) := (h.eq_iff _ _).2 (Or.inr rfl)
  rw [← key a, ← key (D.mate a), h'.eq_iff] at hl
  refine (hl.resolve_left fun e => D.mate_ne a (inj e).symm).symm

/-- A labelling may be moved along a permutation of the ends. -/
theorem eq_iff_rewire (h : D.HasLabelKey ℓ K) (g : Equiv.Perm D.Ends) (a b : D.Ends) :
    ℓ (g.symm a) = ℓ (g.symm b) ↔ a = b ∨ (D.rewire g).mate a = b := by
  rw [h.eq_iff]
  simp [rewire, Equiv.symm_apply_eq, Equiv.eq_symm_apply, eq_comm]

end JacobiDiagram.HasLabelKey

namespace LabelKey

variable {d : ℕ}

/-- Valid data come from a diagram with a labelling. -/
theorem IsValid.exists_realises {K : LabelKey X C β} (hK : K.IsValid d) :
    ∃ (D : JacobiDiagram X C) (ℓ : D.Ends → β), D.HasLabelKey ℓ K ∧ D.degree = d := by
  classical
  obtain ⟨ts, hts⟩ := Quotient.exists_rep K.triples
  obtain ⟨ys, hys⟩ := Quotient.exists_rep K.legs
  let ℓ : End ts.length (fun x => (K.words x).length) ys.length → β :=
    Sum.elim (fun q => ![(ts.get q.1).1, (ts.get q.1).2.1, (ts.get q.1).2.2] q.2)
      (Sum.elim (fun q => (K.words q.1).get q.2) fun j => (ys.get j).2)
  have hl : K.labels = Finset.univ.val.map ℓ := by
    rw [map_univ_eq_sum ℓ, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sigma, ← add_assoc, labels, ← hts, ← hys]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun x _ => ?_)) ?_
    · refine (congrArg Multiset.sum (congrArg (Multiset.map endLabels)
        (congrArg Multiset.ofList (List.ofFn_get ts).symm))).trans ?_
      rw [← Fin.univ_val_map, Multiset.map_map, Finset.sum_map_val]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [endLabels, ℓ, Fin.sum_univ_three]
    · conv_lhs => rw [← List.ofFn_get (K.words x), ← Fin.univ_val_map, map_univ_eq_sum]
      rfl
    · refine (congrArg (Multiset.map Prod.snd)
        (congrArg Multiset.ofList (List.ofFn_get ys).symm)).trans ?_
      rw [← Fin.univ_val_map, Multiset.map_map, map_univ_eq_sum]
      rfl
  have hc : ∀ a, ∃! b, b ≠ a ∧ ℓ a = ℓ b := fun a => by
    have h2 := hK.count_eq (ℓ a) (hl ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val a))
    rw [hl, Multiset.count_map] at h2
    have h1 : ((Finset.univ.filter fun b => ℓ a = ℓ b).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem (by simp)]
      exact congrArg (· - 1) h2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
    have hb1 := hb ▸ Finset.mem_singleton_self b
    refine ⟨b, by simpa using hb1, fun b' hb' => ?_⟩
    exact Finset.mem_singleton.1 (hb ▸ by simp [hb'.1, hb'.2])
  choose mate hm using fun a => (hc a).exists
  have huniq : ∀ a b, b ≠ a → ℓ a = ℓ b → b = mate a := fun a b h1 h2 =>
    (hc a).unique ⟨h1, h2⟩ (hm a)
  let D : JacobiDiagram X C :=
    { numVertices := ts.length
      numPoints := fun x => (K.words x).length
      numLegs := ys.length
      colour := fun j => (ys.get j).1
      mate := mate
      mate_involutive := fun a =>
        (huniq (mate a) a (hm a).1.symm (hm a).2.symm).symm
      mate_ne := fun a => (hm a).1 }
  refine ⟨D, ℓ, ?_⟩
  have hr : D.HasLabelKey ℓ K := by
    refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, ?_, fun x => ?_, ?_⟩
    · by_cases hab : b = a
      · exact Or.inl hab.symm
      · exact Or.inr (huniq a b hab h).symm
    · rintro (rfl | rfl)
      exacts [rfl, (hm a).2]
    · rw [← hts]
      refine (congrArg Multiset.ofList (List.ofFn_get ts).symm).trans ?_
      rw [← Fin.univ_val_map]
      exact Multiset.map_congr rfl fun w _ => by simp [tripleAt, ℓ]
    · exact (List.ofFn_get _).symm
    · rw [← hys]
      refine (congrArg Multiset.ofList (List.ofFn_get ys).symm).trans ?_
      rw [← Fin.univ_val_map]
      rfl
  exact ⟨hr, by have := hr.size_eq; have := hK.size_eq; omega⟩

variable (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype β]

open scoped Classical in
/-- The weighted class of the diagram read off from `K`: one over the number of injective
labellings of its edges times its class, and zero unless `K` is valid in degree `d`. -/
def keyClass (d : ℕ) (K : LabelKey X C β) : StarredSpace R X C :=
  if h : K.IsValid d then
    algebraMap ℚ R (1 / (Nat.descFactorial (Fintype.card β) K.labels.toFinset.card : ℚ)) •
      JacobiSpace.cls R h.exists_realises.choose
  else 0

variable {R}

open scoped Classical in
/-- The value on the data of a labelled diagram. -/
theorem keyClass_of_realises {D : JacobiDiagram X C} {ℓ : D.Ends → β} {K : LabelKey X C β}
    (hK : K.IsValid d) (h : D.HasLabelKey ℓ K) :
    keyClass R d K =
      algebraMap ℚ R (1 / (Nat.descFactorial (Fintype.card β) K.labels.toFinset.card : ℚ)) •
        JacobiSpace.cls R D := by
  rw [keyClass, dif_pos hK]
  obtain ⟨ℓ', h', -⟩ := hK.exists_realises.choose_spec
  exact congrArg _ (JacobiSpace.cls_eq_of_iso (h'.nonempty_iso h).some)

/-- Invalid data go to zero. -/
theorem keyClass_of_not_isValid {K : LabelKey X C β} (hK : ¬K.IsValid d) : keyClass R d K = 0 :=
  dif_neg hK

end LabelKey

end Canon.FiniteType
