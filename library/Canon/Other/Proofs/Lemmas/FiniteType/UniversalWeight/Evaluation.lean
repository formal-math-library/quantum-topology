import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Functional
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The universal weight system and its left inverse

The value of a diagram is the sum over labellings of its ends, constant on edges, of the products
of structure constants at the vertices, variables at the legs and generators along the interval.
The functional of degree `d` takes it back to the class of the diagram if that is its degree, and to
zero otherwise, as soon as there are more than `3 d` labels.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

open JacobiDiagram

variable {X : Skeleton} {C : Type*} {β : Type*} [Fintype β]

/-- The labellings of the ends that are constant on edges. -/
abbrev Labelling (D : JacobiDiagram X C) (β : Type*) : Type _ :=
  {ℓ : D.Ends → β // ∀ a, ℓ (D.mate a) = ℓ a}

section Count

variable {D : JacobiDiagram X C}

/-- Two ends are on one edge. -/
def edgeSetoid (D : JacobiDiagram X C) : Setoid D.Ends where
  r a b := a = b ∨ D.mate a = b
  iseqv :=
    ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) fun e => Or.inr
      (e ▸ D.mate_mate _), fun {a b c} h h' => by
      rcases h with rfl | rfl
      · exact h'
      · rcases h' with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (D.mate_mate a).symm⟩

open scoped Classical in
/-- There are half as many edges as ends. -/
theorem two_mul_card_edges (D : JacobiDiagram X C) :
    2 * Fintype.card (Quotient (edgeSetoid D)) = Fintype.card D.Ends := by
  rw [← Finset.card_univ, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (edgeSetoid D))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_const_nat (m := 2) fun q _ => ?_, mul_comm]
  induction q using Quotient.inductionOn with
  | h a =>
    have e : (Finset.univ.filter fun b => Quotient.mk (edgeSetoid D) b =
        Quotient.mk (edgeSetoid D) a) = {a, D.mate a} := by
      ext b
      simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, Quotient.eq]
      exact ⟨fun h => h.elim Or.inl fun e => Or.inr (e ▸ (D.mate_mate b).symm),
        fun h => h.elim Or.inl fun e => Or.inr (e ▸ D.mate_mate a)⟩
    rw [e, Finset.card_pair (D.mate_ne a).symm]

/-- The labellings that tell edges apart are the embeddings of the edges into the labels. -/
def injectiveLabellingEquiv (D : JacobiDiagram X C) (β : Type*) :
    {ℓ : Labelling D β // ∀ a b, ℓ.1 a = ℓ.1 b ↔ a = b ∨ D.mate a = b} ≃
      (Quotient (edgeSetoid D) ↪ β) where
  toFun ℓ := ⟨Quotient.lift ℓ.1.1 fun a b h => (ℓ.2 a b).2 h, fun q r => by
    induction q using Quotient.inductionOn with
    | h a =>
      induction r using Quotient.inductionOn with
      | h b => exact fun h => Quotient.sound ((ℓ.2 a b).1 h)⟩
  invFun j :=
    ⟨⟨fun a => j (Quotient.mk _ a), fun a =>
        congrArg j (Quotient.sound (Or.inr (D.mate_mate a)))⟩,
      fun _ _ => j.injective.eq_iff.trans Quotient.eq⟩
  left_inv ℓ := rfl
  right_inv j := Function.Embedding.ext fun q => Quotient.inductionOn q fun _ => rfl

end Count

variable (R : Type*) [CommRing R] [Algebra ℚ R] {d : ℕ}

open scoped Classical in
/-- The weighted classes of all labellings of a diagram add up to its class, in its degree. -/
theorem sum_keyClass_labelKey (hN : 3 * d < Fintype.card β) (D : JacobiDiagram X C) :
    ∑ ℓ : Labelling D β, LabelKey.keyClass R d (D.labelKey ℓ.1) =
      if D.degree = d then JacobiSpace.cls R D else 0 := by
  split_ifs with hd
  swap
  · refine Finset.sum_eq_zero fun ℓ _ => LabelKey.keyClass_of_not_isValid fun h => hd ?_
    have := h.size_eq
    rw [size_labelKey] at this
    omega
  set q : R := algebraMap ℚ R
    (1 / (Nat.descFactorial (Fintype.card β) (Fintype.card (Quotient (edgeSetoid D))) : ℚ))
  have hterm : ∀ ℓ : Labelling D β, LabelKey.keyClass R d (D.labelKey ℓ.1) =
      if (∀ a b, ℓ.1 a = ℓ.1 b ↔ a = b ∨ D.mate a = b) then q • JacobiSpace.cls R D else 0 := by
    intro ℓ
    split_ifs with hi
    · have hr : D.HasLabelKey ℓ.1 (D.labelKey ℓ.1) := ⟨hi, rfl, fun _ => rfl, rfl⟩
      have hm : (D.labelKey ℓ.1).labels.toFinset.card =
          Fintype.card (Quotient (edgeSetoid D)) := by
        rw [← Finset.card_univ,
          ← Finset.card_map (injectiveLabellingEquiv D β ⟨ℓ, hi⟩) (s := Finset.univ)]
        refine congrArg Finset.card (Finset.ext fun z => ?_)
        simp only [Multiset.mem_toFinset, labels_labelKey, Multiset.mem_map, Finset.mem_map]
        constructor
        · rintro ⟨a, -, rfl⟩
          exact ⟨Quotient.mk _ a, Finset.mem_univ _, rfl⟩
        · rintro ⟨r, -, rfl⟩
          exact Quotient.inductionOn r fun a => ⟨a, Finset.mem_univ_val a, rfl⟩
      rw [LabelKey.keyClass_of_realises (hr.isValid hd) hr, hm]
    · refine LabelKey.keyClass_of_not_isValid fun h => hi fun a b => ⟨fun hab => ?_, ?_⟩
      · have hc := h.count_eq (ℓ.1 a)
          (by rw [labels_labelKey]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val a))
        rw [labels_labelKey, Multiset.count_map] at hc
        have hsub : ({a, D.mate a} : Finset D.Ends) ⊆
            Finset.univ.filter fun z => ℓ.1 a = ℓ.1 z := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [ℓ.2]
        have he := Finset.eq_of_subset_of_card_le hsub
          (hc.le.trans (Finset.card_pair (D.mate_ne a).symm).ge)
        have hb : b ∈ ({a, D.mate a} : Finset D.Ends) := by rw [he]; simpa using hab
        simpa [eq_comm] using hb
      · rintro (rfl | rfl)
        exacts [rfl, (ℓ.2 a).symm]
  let p : Labelling D β → Prop := fun ℓ => ∀ a b, ℓ.1 a = ℓ.1 b ↔ a = b ∨ D.mate a = b
  have h₁ : ∀ ℓ : {ℓ // p ℓ}, LabelKey.keyClass R d (D.labelKey ℓ.1.1) =
      q • JacobiSpace.cls R D := fun ℓ => (hterm ℓ.1).trans (if_pos ℓ.2)
  have h₂ : ∀ ℓ : {ℓ // ¬p ℓ}, LabelKey.keyClass R d (D.labelKey ℓ.1.1) = 0 :=
    fun ℓ => (hterm ℓ.1).trans (if_neg ℓ.2)
  rw [← Fintype.sum_subtype_add_sum_subtype p, Fintype.sum_congr _ _ h₁, Fintype.sum_congr _ _ h₂,
    Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (injectiveLabellingEquiv D β),
    Fintype.card_embedding_eq, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel, map_one, one_smul]
  refine Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 ?_).ne'
  have h1 := two_mul_card_edges D
  have h2 := two_mul_degree D
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin] at h1
  omega

variable {R}

/-- The product of the structure constants at the vertices and the variables at the legs. -/
def labelTerm (D : JacobiDiagram X C) (ℓ : D.Ends → β) : Coeff R C β :=
  (∏ w, (constants R C β).f (ℓ (vertexEnd w 0)) (ℓ (vertexEnd w 1)) (ℓ (vertexEnd w 2))) *
    ∏ j, legVar (D.colour j) (ℓ (legEnd j))

/-- The functional takes the product of a labelling to the class of its data. -/
theorem coeffFunctional_labelTerm (d : ℕ) (D : JacobiDiagram X C) (ℓ : D.Ends → β) :
    coeffFunctional R d (fun x => List.ofFn fun p => ℓ (pointEnd x p)) (labelTerm D ℓ) =
      LabelKey.keyClass R d (D.labelKey ℓ) := by
  classical
  set m : Var C β →₀ ℕ := (∑ w, Finsupp.single (.inl (tripleAt ℓ w)) 1) +
    ∑ j, Finsupp.single (.inr (D.colour j, ℓ (legEnd j))) 1
  have hterm : labelTerm (R := R) D ℓ = toCoeff R C β (MvPolynomial.monomial m 1) := by
    rw [show (1 : R) = 1 * 1 from (one_mul 1).symm, ← MvPolynomial.monomial_mul, map_mul,
      MvPolynomial.monomial_sum_one, MvPolynomial.monomial_sum_one, map_prod, map_prod]
    rfl
  rw [hterm, coeffFunctional_toCoeff, polyFunctional_monomial, one_smul]
  refine congrArg _ ?_
  simp only [monomialKey, labelKey]
  congr 1
  · refine Multiset.ext.2 fun z => ?_
    rw [Finsupp.count_toMultiset, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_filter]
    simp [m, Finsupp.single_apply, eq_comm]
  · refine Multiset.ext.2 fun z => ?_
    rw [Finsupp.count_toMultiset, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_filter]
    simp [m, Finsupp.single_apply, eq_comm]

open scoped Classical in
/-- The universal value of a diagram without regard to the order along the skeleton. -/
def evalOpen (R : Type*) [CommRing R] (β : Type*) [Fintype β] (D : JacobiDiagram X C) :
    Coeff R C β :=
  ∑ ℓ : Labelling D β, labelTerm D ℓ.1

open scoped Classical in
/-- The universal value of a diagram on the interval: the higher point is the left factor. -/
def evalInterval (R : Type*) [CommRing R] (β : Type*) [Fintype β]
    (D : JacobiDiagram Skeleton.interval C) : (constants R C β).Env :=
  ∑ ℓ : Labelling D β, labelTerm (R := R) D ℓ.1 •
    ((List.ofFn fun p => (constants R C β).gen (ℓ.1 (pointEnd (.inr 0) p))).reverse.prod)

/-- The functional for open diagrams. -/
def openFunctional (R : Type*) [CommRing R] [Algebra ℚ R] (β : Type*) [Fintype β] (d : ℕ) :
    Coeff R C β →ₗ[R] StarredSpace R (Skeleton.circles 0) C :=
  coeffFunctional R d fun _ => []

/-- The functional inverts the universal value of open diagrams. -/
theorem openFunctional_evalOpen (hN : 3 * d < Fintype.card β)
    (D : JacobiDiagram (Skeleton.circles 0) C) :
    openFunctional R β d (evalOpen R β D) =
      if D.degree = d then JacobiSpace.cls R D else 0 := by
  classical
  rw [evalOpen, map_sum, ← sum_keyClass_labelKey (β := β) R hN D]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [openFunctional, ← coeffFunctional_labelTerm]
  refine congrArg (fun ws => coeffFunctional R d ws _) (funext fun x => ?_)
  rcases x with x | x <;> exact x.elim0

/-- The functional inverts the universal value of diagrams on the interval. -/
theorem intervalFunctional_evalInterval (hN : 3 * d < Fintype.card β)
    (D : JacobiDiagram Skeleton.interval C) :
    intervalFunctional R C β d hN (evalInterval R β D) =
      if D.degree = d then JacobiSpace.cls R D else 0 := by
  classical
  rw [evalInterval, map_sum, ← sum_keyClass_labelKey (β := β) R hN D]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have e : (List.ofFn fun p => (constants R C β).gen (ℓ.1 (pointEnd (.inr 0) p))).reverse =
      ((List.ofFn fun p => ℓ.1 (pointEnd (.inr 0) p)).reverse).map (constants R C β).gen := by
    rw [List.map_reverse, List.map_ofFn]
    rfl
  rw [e, intervalFunctional_smul_prod, List.reverse_reverse, ← coeffFunctional_labelTerm]
  refine congrArg (fun ws => coeffFunctional R d ws _) (funext fun x => ?_)
  rcases x with x | x
  · exact x.elim0
  · rw [Subsingleton.elim x 0]

end Canon.FiniteType.UniversalWeight
