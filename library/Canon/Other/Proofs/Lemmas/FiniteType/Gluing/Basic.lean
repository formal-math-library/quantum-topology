import Canon.Other.Proofs.FiniteType.ChordAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution

/-!
# Gluing strands into circles

A gluing says, for each circle, through which strands it runs and whether upwards or downwards.
A diagram on upward strands goes to the diagram read along the circles, with a sign for every chord
end on a strand that is run through downwards. This is compatible with the four-term relations:
reversing a strand exchanges just after with just before, and the moving end changes the sign.
-/

noncomputable section

namespace Canon.FiniteType

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {M : Type*} [AddCommGroup M] {R : Type*}
  [CommRing R] {n m k : ℕ}

/-- A travelling end sees a reversed word with the opposite sign. -/
theorem travel_reversed (a x : α) (l : List α) (g : List α → M) :
    travel a x l.reverse g = -travel a x l fun r => g r.reverse := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons y l ih =>
    rw [List.reverse_cons, travel_append, ih]
    simp only [travel, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    split_ifs with h <;> abel

/-- Multiplying the values by an integer multiplies the sum a travelling end collects. -/
theorem travel_zsmul (z : ℤ) (a x : α) (l : List α) (g : List α → M) :
    travel a x l (fun r => z • g r) = z • travel a x l g :=
  travel_map_addHom (zsmulAddGroupHom z) a x l g

namespace Gluing

/-- The piece of a circle that runs through a strand upwards (`true`) or downwards (`false`). -/
def piece (v : (Skeleton.strands m).Component → List α) (x : Fin m × Bool) : List α :=
  if x.2 then v (.inr x.1) else (v (.inr x.1)).reverse

/-- The words along the circles of a gluing. -/
def glueWord (p : Fin k → List (Fin m × Bool)) (v : (Skeleton.strands m).Component → List α) :
    (Skeleton.circles k).Component → List α :=
  Sum.elim (fun c => (p c).flatMap (piece v)) fun c => c.elim0

/-- The sign of a family of words: one minus for each end on a strand run through downwards. -/
def glueSign (p : Fin k → List (Fin m × Bool)) (v : (Skeleton.strands m).Component → List α) : ℤ :=
  ∏ c, ((p c).map fun x => if x.2 then 1 else (-1) ^ (v (.inr x.1)).length).prod

/-- Every strand is run through exactly once. -/
def IsGluing (p : Fin k → List (Fin m × Bool)) : Prop :=
  ∀ s, ∑ c, ((p c).map Prod.fst).count s = 1

variable {p : Fin k → List (Fin m × Bool)}

theorem IsGluing.nodup (hp : IsGluing p) (c : Fin k) : ((p c).map Prod.fst).Nodup :=
  List.nodup_iff_count_le_one.2 fun s =>
    (Finset.single_le_sum (f := fun d => ((p d).map Prod.fst).count s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)).trans (hp s).le

/-- A sum over the pieces of a gluing is a sum over the strands. -/
theorem IsGluing.sum_pieces (hp : IsGluing p) {N : Type*} [AddCommMonoid N] (f : Fin m → N) :
    ∑ c, ((p c).map fun x => f x.1).sum = ∑ s, f s := by
  have key : ∀ l : List (Fin m), (l.map f).sum = ∑ s, l.count s • f s := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, add_smul,
          Finset.sum_add_distrib]
      rw [add_comm]
      simp [Finset.sum_ite_eq]
  simp only [show ∀ c, ((p c).map fun x => f x.1) = (((p c).map Prod.fst).map f) from
    fun c => by rw [List.map_map]; rfl, key]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ => by rw [hp s, one_smul]

theorem piece_count (v : (Skeleton.strands m).Component → List α) (x : Fin m × Bool) (a : α) :
    (piece v x).count a = (v (.inr x.1)).count a := by
  unfold piece; split_ifs <;> simp

theorem count_glueWord (hp : IsGluing p) (v : (Skeleton.strands m).Component → List α) (a : α) :
    ∑ c, (glueWord p v c).count a = ∑ c, (v c).count a := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, glueWord, Sum.elim_inl]
  simp only [List.count_flatMap, Function.comp_def, piece_count]
  exact hp.sum_pieces fun s => (v (.inr s)).count a

omit [DecidableEq α] in
theorem piece_update_of_ne (v : (Skeleton.strands m).Component → List α) {s : Fin m}
    {x : Fin m × Bool} (r : List α) (h : x.1 ≠ s) :
    piece (Function.update v (.inr s) r) x = piece v x := by
  simp [piece, h]

omit [DecidableEq α] in
/-- Lengthening one strand by one end changes the sign exactly when it is run downwards. -/
theorem glueSign_update (hp : IsGluing p) (v : (Skeleton.strands m).Component → List α)
    {c : Fin k} {x : Fin m × Bool} (hx : x ∈ p c) {r : List α}
    (hr : r.length = (v (.inr x.1)).length + 1) :
    glueSign p (Function.update v (.inr x.1) r) =
      (if x.2 then 1 else -1) * glueSign p v := by
  have hw : ∀ d, ((p d).map fun y => if y.2 then (1 : ℤ)
      else (-1) ^ (Function.update v (.inr x.1) r (.inr y.1)).length).prod =
      ((p d).map fun y => if y.2 then (1 : ℤ) else (-1) ^ (v (.inr y.1)).length).prod *
        if d = c then (if x.2 then 1 else -1) else 1 := fun d => by
    have hne : ∀ y ∈ p d, d ≠ c ∨ y ≠ x → y.1 ≠ x.1 := fun y hy h he => by
      by_cases hd : d = c
      · subst hd
        exact h.resolve_left (by simp) (List.inj_on_of_nodup_map (hp.nodup d) hy hx he)
      · have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hy)
        have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hx)
        have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count x.1)
          (Finset.subset_univ {d, c})
        rw [Finset.sum_pair hd, hp] at h3
        rw [he] at h1
        omega
    by_cases hd : d = c
    · subst hd
      rw [if_pos rfl]
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx
      have hnd := (hp.nodup d).of_map
      rw [hl] at hnd hne
      have hnot : ∀ y, y ∈ l₁ ∨ y ∈ l₂ → y.1 ≠ x.1 := fun y hy => by
        refine hne y (by rcases hy with h | h <;> simp [h]) (Or.inr fun h => ?_)
        subst h
        rw [List.nodup_middle, List.nodup_cons, List.mem_append] at hnd
        exact hnd.1 hy
      have e : ∀ (l : List (Fin m × Bool)), (∀ y ∈ l, y.1 ≠ x.1) → (l.map fun y => if y.2 then
          (1 : ℤ) else (-1) ^ (Function.update v (.inr x.1) r (.inr y.1)).length) =
          l.map fun y => if y.2 then (1 : ℤ) else (-1) ^ (v (.inr y.1)).length :=
        fun l h => List.map_congr_left fun y hy => by simp [h y hy]
      rw [hl, List.map_append, List.map_cons, List.map_append, List.map_cons,
        e l₁ fun y hy => hnot y (.inl hy), e l₂ fun y hy => hnot y (.inr hy)]
      simp only [List.prod_append, List.prod_cons, Function.update_self, hr, pow_succ]
      split_ifs <;> ring
    · rw [if_neg hd, mul_one]
      exact congrArg List.prod (List.map_congr_left fun y hy => by simp [hne y hy (Or.inl hd)])
  simp only [glueSign, hw, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  ring

variable [Fintype α] [Fintype β]

/-- The signed class on the circles of a family of words on the strands. -/
def glueClass (R : Type*) [CommRing R] (n : ℕ) (p : Fin k → List (Fin m × Bool))
    (v : (Skeleton.strands m).Component → List α) : FramedChordSpace R (Skeleton.circles k) n :=
  glueSign p v • ChordWord.classOf R n (glueWord p v)

theorem glueClass_map (e : α ≃ β) (v : (Skeleton.strands m).Component → List α) :
    glueClass R n p (fun c => (v c).map e) = glueClass R n p v := by
  refine congrArg₂ (· • ·) (by simp [glueSign]) (ChordWord.classOf_congr e fun c => .of_eq ?_).symm
  rcases c with c | c
  · simp only [glueWord, Sum.elim_inl, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    unfold piece; split_ifs <;> simp
  · exact c.elim0

omit [Fintype α] [Fintype β] in
/-- A travelling end on the strands travels along the joined words, with the sign of the gluing. -/
theorem sum_travel_joined {M : Type*} [AddCommGroup M] (hp : IsGluing p)
    (v : (Skeleton.strands m).Component → List α) (a x : α) (Ψ : (Fin k → List α) → M) :
    ∑ c, travel a x (v c) (fun r => glueSign p (Function.update v c r) •
        Ψ fun d => (p d).flatMap (piece (Function.update v c r))) =
      glueSign p v • ∑ c, travel a x ((p c).flatMap (piece v))
        (fun r => Ψ (Function.update (fun d => (p d).flatMap (piece v)) c r)) := by
  have key : ∀ c, ∀ y ∈ p c, travel a x (v (.inr y.1))
      (fun r => glueSign p (Function.update v (.inr y.1) r) •
        Ψ fun d => (p d).flatMap (piece (Function.update v (.inr y.1) r))) = glueSign p v •
      travel a x (piece v y) (fun q => Ψ (Function.update (fun d => (p d).flatMap (piece v)) c
        ((p c).flatMap (Function.update (piece v) y q)))) := by
    intro c y hy
    have hgw : ∀ r, (fun d => (p d).flatMap (piece (Function.update v (.inr y.1) r))) =
        Function.update (fun d => (p d).flatMap (piece v)) c ((p c).flatMap
          (Function.update (piece v) y (if y.2 then r else r.reverse))) := fun r => funext fun d =>
              by
      by_cases hd : d = c
      · subst hd
        rw [Function.update_self]
        refine List.flatMap_congr fun z hz => ?_
        by_cases hzy : z = y
        · subst hzy
          simp [piece]
        · rw [Function.update_of_ne hzy, piece_update_of_ne]
          exact fun he => hzy (List.inj_on_of_nodup_map (hp.nodup d) hz hy he)
      · rw [Function.update_of_ne hd]
        refine List.flatMap_congr fun z hz => piece_update_of_ne _ _ fun he => ?_
        have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hz)
        have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hy)
        have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count y.1)
          (Finset.subset_univ {d, c})
        rw [Finset.sum_pair hd, hp] at h3
        rw [he] at h1
        omega
    rw [travel_eq_sum, ← travel_zsmul]
    have hsum : ∀ g : List α → M,
        ∑ i : Fin (v (.inr y.1)).length, (if (v (.inr y.1)).get i = a then
          g ((v (.inr y.1)).insertIdx (i + 1) x) - g ((v (.inr y.1)).insertIdx i x) else 0) =
          travel a x (v (.inr y.1)) g := fun g => (travel_eq_sum a x _ g).symm
    let W := fun r => Ψ fun d => (p d).flatMap (piece (Function.update v (.inr y.1) r))
    have hlen : ∀ (i : ℕ), i ≤ (v (.inr y.1)).length →
        glueSign p (Function.update v (.inr y.1) ((v (.inr y.1)).insertIdx i x)) •
          W ((v (.inr y.1)).insertIdx i x) =
        ((if y.2 then 1 else -1) * glueSign p v) • W ((v (.inr y.1)).insertIdx i x) := fun i hi =>
      congrArg (· • _) (glueSign_update hp v hy (List.length_insertIdx_of_le_length hi x))
    rw [Finset.sum_congr rfl fun i _ => by rw [hlen _ i.isLt, hlen _ i.isLt.le],
      hsum fun r => ((if y.2 then 1 else -1) * glueSign p v) • W r]
    simp only [W, hgw, piece]
    split_ifs with hb
    · simp
    · rw [travel_reversed]
      simp only [neg_one_mul, neg_smul, travel_zsmul]
      rw [← neg_smul, ← travel_zsmul]
      exact congrArg _ (funext fun r => (neg_smul _ _).symm)
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rw [← hp.sum_pieces fun s => travel a x (v (.inr s)) fun r =>
    glueSign p (Function.update v (.inr s) r) •
      Ψ fun d => (p d).flatMap (piece (Function.update v (.inr s) r))]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (Finset.smul_sum (r := glueSign p v)).symm
  rw [travel_flatMap ((hp.nodup c).of_map), List.smul_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun y hy => key c y hy)

/-- The four-term relation passes to the glued diagrams. -/
theorem sum_travel_glueClass (hp : IsGluing p) (v : (Skeleton.strands m).Component → List α)
    (a x : α) (hax : a ≠ x) (hcard : Fintype.card α = n)
    (hcount : ∀ b, ∑ c, (v c).count b = if b = x then 1 else 2) :
    ∑ c, travel a x (v c) (fun r => glueClass R n p (Function.update v c r)) = 0 := by
  have h4 := sum_travel_classOf_eq_zero (R := R) (glueWord p v) a x hax hcard fun b => by
    rw [count_glueWord hp, hcount]
  rw [Fintype.sum_sum_type] at h4
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h4
  let Ψ : (Fin k → List α) → FramedChordSpace R (Skeleton.circles k) n := fun W =>
    ChordWord.classOf R n (Sum.elim W fun c => c.elim0 : (Skeleton.circles k).Component → List α)
  have h := sum_travel_joined hp v a x Ψ
  simp only [Ψ, Sum.elim_update_left] at h
  simp only [glueWord, Sum.elim_inl] at h4
  simp only [glueClass, glueWord]
  rw [h, h4, smul_zero]

end Gluing

namespace FramedChordSpace

open Gluing ChordWord

variable {p : Fin k → List (Fin m × Bool)}

/-- The signed class on the circles of a diagram on the strands. -/
def glueDiagram (R : Type*) [CommRing R] (p : Fin k → List (Fin m × Bool))
    (D : ChordDiagram (Skeleton.strands m) n) : FramedChordSpace R (Skeleton.circles k) n :=
  Quotient.liftOn D (fun w => glueClass R n p w.word) fun w w' ⟨e, h⟩ => by
    rw [← glueClass_map e w.word]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · exact h (.inr c)

theorem satisfiesFourTerm_glueDiagram (hp : IsGluing p) :
    SatisfiesFourTerm (glueDiagram R p : ChordDiagram (Skeleton.strands m) n → _) := fun T =>
  (T.sum_fixedEnds (glueDiagram R p) (glueClass R n p) fun _ => rfl).trans
    (sum_travel_glueClass hp T.word _ _ T.fixedChord_ne_movingChord (Fintype.card_fin n) T.count_eq)

/-- Gluing upward strands into circles along `p`, as a linear map on diagrams modulo the four-term
relations. -/
def glue (hp : IsGluing p) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.circles k) n :=
  lift (glueDiagram R p) (satisfiesFourTerm_glueDiagram hp)

theorem glue_ofDiagram_mk (hp : IsGluing p) (w : ChordWord (Skeleton.strands m) (Fin n)) :
    glue hp (ofDiagram R (.mk w)) = glueClass R n p w.word :=
  lift_ofDiagram _ _ _

end FramedChordSpace

end Canon.FiniteType
