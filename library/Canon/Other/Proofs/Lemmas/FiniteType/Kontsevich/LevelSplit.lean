import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Integrals over decreasing levels split along a band

Let two sets of levels be such that each outer level is above all inner levels or below all of
them. A decreasing tuple of levels from their union is a decreasing tuple of outer levels with a
decreasing tuple of inner levels inserted as one block. This turns an integral over the former
tuples into sums of products of integrals over the latter.
-/

noncomputable section

open Set MeasureTheory

namespace Canon.LevelSplit

variable {k l : ℕ}

/-- The position map that inserts a block of `l` indices after the first `p` of `k`. -/
def insertFun (p : ℕ) : Fin k ⊕ Fin l → Fin (k + l) :=
  Sum.elim (fun j => if (j : ℕ) < p then j.castAdd l else ⟨j + l, by omega⟩)
    (fun i => ⟨min p k + i, by omega⟩)

/-- Inserting a block is injective. -/
lemma insertFun_injective (p : ℕ) : Function.Injective (insertFun p : Fin k ⊕ Fin l → _) := by
  rintro (a | a) (b | b) h <;> simp only [insertFun, Sum.elim_inl, Sum.elim_inr] at h <;>
    (try split_ifs at h) <;> simp [Fin.ext_iff] at h ⊢ <;> omega

/-- Insert a block of `l` indices after the first `p` of `k`. -/
def insertBlock (p : ℕ) : Fin k ⊕ Fin l ≃ Fin (k + l) :=
  Equiv.ofBijective (insertFun p)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨insertFun_injective p, by simp⟩)

/-- The tuples put together along a renaming of the indices. -/
def merge (e : Fin k ⊕ Fin l ≃ Fin (k + l)) : (Fin k → ℝ) × (Fin l → ℝ) ≃ᵐ (Fin (k + l) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

/-- The outer part of a merged tuple. -/
@[simp] lemma merge_inl (e : Fin k ⊕ Fin l ≃ Fin (k + l)) (x : (Fin k → ℝ) × (Fin l → ℝ))
    (j : Fin k) : merge e x (e (.inl j)) = x.1 j := by
  simp [merge, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

/-- The inner part of a merged tuple. -/
@[simp] lemma merge_inr (e : Fin k ⊕ Fin l ≃ Fin (k + l)) (x : (Fin k → ℝ) × (Fin l → ℝ))
    (i : Fin l) : merge e x (e (.inr i)) = x.2 i := by
  simp [merge, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

/-- Merging preserves Lebesgue measure. -/
lemma measurePreserving_merge (e : Fin k ⊕ Fin l ≃ Fin (k + l)) :
    MeasurePreserving (merge e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : Fin k ⊕ Fin l => ℝ)

variable (Lo Li : Set ℝ)

/-- Decreasing tuples of levels in a set. -/
def tuples (L : Set ℝ) (m : ℕ) : Set (Fin m → ℝ) := {t | StrictAnti t ∧ ∀ j, t j ∈ L}

/-- The decreasing outer tuples of which exactly the first `p` are above the inner levels. -/
def outerPiece (k p : ℕ) : Set (Fin k → ℝ) :=
  {o ∈ tuples Lo k | ∀ j : Fin k, (∀ y ∈ Li, y < o j) ↔ (j : ℕ) < p}

/-- The decreasing tuples from both sets with the inner levels in the block after `p` levels. -/
def piece (k l p : ℕ) : Set (Fin (k + l) → ℝ) :=
  merge (insertBlock p) '' (outerPiece Lo Li k p ×ˢ tuples Li l)

variable {Lo Li}

/-- A set of decreasing tuples from a measurable set is measurable. -/
lemma measurableSet_tuples {L : Set ℝ} (hL : MeasurableSet L) (m : ℕ) :
    MeasurableSet (tuples L m) := by
  have : tuples L m = (⋂ (a : Fin m) (b : Fin m) (_ : a < b), {t | t b < t a}) ∩
      ⋂ j, (fun t => t j) ⁻¹' L := by
    ext t; simp [tuples, StrictAnti]
  rw [this]
  exact (MeasurableSet.iInter fun a => .iInter fun b => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply a)).inter
      (MeasurableSet.iInter fun j => measurable_pi_apply j hL)

/-- A piece of outer tuples is measurable. -/
lemma measurableSet_outerPiece (hLo : MeasurableSet Lo) (k p : ℕ) :
    MeasurableSet (outerPiece Lo Li k p) := by
  have hA : MeasurableSet {x : ℝ | ∀ y ∈ Li, y < x} := by
    refine OrdConnected.measurableSet ⟨fun x hx z _ w hw y hy => (hx y hy).trans_le hw.1⟩
  refine (measurableSet_tuples hLo k).inter ?_
  show MeasurableSet {o : Fin k → ℝ | ∀ j : Fin k, (∀ y ∈ Li, y < o j) ↔ (j : ℕ) < p}
  rw [ofPred_forall]
  refine .iInter fun j => ?_
  have hj' : MeasurableSet ((fun o : Fin k → ℝ => o j) ⁻¹' {x : ℝ | ∀ y ∈ Li, y < x}) :=
    measurableSet_preimage (measurable_pi_apply j) hA
  by_cases hj : (j : ℕ) < p
  · convert hj' using 1
    ext o; simp [hj]
  · convert hj'.compl using 1
    ext o; simp [hj]

variable (hsep : ∀ x ∈ Lo, (∀ y ∈ Li, y < x) ∨ ∀ y ∈ Li, x < y)

include hsep in
/-- The merged tuple of a piece decreases. -/
lemma strictAnti_merge {p : ℕ} (hp : p ≤ k) {x : (Fin k → ℝ) × (Fin l → ℝ)}
    (hx : x ∈ outerPiece Lo Li k p ×ˢ tuples Li l) :
    StrictAnti (merge (insertBlock p) x) := by
  obtain ⟨⟨⟨ho, hoL⟩, habove⟩, hi, hiL⟩ := hx
  intro a b hab
  obtain ⟨a, rfl⟩ := (insertBlock p).surjective a
  obtain ⟨b, rfl⟩ := (insertBlock p).surjective b
  have hval : (insertFun p a : ℕ) < (insertFun p b : ℕ) := hab
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [merge_inl, merge_inr] <;>
    simp only [insertFun, Sum.elim_inl, Sum.elim_inr] at hval
  · exact ho (by rw [Fin.lt_def]; split_ifs at hval <;> simp at hval <;> omega)
  · refine (habove a).2 ?_ _ (hiL b)
    split_ifs at hval with h <;> simp at hval <;> omega
  · refine ((hsep _ (hoL b)).resolve_left fun h => ?_) _ (hiL a)
    have := (habove b).1 h
    simp [this] at hval; omega
  · exact hi (by simp at hval; omega)

include hsep in
/-- The pieces cover the decreasing tuples of both sets. -/
lemma exists_mem_piece {m : ℕ} {t : Fin m → ℝ} (ht : t ∈ tuples (Lo ∪ Li) m)
    (hdisj : Disjoint Lo Li) :
    ∃ k l p, ∃ h : k + l = m, p ≤ k ∧ (fun j => t (Fin.cast h j)) ∈ piece Lo Li k l p := by
  classical
  obtain ⟨ha, hL⟩ := ht
  set A := Finset.univ.filter fun j : Fin m => t j ∈ Lo ∧ ∀ y ∈ Li, y < t j
  -- indices above the inner levels come first, then the inner ones
  have hA : ∀ j, j ∈ A ↔ (j : ℕ) < A.card := by
    intro j
    have hdown : ∀ i j, i ≤ j → j ∈ A → i ∈ A := by
      intro i j hij hj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨(hL i).resolve_right fun hi => ?_, fun y hy => (hj.2 y hy).trans_le (ha.antitone hij)⟩
      exact absurd (ha.antitone hij) (not_le.2 (hj.2 _ hi))
    constructor
    · intro hj
      have := Finset.card_le_card (s := Finset.Iic j) (t := A)
        fun i hi => hdown i j (Finset.mem_Iic.1 hi) hj
      simp at this; omega
    · intro hj
      by_contra hn
      have := Finset.card_le_card (s := A) (t := Finset.Iio j) fun i hi => Finset.mem_Iio.2
        (lt_of_not_ge fun h => hn (hdown j i h hi))
      simp at this; omega
  set B := Finset.univ.filter fun j : Fin m => (t j ∈ Lo ∧ ∀ y ∈ Li, y < t j) ∨ t j ∈ Li
  have hB : ∀ j, j ∈ B ↔ (j : ℕ) < B.card := by
    intro j
    have hdown : ∀ i j, i ≤ j → j ∈ B → i ∈ B := by
      intro i j hij hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine (hL i).elim (fun hi => .inl ⟨hi, fun y hy => ?_⟩) .inr
      rcases hj with hj | hj
      · exact (hj.2 y hy).trans_le (ha.antitone hij)
      · refine (hsep _ hi).elim (fun h => h y hy) fun h => ?_
        exact absurd (ha.antitone hij) (not_le.2 (h _ hj))
    constructor
    · intro hj
      have := Finset.card_le_card (s := Finset.Iic j) (t := B)
        fun i hi => hdown i j (Finset.mem_Iic.1 hi) hj
      simp at this; omega
    · intro hj
      by_contra hn
      have := Finset.card_le_card (s := B) (t := Finset.Iio j) fun i hi => Finset.mem_Iio.2
        (lt_of_not_ge fun h => hn (hdown j i h hi))
      simp at this; omega
  set p := A.card
  set l := B.card - p
  have hpB : p ≤ B.card := Finset.card_le_card fun j hj => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact .inl hj
  have hBm : B.card ≤ m := by simpa using Finset.card_le_univ B
  have h : m - l + l = m := by omega
  refine ⟨m - l, l, p, h, by omega, ?_⟩
  set e := insertBlock (k := m - l) (l := l) p
  replace hA : ∀ j, (t j ∈ Lo ∧ ∀ y ∈ Li, y < t j) ↔ (j : ℕ) < p := fun j => by
    rw [← hA j]; simp [A]
  replace hB : ∀ j, ((t j ∈ Lo ∧ ∀ y ∈ Li, y < t j) ∨ t j ∈ Li) ↔ (j : ℕ) < B.card := fun j => by
    rw [← hB j]; simp [B]
  refine ⟨(fun j => t (Fin.cast h (e (.inl j))), fun i => t (Fin.cast h (e (.inr i)))),
    ⟨⟨⟨?_, fun j => ?_⟩, fun j => ?_⟩, ?_, fun i => ?_⟩, ?_⟩
  · intro a b hab
    refine ha ?_
    simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inl, Fin.lt_def]
    rw [Fin.lt_def] at hab
    split_ifs <;> simp <;> omega
  · refine (hL _).resolve_right fun hj => ?_
    have h1 := (hB _).1 (.inr hj)
    have h2 : ¬ (Fin.cast h (e (.inl j)) : ℕ) < p := fun h2 =>
      hdisj.le_bot ⟨((hA _).2 h2).1, hj⟩
    simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inl] at h1 h2
    split_ifs at h1 h2 with hjp <;> simp at h1 h2 <;> omega
  · have hLo : t (Fin.cast h (e (.inl j))) ∈ Lo := by
      refine (hL _).resolve_right fun hj => ?_
      have h1 := (hB _).1 (.inr hj)
      have h2 : ¬ (Fin.cast h (e (.inl j)) : ℕ) < p := fun h2 =>
        hdisj.le_bot ⟨((hA _).2 h2).1, hj⟩
      simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inl] at h1 h2
      split_ifs at h1 h2 with hjp <;> simp at h1 h2 <;> omega
    rw [show (∀ y ∈ Li, y < t (Fin.cast h (e (.inl j)))) ↔ _ from
      ⟨fun hy => (hA _).1 ⟨hLo, hy⟩, fun hy => ((hA _).2 hy).2⟩]
    simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inl]
    split_ifs with hjp <;> simp [hjp] <;> omega
  · intro a b hab
    refine ha ?_
    simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inr, Fin.lt_def]
    rw [Fin.lt_def] at hab
    simp; omega
  · have h1 : (Fin.cast h (e (.inr i)) : ℕ) < B.card := by
      simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inr]
      simp; omega
    refine ((hB _).2 h1).resolve_left fun hh => ?_
    have := (hA _).1 hh
    simp only [e, insertBlock, Equiv.ofBijective_apply, insertFun, Sum.elim_inr] at this
    simp at this; omega
  · funext q
    obtain ⟨q | q, rfl⟩ := e.surjective q <;> simp [e]

omit Lo Li in
/-- The number of indices that the block covers. -/
lemma card_filter_merge {P : ℝ → Prop} [DecidablePred P] (e : Fin k ⊕ Fin l ≃ Fin (k + l))
    (x : (Fin k → ℝ) × (Fin l → ℝ)) :
    (Finset.univ.filter fun j => P (merge e x j)).card =
      (Finset.univ.filter fun j => P (x.1 j)).card +
        (Finset.univ.filter fun i => P (x.2 i)).card := by
  simp only [Finset.card_filter]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp

/-- The count of inner levels and that of the levels above them tell the pieces apart. -/
lemma card_of_mem_piece (hdisj : Disjoint Lo Li) {p : ℕ} (hp : p ≤ k) {t : Fin (k + l) → ℝ}
    (ht : t ∈ piece Lo Li k l p) :
    by classical exact (Finset.univ.filter fun j => t j ∈ Li).card = l ∧
      (Finset.univ.filter fun j => t j ∈ Lo ∧ ∀ y ∈ Li, y < t j).card = p := by
  classical
  obtain ⟨x, ⟨⟨⟨-, hoL⟩, habove⟩, -, hiL⟩, rfl⟩ := ht
  rw [card_filter_merge (P := fun y => y ∈ Li), card_filter_merge
      (P := fun y => y ∈ Lo ∧ ∀ z ∈ Li, z < y)]
  have h1 : ∀ j, x.1 j ∉ Li := fun j hj => hdisj.le_bot ⟨hoL j, hj⟩
  have h2 : ∀ i, x.2 i ∉ Lo := fun i hi => hdisj.le_bot ⟨hi, hiL i⟩
  simp [h1, h2, hiL, hoL, habove, Fin.card_filter_val_lt, hp]

/-- The outer pieces cover the decreasing outer tuples. -/
lemma exists_mem_outerPiece {o : Fin k → ℝ} (ho : o ∈ tuples Lo k) :
    ∃ p ≤ k, o ∈ outerPiece Lo Li k p := by
  classical
  set A := Finset.univ.filter fun j : Fin k => ∀ y ∈ Li, y < o j
  refine ⟨A.card, by simpa using Finset.card_le_univ A, ho, fun j => ?_⟩
  have hdown : ∀ i j, i ≤ j → j ∈ A → i ∈ A := by
    intro i j hij hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun y hy => (hj y hy).trans_le (ho.1.antitone hij)
  constructor
  · intro hj
    have := Finset.card_le_card (s := Finset.Iic j) (t := A)
      fun i hi => hdown i j (Finset.mem_Iic.1 hi) (by simpa [A] using hj)
    simp at this; omega
  · intro hj
    by_contra hn
    have := Finset.card_le_card (s := A) (t := Finset.Iio j) fun i hi => Finset.mem_Iio.2
      (lt_of_not_ge fun h => hn (by simpa [A] using hdown j i h hi))
    simp at this; omega

/-- The tuples of `m` levels with a given shape. -/
def pieceIn (Lo Li : Set ℝ) (m : ℕ) (q : (_ : ℕ × ℕ) × ℕ) : Set (Fin m → ℝ) :=
  if h : q.1.1 + q.1.2 = m then (fun t j => t (Fin.cast h j)) ⁻¹' piece Lo Li q.1.1 q.1.2 q.2
  else ∅

variable {α : ℕ → ℕ → Type*} [∀ k l, Fintype (α k l)] {f : ∀ k l, α k l → (Fin k → ℝ) → ℂ}
  {g : ∀ k l, α k l → (Fin l → ℝ) → ℂ} {F : ∀ m, (Fin m → ℝ) → ℂ}

/-- The integral over one piece. -/
lemma setIntegral_pieceIn {m p : ℕ} (h : k + l = m) (hLo : MeasurableSet Lo)
    (hLi : MeasurableSet Li)
    (hF : ∀ x ∈ outerPiece Lo Li k p ×ˢ tuples Li l,
      F (k + l) (merge (insertBlock p) x) = ∑ a, f k l a x.1 * g k l a x.2)
    (hf : ∀ a, IntegrableOn (f k l a) (tuples Lo k)) (hg : ∀ a, IntegrableOn (g k l a)
        (tuples Li l)) :
    MeasurableSet (pieceIn Lo Li m ⟨(k, l), p⟩) ∧
      IntegrableOn (F m) (pieceIn Lo Li m ⟨(k, l), p⟩) ∧
      ∫ t in pieceIn Lo Li m ⟨(k, l), p⟩, F m t =
        ∑ a, (∫ o in outerPiece Lo Li k p, f k l a o) * ∫ i in tuples Li l, g k l a i := by
  subst h
  have hset : pieceIn Lo Li (k + l) ⟨(k, l), p⟩ = piece Lo Li k l p := by simp [pieceIn]
  set Q := outerPiece Lo Li k p ×ˢ tuples Li l
  set μ := merge (k := k) (l := l) (insertBlock p)
  have hQ : MeasurableSet Q := (measurableSet_outerPiece hLo k p).prod (measurableSet_tuples hLi l)
  have hμ : MeasurePreserving μ volume volume := measurePreserving_merge _
  rw [hset]
  refine ⟨μ.measurableSet_image.2 hQ, ?_⟩
  have hterm : ∀ a, Integrable (fun x : (Fin k → ℝ) × (Fin l → ℝ) => f k l a x.1 * g k l a x.2)
      (volume.restrict Q) := fun a => by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((hf a).mono_set (by exact fun o ho => ho.1)).mul_prod (hg a)
  have hsum : IntegrableOn (fun x : (Fin k → ℝ) × (Fin l → ℝ) =>
      ∑ a, f k l a x.1 * g k l a x.2) Q := integrable_finsetSum _ fun a _ => hterm a
  refine ⟨(hμ.integrableOn_image μ.measurableEmbedding).2
    (hsum.congr_fun (fun x hx => (hF x hx).symm) hQ), ?_⟩
  rw [show piece Lo Li k l p = μ '' Q from rfl, hμ.setIntegral_image_emb μ.measurableEmbedding,
    setIntegral_congr_fun hQ hF, integral_finsetSum _ fun a _ => hterm a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.volume_eq_prod, setIntegral_prod_mul]

include hsep in
/-- An integral over decreasing tuples from the outer and the inner levels, for an integrand that
factors on every piece: the sum over the ways to split the number of levels of the products of
the integrals over decreasing outer and inner tuples. -/
theorem setIntegral_tuples_union (hLo : MeasurableSet Lo) (hLi : MeasurableSet Li)
    (hdisj : Disjoint Lo Li) (m : ℕ)
    (hF : ∀ k l p, k + l = m → p ≤ k → ∀ x ∈ outerPiece Lo Li k p ×ˢ tuples Li l,
      F (k + l) (merge (insertBlock p) x) = ∑ a, f k l a x.1 * g k l a x.2)
    (hf : ∀ k l a, k + l = m → IntegrableOn (f k l a) (tuples Lo k))
    (hg : ∀ k l a, k + l = m → IntegrableOn (g k l a) (tuples Li l)) :
    IntegrableOn (F m) (tuples (Lo ∪ Li) m) ∧
      ∫ t in tuples (Lo ∪ Li) m, F m t = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
        ∑ a, (∫ o in tuples Lo kl.1, f kl.1 kl.2 a o) * ∫ i in tuples Li kl.2, g kl.1 kl.2 a i := by
  classical
  set J := (Finset.HasAntidiagonal.antidiagonal m).sigma fun kl => Finset.range (kl.1 + 1)
  have hJ : ∀ {q}, q ∈ J → q.1.1 + q.1.2 = m ∧ q.2 ≤ q.1.1 := fun {q} hq => by
    simpa [J, Nat.lt_succ_iff] using hq
  have key := fun q (hq : q ∈ J) => setIntegral_pieceIn (hJ hq).1 hLo hLi
    (hF _ _ _ (hJ hq).1 (hJ hq).2) (fun a => hf _ _ a (hJ hq).1) (fun a => hg _ _ a (hJ hq).1)
  have hcover : tuples (Lo ∪ Li) m = ⋃ q ∈ J, pieceIn Lo Li m q := by
    refine Subset.antisymm (fun t ht => ?_) (iUnion₂_subset fun q hq => ?_)
    · obtain ⟨k, l, p, h, hp, hmem⟩ := exists_mem_piece hsep ht hdisj
      exact mem_iUnion₂.2 ⟨⟨(k, l), p⟩, by simp [J, h, hp], by simp [pieceIn, h]; exact hmem⟩
    · obtain ⟨⟨k, l⟩, p⟩ := q
      obtain ⟨rfl, hp⟩ : k + l = m ∧ p ≤ k := hJ hq
      intro t ht
      obtain ⟨x, hx, rfl⟩ : t ∈ piece Lo Li k l p := by simpa [pieceIn] using ht
      refine ⟨strictAnti_merge hsep hp hx, fun j => ?_⟩
      obtain ⟨j | j, rfl⟩ := (insertBlock p).surjective j
      · exact .inl (by simpa using hx.1.1.2 j)
      · exact .inr (by simpa using hx.2.2 j)
  have hpd : Set.PairwiseDisjoint ↑J (pieceIn Lo Li m) := by
    rintro ⟨⟨k, l⟩, p⟩ hq ⟨⟨k', l'⟩, p'⟩ hq' hne
    refine Set.disjoint_left.2 fun t ht ht' => hne ?_
    obtain ⟨h, hp⟩ : k + l = m ∧ p ≤ k := hJ hq
    obtain ⟨h', hp'⟩ : k' + l' = m ∧ p' ≤ k' := hJ hq'
    subst h
    have h1 : t ∈ piece Lo Li k l p := by simpa [pieceIn] using ht
    simp [pieceIn, h'] at ht'
    obtain ⟨hl, hpp⟩ := card_of_mem_piece hdisj hp h1
    obtain ⟨hl', hpp'⟩ := card_of_mem_piece hdisj hp' ht'
    have hll : l = l' := by
      rw [← hl, ← hl', Finset.card_filter, Finset.card_filter]
      exact ((finCongr h').sum_comp fun j => if t j ∈ Li then 1 else 0).symm
    have hppp : p = p' := by
      rw [← hpp, ← hpp', Finset.card_filter, Finset.card_filter]
      exact ((finCongr h').sum_comp
        fun j => if t j ∈ Lo ∧ ∀ y ∈ Li, y < t j then 1 else 0).symm
    obtain rfl : k = k' := by omega
    subst hll hppp; rfl
  constructor
  · rw [hcover]; exact (integrableOn_finset_iUnion).2 fun q hq => (key q hq).2.1
  rw [hcover, integral_biUnion_finset J (fun q hq => (key q hq).1) hpd fun q hq => (key q hq).2.1,
    Finset.sum_congr rfl fun q hq => (key q hq).2.2, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  show (∑ p ∈ Finset.range (kl.1 + 1), ∑ a : α kl.1 kl.2,
    (∫ o in outerPiece Lo Li kl.1 p, f kl.1 kl.2 a o) *
      ∫ i in tuples Li kl.2, g kl.1 kl.2 a i) = _
  refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Finset.sum_mul]
  congr 1
  have hkl' : kl.1 + kl.2 = m := by simpa using hkl
  have hU : tuples Lo kl.1 = ⋃ p ∈ Finset.range (kl.1 + 1), outerPiece Lo Li kl.1 p :=
    Subset.antisymm (fun o ho => by
      obtain ⟨p, hp, h⟩ := exists_mem_outerPiece (Li := Li) ho
      exact mem_iUnion₂.2 ⟨p, by simpa [Nat.lt_succ_iff] using hp, h⟩)
      (iUnion₂_subset fun p _ o ho => ho.1)
  rw [hU, integral_biUnion_finset]
  · exact fun p _ => measurableSet_outerPiece hLo _ p
  · intro p hp q hq hpq
    refine Set.disjoint_left.2 fun o ho ho' => hpq ?_
    simp at hp hq
    rcases lt_trichotomy p q with h | h | h
    · exact absurd ((ho.2 ⟨p, by omega⟩).1 ((ho'.2 ⟨p, by omega⟩).2 h)) (lt_irrefl _)
    · exact h
    · exact absurd ((ho'.2 ⟨q, by omega⟩).1 ((ho.2 ⟨q, by omega⟩).2 h)) (lt_irrefl _)
  · exact fun p _ => (hf _ _ a hkl').mono_set fun o ho => ho.1

end Canon.LevelSplit
