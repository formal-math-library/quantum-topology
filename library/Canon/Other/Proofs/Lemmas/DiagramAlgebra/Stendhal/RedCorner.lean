import Canon.Other.Proofs.Lemmas.Algebra.CrossingFamily
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Faithful
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Tail
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedEmbedding
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Relations

/-!
# The corner of triples in the KLR algebra of the extended datum

A cycle of crossings can only bring colour sequences of triples to one another through such
sequences, as a black strand moved past the others keeps the order of the red ones and a red strand
moved past another one cannot come back. So `redEmbedding` is onto the corner. For the same reason
what factors through a sequence beginning with a black colour factors, in the corner, through the
violated triples.

## Main statements

* `Canon.Stendhal.redEmbedding_surjective`: the corner is made of Stendhal diagrams.
* `Canon.Stendhal.mem_violatedImage`: a black first strand gives violated diagrams.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon.KLR

universe u v

open IsCrossingFamily
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

variable (ν) in
/-- The crossings are crossings over the algebra of dots. -/
lemma isCrossingFamily : IsCrossingFamily (dotAlgebra P ν) (tau P ν) where
  comm _ _ h := tau_mul_tau P h
  sq := tau_mul_self_mem_dotAlgebra P
  braid := tau_braid_mem_dotAlgebra P
  pass a _ hp := tau_mul_mem_dotAlgebra P a hp

/-- A cycle moves one colour to the right past the others. -/
lemma wordSeq_cycleLetters_val : ∀ (B A C : List I) (p : I) {s : Seq ν},
    s.1 = A ++ p :: B ++ C →
      (wordSeq (cycleLetters (A.length + B.length) B.length) s).1 = A ++ B ++ p :: C
  | [], A, C, p, s, hs => by simpa [cycleLetters, wordSeq] using hs
  | c :: B, A, C, p, s, hs => by
    have hsw : (s.swap A.length).1 = (A ++ [c]) ++ p :: B ++ C := by
      show swapAt s.1 A.length = _
      rw [hs]
      simp [swapAt_append]
    have hlen : A.length + (c :: B).length = (A ++ [c]).length + B.length := by simp; omega
    rw [List.length_cons, cycleLetters_succ, wordSeq_append]
    show (wordSeq (cycleLetters _ _) (s.swap _)).1 = _
    rw [show A.length + (B.length + 1) - 1 - B.length = A.length by omega,
      show A.length + (B.length + 1) = (A ++ [c]).length + B.length by simp; omega,
      wordSeq_cycleLetters_val B (A ++ [c]) C p hsw]
    simp

/-- A cycle changes the colours by its word. -/
lemma cycleWord_mul_e (n d : ℕ) (s : Seq ν) :
    cycleWord P ν n d * e P s = e P (wordSeq (cycleLetters n d) s) * cycleWord P ν n d := by
  rw [← crossingWord_cycleLetters, crossingWord_mul_e]

end Canon.KLR

namespace Canon.Stendhal

universe u v

open KLR (cycleWord strandAlgebra cycleLetters wordSeq)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

variable (P lam ν) in
/-- The image of `redEmbedding` in the quotient. -/
def embeddedImage : Submodule k (RedAlgebra P lam ν ⧸ redIdeal P lam ν) :=
  LinearMap.range ((IsIdempotentElem.Corner.inclusion k
    (isIdempotentElem_quotient_redUnit P lam ν) :
      RedCorner P lam ν →ₗ[k] _) ∘ₗ (redEmbedding P lam ν).toLinearMap)

/-- An element is in the image when it is the value of a diagram. -/
lemma mem_embeddedImage {y : RedAlgebra P lam ν ⧸ redIdeal P lam ν} :
    y ∈ embeddedImage P lam ν ↔ ∃ t, (redEmbedding P lam ν t).val = y :=
  Iff.rfl

/-- The image is closed under products. -/
lemma mul_mem_embeddedImage {y y' : RedAlgebra P lam ν ⧸ redIdeal P lam ν}
    (hy : y ∈ embeddedImage P lam ν) (hy' : y' ∈ embeddedImage P lam ν) :
    y * y' ∈ embeddedImage P lam ν := by
  obtain ⟨t, rfl⟩ := mem_embeddedImage.1 hy
  obtain ⟨t', rfl⟩ := mem_embeddedImage.1 hy'
  exact mem_embeddedImage.2 ⟨t * t', by rw [map_mul]; rfl⟩

/-- The idempotents of triples are in the image. -/
lemma e_mem_embeddedImage (w : Triple ν ℓ) : redQuotientMap P lam ν (KLR.e (extParams P lam)
    w.toSeq) ∈
    embeddedImage P lam ν :=
  mem_embeddedImage.2 ⟨StendhalAlgebra.e P lam w, by
    rw [← val_redGen_e, redEmbedding, StendhalAlgebra.e, StendhalAlgebra.lift_mk]⟩

/-- A dot on a triple is in the image. -/
lemma x_mul_e_mem_embeddedImage (a : ℕ) (w : Triple ν ℓ) :
    redQuotientMap P lam ν (KLR.x (extParams P lam) _ a * KLR.e (extParams P lam) w.toSeq) ∈
      embeddedImage P lam ν :=
  mem_embeddedImage.2 ⟨StendhalAlgebra.x P lam ν a * StendhalAlgebra.e P lam w, by
    rw [← (Realises.dot (w := w) a).1, map_mul, redEmbedding, StendhalAlgebra.e, StendhalAlgebra.x,
      StendhalAlgebra.lift_mk, StendhalAlgebra.lift_mk]⟩

/-- A crossing of strands that are not both red is in the image. -/
lemma tau_mul_e_mem_embeddedImage {w : Triple ν ℓ} {l₁ l₂ : List (Option I)} {p r : Option I}
    {a : ℕ} (hw : w.1 = l₁ ++ p :: r :: l₂) (ha : a = l₁.length) (h : p ≠ none ∨ r ≠ none) :
    redQuotientMap P lam ν (KLR.tau (extParams P lam) _ a * KLR.e (extParams P lam) w.toSeq) ∈
      embeddedImage P lam ν :=
  mem_embeddedImage.2 ⟨StendhalAlgebra.tau P lam ν a * StendhalAlgebra.e P lam w, by
    rw [← (Realises.crossing (P := P) (lam := lam) hw ha h).1, map_mul, redEmbedding,
      StendhalAlgebra.e, StendhalAlgebra.tau, StendhalAlgebra.lift_mk, StendhalAlgebra.lift_mk]⟩

/-- A black strand, or a red one with only black ones on its way, moves along a cycle. -/
lemma exists_cycleWord_mul_e_mem : ∀ (B A C : List (Option I)) (p : Option I) (z : Triple ν ℓ),
    z.1 = A ++ p :: B ++ C → (p = none → none ∉ B) →
      redQuotientMap P lam ν (cycleWord (extParams P lam) _ (A.length + B.length) B.length * KLR.e
          (extParams P lam) z.toSeq) ∈
          embeddedImage P lam ν ∧
        ∃ z' : Triple ν ℓ,
          wordSeq (cycleLetters (A.length + B.length) B.length) z.toSeq = z'.toSeq
  | [], A, C, p, z, _, _ => ⟨by simpa [cycleWord] using e_mem_embeddedImage z,
      z, by simp [cycleLetters, wordSeq]⟩
  | b :: B, A, C, p, z, hz, h => by
    have hz' : z.1 = A ++ p :: b :: (B ++ C) := by simp [hz]
    have hne : p ≠ none ∨ b ≠ none := by
      rcases p with _ | i
      · exact .inr fun hb => h rfl (by simp [hb])
      · exact .inl (by simp)
    have hsw : (z.swap A.length).1 = (A ++ [b]) ++ p :: B ++ C := by
      simp [z.swap_val_append hz' rfl]
    obtain ⟨hm, z', hz''⟩ := exists_cycleWord_mul_e_mem B (A ++ [b]) C p (z.swap A.length) hsw
      fun hp hB => h hp (List.mem_cons_of_mem _ hB)
    have hlen : A.length + (b :: B).length = (A ++ [b]).length + B.length := by simp; omega
    have hidx : (A ++ [b]).length + B.length - 1 - B.length = A.length := by simp
    refine ⟨?_, z', ?_⟩
    · rw [hlen, List.length_cons, cycleWord, hidx, mul_assoc,
        show KLR.tau (extParams P lam) _ A.length * KLR.e (extParams P lam) z.toSeq =
          KLR.e (extParams P lam) (z.swap A.length).toSeq * (KLR.tau (extParams P lam) _ A.length *
              KLR.e (extParams P lam) z.toSeq) from
          (Realises.crossing (P := P) (lam := lam) hz' rfl hne).2.symm, ← mul_assoc, map_mul]
      exact mul_mem_embeddedImage hm (tau_mul_e_mem_embeddedImage hz' rfl hne)
    · rw [hlen, List.length_cons, KLR.cycleLetters_succ, hidx, KLR.wordSeq_append, ← hz'',
        Triple.toSeq_swap hz' rfl hne]
      rfl

/-- The colours of red strands are below their number. -/
lemma lt_of_inr_mem_colours : ∀ (l : List (Option I)) (m c : ℕ),
    Sum.inr c ∈ colours m l → m ≤ c ∧ c < m + redCount l
  | [], _, _, h => by simp [colours] at h
  | none :: l, m, c, h => by
    simp only [colours, List.mem_cons, Sum.inr.injEq] at h
    rcases h with rfl | h
    · simp [redCount]
    · have := lt_of_inr_mem_colours l (m + 1) c h
      simp only [redCount]
      omega
  | some i :: l, m, c, h => by
    simp only [colours, List.mem_cons, reduceCtorEq, false_or] at h
    exact lt_of_inr_mem_colours l m c h

/-- A list with a red strand has a red colour at least its first label. -/
lemma exists_inr_mem_colours : ∀ (l : List (Option I)) (m : ℕ),
    none ∈ l → ∃ c, Sum.inr c ∈ colours m l
  | none :: l, m, _ => ⟨m, by simp [colours]⟩
  | some i :: l, m, h => by
    obtain ⟨c, hc⟩ := exists_inr_mem_colours l m (by simpa using h)
    exact ⟨c, by simp [colours, hc]⟩

/-- Between two triples there are only Stendhal diagrams. -/
lemma toSeq_mul_mul_toSeq_mem {m : ℕ} (hm : m ≤ KLR.size ν + ℓ) {b : RedAlgebra P lam ν}
    (hb : b ∈ strandAlgebra (extParams P lam) _ m) (w z : Triple ν ℓ) :
    redQuotientMap P lam ν (KLR.e (extParams P lam) w.toSeq * b * KLR.e (extParams P lam) z.toSeq) ∈
        embeddedImage P lam ν := by
  induction m generalizing b w z with
  | zero =>
    suffices H : ∀ z : Triple ν ℓ, redQuotientMap P lam ν (b * KLR.e (extParams P lam) z.toSeq) ∈
        embeddedImage P lam ν ∧
        b * KLR.e (extParams P lam) z.toSeq = KLR.e (extParams P lam) z.toSeq * b by
      rw [mul_assoc, map_mul]
      exact mul_mem_embeddedImage (e_mem_embeddedImage w) (H z).1
    intro z
    induction hb using Algebra.adjoin_induction generalizing z with
    | mem b hb =>
      rcases hb with (⟨a, rfl⟩ | ⟨s, rfl⟩) | ⟨a, ha, rfl⟩
      · exact ⟨x_mul_e_mem_embeddedImage a z, KLR.x_mul_e (extParams P lam) a _⟩
      · rcases eq_or_ne s z.toSeq with rfl | h
        · exact ⟨by rw [KLR.e_mul_self]; exact e_mem_embeddedImage z, rfl⟩
        · rw [KLR.e_mul_of_ne (extParams P lam) h, KLR.e_mul_of_ne (extParams P lam) h.symm,
            map_zero]
          exact ⟨zero_mem _, rfl⟩
      · exact absurd ha (Nat.not_lt_zero _)
    | algebraMap c =>
      refine ⟨?_, Algebra.commutes c _⟩
      rw [← Algebra.smul_def, map_smul]
      exact Submodule.smul_mem _ c (e_mem_embeddedImage z)
    | add b c _ _ hb hc =>
      exact ⟨by rw [add_mul, map_add]; exact add_mem (hb z).1 (hc z).1,
        by rw [add_mul, mul_add, (hb z).2, (hc z).2]⟩
    | mul b c _ _ hb hc =>
      have e : b * c * KLR.e (extParams P lam) z.toSeq = b * KLR.e (extParams P lam) z.toSeq * (c *
          KLR.e (extParams P lam) z.toSeq) := by
        conv_lhs => rw [mul_assoc, ← KLR.e_mul_self (extParams P lam) z.toSeq, ← mul_assoc c, (hc
            z).2, mul_assoc]
        rw [← mul_assoc, mul_assoc b]
      refine ⟨?_, by rw [mul_assoc, (hc z).2, ← mul_assoc, (hb z).2, mul_assoc]⟩
      rw [e, map_mul]
      exact mul_mem_embeddedImage (hb z).1 (hc z).1
  | succ m ih =>
    refine KLR.cycleSpan_induction (extParams P lam)
      (C := fun r => redQuotientMap P lam ν (KLR.e (extParams P lam) w.toSeq * r * KLR.e (extParams
          P lam) z.toSeq) ∈ embeddedImage P lam ν)
      (KLR.strandAlgebra_succ_le (extParams P lam) m hb) (fun c hc l hl => ?_)
      fun y y' hy hy' => by rw [mul_add, add_mul, map_add]; exact add_mem hy hy'
    have hlen := z.length_eq
    obtain ⟨A, p, B, C, hz, hA, hB⟩ : ∃ A p B C,
        z.1 = A ++ p :: B ++ C ∧ A.length = m - l ∧ B.length = l := by
      have h1 : m - l < z.1.length := by omega
      refine ⟨z.1.take (m - l), z.1[m - l], (z.1.drop (m - l + 1)).take l,
        (z.1.drop (m - l + 1)).drop l, ?_, by simp; omega, by simp; omega⟩
      rw [List.append_assoc, List.cons_append, List.take_append_drop,
        ← List.drop_eq_getElem_cons h1, List.take_append_drop]
    subst hB
    obtain rfl : m = A.length + B.length := by omega
    rw [← mul_assoc, mul_assoc _ (cycleWord _ _ _ _)]
    by_cases h : p = none → none ∉ B
    · obtain ⟨hcy, z', hz'⟩ := exists_cycleWord_mul_e_mem (P := P) (lam := lam) B A C p z hz h
      rw [← KLR.e_mul_self (extParams P lam) z.toSeq, ← mul_assoc (cycleWord _ _ _ _),
          KLR.cycleWord_mul_e, hz',
        mul_assoc (KLR.e (extParams P lam) z'.toSeq), ← mul_assoc, map_mul]
      exact mul_mem_embeddedImage (ih (by omega) hc w z') hcy
    obtain ⟨rfl, hB⟩ : p = none ∧ none ∈ B := by simpa using h
    set r := redCount A with hr
    have hzc : z.toSeq.1 = colours 0 A ++ Sum.inr r :: colours (r + 1) B ++
        colours (r + 1 + redCount B) C := by
      show colours 0 z.1 = _
      rw [hz, List.append_assoc, colours_append, zero_add, List.cons_append, colours,
        colours_append]
      simp [hr]
    have ht := KLR.wordSeq_cycleLetters_val _ _ _ _ hzc
    simp only [length_colours] at ht
    set t := wordSeq (cycleLetters (A.length + B.length) B.length) z.toSeq
    suffices h0 : KLR.e (extParams P lam) w.toSeq * c * KLR.e (extParams P lam) t = 0 by
      rw [KLR.cycleWord_mul_e, ← mul_assoc, h0, zero_mul, map_zero]
      exact zero_mem _
    by_contra h0
    have hdrop : ∀ p', A.length + B.length ≤ p' → w.toSeq.1[p']? = t.1[p']? := fun p' hp' => by
      by_contra hne
      exact h0 (KLR.e_mul_mul_e_eq_zero (extParams P lam) hp' hc _ _ hne)
    have hdrop' : w.toSeq.1.drop (A.length + B.length) = t.1.drop (A.length + B.length) :=
      List.ext_getElem? fun p' => by simpa using hdrop _ (Nat.le_add_right _ p')
    have htake : (w.toSeq.1.take (A.length + B.length)).Perm
        (t.1.take (A.length + B.length)) := by
      have e : w.toSeq.1.Perm t.1 := Multiset.coe_eq_coe.1 (w.toSeq.2.trans t.2.symm)
      rw [← List.take_append_drop (A.length + B.length) w.toSeq.1,
        ← List.take_append_drop (A.length + B.length) t.1, hdrop'] at e
      exact (List.perm_append_right_iff _).1 e
    obtain ⟨r', hr'⟩ := exists_inr_mem_colours B (r + 1) hB
    have hr'' : Sum.inr r' ∈ t.1.take (A.length + B.length) := by
      rw [ht, List.take_left' (by simp)]
      exact List.mem_append_right _ hr'
    have hw' : (Sum.inr r' : I ⊕ ℕ) ∈ colours 0 (w.1.take (A.length + B.length)) := by
      have h1 := htake.mem_iff.2 hr''
      have h2 : w.toSeq.1.take (A.length + B.length) =
          colours 0 (w.1.take (A.length + B.length)) := by
        show (colours 0 w.1).take _ = _
        conv_lhs => rw [← List.take_append_drop (A.length + B.length) w.1, colours_append]
        exact List.take_left' (by simp [w.length_eq]; omega)
      rwa [h2] at h1
    have hwd : colours (redCount (w.1.take (A.length + B.length)))
        (w.1.drop (A.length + B.length)) = Sum.inr r :: colours (r + 1 + redCount B) C := by
      have h2 : w.toSeq.1.drop (A.length + B.length) =
          colours (redCount (w.1.take (A.length + B.length))) (w.1.drop (A.length + B.length)) := by
        show (colours 0 w.1).drop _ = _
        conv_lhs => rw [← List.take_append_drop (A.length + B.length) w.1, colours_append, zero_add]
        exact List.drop_left' (by simp [w.length_eq]; omega)
      rw [← h2, hdrop', ht]
      exact List.drop_left' (by simp)
    have hcount : redCount (w.1.take (A.length + B.length)) = r := by
      revert hwd
      rcases w.1.drop (A.length + B.length) with _ | ⟨_ | i, l'⟩ <;>
        simp +contextual [colours]
    have h1 := lt_of_inr_mem_colours _ _ _ hw'
    have h2 := lt_of_inr_mem_colours _ _ _ hr'
    omega

/-- Between two triples there are only Stendhal diagrams. -/
lemma toSeq_mul_toSeq_mem (b : RedAlgebra P lam ν) (w z : Triple ν ℓ) :
    redQuotientMap P lam ν (KLR.e (extParams P lam) w.toSeq * b * KLR.e (extParams P lam) z.toSeq) ∈
        embeddedImage P lam ν :=
  toSeq_mul_mul_toSeq_mem (m := KLR.size (redContent ν ℓ)) (size_redContent ν ℓ).le
    (by rw [KLR.strandAlgebra_eq_top]; trivial) w z

/-- The corner of triples is the image of `redEmbedding`. -/
lemma redUnit_mul_mul_redUnit_mem (b : RedAlgebra P lam ν) :
    redQuotientMap P lam ν (redUnit P lam ν * b * redUnit P lam ν) ∈ embeddedImage P lam ν := by
  rw [redUnit, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine sum_mem fun w _ => ?_
  rw [Finset.mul_sum, map_sum]
  exact sum_mem fun z _ => toSeq_mul_toSeq_mem b w z

variable (P lam ν) in
/-- `redEmbedding` is onto the corner. -/
theorem redEmbedding_surjective : Function.Surjective (redEmbedding P lam ν) := fun X => by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam ν) X.val
  obtain ⟨t, ht⟩ := mem_embeddedImage.1 (redUnit_mul_mul_redUnit_mem b)
  refine ⟨t, IsIdempotentElem.Corner.val_injective ?_⟩
  rw [ht, map_mul, map_mul, hb, IsIdempotentElem.Corner.mul_val,
    IsIdempotentElem.Corner.val_mul_self]

/-! ### Violated diagrams -/

variable (P lam ν) in
/-- The image of the diagrams that vanish in `T^lam`. -/
def violatedImage : Submodule k (RedAlgebra P lam ν ⧸ redIdeal P lam ν) :=
  (LinearMap.ker (TensorProductAlgebra.ofStendhal P lam ν).toLinearMap).map
    ((IsIdempotentElem.Corner.inclusion k (isIdempotentElem_quotient_redUnit P lam ν) :
      RedCorner P lam ν →ₗ[k] _) ∘ₗ (redEmbedding P lam ν).toLinearMap)

/-- An element is in the violated image when it is the value of a diagram that vanishes. -/
lemma mem_violatedImage_iff {y : RedAlgebra P lam ν ⧸ redIdeal P lam ν} :
    y ∈ violatedImage P lam ν ↔ ∃ t, TensorProductAlgebra.ofStendhal P lam ν t = 0 ∧
      (redEmbedding P lam ν t).val = y :=
  Iff.rfl

/-- A black colour in front is kept to the bottom. -/
lemma toSeq_mul_e_mul_toSeq_mem {f : KLR.Seq (redContent ν ℓ)} {i : I}
    {l : List (I ⊕ ℕ)} (hf : f.1 = Sum.inl i :: l) (a b : RedAlgebra P lam ν) (w z : Triple ν ℓ) :
    redQuotientMap P lam ν (KLR.e (extParams P lam) w.toSeq * a * KLR.e (extParams P lam) f * b *
        KLR.e (extParams P lam) z.toSeq) ∈ violatedImage P lam ν := by
  have hfam := (KLR.isCrossingFamily (extParams P lam) (redContent ν ℓ))
  obtain ⟨N, hN⟩ : ∃ N, KLR.size (redContent ν ℓ) = N + 1 := by
    have := f.length_eq
    rw [hf] at this
    exact ⟨l.length, this.symm⟩
  have hrev := hfam.reverse (N - 1)
  have hb : b ∈ IsCrossingFamily.cycleSpan (KLR.dotAlgebra (extParams P lam) _)
      (IsCrossingFamily.reverseFamily (KLR.tau (extParams P lam) _) (N - 1)) N N := by
    refine IsCrossingFamily.span_succ_le hrev N ?_
    have htop : IsCrossingFamily.strandSpan (KLR.dotAlgebra (extParams P lam) _)
        (IsCrossingFamily.reverseFamily (KLR.tau (extParams P lam) (redContent ν ℓ)) (N - 1)) (N +
            1) =
            ⊤ := by
      rw [eq_top_iff, ← KLR.strandAlgebra_eq_top (extParams P lam), hN, strandAlgebra,
          Algebra.adjoin_le_iff]
      rintro y ((⟨c, rfl⟩ | ⟨s, rfl⟩) | ⟨c, hc, rfl⟩)
      · exact IsCrossingFamily.le_strandSpan _ (KLR.x_mem_dotAlgebra (extParams P lam) c)
      · exact IsCrossingFamily.le_strandSpan _ (KLR.e_mem_dotAlgebra (extParams P lam) s)
      · simp only [Set.mem_ofPred_eq] at hc
        have := IsCrossingFamily.mem_strandSpan (B := KLR.dotAlgebra (extParams P lam) (redContent ν
            ℓ))
          (T := IsCrossingFamily.reverseFamily (KLR.tau (extParams P lam) (redContent ν ℓ)) (N - 1))
          (j := N - 1 - c) (n := N + 1) (by omega)
        simpa [IsCrossingFamily.reverseFamily, show N - 1 - (N - 1 - c) = c by omega] using this
    rw [htop]
    simp
  refine IsCrossingFamily.cycleSpan_induction (k := k)
    (C := fun r => redQuotientMap P lam ν (KLR.e (extParams P lam) w.toSeq * a * KLR.e (extParams P
        lam) f * r * KLR.e (extParams P lam) z.toSeq) ∈
      violatedImage P lam ν) hb (fun c hc d hd => ?_)
    fun y y' hy hy' => by rw [mul_add, add_mul, map_add]; exact add_mem hy hy'
  have hcy : ∀ d ≤ N, IsCrossingFamily.cycleProd
      (IsCrossingFamily.reverseFamily (KLR.tau (extParams P lam) (redContent ν ℓ)) (N - 1)) N d =
      KLR.crossingWord (extParams P lam) _ (List.range d) := by
    intro d hd
    induction d with
    | zero => simp [IsCrossingFamily.cycleProd, KLR.crossingWord]
    | succ d ih =>
      rw [IsCrossingFamily.cycleProd, ih (by omega), IsCrossingFamily.reverseFamily,
        if_pos (by omega), show N - 1 - (N - 1 - d) = d by omega]
      simp [KLR.crossingWord, List.range_succ]
  rw [hcy d hd, ← mul_assoc, mul_assoc _ (KLR.crossingWord _ _ _), KLR.crossingWord_mul_e]
  set t := KLR.wordSeq (List.range d) z.toSeq
  have hfront : ∀ (d : ℕ) (A C : List (I ⊕ ℕ)) (p : I ⊕ ℕ) (s : KLR.Seq (redContent ν ℓ)),
      A.length = d → s.1 = A ++ p :: C →
        (KLR.wordSeq (List.range d) s).1 = p :: A ++ C := by
    intro d
    induction d with
    | zero =>
      intro A C p s hA hs
      obtain rfl := List.length_eq_zero_iff.1 hA
      simpa [KLR.wordSeq] using hs
    | succ d ih =>
      intro A C p s hA hs
      obtain ⟨A', c', rfl⟩ : ∃ A' c', A = A' ++ [c'] := by
        rcases List.eq_nil_or_concat' A with rfl | h
        · simp at hA
        · exact h
      have hA' : A'.length = d := by simpa using hA
      rw [List.range_succ, KLR.wordSeq_append,
        ih A' (c' :: C) p _ hA' (show (KLR.wordSeq [d] s).1 = _ by
          show KLR.swapAt s.1 d = _
          rw [hs, ← hA']
          simp [KLR.swapAt_append])]
      simp
  have hzl := z.length_eq
  have hd' : d < z.1.length := by
    rw [size_redContent] at hN
    omega
  have hzs : z.1 = z.1.take d ++ z.1[d] :: z.1.drop (d + 1) := by
    rw [← List.drop_eq_getElem_cons hd', List.take_append_drop]
  by_cases h0 : KLR.e (extParams P lam) f * c * KLR.e (extParams P lam) t = 0
  · rw [← mul_assoc, mul_assoc (KLR.e (extParams P lam) w.toSeq * a), mul_assoc (KLR.e (extParams P
      lam) w.toSeq * a), h0]
    simp
  have hfirst : t.1[0]? = f.1[0]? := by
    by_contra hne
    refine h0 (KLR.e_mul_mul_e_eq_zero_of_avoid (extParams P lam) (q := 0) (S := {c' | 0 < c'})
      (fun c' hc' => by simp only [Set.mem_ofPred_eq] at hc'; omega) ?_ _ _ (Ne.symm hne))
    refine SetLike.le_def.1 (Algebra.adjoin_le (R := k) (S := Algebra.adjoin k (Set.range
      (KLR.x (extParams P lam) (redContent ν ℓ)) ∪ Set.range (KLR.e (extParams P lam)) ∪
        KLR.tau (extParams P lam) (redContent ν ℓ) '' {c' | 0 < c'})) ?_) hc
    rintro y (hy | ⟨j, hj, rfl⟩)
    · exact Algebra.adjoin_mono Set.subset_union_left hy
    · simp only [Set.mem_ofPred_eq] at hj
      rw [IsCrossingFamily.reverseFamily, if_pos (by omega)]
      exact Algebra.subset_adjoin (.inr ⟨_, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩)
  have hzc : z.toSeq.1 = colours 0 (z.1.take d) ++ colourOf (redCount (z.1.take d)) z.1[d] ::
      colours (redCount (z.1.take d) + redCount [z.1[d]]) (z.1.drop (d + 1)) := by
    show colours 0 z.1 = _
    conv_lhs => rw [hzs, colours_append, zero_add]
    rcases z.1[d] with _ | i <;> simp [colours, colourOf, redCount]
  have ht : t.1 = colourOf (redCount (z.1.take d)) z.1[d] :: colours 0 (z.1.take d) ++
      colours (redCount (z.1.take d) + redCount [z.1[d]]) (z.1.drop (d + 1)) :=
    hfront d _ _ _ _ (by simp; omega) hzc
  rw [ht, hf] at hfirst
  simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hfirst
  obtain ⟨i', hi'⟩ : ∃ i', z.1[d] = some i' := by
    rcases hzd : z.1[d] with _ | i'
    · simp [hzd, colourOf] at hfirst
    · exact ⟨i', rfl⟩
  let g : Triple ν ℓ := ⟨some i' :: (z.1.take d ++ z.1.drop (d + 1)), by
    rw [← z.2, Multiset.coe_eq_coe]
    conv_rhs => rw [hzs, hi']
    exact List.perm_middle.symm⟩
  have hg : g.toSeq = t := by
    refine KLR.Seq.ext ?_
    show colours 0 (some i' :: (z.1.take d ++ z.1.drop (d + 1))) = _
    rw [ht, hi', colours, colours_append]
    simp [colourOf, redCount]
  obtain ⟨u₁, hu₁⟩ := mem_embeddedImage.1 (toSeq_mul_toSeq_mem (P := P) (lam := lam)
    (a * KLR.e (extParams P lam) f * c) w g)
  obtain ⟨u₂, hu₂⟩ := mem_embeddedImage.1 (toSeq_mul_toSeq_mem (P := P) (lam := lam)
    (KLR.crossingWord (extParams P lam) _ (List.range d)) g z)
  refine mem_violatedImage_iff.2 ⟨u₁ * StendhalAlgebra.e P lam g * u₂, ?_, ?_⟩
  · rw [map_mul, map_mul, show TensorProductAlgebra.ofStendhal P lam ν
      (StendhalAlgebra.e P lam g) = 0 from
        TensorProductAlgebra.e_eq_zero_of_isViolated P lam ⟨i', _, rfl⟩, mul_zero, zero_mul]
  · have he : (redEmbedding P lam ν (StendhalAlgebra.e P lam g)).val = redQuotientMap P lam ν
      (KLR.e (extParams P lam) g.toSeq) := by
      rw [redEmbedding, StendhalAlgebra.e, StendhalAlgebra.lift_mk, val_redGen_e]
    rw [map_mul, map_mul, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul, hu₁,
      hu₂, he, ← map_mul, ← map_mul, hg]
    congr 1
    have ew : KLR.e (extParams P lam) t * (KLR.crossingWord (extParams P lam) _ (List.range d) *
        KLR.e (extParams P lam) z.toSeq) =
        KLR.crossingWord (extParams P lam) _ (List.range d) * KLR.e (extParams P lam) z.toSeq := by
      rw [← mul_assoc, ← KLR.crossingWord_mul_e, mul_assoc, KLR.e_mul_self]
    simp only [mul_assoc, ew]
    rw [← KLR.crossingWord_mul_e]

/-- In the corner of triples a black first strand gives violated diagrams. -/
theorem mem_violatedImage {f : KLR.Seq (redContent ν ℓ)} {i : I}
    {l : List (I ⊕ ℕ)} (hf : f.1 = Sum.inl i :: l) (a b : RedAlgebra P lam ν) :
    redQuotientMap P lam ν (redUnit P lam ν * (a * KLR.e (extParams P lam) f * b) * redUnit P lam ν)
        ∈
        violatedImage P lam ν := by
  rw [redUnit, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine sum_mem fun w _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine sum_mem fun z _ => ?_
  simpa only [mul_assoc] using toSeq_mul_e_mul_toSeq_mem hf a b w z

/-- A dot on a red first strand lies in the ideal of the red dots. -/
lemma x_zero_mul_e_mem_redIdeal {f : KLR.Seq (redContent ν ℓ)} {m : ℕ}
    {l : List (I ⊕ ℕ)} (hf : f.1 = Sum.inr m :: l) :
    KLR.x (extParams P lam) _ 0 * KLR.e (extParams P lam) f ∈ redIdeal P lam ν := by
  have hm : m < ℓ := by
    have h : (Sum.inr m : I ⊕ ℕ) ∈ Finsupp.toMultiset (redContent ν ℓ) := by
      rw [← f.2, hf]; simp
    simpa [toMultiset_redContent] using h
  have h := Ideal.mul_mem_left (redIdeal P lam ν) (KLR.e (extParams P lam) f)
    (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
  rw [← (commute_redDot m _).eq, redDot, Finset.sum_mul, Finset.sum_eq_single f] at h
  · rwa [mul_assoc, KLR.e_mul_self, hf, List.idxOf_cons_self] at h
  · intro t _ ht
    rw [mul_assoc, KLR.e_mul_of_ne _ ht, mul_zero]
  · simp

end Canon.Stendhal

end
