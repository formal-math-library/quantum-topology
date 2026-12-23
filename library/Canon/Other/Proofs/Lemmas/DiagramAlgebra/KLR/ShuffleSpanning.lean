import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleWords

/-!
# Shuffles span the restriction of a KLR algebra

The part `1_{ν,ν'} R(ν + ν')` is spanned over juxtapositions by the words of shuffles: by
induction on the length, such a word times a dot or a crossing is a combination of words of
shuffles, as crossings of two strands of one block move to the top up to shorter words.

## Main statements

* `Canon.KLR.exists_shuffle_sum`: the spanning, on each colour sequence.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  (ν ν' : I →₀ ℕ)

/-- A list of booleans that sends `|ν|` of the `|ν + ν'|` strands to the left. -/
def IsBlockShuffle (f : List Bool) : Prop :=
  f.length = size (ν + ν') ∧ f.count true = size ν

/-- The combinations over juxtapositions of words of shuffles with fewer than `m` crossings. -/
def shuffleSpan (m : ℕ) : Submodule k (KLRAlgebra P (ν + ν')) :=
  Submodule.span k {y | ∃ c f, IsBlockShuffle ν ν' f ∧ (shuffleLetters 0 f).length < m ∧
    y = juxtapose P ν ν' c * crossingWord P (ν + ν') (shuffleLetters 0 f)}

/-- The word of `f` with a juxtaposition on top, up to shorter words of shuffles. -/
def NearShuffle (f : List Bool) (y : KLRAlgebra P (ν + ν')) : Prop :=
  ∃ c, y - juxtapose P ν ν' c * crossingWord P (ν + ν') (shuffleLetters 0 f) ∈
    shuffleSpan P ν ν' (shuffleLetters 0 f).length

variable {P ν ν'}

lemma IsBlockShuffle.swapAt {f : List Bool} (h : IsBlockShuffle ν ν' f) (a : ℕ) :
    IsBlockShuffle ν ν' (KLR.swapAt f a) :=
  ⟨(swapAt_perm f a).length_eq.trans h.1, (count_swapAt f a true).trans h.2⟩

lemma getElem?_swapAt {α : Type*} {l : List α} {a : ℕ} (h : a + 1 < l.length) :
    (swapAt l a)[a]? = l[a + 1]? ∧ (swapAt l a)[a + 1]? = l[a]? :=
  (swapAt_getElem?_self l a).resolve_right fun h' => by
    rw [List.getElem?_eq_getElem h] at h'
    exact Option.some_ne_none _ h'.2

/-- A shuffle without crossings is sorted. -/
lemma getElem?_of_shuffleLetters_eq_nil : ∀ {f : List Bool} {o : ℕ}, shuffleLetters o f = [] →
    ∀ q < f.length, f[q]? = some (decide (q < f.count true))
  | [], _, _, q, hq => by simp at hq
  | b :: f, o, h, q, hq => by
    cases b with
    | true =>
      cases q with
      | zero => simp
      | succ q =>
        simpa using getElem?_of_shuffleLetters_eq_nil (f := f) (o := o + 1) h q (by simpa using hq)
    | false =>
      rw [shuffleLetters, List.append_eq_nil_iff] at h
      have hc : f.count true = 0 := by simpa [length_passLetters] using congrArg List.length h.1
      cases q with
      | zero => simp [hc]
      | succ q => simpa [hc] using getElem?_of_shuffleLetters_eq_nil h.2 q (by simpa using hq)

lemma shuffleSpan_mono {m m' : ℕ} (h : m ≤ m') :
    shuffleSpan P ν ν' m ≤ shuffleSpan P ν ν' m' :=
  Submodule.span_mono fun _ ⟨c, f, hf, hl, he⟩ => ⟨c, f, hf, hl.trans_le h, he⟩

lemma juxtapose_mul_mem_shuffleSpan (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') {m : ℕ}
    {y : KLRAlgebra P (ν + ν')} (hy : y ∈ shuffleSpan P ν ν' m) :
    juxtapose P ν ν' c * y ∈ shuffleSpan P ν ν' m := by
  refine Submodule.span_induction
    (p := fun y _ => juxtapose P ν ν' c * y ∈ shuffleSpan P ν ν' m) ?_ (by simp)
    (fun y z _ _ hy hz => by rw [mul_add]; exact add_mem hy hz)
    (fun r y _ hy => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy) hy
  rintro _ ⟨c', f, hf, hl, rfl⟩
  exact Submodule.subset_span ⟨c * c', f, hf, hl, by rw [map_mul, mul_assoc]⟩

lemma crossingWord_mem_shuffleSpan {f : List Bool} (hf : IsBlockShuffle ν ν' f) {m : ℕ}
    (hm : (shuffleLetters 0 f).length < m) :
    concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) ∈ shuffleSpan P ν ν' m :=
  Submodule.subset_span ⟨1 ⊗ₜ 1, f, hf, hm, by rw [juxtapose_one]⟩

/-- A dot or an idempotent with `1_{ν,ν'}` is a juxtaposition. -/
lemma exists_juxtapose_eq_concatUnit_mul {p : KLRAlgebra P (ν + ν')}
    (hp : p ∈ dotAlgebra P (ν + ν')) :
    (∃ c, concatUnit P ν ν' * p = juxtapose P ν ν' c) ∧
      concatUnit P ν ν' * p = p * concatUnit P ν ν' := by
  classical
  induction hp using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · refine ⟨?_, (x_mul_concatUnit P ν ν' a).symm⟩
      rw [← x_mul_concatUnit]
      rcases lt_or_ge a (size ν) with h | h
      · exact ⟨_, (juxtapose_x_one P h).symm⟩
      · refine ⟨1 ⊗ₜ x P ν' (a - size ν), ?_⟩
        rw [juxtapose_one_x, show size ν + (a - size ν) = a by omega]
    · by_cases h : ∃ t u, s = Seq.append (ν := ν) (ν' := ν') t u
      · obtain ⟨t, u, rfl⟩ := h
        exact ⟨⟨e P t ⊗ₜ e P u, by rw [juxtapose_e, concatUnit_mul_e_append]⟩,
          by rw [concatUnit_mul_e_append, e_append_mul_concatUnit]⟩
      · simp only [not_exists] at h
        have h1 : concatUnit P ν ν' * e P s = 0 := by
          simp only [concatUnit, Finset.sum_mul]
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ =>
            e_mul_of_ne P fun e => h t u e.symm
        have h2 : e P s * concatUnit P ν ν' = 0 := by
          simp only [concatUnit, Finset.mul_sum]
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => e_mul_of_ne P (h t u)
        exact ⟨⟨0, by rw [h1, map_zero]⟩, h1.trans h2.symm⟩
  | algebraMap r =>
    refine ⟨⟨r • (1 ⊗ₜ 1), ?_⟩, (Algebra.commutes r _).symm⟩
    rw [map_smul, juxtapose_one, ← Algebra.commutes, Algebra.smul_def]
  | add p q _ _ hp hq =>
    obtain ⟨⟨⟨c, hc⟩, h1⟩, ⟨⟨c', hc'⟩, h2⟩⟩ := And.intro hp hq
    exact ⟨⟨c + c', by rw [mul_add, hc, hc', map_add]⟩, by rw [mul_add, h1, h2, add_mul]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨⟨⟨c, hc⟩, h1⟩, ⟨⟨c', hc'⟩, h2⟩⟩ := And.intro hp hq
    refine ⟨⟨c * c', ?_⟩, by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]⟩
    rw [map_mul, ← hc', ← mul_assoc _ (concatUnit P ν ν') q, ← hc,
      show concatUnit P ν ν' * p * concatUnit P ν ν' = concatUnit P ν ν' * p by
        rw [mul_assoc, ← h1, ← mul_assoc, concatUnit_mul_self]]
    rw [mul_assoc]

/-- A crossing inside one block with `1_{ν,ν'}` is a juxtaposition. -/
lemma exists_juxtapose_eq_concatUnit_mul_tau {a : ℕ} (h : a + 1 ≠ size ν) :
    ∃ c, concatUnit P ν ν' * tau P (ν + ν') a = juxtapose P ν ν' c := by
  rw [← tau_mul_concatUnit P ν ν' h]
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨_, (juxtapose_tau_one P h).symm⟩
  · refine ⟨1 ⊗ₜ tau P ν' (a - size ν), ?_⟩
    rw [juxtapose_one_tau, show size ν + (a - size ν) = a by omega]

variable (P ν ν') in
/-- Multiplying shorter words of shuffles by a crossing adds at most one crossing. -/
def TauBound (n : ℕ) : Prop :=
  ∀ g, IsBlockShuffle ν ν' g → (shuffleLetters 0 g).length < n → ∀ a,
    concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 g) * tau P (ν + ν') a ∈
      shuffleSpan P ν ν' ((shuffleLetters 0 g).length + 2)

lemma TauBound.mul_tau_mem {n m : ℕ} (hn : TauBound P ν ν' n) (hm : m ≤ n)
    {y : KLRAlgebra P (ν + ν')} (hy : y ∈ shuffleSpan P ν ν' m) (a : ℕ) :
    y * tau P (ν + ν') a ∈ shuffleSpan P ν ν' (m + 1) := by
  refine Submodule.span_induction
    (p := fun y _ => y * tau P (ν + ν') a ∈ shuffleSpan P ν ν' (m + 1)) ?_ (by simp)
    (fun y z _ _ hy hz => by rw [add_mul]; exact add_mem hy hz)
    (fun r y _ hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy) hy
  rintro _ ⟨c, f, hf, hl, rfl⟩
  rw [← juxtapose_mul_concatUnit c, mul_assoc, mul_assoc,
    ← mul_assoc (concatUnit P ν ν')]
  exact juxtapose_mul_mem_shuffleSpan c
    (shuffleSpan_mono (by omega) (hn f hf (hl.trans_le hm) a))

lemma NearShuffle.mem {f : List Bool} {y : KLRAlgebra P (ν + ν')} (h : NearShuffle P ν ν' f y)
    (hf : IsBlockShuffle ν ν' f) {m : ℕ} (hm : (shuffleLetters 0 f).length < m) :
    y ∈ shuffleSpan P ν ν' m := by
  obtain ⟨c, hc⟩ := h
  rw [← sub_add_cancel y (juxtapose P ν ν' c * crossingWord P (ν + ν') (shuffleLetters 0 f))]
  exact add_mem (shuffleSpan_mono hm.le hc) (Submodule.subset_span ⟨c, f, hf, hm, rfl⟩)

lemma NearShuffle.mul_tau {n : ℕ} (hn : TauBound P ν ν' n) {f : List Bool} {a : ℕ}
    (hd : IsDescent f a) (hfn : (shuffleLetters 0 f).length ≤ n) {y : KLRAlgebra P (ν + ν')}
    (h : NearShuffle P ν ν' (KLR.swapAt f a) y) :
    NearShuffle P ν ν' f (y * tau P (ν + ν') a) := by
  obtain ⟨c, hc⟩ := h
  have hl := length_shuffleLetters_of_descent f a 0 hd
  refine ⟨c, ?_⟩
  rw [hl, crossingWord_shuffleLetters_of_descent P f a 0 hd, Nat.zero_add, ← mul_assoc, ← sub_mul]
  exact hn.mul_tau_mem (by omega) hc a

lemma NearShuffle.add_short {f : List Bool} {y z : KLRAlgebra P (ν + ν')}
    (h : NearShuffle P ν ν' f y) (hz : z ∈ shuffleSpan P ν ν' (shuffleLetters 0 f).length) :
    NearShuffle P ν ν' f (y + z) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [add_sub_right_comm]
  exact add_mem hc hz

/-- The three statements proved together by induction on the length of a shuffle. -/
theorem shuffle_mul_mem : ∀ (n : ℕ) (f : List Bool), IsBlockShuffle ν ν' f →
    (shuffleLetters 0 f).length = n →
      (∀ p ∈ dotAlgebra P (ν + ν'),
        concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) * p ∈
          shuffleSpan P ν ν' (n + 1)) ∧
      (∀ a,
        concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) * tau P (ν + ν') a ∈
          shuffleSpan P ν ν' (n + 2)) ∧
      ∀ a, a + 1 < f.length → f[a]? = f[a + 1]? → NearShuffle P ν ν' f
        (concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) *
          tau P (ν + ν') a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  have hB : TauBound P ν ν' n := fun g hg hgn => (ih _ hgn g hg rfl).2.1
  -- dots
  have hA : ∀ p ∈ dotAlgebra P (ν + ν'),
      concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) * p ∈
        shuffleSpan P ν ν' (n + 1) := by
    intro p hp
    by_cases h0 : shuffleLetters 0 f = []
    · obtain ⟨c, hc⟩ := (exists_juxtapose_eq_concatUnit_mul hp).1
      exact Submodule.subset_span ⟨c, f, hf, by omega, by simp [h0, crossingWord, hc]⟩
    obtain ⟨b, hb⟩ := exists_descent h0
    obtain ⟨p', hp', p'', hp'', hpp⟩ := tau_mul_mem_dotAlgebra P b hp
    have hl := length_shuffleLetters_of_descent f b 0 hb
    obtain ⟨hA', -, -⟩ := ih _ (by omega) _ (hf.swapAt b) rfl
    rw [crossingWord_shuffleLetters_of_descent P f b 0 hb, Nat.zero_add, mul_assoc, mul_assoc,
      hpp, ← mul_assoc (concatUnit P ν ν'), mul_add, ← mul_assoc]
    exact add_mem (hB.mul_tau_mem le_rfl (shuffleSpan_mono (by omega) (hA' _ hp')) b)
      (shuffleSpan_mono (by omega) (hA' _ hp''))
  -- crossings of strands of one block
  have hC : ∀ a, a + 1 < f.length → f[a]? = f[a + 1]? → NearShuffle P ν ν' f
      (concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) * tau P (ν + ν') a) := by
    intro a ha he
    by_cases h0 : shuffleLetters 0 f = []
    · have h1 := getElem?_of_shuffleLetters_eq_nil h0 a (by omega)
      rw [he, getElem?_of_shuffleLetters_eq_nil h0 (a + 1) ha, hf.2, Option.some.injEq] at h1
      obtain ⟨c, hc⟩ := exists_juxtapose_eq_concatUnit_mul_tau (P := P) (ν := ν) (ν' := ν')
        (a := a) fun e => by simp [← e] at h1
      exact ⟨c, by simp [h0, crossingWord, hc]⟩
    obtain ⟨b, hb⟩ := exists_descent h0
    have hl := length_shuffleLetters_of_descent f b 0 hb
    have hw := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') f b 0 hb
    have hb1 : b + 1 < f.length := by
      by_contra hc
      simp [IsDescent, List.getElem?_eq_none (by omega : f.length ≤ b + 1)] at hb
    have hlen : (KLR.swapAt f b).length = f.length := (swapAt_perm f b).length_eq
    have hba : b ≠ a := by
      rintro rfl
      rw [hb.1, hb.2] at he
      simp at he
    rcases eq_or_ne b (a + 1) with rfl | hb'
    · -- right, right, left
      obtain ⟨g1, g2⟩ := getElem?_swapAt (l := f) hb1
      have g0 := swapAt_getElem? f (a := a + 1) (b := a) (by omega) (by omega)
      have hd : IsDescent (KLR.swapAt f (a + 1)) a :=
        ⟨by rw [g0, he, hb.1], by rw [g1, hb.2]⟩
      obtain ⟨k1, k2⟩ := getElem?_swapAt (l := KLR.swapAt f (a + 1)) (a := a)
        (by rw [hlen]; omega)
      have k3 := swapAt_getElem? (KLR.swapAt f (a + 1)) (a := a) (b := a + 1 + 1)
        (by omega) (by omega)
      have hl' := length_shuffleLetters_of_descent _ a 0 hd
      obtain ⟨hA'', -, hC''⟩ := ih _ (by omega) _ ((hf.swapAt (a + 1)).swapAt a) rfl
      have h := ((hC'' (a + 1) (by rw [(swapAt_perm _ a).length_eq, hlen]; omega)
        (by rw [k2, k3, g0, g2, he])).mul_tau hB hd (by omega)).mul_tau hB hb (by omega)
      rw [hw, Nat.zero_add, crossingWord_shuffleLetters_of_descent P _ a 0 hd, Nat.zero_add]
      convert h.add_short (shuffleSpan_mono (by omega) (hA'' _ (tau_braid_mem_dotAlgebra P a)))
        using 1
      noncomm_ring
    rcases eq_or_ne (b + 1) a with rfl | hb''
    · -- right, left, left
      obtain ⟨g1, g2⟩ := getElem?_swapAt (l := f) hb1
      have g0 := swapAt_getElem? f (a := b) (b := b + 1 + 1) (by omega) (by omega)
      have hd : IsDescent (KLR.swapAt f b) (b + 1) :=
        ⟨by rw [g2, hb.1], by rw [g0, ← he, hb.2]⟩
      obtain ⟨k1, k2⟩ := getElem?_swapAt (l := KLR.swapAt f b) (a := b + 1) (by rw [hlen]; omega)
      have k3 := swapAt_getElem? (KLR.swapAt f b) (a := b + 1) (b := b) (by omega) (by omega)
      have hl' := length_shuffleLetters_of_descent _ (b + 1) 0 hd
      obtain ⟨hA'', -, hC''⟩ := ih _ (by omega) _ ((hf.swapAt b).swapAt (b + 1)) rfl
      have h := ((hC'' b (by rw [(swapAt_perm _ (b + 1)).length_eq, hlen]; omega)
        (by rw [k3, k1, g1, g0, he])).mul_tau hB hd (by omega)).mul_tau hB hb (by omega)
      rw [hw, Nat.zero_add, crossingWord_shuffleLetters_of_descent P _ (b + 1) 0 hd, Nat.zero_add]
      convert h.add_short (shuffleSpan_mono (by omega)
        (hA'' _ (neg_mem (tau_braid_mem_dotAlgebra P b)))) using 1
      noncomm_ring
    · -- far apart
      obtain ⟨-, -, hC'⟩ := ih _ (by omega) _ (hf.swapAt b) rfl
      have h := (hC' a (by omega) (by
        rw [swapAt_getElem? f (by omega) (by omega), swapAt_getElem? f (by omega) (by omega),
          he])).mul_tau hB hb (by omega)
      rw [hw, Nat.zero_add]
      convert h using 1
      simp only [mul_assoc]
      rcases lt_or_gt_of_ne hba with h' | h'
      · rw [tau_mul_tau P (show b + 1 < a by omega)]
      · rw [tau_mul_tau P (show a + 1 < b by omega)]
  refine ⟨hA, fun a => ?_, hC⟩
  rcases le_or_gt f.length (a + 1) with h | h
  · rw [tau_out P (hf.1.symm.trans_le h), mul_zero]
    exact zero_mem _
  obtain ⟨u, hu⟩ : ∃ u, f[a]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w, hw⟩ : ∃ w, f[a + 1]? = some w := ⟨_, List.getElem?_eq_getElem h⟩
  rcases eq_or_ne u w with rfl | huw
  · exact (hC a h (hu.trans hw.symm)).mem hf (by omega)
  cases u with
  | false =>
    obtain rfl : w = true := by simpa using huw.symm
    have hd : IsDescent f a := ⟨hu, hw⟩
    have hl := length_shuffleLetters_of_descent f a 0 hd
    obtain ⟨hA', -, -⟩ := ih _ (by omega) _ (hf.swapAt a) rfl
    rw [crossingWord_shuffleLetters_of_descent P f a 0 hd, Nat.zero_add, ← mul_assoc, mul_assoc]
    exact shuffleSpan_mono (by omega) (hA' _ (tau_mul_self_mem_dotAlgebra P a))
  | true =>
    obtain rfl : w = false := by simpa using huw.symm
    obtain ⟨g1, g2⟩ := getElem?_swapAt h
    have hd : IsDescent (KLR.swapAt f a) a := ⟨g1.trans hw, g2.trans hu⟩
    have hl := length_shuffleLetters_of_descent _ a 0 hd
    have e := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') _ a 0 hd
    rw [swapAt_swapAt] at hl e
    rw [Nat.zero_add] at e
    rw [mul_assoc, ← e]
    exact crossingWord_mem_shuffleSpan (hf.swapAt a) (by omega)

/-- Shuffles span `1_{ν,ν'} R(ν + ν')` over juxtapositions. -/
theorem concatUnit_mul_mem_iSup_shuffleSpan (r : KLRAlgebra P (ν + ν')) :
    concatUnit P ν ν' * r ∈ ⨆ m, shuffleSpan P ν ν' m := by
  suffices h : ∀ y ∈ ⨆ m, shuffleSpan P ν ν' m, y * r ∈ ⨆ m, shuffleSpan P ν ν' m by
    refine h _ (Submodule.mem_iSup_of_mem 1 ?_)
    let f := List.replicate (size ν) true ++ List.replicate (size ν') false
    have hf : IsBlockShuffle ν ν' f := ⟨by simp [f], by simp [f, List.count_replicate]⟩
    exact Submodule.subset_span ⟨1 ⊗ₜ 1, f, hf,
      by simp [f, shuffleLetters_replicate_append_replicate],
      by simp [f, shuffleLetters_replicate_append_replicate, crossingWord, juxtapose_one]⟩
  have gen : ∀ g : KLRAlgebra P (ν + ν'),
      (∀ f, IsBlockShuffle ν ν' f → concatUnit P ν ν' *
        crossingWord P (ν + ν') (shuffleLetters 0 f) * g ∈ ⨆ m, shuffleSpan P ν ν' m) →
      ∀ y ∈ ⨆ m, shuffleSpan P ν ν' m, y * g ∈ ⨆ m, shuffleSpan P ν ν' m := by
    intro g hg y hy
    have hleft : ∀ c z, z ∈ ⨆ m, shuffleSpan P ν ν' m →
        juxtapose P ν ν' c * z ∈ ⨆ m, shuffleSpan P ν ν' m := fun c z hz =>
      Submodule.iSup_induction _
        (motive := fun z => juxtapose P ν ν' c * z ∈ ⨆ m, shuffleSpan P ν ν' m) hz
        (fun m z hz => Submodule.mem_iSup_of_mem m (juxtapose_mul_mem_shuffleSpan c hz))
        (by simp) (fun z z' h h' => by rw [mul_add]; exact add_mem h h')
    refine Submodule.iSup_induction _
      (motive := fun y => y * g ∈ ⨆ m, shuffleSpan P ν ν' m) hy (fun m y hy => ?_) (by simp)
      (fun y z h h' => by rw [add_mul]; exact add_mem h h')
    refine Submodule.span_induction
      (p := fun y _ => y * g ∈ ⨆ m, shuffleSpan P ν ν' m) ?_ (by simp)
      (fun y z _ _ hy hz => by rw [add_mul]; exact add_mem hy hz)
      (fun r y _ hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy) hy
    rintro _ ⟨c, f, hf, -, rfl⟩
    rw [← juxtapose_mul_concatUnit c, mul_assoc, mul_assoc, ← mul_assoc (concatUnit P ν ν')]
    exact hleft c _ (hg f hf)
  induction r using KLR.induction with
  | algebraMap r =>
    intro y hy
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hy
  | e s =>
    exact gen _ fun f hf =>
      Submodule.mem_iSup_of_mem _ ((shuffle_mul_mem _ f hf rfl).1 _ (e_mem_dotAlgebra P s))
  | x a =>
    exact gen _ fun f hf =>
      Submodule.mem_iSup_of_mem _ ((shuffle_mul_mem _ f hf rfl).1 _ (x_mem_dotAlgebra P a))
  | tau a =>
    exact gen _ fun f hf => Submodule.mem_iSup_of_mem _ ((shuffle_mul_mem _ f hf rfl).2.1 a)
  | add p q hp hq => intro y hy; rw [mul_add]; exact add_mem (hp y hy) (hq y hy)
  | mul p q hp hq => intro y hy; rw [← mul_assoc]; exact hq _ (hp y hy)

/-- On colours `s` each element of `1_{ν,ν'} R(ν + ν')` is a combination of the words of the
shuffles of `s` over juxtapositions. -/
theorem exists_shuffle_sum (s : Seq (ν + ν')) (r : KLRAlgebra P (ν + ν')) :
    ∃ c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      concatUnit P ν ν' * r * e P s = ∑ f, juxtapose P ν ν'
        (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
          (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) := by
  classical
  let S : KLRAlgebra P (ν + ν') → Prop := fun y =>
    ∃ c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      y * e P s = ∑ f, juxtapose P ν ν' (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
        (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s)
  have hadd : ∀ y z, S y → S z → S (y + z) := by
    rintro y z ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by simp [add_mul, hc, hc', Finset.sum_add_distrib]⟩
  have hzero : S 0 := ⟨0, by simp⟩
  refine Submodule.iSup_induction _ (motive := S) (concatUnit_mul_mem_iSup_shuffleSpan r)
    (fun m y hy => ?_) hzero hadd
  refine Submodule.span_induction (p := fun y _ => S y) ?_ hzero
    (fun y z _ _ hy hz => hadd y z hy hz) (fun a y _ hy => ?_) hy
  swap
  · obtain ⟨c, hc⟩ := hy
    exact ⟨a • c, by simp [hc, Finset.smul_sum]⟩
  rintro _ ⟨c, f, hf, -, rfl⟩
  obtain ⟨hwseq, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P f s.1 [] s
    (by rw [hf.1, Seq.length_eq]) rfl
  rw [List.nil_append, List.length_nil] at hwseq
  by_cases hν : (leftPart f s.1 : Multiset I) = Finsupp.toMultiset ν
  · let F : Shuffle ν ν' s := ⟨f, hf.1, hν⟩
    refine ⟨Pi.single F c, ?_⟩
    rw [Finset.sum_eq_single F (fun g _ hg => by simp [hg]) (by simp), Pi.single_eq_same,
      map_mul, juxtapose_e, mul_assoc, mul_assoc]
    congr 1
    rw [show F.leftSeq.append F.rightSeq = wordSeq (shuffleLetters 0 F.1) s from
        Seq.ext hwseq.symm, crossingWord_mul_e, ← mul_assoc, e_mul_self]
  · refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero]
    rw [← juxtapose_mul_concatUnit c, mul_assoc, crossingWord_mul_e, ← mul_assoc, mul_assoc _ _
      (e P _), show concatUnit P ν ν' * e P (wordSeq (shuffleLetters 0 f) s) = 0 from ?_,
      mul_zero, zero_mul]
    simp only [concatUnit, Finset.sum_mul]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => e_mul_of_ne P fun he => hν ?_
    have hh := congrArg Seq.val he
    rw [Seq.append_val, hwseq] at hh
    have hlen : t.1.length = (leftPart f s.1).length := by
      rw [Seq.length_eq, length_leftPart (by rw [hf.1, Seq.length_eq]), hf.2]
    rw [← (List.append_inj hh hlen).1, t.2]

end Canon.KLR

end
