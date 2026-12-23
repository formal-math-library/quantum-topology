/-
The regions between chords at the corners of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Pieces
import Canon.Lemmas.Surface.FatGraph.Efficient.Split

/-!
# Chains

Cut open at the corner after a dart, the chord ends of a vertex are in a line, and chords without
crossings are nested there.  When the chords connect the darts, those which lie below no other
lead from the end of the side of the dart to the start of the side of the next dart: the chain of
the region at the corner.

* `Surface.FatGraph.IsFilling.exists_chains`: the chains, and where they have one chord only.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {a b : G.Dart} {e f : G.Dart × ℕ}

theorem IsChordEnd.mate_ne (h : G.IsChordEnd e) : G.mate e ≠ e := by
  obtain ⟨c, r⟩ := e
  intro he
  have h₁ : G.keyBound c - r = r := congrArg Prod.snd he
  by_cases hc : c ∈ G.marked
  · rw [keyBound_of_mem hc] at h₁
    omega
  · have h0 := h.1
    have hr : r < G.valence c := keyBound_of_notMem hc ▸ h.2
    have h₂ : G.mateDart (c, r) = c := congrArg Prod.fst he
    rw [mateDart_of_le hr.le] at h₂
    exact pow_ne_pow (G := G) (a := c) (i := 0) (j := r) h0
      (by rw [Nat.zero_add]; exact hr) (by simpa using h₂.symm)

/-- The chord end `e` comes before `f` in the line which starts after the corner after `a`. -/
def LinLt (G : FatGraph) (a : G.Dart) (e f : G.Dart × ℕ) : Prop :=
  G.steps a e.1 < G.steps a f.1 ∨ (G.steps a e.1 = G.steps a f.1 ∧ f.2 < e.2)

/-- The steps to a dart some steps further on. -/
private theorem steps_add (h : G.SameVertex a b) {s : ℕ} (hs : s ≤ G.valence a) :
    (G.steps a b + s ≤ G.valence a → G.steps a ((G.σ ^ s) b) = G.steps a b + s) ∧
      (G.valence a < G.steps a b + s →
        G.steps a ((G.σ ^ s) b) + G.valence a = G.steps a b + s) := by
  have h0 := steps_pos h
  have h1 : G.steps a b ≤ G.valence a := steps_le_self h
  have e : (G.σ ^ (G.steps a b + s)) a = (G.σ ^ s) b := by
    rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, pow_steps h]
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · rw [← e]
    exact steps_pow (by omega) hle
  · have e' : (G.σ ^ (G.steps a b + s - G.valence a)) a = (G.σ ^ s) b := by
      rw [← e]
      conv_rhs => rw [show G.steps a b + s = G.steps a b + s - G.valence a + G.valence a by omega]
      rw [σ_pow_add_valence]
    rw [← e', steps_pow (by omega) (show _ ≤ G.valence a by omega)]
    omega

/-- How many steps further on another dart of the line is. -/
private theorem exists_gap {c d : G.Dart} (hc : G.SameVertex a c) (hd : G.SameVertex a d) :
    ∃ j < G.valence a, (G.σ ^ j) c = d ∧
      ((G.steps a c ≤ G.steps a d ∧ j = G.steps a d - G.steps a c) ∨
        (G.steps a d < G.steps a c ∧ j = G.steps a d + G.valence a - G.steps a c)) := by
  have h1 : G.steps a c ≤ G.valence a := steps_le_self hc
  have h2 : G.steps a d ≤ G.valence a := steps_le_self hd
  have h3 := steps_pos hc
  rcases le_or_gt (G.steps a c) (G.steps a d) with h | h
  · refine ⟨_, by omega, ?_, Or.inl ⟨h, rfl⟩⟩
    conv_lhs => arg 2; rw [← pow_steps hc]
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h, pow_steps hd]
  · refine ⟨_, by omega, ?_, Or.inr ⟨h, rfl⟩⟩
    conv_lhs => arg 2; rw [← pow_steps hc]
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), σ_pow_add_valence,
      pow_steps hd]

/-- So many steps after the start of a chord of `r` steps and with this key an end is inside. -/
private def Inside (N R r j q : ℕ) : Prop :=
  (j = 0 ∧ q < r) ∨ (0 < j ∧ j < r) ∨ (j = r ∧ r < N ∧ R - r < q) ∨ (j = 0 ∧ r = N ∧ R - r < q)

/-- In the line an end is between the ends of a chord exactly when it is inside or outside. -/
private theorem inside_line {N R P P' r J j q : ℕ} (hR : R = N ∨ R = 2 * N + 1)
    (hP : 0 < P ∧ P ≤ N) (hJ : 0 < J ∧ J ≤ N) (hr : 0 < r ∧ r ≤ N ∧ r < R) (hq : 0 < q ∧ q < R)
    (hP' : (P + r ≤ N ∧ P' = P + r) ∨ (N < P + r ∧ P' + N = P + r))
    (hj : (P ≤ J ∧ j = J - P) ∨ (J < P ∧ j = J + N - P))
    (hne : ¬(J = P ∧ q = r)) (hne' : ¬(J = P' ∧ q = R - r)) :
    ((P < P' ∨ (P = P' ∧ R - r < r)) →
      (((P < J ∨ (P = J ∧ q < r)) ∧ (J < P' ∨ (J = P' ∧ R - r < q))) ↔ Inside N R r j q)) ∧
    ((P' < P ∨ (P' = P ∧ r < R - r)) →
      (((P' < J ∨ (P' = J ∧ q < R - r)) ∧ (J < P ∨ (J = P ∧ r < q))) ↔ ¬ Inside N R r j q)) := by
  rcases hP' with ⟨hPr, hP'⟩ | ⟨hPr, hP'⟩ <;> rcases hj with ⟨hPJ, hj⟩ | ⟨hPJ, hj⟩ <;>
    subst hj <;> unfold Inside <;>
      refine ⟨fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;> omega

/-- Of two chords with the free arcs forward both ends of the second are inside or neither is. -/
private theorem inside_mate {N R r s j j' : ℕ} (hR : R = N ∨ R = 2 * N + 1)
    (hr : 0 < r ∧ r ≤ N ∧ r < R) (hs : 0 < s ∧ s ≤ N ∧ s < R) (hj : j < N)
    (hj' : (j + s < N ∧ j' = j + s) ∨ (N ≤ j + s ∧ j' = j + s - N))
    (hA : 0 < j → j < r → j + s ≤ r ∨ (R = N ∧ N ≤ j + s))
    (hB : 0 < j → N - j < s → N - j + r ≤ s ∨ (R = N ∧ N ≤ N - j + r))
    (hne : ¬(j = 0 ∧ s = r))
    (hne' : ¬(((r < N ∧ j = r) ∨ (r = N ∧ j = 0)) ∧ s = R - r)) :
    Inside N R r j s ↔ Inside N R r j' (R - s) := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · clear hA hB
    subst h0
    rcases hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> unfold Inside <;> omega
  rcases Nat.lt_trichotomy j r with hjr | hjr | hjr
  · rcases hA h0 hjr with hA | ⟨hA, hA'⟩ <;> clear hB <;>
      rcases hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> unfold Inside <;> omega
  all_goals clear hA
  all_goals
    rcases hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩
  all_goals
    rcases Nat.lt_or_ge (N - j) s with hs' | hs'
  all_goals
    first
    | (clear hB; unfold Inside; omega)
    | (rcases hB h0 hs' with hB | ⟨hB, hB'⟩ <;> unfold Inside <;> omega)

/-- The place of the far end of a chord, counted from another one. -/
private theorem gap_add {N P J J' s j : ℕ} (hP : 0 < P ∧ P ≤ N) (hJ : 0 < J ∧ J ≤ N)
    (hs : 0 < s ∧ s ≤ N)
    (hJ' : (J + s ≤ N ∧ J' = J + s) ∨ (N < J + s ∧ J' + N = J + s))
    (hj : (P ≤ J ∧ j = J - P) ∨ (J < P ∧ j = J + N - P)) :
    0 < J' ∧ J' ≤ N ∧
      ((P ≤ J' ∧ (if j + s < N then j + s else j + s - N) = J' - P) ∨
        (J' < P ∧ (if j + s < N then j + s else j + s - N) = J' + N - P)) := by
  split_ifs <;> omega

private theorem exists_forward (hc : G.IsChordEnd e) :
    e.2 ≤ G.valence e.1 ∨ (G.mate e).2 ≤ G.valence (G.mate e).1 := by
  by_cases h : e.2 ≤ G.valence e.1
  · exact Or.inl h
  by_cases hm : e.1 ∈ G.marked
  · refine Or.inr ?_
    rw [mate_fst, valence_eq_of_sameVertex (sameVertex_mateDart e)]
    exact (hc.mate_snd_le_iff hm).2 (not_le.1 h)
  · exact absurd (hc.le_valence_of_notMem hm) h

/-- Nesting in the line, of two chords with the free arcs forward. -/
private theorem IsNoncrossing.between_forward {E : Set (G.Dart × ℕ)} (hnc : G.IsNoncrossing E)
    (hc : ∀ e ∈ E, G.IsChordEnd e) {c d : G.Dart} {r s : ℕ} (hx : (c, r) ∈ E) (hy : (d, s) ∈ E)
    (hca : G.SameVertex a c) (hda : G.SameVertex a d) (hxy : (d, s) ≠ (c, r))
    (hxy' : (d, s) ≠ G.mate (c, r)) (hr : r ≤ G.valence c) (hs : s ≤ G.valence d) :
    (G.LinLt a (c, r) (G.mate (c, r)) →
      ((G.LinLt a (c, r) (d, s) ∧ G.LinLt a (d, s) (G.mate (c, r))) ↔
        (G.LinLt a (c, r) (G.mate (d, s)) ∧ G.LinLt a (G.mate (d, s)) (G.mate (c, r))))) ∧
    (G.LinLt a (G.mate (c, r)) (c, r) →
      ((G.LinLt a (G.mate (c, r)) (d, s) ∧ G.LinLt a (d, s) (c, r)) ↔
        (G.LinLt a (G.mate (c, r)) (G.mate (d, s)) ∧ G.LinLt a (G.mate (d, s)) (c, r)))) := by
  have hvc := valence_eq_of_sameVertex hca
  have hvd := valence_eq_of_sameVertex hda
  have hkc : G.keyBound c = G.keyBound a := keyBound_eq_of_sameVertex hca
  have hkd : G.keyBound d = G.keyBound a := keyBound_eq_of_sameVertex hda
  have hb₀ : 0 < r := (hc _ hx).1
  have hb₀' : 0 < s := (hc _ hy).1
  have hrR : r < G.keyBound a := hkc ▸ (hc _ hx).2
  have hsR : s < G.keyBound a := hkd ▸ (hc _ hy).2
  obtain ⟨j, hj0, hcd, hjJ⟩ := exists_gap hca hda
  have hdc : (G.σ ^ (G.valence a - j)) d = c := by
    rw [← hcd, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hj0.le, ← hvc,
      σ_pow_valence]
  have hR : G.keyBound a = G.valence a ∨ G.keyBound a = 2 * G.valence a + 1 := by
    by_cases ha : a ∈ G.marked
    · exact Or.inr (keyBound_of_mem ha)
    · exact Or.inl (keyBound_of_notMem ha)
  have hun : ∀ {z : G.Dart}, G.SameVertex a z → z ∉ G.marked → G.keyBound a = G.valence a :=
    fun hz h => keyBound_of_notMem fun ha => h (hz.mem_marked.1 ha)
  have hP : 0 < G.steps a c ∧ G.steps a c ≤ G.valence a := ⟨steps_pos hca, steps_le_self hca⟩
  have hJ : 0 < G.steps a d ∧ G.steps a d ≤ G.valence a := ⟨steps_pos hda, steps_le_self hda⟩
  have hr' : r ≤ G.valence a := hvc ▸ hr
  have hs' : s ≤ G.valence a := hvd ▸ hs
  have hcσ : G.SameVertex a ((G.σ ^ r) c) := hca.trans (sameVertex_σ_pow c r)
  have hdσ : G.SameVertex a ((G.σ ^ s) d) := hda.trans (sameVertex_σ_pow d s)
  have hc1 := steps_add hca hr'
  have hd1 := steps_add hda hs'
  have hP' := (le_or_gt (G.steps a c + r) (G.valence a)).imp (fun h => And.intro h (hc1.1 h))
    fun h => And.intro h (hc1.2 h)
  have hJ' := (le_or_gt (G.steps a d + s) (G.valence a)).imp (fun h => And.intro h (hd1.1 h))
    fun h => And.intro h (hd1.2 h)
  obtain ⟨hJ₀, hJ₁, hkJ⟩ := gap_add hP hJ ⟨hb₀', hs'⟩ hJ' hjJ
  have hne₁ : ¬(G.steps a d = G.steps a c ∧ s = r) := fun ⟨h₁, h₂⟩ =>
    hxy (Prod.ext (eq_of_steps_eq hda hca h₁) h₂)
  have hne₂ : ¬(G.steps a d = G.steps a ((G.σ ^ r) c) ∧ s = G.keyBound a - r) :=
    fun ⟨h₁, h₂⟩ => hxy' (Prod.ext
      (by rw [mate_fst, mateDart_of_le hr]; exact eq_of_steps_eq hda hcσ h₁)
      (by rw [mate_snd, hkc]; exact h₂))
  have hne₃ : ¬(G.steps a ((G.σ ^ s) d) = G.steps a c ∧ G.keyBound a - s = r) :=
    fun ⟨h₁, h₂⟩ => by
      have hm : G.mate (d, s) = (c, r) := Prod.ext
        (by rw [mate_fst, mateDart_of_le hs]; exact eq_of_steps_eq hdσ hca h₁)
        (by rw [mate_snd, hkd]; exact h₂)
      exact hxy' (by rw [← hm, mate_mate (hc _ hy)])
  have hne₄ : ¬(G.steps a ((G.σ ^ s) d) = G.steps a ((G.σ ^ r) c) ∧
      G.keyBound a - s = G.keyBound a - r) := fun ⟨h₁, h₂⟩ => by
    obtain rfl : s = r := by omega
    exact hxy (Prod.ext ((G.σ ^ s).injective (eq_of_steps_eq hdσ hcσ h₁)) rfl)
  have hne₅ : ¬(j = 0 ∧ s = r) := fun ⟨h₁, h₂⟩ => by
    subst h₁
    rw [pow_zero, Equiv.Perm.one_apply] at hcd
    exact hxy (Prod.ext hcd.symm h₂)
  have hne₆ : ¬(((r < G.valence a ∧ j = r) ∨ (r = G.valence a ∧ j = 0)) ∧
      s = G.keyBound a - r) := fun ⟨h₁, h₂⟩ => by
    refine hxy' (Prod.ext ?_ (by rw [mate_snd, hkc]; exact h₂))
    rw [mate_fst, mateDart_of_le hr]
    rcases h₁ with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd.symm
    · rw [pow_zero, Equiv.Perm.one_apply] at hcd
      rw [← hvc, σ_pow_valence]
      exact hcd.symm
  have h₁ := inside_line hR hP hJ ⟨hb₀, hr', hrR⟩ ⟨hb₀', hsR⟩ hP' hjJ hne₁ hne₂
  have h₂ := inside_line hR hP ⟨hJ₀, hJ₁⟩ ⟨hb₀, hr', hrR⟩
    (⟨by omega, by omega⟩ : 0 < G.keyBound a - s ∧ G.keyBound a - s < G.keyBound a)
    hP' hkJ hne₃ hne₄
  have hk : ∀ N, (j + s < N ∧ (if j + s < N then j + s else j + s - N) = j + s) ∨
      (N ≤ j + s ∧ (if j + s < N then j + s else j + s - N) = j + s - N) := fun N =>
    (lt_or_ge (j + s) N).imp (fun h => ⟨h, if_pos h⟩) fun h => ⟨h, if_neg (not_lt.2 h)⟩
  have h₃ := inside_mate hR ⟨hb₀, hr', hrR⟩ ⟨hb₀', hs', hsR⟩ hj0 (hk (G.valence a))
    (fun h0 hlt => (hnc c r j s hx (hcd.symm ▸ hy) hr (hvc.symm ▸ hs') h0 hlt).imp id
      fun h => ⟨hun hca h.1, hvc ▸ h.2⟩)
    (fun h0 hlt => (hnc d s (G.valence a - j) r hy (hdc.symm ▸ hx) hs (hvd.symm ▸ hr') (by omega)
      hlt).imp id fun h => ⟨hun hda h.1, by have := h.2; omega⟩) hne₅ hne₆
  simp only [LinLt, mate_fst, mate_snd, hkc, hkd, mateDart_of_le hr, mateDart_of_le hs]
  exact ⟨fun h => (h₁.1 h).trans (h₃.trans (h₂.1 h).symm),
    fun h => (h₁.2 h).trans ((not_congr h₃).trans (h₂.2 h).symm)⟩

/-- Chords without crossings are nested in the line. -/
theorem IsNoncrossing.between_iff {E : Set (G.Dart × ℕ)} (hnc : G.IsNoncrossing E)
    (hc : ∀ e ∈ E, G.IsChordEnd e) (hm : ∀ e ∈ E, G.mate e ∈ E) (he : e ∈ E) (hf : f ∈ E)
    (hea : G.SameVertex a e.1) (hfa : G.SameVertex a f.1) (hlt : G.LinLt a e (G.mate e))
    (hne : f ≠ e) (hne' : f ≠ G.mate e) :
    (G.LinLt a e f ∧ G.LinLt a f (G.mate e)) ↔
      (G.LinLt a e (G.mate f) ∧ G.LinLt a (G.mate f) (G.mate e)) := by
  suffices H : ∀ x y : G.Dart × ℕ, x ∈ E → y ∈ E → G.SameVertex a x.1 → G.SameVertex a y.1 →
      y ≠ x → y ≠ G.mate x → x.2 ≤ G.valence x.1 → y.2 ≤ G.valence y.1 →
      (G.LinLt a x (G.mate x) → ((G.LinLt a x y ∧ G.LinLt a y (G.mate x)) ↔
        (G.LinLt a x (G.mate y) ∧ G.LinLt a (G.mate y) (G.mate x)))) ∧
      (G.LinLt a (G.mate x) x → ((G.LinLt a (G.mate x) y ∧ G.LinLt a y x) ↔
        (G.LinLt a (G.mate x) (G.mate y) ∧ G.LinLt a (G.mate y) x))) by
    have hme := mate_mate (hc e he)
    have hmf := mate_mate (hc f hf)
    have hea' : G.SameVertex a (G.mate e).1 := hea.trans (sameVertex_mateDart e)
    have hfa' : G.SameVertex a (G.mate f).1 := hfa.trans (sameVertex_mateDart f)
    have hne₂ : G.mate f ≠ e := fun h => hne' (by rw [← h, hmf])
    have hne₃ : G.mate f ≠ G.mate e := fun h => hne (by rw [← hme, ← h, hmf])
    rcases exists_forward (hc e he) with hx | hx <;>
      rcases exists_forward (hc f hf) with hy | hy
    · exact (H e f he hf hea hfa hne hne' hx hy).1 hlt
    · have := (H e _ he (hm f hf) hea hfa' hne₂ hne₃ hx hy).1 hlt
      rw [hmf] at this
      exact this.symm
    · have := (H _ f (hm e he) hf hea' hfa hne' (by rwa [hme]) hx hy).2
      rw [hme] at this
      exact this hlt
    · have := (H _ _ (hm e he) (hm f hf) hea' hfa' hne₃ (by rwa [hme]) hx hy).2
      rw [hme, hmf] at this
      exact (this hlt).symm
  rintro ⟨c, r⟩ ⟨d, s⟩ hx hy hca hda hxy hxy' hr hs
  exact hnc.between_forward hc hx hy hca hda hxy hxy' hr hs

/-- **Filling chords without crossings have a chain at every corner.**  It is a single chord exactly
where the corner has a chord across it. -/
theorem IsFilling.exists_chains {E : Set (G.Dart × ℕ)} (hfill : G.IsFilling E)
    (hnc : G.IsNoncrossing E) (hc : ∀ e ∈ E, G.IsChordEnd e) (hm : ∀ e ∈ E, G.mate e ∈ E)
    (hall : ∀ a, ∃ r, (a, r) ∈ E) :
    ∃ chain : G.Dart → List (G.Dart × ℕ), (∀ a, chain a ≠ []) ∧
      (∀ a, ∀ e ∈ (chain a).head?, e.1 = a ∧ (a, e.2) ∈ E ∧ ∀ r < e.2, (a, r) ∉ E) ∧
      (∀ a, (chain a).IsChain fun e e' =>
        e'.1 = (G.mate e).1 ∧ (G.mate e).2 < e'.2 ∧ (e'.1, e'.2) ∈ E ∧
          (∀ r, (G.mate e).2 < r → r < e'.2 → (e'.1, r) ∉ E)) ∧
      (∀ a, ∀ e ∈ (chain a).getLast?, (G.mate e).1 = G.σ a ∧
        ∀ r, (G.mate e).2 < r → (G.σ a, r) ∉ E) ∧
      ∀ a, 2 ≤ (chain a).length ↔ (a, 1) ∉ E := by
  suffices H : ∀ a, ∃ l : List (G.Dart × ℕ), l ≠ [] ∧
      (∀ e ∈ l.head?, e.1 = a ∧ (a, e.2) ∈ E ∧ ∀ r < e.2, (a, r) ∉ E) ∧
      l.IsChain (fun e e' => e'.1 = (G.mate e).1 ∧ (G.mate e).2 < e'.2 ∧ (e'.1, e'.2) ∈ E ∧
        (∀ r, (G.mate e).2 < r → r < e'.2 → (e'.1, r) ∉ E)) ∧
      (∀ e ∈ l.getLast?, (G.mate e).1 = G.σ a ∧ ∀ r, (G.mate e).2 < r → (G.σ a, r) ∉ E) ∧
      (2 ≤ l.length ↔ (a, 1) ∉ E) by
    choose chain h₁ h₂ h₃ h₄ h₅ using H
    exact ⟨chain, h₁, h₂, h₃, h₄, h₅⟩
  intro a
  -- the rest of a chain, from an end above which no chord straddles
  have walk : ∀ (n : ℕ) (e : G.Dart × ℕ), G.steps a e.1 * (G.keyBound a + 1) ≤ n + e.2 →
      e ∈ E → G.SameVertex a e.1 → G.LinLt a (G.mate e) e →
      (∀ f ∈ E, G.SameVertex a f.1 → G.LinLt a f e → G.LinLt a (G.mate f) e ∨ G.mate f = e) →
      ∃ l : List (G.Dart × ℕ), l.head? = some e ∧
        l.IsChain (fun e e' => e'.1 = (G.mate e).1 ∧ (G.mate e).2 < e'.2 ∧ (e'.1, e'.2) ∈ E ∧
          (∀ r, (G.mate e).2 < r → r < e'.2 → (e'.1, r) ∉ E)) ∧
        ∀ e ∈ l.getLast?, (G.mate e).1 = G.σ a ∧ ∀ r, (G.mate e).2 < r → (G.σ a, r) ∉ E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn he hea hlt hclosed
      have hme := mate_mate (hc e he)
      have hea' : G.SameVertex a (G.mate e).1 := hea.trans (sameVertex_mateDart e)
      have hmne := (hc e he).mate_ne
      -- what lies before the mate is closed under mates
      have hclosed' : ∀ f ∈ E, G.SameVertex a f.1 → G.LinLt a f (G.mate e) →
          G.LinLt a (G.mate f) (G.mate e) := by
        intro f hf hfa hfe
        have hfne : f ≠ e := fun h => by subst h; simp only [LinLt] at hfe hlt; omega
        have hfne' : f ≠ G.mate e := fun h => by subst h; simp only [LinLt] at hfe; omega
        have hmf : G.mate f ≠ e := fun h => hfne' (by rw [← h, mate_mate (hc f hf)])
        have hmf' : G.mate f ≠ G.mate e := fun h => hfne (by
          rw [← mate_mate (hc f hf), h, hme])
        have hb := hnc.between_iff hc hm (hm e he) hf hea' hfa (by rwa [hme]) hfne'
          (by rwa [hme])
        rw [hme] at hb
        have hfa' : G.SameVertex a (G.mate f).1 := hfa.trans (sameVertex_mateDart f)
        rcases hclosed f hf hfa (by simp only [LinLt] at hfe hlt ⊢; omega) with h | h
        swap
        · exact absurd h hmf
        by_contra hcon
        have hmid : G.LinLt a (G.mate e) (G.mate f) := by
          rcases Nat.lt_trichotomy (G.steps a (G.mate f).1) (G.steps a (G.mate e).1) with
            h' | h' | h'
          · exact absurd (Or.inl h') hcon
          · rcases Nat.lt_trichotomy (G.mate f).2 (G.mate e).2 with h'' | h'' | h''
            · exact Or.inr ⟨h'.symm, h''⟩
            · exact absurd (Prod.ext (eq_of_steps_eq hfa' hea' h') h'') hmf'
            · exact absurd (Or.inr ⟨h', h''⟩) hcon
          · exact Or.inl h'
        have := hb.2 ⟨hmid, h⟩
        simp only [LinLt] at this hfe
        omega
      by_cases hex : ∃ r, (G.mate e).2 < r ∧ ((G.mate e).1, r) ∈ E
      · -- the neighbour of the mate starts the rest
        have hr₀ := Nat.find_spec hex
        have hfle : ∀ r, (G.mate e).2 < r → r < Nat.find hex → ((G.mate e).1, r) ∉ E :=
          fun r h h' hr => Nat.find_min hex h' ⟨h, hr⟩
        set f : G.Dart × ℕ := ((G.mate e).1, Nat.find hex) with hfdef
        have hfe : G.LinLt a f (G.mate e) := Or.inr ⟨rfl, hr₀.1⟩
        have hf : f ∈ E := hr₀.2
        have hfmf : G.LinLt a (G.mate f) f := by
          have h := hclosed' f hf hea' hfe
          have hne : G.mate f ≠ f := (hc f hf).mate_ne
          simp only [LinLt, hfdef] at h ⊢
          rcases h with h | ⟨h, h'⟩
          · exact Or.inl h
          · refine Or.inr ⟨h, ?_⟩
            have hd : (G.mate f).1 = (G.mate e).1 :=
              eq_of_steps_eq (hea'.trans (sameVertex_mateDart f)) hea' h
            by_contra hle
            rcases Nat.lt_trichotomy (G.mate f).2 (Nat.find hex) with h'' | h'' | h''
            · have hmem := hm f hf
              rw [show G.mate f = ((G.mate e).1, (G.mate f).2) from Prod.ext hd rfl] at hmem
              exact hfle _ h' h'' hmem
            · exact hne (Prod.ext hd h'')
            · exact hle h''
        have hfbd : Nat.find hex < G.keyBound a := by
          have := (hc f hf).2
          rwa [keyBound_eq_of_sameVertex (show G.SameVertex a f.1 from hea')] at this
        have hebd : e.2 < G.keyBound a := by
          have := (hc e he).2
          rwa [keyBound_eq_of_sameVertex hea] at this
        obtain ⟨m, hm₁, hm₂⟩ : ∃ m < n, G.steps a f.1 * (G.keyBound a + 1) ≤ m + f.2 := by
          refine ⟨n - 1, ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos n with h | h
            · subst h
              have := Nat.le_mul_of_pos_left (G.keyBound a + 1) (steps_pos hea)
              omega
            · omega
          · show G.steps a (G.mate e).1 * _ ≤ n - 1 + Nat.find hex
            rcases hlt with h | ⟨h, h'⟩
            · have h1 := Nat.mul_le_mul_right (G.keyBound a + 1)
                (show G.steps a (G.mate e).1 + 1 ≤ G.steps a e.1 from h)
              rw [Nat.add_mul, Nat.one_mul] at h1
              omega
            · have : e.2 < Nat.find hex := lt_trans h' hr₀.1
              rw [h]
              omega
        obtain ⟨l, hl₁, hl₂, hl₃⟩ := ih m hm₁ f hm₂ hf hea' hfmf fun z hz hza hzf => by
          have h := hclosed' z hz hza (by simp only [LinLt] at hzf hfe ⊢; omega)
          by_cases hzf' : G.mate z = f
          · exact Or.inr hzf'
          refine Or.inl ?_
          simp only [LinLt, hfdef] at h ⊢
          rcases h with h | ⟨h, h'⟩
          · exact Or.inl h
          · refine Or.inr ⟨h, ?_⟩
            have hd : (G.mate z).1 = (G.mate e).1 :=
              eq_of_steps_eq (hza.trans (sameVertex_mateDart z)) hea' h
            by_contra hle
            rcases Nat.lt_trichotomy (G.mate z).2 (Nat.find hex) with h'' | h'' | h''
            · exact hfle _ h' h'' (by rw [← hd]; exact hm z hz)
            · exact hzf' (Prod.ext hd h'')
            · exact hle h''
        have hl : l ≠ [] := fun h => by simp [h] at hl₁
        refine ⟨e :: l, rfl, List.isChain_cons.2 ⟨fun e' he' => ?_, hl₂⟩, fun z hz => hl₃ z ?_⟩
        · rw [hl₁] at he'
          cases he'
          exact ⟨rfl, hr₀.1, hf, hfle⟩
        · rw [List.getLast?_cons_of_ne_nil hl] at hz
          exact hz
      · -- nothing before the mate: only the first dart is left
        push Not at hex
        refine ⟨[e], rfl, List.isChain_singleton _, fun z hz => ?_⟩
        cases hz
        have hone : G.steps a (G.mate e).1 = 1 := by
          by_contra hne1
          have h1 : 1 < G.steps a (G.mate e).1 :=
            lt_of_le_of_ne (steps_pos hea') (Ne.symm hne1)
          -- the darts before would be a part on their own
          have hinv : ∀ p q : G.Dart, Relation.ReflTransGen
              (fun p q => ∃ r, (p, r) ∈ E ∧ G.mateDart (p, r) = q) p q → G.SameVertex a p →
              G.steps a p < G.steps a (G.mate e).1 →
              G.SameVertex a q ∧ G.steps a q < G.steps a (G.mate e).1 := by
            intro p q hpq hp hp'
            induction hpq with
            | refl => exact ⟨hp, hp'⟩
            | tail _ hstep ih' =>
              obtain ⟨r, hr, rfl⟩ := hstep
              obtain ⟨hx, hx'⟩ := ih'
              refine ⟨hx.trans (sameVertex_mateDart (_, r)), ?_⟩
              rcases hclosed' _ hr hx (Or.inl hx') with h | ⟨h, h'⟩
              · exact h
              · have hd : (G.mate (_, r)).1 = (G.mate e).1 :=
                  eq_of_steps_eq (hx.trans (sameVertex_mateDart (_, r))) hea' h
                exact absurd (hd ▸ hm _ hr) (hex _ h')
          have h1' : G.steps a (G.σ a) < G.steps a (G.mate e).1 := by
            rw [steps_σ_self]; exact h1
          obtain ⟨-, hlast⟩ := hinv (G.σ a) a (hfill.1 _ _ (sameVertex_σ a).symm)
            (sameVertex_σ a) h1'
          have := steps_le_self hea'
          omega
        have hd : (G.mate e).1 = G.σ a :=
          eq_of_steps_eq hea' (sameVertex_σ a) (hone.trans (steps_σ_self a).symm)
        exact ⟨hd, fun r hr => hd ▸ hex r hr⟩
  set r₀ := Nat.find (hall a) with hr₀
  have hr : (a, r₀) ∈ E := Nat.find_spec (hall a)
  have hmin : ∀ r < r₀, (a, r) ∉ E := fun r h => Nat.find_min (hall a) h
  have haa : G.steps a a = G.valence a := rfl
  have hlast : ∀ f ∈ E, G.SameVertex a f.1 → f ≠ (a, r₀) → G.LinLt a f (a, r₀) := by
    intro f hf hfa hne
    rcases (steps_le_self hfa).lt_or_eq with h | h
    · exact Or.inl h
    · have hd : f.1 = a := eq_of_steps_eq hfa (SameVertex.refl G a) h
      refine Or.inr ⟨h, ?_⟩
      rcases Nat.lt_trichotomy r₀ f.2 with h' | h' | h'
      · exact h'
      · exact absurd (Prod.ext hd h'.symm) hne
      · exact absurd (show (a, f.2) ∈ E by rw [← hd]; exact hf) (hmin _ h')
  have hma : G.SameVertex a (G.mate (a, r₀)).1 := sameVertex_mateDart (a, r₀)
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := walk (G.valence a * (G.keyBound a + 1)) (a, r₀)
    (by rw [show G.steps a (a, r₀).1 = G.valence a from haa]; exact Nat.le_add_right _ _) hr
    (SameVertex.refl G a) (hlast _ (hm _ hr) hma (hc _ hr).mate_ne) fun f hf hfa _ => by
      by_cases h : G.mate f = (a, r₀)
      · exact Or.inr h
      · exact Or.inl (hlast _ (hm f hf) (hfa.trans (sameVertex_mateDart f)) h)
  refine ⟨l, fun h => by simp [h] at hl₁, fun e he => ?_, hl₂, hl₃, fun h2 ha1 => ?_, fun ha1 => ?_⟩
  · rw [hl₁] at he
    cases he
    exact ⟨rfl, hr, hmin⟩
  · -- a chord across the corner is the whole chain
    have h1 : r₀ = 1 := by
      have h0 : 0 < r₀ := (hc _ hr).1
      by_contra hne
      exact hmin 1 (by omega) ha1
    obtain ⟨x, y, rest, rfl⟩ : ∃ x y rest, l = x :: y :: rest := by
      match l, h2 with
      | x :: y :: rest, _ => exact ⟨x, y, rest, rfl⟩
    cases hl₁
    obtain ⟨hd, hlt, hy, -⟩ := (List.isChain_cons_cons.1 hl₂).1
    have hkb := (hc _ hy).2
    rw [hd, keyBound_mate] at hkb
    simp only [mate_snd, h1] at hlt hkb
    omega
  · by_contra hlen
    obtain rfl : l = [(a, r₀)] := by
      match l, hl₁ with
      | [x], h => cases h; rfl
      | x :: y :: rest, _ => simp at hlen
    obtain ⟨hd, hup⟩ := hl₃ (a, r₀) rfl
    rw [mate_fst] at hd
    have h0 : 0 < r₀ := (hc _ hr).1
    have hr1 : r₀ ≠ 1 := fun h => ha1 (h ▸ hr)
    by_cases hle : r₀ ≤ G.valence a
    · rw [mateDart_of_le hle] at hd
      have := steps_pow h0 hle
      rw [hd, steps_σ_self] at this
      exact hr1 this.symm
    · -- the corner would have no chord over it
      have hM : a ∈ G.marked := by
        by_contra hh
        exact hle ((hc _ hr).le_valence_of_notMem hh)
      have hkb : r₀ < 2 * G.valence a + 1 := keyBound_of_mem hM ▸ (hc _ hr).2
      rw [mateDart_of_lt hM (not_le.1 hle)] at hd
      have hN := valence_pos a
      have hk : r₀ = G.valence a + 2 := by
        rcases Nat.lt_or_ge (r₀ - 1) (G.valence a + 1) with h | h
        · -- the other end would be a lower chord end at `a`
          have h' : r₀ - 1 = G.valence a := by omega
          have hmem := hm _ hr
          rw [show G.mate (a, r₀) = (a, G.valence a) from Prod.ext
            (by rw [mate_fst, mateDart_of_lt hM (not_le.1 hle), h', σ_pow_valence])
            (by rw [mate_snd, keyBound_of_mem hM]; omega)] at hmem
          exact absurd hmem (hmin _ (not_le.1 hle))
        · have e : (G.σ ^ (r₀ - 1 - G.valence a)) a = G.σ a := by
            rw [← hd]
            conv_rhs => rw [show r₀ - 1 = r₀ - 1 - G.valence a + G.valence a by omega]
            rw [σ_pow_add_valence]
          have := steps_pow (x := a) (k := r₀ - 1 - G.valence a) (by omega)
            (show _ ≤ G.valence a by omega)
          rw [e, steps_σ_self] at this
          omega
      have hd' : G.mateDart (a, r₀) = G.σ a := by rw [mateDart_of_lt hM (not_le.1 hle), hd]
      have hmate : G.mate (a, r₀) = (G.σ a, G.valence a - 1) :=
        Prod.ext hd' (by simp only [mate_snd, keyBound_of_mem hM]; omega)
      obtain ⟨b, i, s, hb, his, hs, hbs⟩ := hfill.2 a hM
      have hab : G.SameVertex a b := hb ▸ (sameVertex_σ_pow b i).symm
      rw [valence_eq_of_sameVertex hab] at hs
      -- the chord over the dart crosses that of the corner
      have hP := steps_pos hab
      have hP₁ : G.steps a b ≤ G.valence a := steps_le_self hab
      have hba : G.steps a b ≠ G.valence a := fun h => by
        obtain rfl := eq_of_steps_eq hab (SameVertex.refl G a) h
        exact hmin s (by omega) hbs
      have hwrap : G.valence a < G.steps a b + s := by
        by_contra hwrap
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          exact hba (congrArg (G.steps a) (hb : b = a))
        · have := (steps_add hab (show i ≤ G.valence a by omega)).1 (by omega)
          rw [hb, haa] at this
          omega
      rcases Nat.eq_or_lt_of_le (show 1 ≤ G.steps a b from hP) with h | h
      · have hbσ : b = G.σ a :=
          eq_of_steps_eq hab (sameVertex_σ a) (h.symm.trans (steps_σ_self a).symm)
        exact hup s (by rw [hmate]; show G.valence a - 1 < s; omega) (hbσ ▸ hbs)
      have hbpow : (G.σ ^ (G.steps a b - 1)) (G.σ a) = b := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hP, pow_steps hab]
      have hv : G.valence (G.σ a) = G.valence a := valence_eq_of_sameVertex (sameVertex_σ a)
      rcases hnc (G.σ a) (G.valence a - 1) (G.steps a b - 1) s (hmate ▸ hm _ hr)
        (hbpow.symm ▸ hbs) (by omega) (by omega) (by omega) (by omega) with h' | ⟨h', -⟩
      · omega
      · exact h' ((sameVertex_σ a).mem_marked.1 hM)

end FatGraph

end Surface

end
