/-
The classes of a system of chords on the graph with loops at the punctures.
-/
import Canon.Lemmas.Surface.FatGraph.Splitting.CutChoice

/-!
# The classes of chords

On the graph with a loop in every cut corner a chord is an arc between two darts of a vertex: a
forward chord which ends at the cut ends at the loop instead, and the loop is then joined to the
dart after the cut.  The arcs do not cross, so their classes make a partition without crossings.

* `Surface.FatGraph.Cut.Arc`, `Surface.FatGraph.Cut.Related`: the arcs and the classes.
* `Surface.FatGraph.Cut.IsGood.isVertexPartition`: the classes do not cross.
* `Surface.FatGraph.Cut.IsGood.exists_ne_related`: every class has two darts.
* `Surface.FatGraph.Cut.IsGood.exists_not_related`: chords which do not fill make two classes at
  some vertex.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {E : Set (G.Dart × ℕ)}

namespace Cut

variable (C : G.Cut)

/-- The rotation at a cut vertex runs from the dart after the cut through the stems to the
loop. -/
theorem pow_σ_start {c : G.Dart} (hc : c ∈ C.cuts) {i : ℕ} (hi : i < G.valence c) :
    (C.graph.σ ^ i) (.inl (G.σ c)) = .inl ((G.σ ^ i) (G.σ c)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hne : (G.σ ^ i) (G.σ c) ∉ C.cuts := fun h => by
      have e := C.eq_of_sameVertex _ h c hc
        ((sameVertex_σ c).trans (sameVertex_σ_pow _ i)).symm
      rw [← Equiv.Perm.mul_apply, ← pow_succ] at e
      exact pow_ne_pow (i := 0) (a := c) i.succ_pos
        (show i + 1 < 0 + G.valence c by omega) e.symm
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), σ_inl C hne, pow_succ',
      Equiv.Perm.mul_apply]

theorem pow_σ_valence {c : G.Dart} (hc : c ∈ C.cuts) :
    (C.graph.σ ^ G.valence c) (.inl (G.σ c)) = .inr (⟨c, hc⟩, true) := by
  have h := valence_pos c
  conv_lhs => rw [show G.valence c = G.valence c - 1 + 1 from (Nat.sub_add_cancel h).symm]
  rw [pow_succ', Equiv.Perm.mul_apply, C.pow_σ_start hc (Nat.sub_lt h Nat.one_pos),
    pow_valence_sub_one, σ_cut C hc]

theorem pow_σ_valence_succ {c : G.Dart} (hc : c ∈ C.cuts) :
    (C.graph.σ ^ (G.valence c + 1)) (.inl (G.σ c)) = .inr (⟨c, hc⟩, false) := by
  rw [pow_succ', Equiv.Perm.mul_apply, C.pow_σ_valence hc]
  rfl

theorem valence_start {c : G.Dart} (hc : c ∈ C.cuts) :
    C.graph.valence (.inl (G.σ c)) = G.valence c + 2 := by
  have h₂ : (C.graph.σ ^ (G.valence c + 2)) (.inl (G.σ c)) = .inl (G.σ c) := by
    rw [pow_succ', Equiv.Perm.mul_apply, C.pow_σ_valence_succ hc]
    rfl
  refine le_antisymm (steps_le (by omega) h₂) ?_
  by_contra hlt
  have h₀ := pow_steps (SameVertex.refl C.graph (.inl (G.σ c)))
  have hv := valence_pos (G := C.graph) (.inl (G.σ c))
  unfold valence at hlt hv h₂
  rcases lt_trichotomy (C.graph.steps (.inl (G.σ c)) (.inl (G.σ c))) (G.steps c c) with h | h | h
  · rw [C.pow_σ_start hc h] at h₀
    exact pow_ne_pow (i := 0) hv (show _ < 0 + G.steps (G.σ c) (G.σ c) by
      rw [show G.steps (G.σ c) (G.σ c) = G.steps c c from valence_σ c]; omega) (Sum.inl.inj h₀).symm
  · rw [h, show G.steps c c = G.valence c from rfl, C.pow_σ_valence hc] at h₀
    exact Sum.inr_ne_inl h₀
  · rw [show C.graph.steps (.inl (G.σ c)) (.inl (G.σ c)) = G.valence c + 1 by
      unfold valence; omega, C.pow_σ_valence_succ hc] at h₀
    exact Sum.inr_ne_inl h₀

theorem pow_σ_inl {a : G.Dart} (ha : a ∉ G.marked) (i : ℕ) :
    (C.graph.σ ^ i) (.inl a) = .inl ((G.σ ^ i) a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, σ_inl C fun h =>
      ha ((sameVertex_σ_pow a i).mem_marked.2 (C.mem_marked _ h)), pow_succ',
      Equiv.Perm.mul_apply]

theorem valence_inl {a : G.Dart} (ha : a ∉ G.marked) :
    C.graph.valence (.inl a) = G.valence a := by
  refine le_antisymm (steps_le (valence_pos a) ?_) (steps_le (valence_pos _) ?_)
  · rw [C.pow_σ_inl ha, σ_pow_valence]
  · have h := σ_pow_valence (G := C.graph) (.inl a)
    rw [C.pow_σ_inl ha] at h
    exact Sum.inl.inj h

/-- The rotation keeps the cyclic order of the stems. -/
theorem btw_inl {a b d : G.Dart} (h : G.Btw a b d) :
    C.graph.Btw (.inl a) (.inl b) (.inl d) := by
  by_cases ha : a ∈ G.marked
  · obtain ⟨c, hc, hv⟩ := C.exists_mem a ha
    have hσa : G.SameVertex (G.σ c) a := (sameVertex_σ c).symm.trans hv.symm
    obtain ⟨i, hi, rfl⟩ := hσa.exists_pow_lt
    obtain ⟨j, hj, rfl⟩ := (hσa.trans h.1).exists_pow_lt
    obtain ⟨k, hk, rfl⟩ := (hσa.trans h.2.1).exists_pow_lt
    rw [btw_pow_iff hi hj hk] at h
    rw [valence_σ] at hi hj hk
    rw [← C.pow_σ_start hc hi, ← C.pow_σ_start hc hj, ← C.pow_σ_start hc hk,
      btw_pow_iff (by rw [C.valence_start hc]; omega) (by rw [C.valence_start hc]; omega)
        (by rw [C.valence_start hc]; omega)]
    exact h
  · obtain ⟨j, hj, rfl⟩ := h.1.exists_pow_lt
    obtain ⟨k, hk, rfl⟩ := h.2.1.exists_pow_lt
    rw [← C.pow_σ_inl ha j, ← C.pow_σ_inl ha k]
    refine (btw_pow_iff (i := 0) (valence_pos _) (by rwa [C.valence_inl ha])
      (by rwa [C.valence_inl ha])).2 ?_
    exact (btw_pow_iff (i := 0) (valence_pos a) hj hk).1 h

theorem old_pow (c : G.Dart) (n : ℕ) :
    G.SameVertex c (C.old ((C.graph.σ ^ n) (.inl (G.σ c)))) :=
  (sameVertex_σ c).trans (C.sameVertex_iff.1 (sameVertex_σ_pow (G := C.graph) (.inl (G.σ c)) n))

/-- The places of the arcs at a cut vertex. -/
def IsPlace (E : Set (G.Dart × ℕ)) (c : G.Dart) (i j : ℕ) : Prop :=
  (i < G.valence c ∧ i < j ∧ j ≤ G.valence c ∧ ((G.σ ^ i) (G.σ c), j - i) ∈ E) ∨
    (i = G.valence c ∧ j = G.valence c + 1) ∨
    (G.IsCrossedCorner E c ∧ i = 0 ∧ j = G.valence c + 1)

theorem IsPlace.lt {c : G.Dart} {i j : ℕ} (h : IsPlace E c i j) :
    i < j ∧ j < G.valence c + 2 := by
  rcases h with ⟨-, h, h', -⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> omega

/-- An arc of a chord, or one which joins the two ends of a loop, or the loop of a crossed corner
and the dart after it. -/
def Link (E : Set (G.Dart × ℕ)) (p q : C.graph.Dart) : Prop :=
  (∃ a r, a ∉ G.marked ∧ (a, r) ∈ E ∧ p = .inl a ∧ q = .inl (G.mateDart (a, r))) ∨
    ∃ c ∈ C.cuts, ∃ i j, IsPlace E c i j ∧
      p = (C.graph.σ ^ i) (.inl (G.σ c)) ∧ q = (C.graph.σ ^ j) (.inl (G.σ c))

/-- An arc in either direction. -/
def Arc (E : Set (G.Dart × ℕ)) (p q : C.graph.Dart) : Prop :=
  C.Link E p q ∨ C.Link E q p

/-- The classes of the arcs. -/
def Related (E : Set (G.Dart × ℕ)) (p q : C.graph.Dart) : Prop :=
  Relation.ReflTransGen (C.Arc E) p q

variable {C}

theorem Arc.sameVertex {p q : C.graph.Dart} (h : C.Arc E p q) : C.graph.SameVertex p q := by
  have key : ∀ {p q}, C.Link E p q → C.graph.SameVertex p q := by
    rintro p q (⟨a, r, -, -, rfl, rfl⟩ | ⟨c, -, i, j, -, rfl, rfl⟩)
    · exact C.sameVertex_inl (sameVertex_mateDart (a, r))
    · exact (sameVertex_σ_pow _ i).symm.trans (sameVertex_σ_pow _ j)
  exact h.elim key fun h => (key h).symm

theorem sameVertex_cut_of_pow {c d : G.Dart} (hc : c ∈ C.cuts) (hd : d ∈ C.cuts) {i j : ℕ}
    (h : C.graph.SameVertex ((C.graph.σ ^ i) (.inl (G.σ c)))
      ((C.graph.σ ^ j) (.inl (G.σ d)))) : c = d :=
  C.eq_of_sameVertex c hc d hd
    (((C.old_pow c i).trans (C.sameVertex_iff.1 h)).trans (C.old_pow d j).symm)

theorem not_mem_marked_pow {a : G.Dart} (ha : a ∉ G.marked) {c : G.Dart} (hc : c ∈ C.cuts)
    {i : ℕ} : ¬ C.graph.SameVertex (.inl a) ((C.graph.σ ^ i) (.inl (G.σ c))) := fun h =>
  ha (((C.sameVertex_iff.1 h).trans (C.old_pow c i).symm).mem_marked.2 (C.mem_marked c hc))

namespace IsGood

variable (hC : C.IsGood E) (hE : G.IsChordSystem E)

include hE

theorem mem_of_link_inl {a : G.Dart} (ha : a ∉ G.marked) {p q : C.graph.Dart}
    (h : C.Arc E p q) {i k : ℕ} (hk : k < G.valence a) (hik : i < k)
    (hp : p = (C.graph.σ ^ i) (.inl a)) (hq : q = (C.graph.σ ^ k) (.inl a)) :
    ((G.σ ^ i) a, k - i) ∈ E := by
  rw [C.pow_σ_inl ha] at hp hq
  have ha' : ∀ n, (G.σ ^ n) a ∉ G.marked := fun n h => ha ((sameVertex_σ_pow a n).mem_marked.2 h)
  have key : ∀ {b r}, (b, r) ∈ E → b = (G.σ ^ i) a → G.mateDart (b, r) = (G.σ ^ k) a →
      r = k - i := by
    intro b r hbr hb hm
    subst hb
    have hr := (hE.isChordEnd _ hbr).le_valence_of_notMem (ha' i)
    have hr' := (hE.isChordEnd _ hbr).2
    rw [keyBound_of_notMem (ha' i)] at hr'
    have hv : G.valence ((G.σ ^ i) a) = G.valence a := valence_σ_pow a i
    rw [mateDart_of_le hr, ← Equiv.Perm.mul_apply, ← pow_add] at hm
    by_contra hne
    rcases lt_or_gt_of_ne (show r + i ≠ k by omega) with h' | h'
    · exact pow_ne_pow h' (show k < r + i + G.valence a by omega) hm
    · exact pow_ne_pow h' (show r + i < k + G.valence a by omega) hm.symm
  rcases h with h | h
  · rcases h with ⟨b, r, -, hbr, e₁, e₂⟩ | ⟨c, hc, x, y, -, e₁, -⟩
    · have hb := Sum.inl.inj (hp.symm.trans e₁).symm
      exact key hbr hb (Sum.inl.inj (e₂.symm.trans hq)) ▸ hb ▸ hbr
    · exact absurd (by rw [← e₁, hp]; exact C.sameVertex_inl (sameVertex_σ_pow a i))
        (C.not_mem_marked_pow ha hc)
  · rcases h with ⟨b, r, -, hbr, e₁, e₂⟩ | ⟨c, hc, x, y, -, -, e₂⟩
    · have hm : G.mate (b, r) = (G.mateDart (b, r), (G.mate (b, r)).2) := rfl
      have hmem : (G.mateDart (b, r), (G.mate (b, r)).2) ∈ E := hm ▸ hE.mate_mem _ hbr
      have hback : G.mateDart (G.mateDart (b, r), (G.mate (b, r)).2) = b :=
        congrArg Prod.fst (mate_mate (hE.isChordEnd _ hbr))
      have hb : G.mateDart (b, r) = (G.σ ^ i) a := Sum.inl.inj (e₂.symm.trans hp)
      have hk' : b = (G.σ ^ k) a := Sum.inl.inj (e₁.symm.trans hq)
      exact key hmem hb (hback.trans hk') ▸ hb ▸ hmem
    · exact absurd (by rw [← e₂, hp]; exact C.sameVertex_inl (sameVertex_σ_pow a i))
        (C.not_mem_marked_pow ha hc)

omit hE in
theorem isPlace_of_arc {c : G.Dart} (hc : c ∈ C.cuts) {p q : C.graph.Dart}
    (h : C.Arc E p q) {i k : ℕ} (hi : i < G.valence c + 2) (hk : k < G.valence c + 2)
    (hik : i < k) (hp : p = (C.graph.σ ^ i) (.inl (G.σ c)))
    (hq : q = (C.graph.σ ^ k) (.inl (G.σ c))) : IsPlace E c i k := by
  have hinj : ∀ {x y : ℕ}, x < G.valence c + 2 → y < G.valence c + 2 →
      (C.graph.σ ^ x) (.inl (G.σ c)) = (C.graph.σ ^ y) (.inl (G.σ c)) → x = y := by
    intro x y hx hy e
    rw [← C.valence_start hc] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact pow_ne_pow h' (lt_of_lt_of_le hy (Nat.le_add_left _ _)) e
    · exact pow_ne_pow h' (lt_of_lt_of_le hx (Nat.le_add_left _ _)) e.symm
  have hno : ∀ {a r}, a ∉ G.marked → (p = .inl a ∨ q = .inl a) → (a, r) ∈ E → False := by
    rintro a r ha (e | e) -
    · exact C.not_mem_marked_pow ha hc (by rw [← e, hp])
    · exact C.not_mem_marked_pow ha hc (by rw [← e, hq])
  rcases h with h | h
  · rcases h with ⟨a, r, ha, har, e₁, -⟩ | ⟨d, hd, x, y, hxy, e₁, e₂⟩
    · exact (hno ha (Or.inl e₁) har).elim
    obtain rfl := C.sameVertex_cut_of_pow hd hc (i := x) (j := i) (by rw [← e₁, hp])
    rwa [hinj hi (by have := hxy.lt; omega) (hp.symm.trans e₁),
      hinj hk hxy.lt.2 (hq.symm.trans e₂)]
  · rcases h with ⟨a, r, ha, har, e₁, -⟩ | ⟨d, hd, x, y, hxy, e₁, e₂⟩
    · exact (hno ha (Or.inr e₁) har).elim
    obtain rfl := C.sameVertex_cut_of_pow hd hc (i := y) (j := i) (by rw [← e₂, hp])
    have := hinj hi hxy.lt.2 (hp.symm.trans e₂)
    have := hinj hk (by have := hxy.lt; omega) (hq.symm.trans e₁)
    have := hxy.lt
    omega

/-- Two arcs at a cut vertex do not cross. -/
theorem place_noncrossing {c : G.Dart} (hc : c ∈ C.cuts) {i j k l : ℕ}
    (h : IsPlace E c i k) (h' : IsPlace E c j l) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    False := by
  rcases h with ⟨hi, -, hk, hmem⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rcases h' with ⟨hj, -, hl, hmem'⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · have hv : G.valence ((G.σ ^ i) (G.σ c)) = G.valence c := by rw [valence_σ_pow, valence_σ]
      have hm : (G.σ ^ i) (G.σ c) ∈ G.marked :=
        ((sameVertex_σ c).trans (sameVertex_σ_pow _ i)).mem_marked.1 (C.mem_marked c hc)
      have hcr := hE.isNoncrossing _ (k - i) (j - i) (l - j) hmem
        (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]; exact hmem')
        (by rw [hv]; omega) (by rw [hv]; omega) (by omega) (by omega)
      rcases hcr with h' | h'
      · omega
      · exact h'.1 hm
    · omega
    · omega
  · have := h'.lt
    omega
  · have := h'.lt
    omega

theorem cross_false {a b c d : C.graph.Dart} (hac : C.Arc E a c) (hbd : C.Arc E b d)
    (h₁ : C.graph.Btw a b c) (h₂ : C.graph.Btw c d a) : False := by
  have hb : C.graph.SameVertex a b := h₁.1
  have hd : C.graph.SameVertex a d := h₂.2.1.symm.trans h₂.1
  -- all four darts seen from one of the vertex
  obtain ⟨x, N, hN, hxa, hplace⟩ : ∃ (x : C.graph.Dart) (N : ℕ), C.graph.valence x = N ∧
      C.graph.SameVertex x a ∧ ∀ i j k l, i < N → j < N → k < N → l < N → i < j → j < k → k < l →
        C.Arc E ((C.graph.σ ^ i) x) ((C.graph.σ ^ k) x) →
        C.Arc E ((C.graph.σ ^ j) x) ((C.graph.σ ^ l) x) → False := by
    by_cases ha : C.old a ∈ G.marked
    · obtain ⟨e, he, hv⟩ := C.exists_mem _ ha
      refine ⟨.inl (G.σ e), _, C.valence_start he,
        C.sameVertex_iff.2 ((sameVertex_σ e).symm.trans hv.symm),
        fun i j k l hi hj hk hl hij hjk hkl h h' => ?_⟩
      exact place_noncrossing hE he (isPlace_of_arc he h hi hk (hij.trans hjk) rfl rfl)
        (isPlace_of_arc he h' hj hl (hjk.trans hkl) rfl rfl) hij hjk hkl
    · refine ⟨.inl (C.old a), _, C.valence_inl ha,
        C.sameVertex_iff.2 (SameVertex.refl G _), fun i j k l hi hj hk hl hij hjk hkl h h' => ?_⟩
      have m₁ := mem_of_link_inl hE ha h hk (hij.trans hjk) rfl rfl
      have m₂ := mem_of_link_inl hE ha h' hl (hjk.trans hkl) rfl rfl
      have hv : G.valence ((G.σ ^ i) (C.old a)) = G.valence (C.old a) := valence_σ_pow _ i
      have hcr := hE.isNoncrossing _ (k - i) (j - i) (l - j) m₁
        (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]; exact m₂)
        (by rw [hv]; omega) (by rw [hv]; omega) (by omega) (by omega)
      rcases hcr with h'' | ⟨-, h''⟩
      · omega
      · rw [hv] at h''
        omega
  obtain ⟨i, hi, rfl⟩ := hxa.exists_pow_lt
  obtain ⟨j, hj, rfl⟩ := (hxa.trans hb).exists_pow_lt
  obtain ⟨k, hk, rfl⟩ := (hxa.trans h₁.2.1).exists_pow_lt
  obtain ⟨l, hl, rfl⟩ := (hxa.trans hd).exists_pow_lt
  rw [btw_pow_iff hi hj hk] at h₁
  rw [btw_pow_iff hk hl hi] at h₂
  rw [hN] at hi hj hk hl
  rcases h₁ with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases h₂ with ⟨p', q'⟩ | ⟨p', q'⟩ | ⟨p', q'⟩
  all_goals first
    | exact hplace i j k l hi hj hk hl (by omega) (by omega) (by omega) hac hbd
    | exact hplace j k l i hj hk hl hi (by omega) (by omega) (by omega) hbd hac.symm
    | exact hplace k l i j hk hl hi hj (by omega) (by omega) (by omega) hac.symm hbd.symm
    | exact hplace l i j k hl hi hj hk (by omega) (by omega) (by omega) hbd.symm hac

/-- **The classes of the arcs do not cross.** -/
theorem isVertexPartition : C.graph.IsVertexPartition (C.Related E) :=
  isVertexPartition_reflTransGen (fun h => h.symm) Arc.sameVertex
    fun h h' h₁ h₂ => (cross_false hE h h' h₁ h₂).elim

include hC

omit hE in
theorem related_of_forward {c : G.Dart} (hc : c ∈ C.cuts) {i s : ℕ} (hi : i < G.valence c)
    (hs0 : 0 < s) (hs : s ≤ G.valence c) (h : ((G.σ ^ i) (G.σ c), s) ∈ E) :
    C.Related E (.inl ((G.σ ^ i) (G.σ c))) (.inl ((G.σ ^ (i + s)) (G.σ c))) := by
  have hle := hC c hc i s hi hs h
  have hp : IsPlace E c i (i + s) :=
    Or.inl ⟨hi, by omega, hle, by rwa [Nat.add_sub_cancel_left]⟩
  have h₁ : C.Arc E ((C.graph.σ ^ i) (.inl (G.σ c))) ((C.graph.σ ^ (i + s)) (.inl (G.σ c))) :=
    Or.inl (Or.inr ⟨c, hc, i, i + s, hp, rfl, rfl⟩)
  rw [C.pow_σ_start hc hi] at h₁
  rcases eq_or_lt_of_le hle with he | hlt
  · -- round the loop
    have hcr : G.IsCrossedCorner E c := ⟨i, s, hi, hs, h, he⟩
    have h₂ : C.Arc E ((C.graph.σ ^ G.valence c) (.inl (G.σ c)))
        ((C.graph.σ ^ (G.valence c + 1)) (.inl (G.σ c))) :=
      Or.inl (Or.inr ⟨c, hc, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩)
    have h₃ : C.Arc E ((C.graph.σ ^ (G.valence c + 1)) (.inl (G.σ c)))
        ((C.graph.σ ^ 0) (.inl (G.σ c))) :=
      Or.inr (Or.inr ⟨c, hc, _, _, Or.inr (Or.inr ⟨hcr, rfl, rfl⟩), rfl, rfl⟩)
    rw [he] at h₁
    have hN : (G.σ ^ (i + s)) (G.σ c) = G.σ c := by
      rw [he, ← valence_σ c]
      exact σ_pow_valence _
    rw [hN]
    exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃
  · rw [C.pow_σ_start hc hlt] at h₁
    exact Relation.ReflTransGen.single h₁

/-- The two ends of a chord are related. -/
theorem related_mateDart {a : G.Dart} {r : ℕ} (h : (a, r) ∈ E) :
    C.Related E (.inl a) (.inl (G.mateDart (a, r))) := by
  by_cases ha : a ∈ G.marked
  swap
  · exact Relation.ReflTransGen.single (Or.inl (Or.inl ⟨a, r, ha, h, rfl, rfl⟩))
  obtain ⟨c, hc, hv⟩ := C.exists_mem a ha
  have hvc : G.SameVertex (G.σ c) a := (sameVertex_σ c).symm.trans hv.symm
  have key : ∀ {b s}, G.SameVertex (G.σ c) b → (b, s) ∈ E → s ≤ G.valence b →
      C.Related E (.inl b) (.inl (G.mateDart (b, s))) := by
    intro b s hb hbs hs
    obtain ⟨i, hi, rfl⟩ := hb.exists_pow_lt
    rw [valence_σ] at hi
    have hv' : G.valence ((G.σ ^ i) (G.σ c)) = G.valence c := by rw [valence_σ_pow, valence_σ]
    rw [mateDart_of_le hs, ← Equiv.Perm.mul_apply (G.σ ^ s), ← pow_add, Nat.add_comm]
    exact hC.related_of_forward hc hi (hE.pos_of_mem hbs) (hv' ▸ hs) hbs
  by_cases hr : r ≤ G.valence a
  · exact key hvc h hr
  · have hm := hE.mate_mem _ h
    have hsv := sameVertex_mateDart (a, r)
    have hle : (G.mate (a, r)).2 ≤ G.valence a :=
      ((hE.isChordEnd _ h).mate_snd_le_iff ha).2 (not_le.1 hr)
    have hk := key (hvc.trans hsv) (show (G.mateDart (a, r), (G.mate (a, r)).2) ∈ E from hm)
      (by rw [valence_eq_of_sameVertex hsv]; exact hle)
    rw [show G.mateDart (G.mateDart (a, r), (G.mate (a, r)).2) = a from
      congrArg Prod.fst (mate_mate (hE.isChordEnd _ h))] at hk
    exact (isVertexPartition hE).equivalence.symm hk

omit hC hE in
theorem related_loop (r : {d // d ∈ C.cuts}) (b : Bool) :
    C.Related E (.inr (r, b)) (.inr (r, !b)) := by
  have h : C.Arc E (.inr (r, true)) (.inr (r, false)) := by
    refine Or.inl (Or.inr ⟨r.1, r.2, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩)
    · rw [C.pow_σ_valence r.2]
    · rw [C.pow_σ_valence_succ r.2]
  cases b
  · exact Relation.ReflTransGen.single h.symm
  · exact Relation.ReflTransGen.single h

/-- A chord from a dart to itself runs to the loop. -/
theorem exists_related_inr {a : G.Dart} {r : ℕ} (hr : (a, r) ∈ E) (hne : G.mateDart (a, r) = a) :
    ∃ b, C.Related E (.inl a) (.inr b) := by
  have ha : a ∈ G.marked := by
    by_contra ha
    have hr' := (hE.isChordEnd _ hr).2
    rw [keyBound_of_notMem ha] at hr'
    rw [mateDart_of_le hr'.le] at hne
    exact pow_ne_pow (i := 0) (hE.pos_of_mem hr) (show r < 0 + G.valence a by omega) hne.symm
  obtain ⟨c, hc, hv⟩ := C.exists_mem a ha
  obtain ⟨s, hs, hsN⟩ : ∃ s, (a, s) ∈ E ∧ s = G.valence a := by
    have hb := hE.isChordEnd _ hr
    have hM := keyBound_of_mem ha
    have hb' := hb.2
    by_cases hle : r ≤ G.valence a
    · refine ⟨r, hr, le_antisymm hle ?_⟩
      rw [mateDart_of_le hle] at hne
      exact steps_le (hE.pos_of_mem hr) hne
    · rw [mateDart_of_lt ha (not_le.1 hle)] at hne
      refine ⟨(G.mate (a, r)).2, ?_, ?_⟩
      · have := hE.mate_mem _ hr
        rwa [show G.mate (a, r) = (a, (G.mate (a, r)).2) from
          Prod.ext (by rw [mate_fst, mateDart_of_lt ha (not_le.1 hle)]; exact hne) rfl] at this
      · rw [mate_snd]
        simp only at hb' ⊢
        have hle' : G.valence a ≤ r - 1 := not_lt.1 fun hlt =>
          pow_ne_pow (i := 0) (show 0 < r - 1 by have := valence_pos a; omega)
            (show r - 1 < 0 + G.valence a by omega) hne.symm
        by_contra hne'
        have hv : r - 1 - G.valence a < G.valence a := by omega
        have e : (G.σ ^ (r - 1 - G.valence a)) a = a := by
          conv_rhs => rw [← hne, ← Nat.sub_add_cancel hle']
          rw [σ_pow_add_valence]
        exact pow_ne_pow (i := 0) (show 0 < r - 1 - G.valence a by omega)
          (show r - 1 - G.valence a < 0 + G.valence a by omega) e.symm
  obtain ⟨i, hi, e⟩ := ((sameVertex_σ c).symm.trans hv.symm).exists_pow_lt
  rw [valence_σ] at hi
  have hvN : G.valence a = G.valence c := valence_eq_of_sameVertex hv.symm
  subst e
  have hle := hC c hc i s hi (by omega) hs
  obtain rfl : i = 0 := by omega
  refine ⟨(⟨c, hc⟩, true), Relation.ReflTransGen.single (Or.inl (Or.inr ⟨c, hc, 0,
    G.valence c, Or.inl ⟨hi, by omega, le_rfl, ?_⟩, ?_, ?_⟩))⟩
  · rwa [Nat.sub_zero, ← hvN, ← hsN]
  · rw [C.pow_σ_start hc hi]
  · rw [C.pow_σ_valence hc]

/-- Every class has two darts. -/
theorem exists_ne_related (p : C.graph.Dart) : ∃ q, C.Related E p q ∧ q ≠ p := by
  rcases p with a | ⟨r, b⟩
  swap
  · exact ⟨_, related_loop r b, fun e => by cases b <;> simp at e⟩
  obtain ⟨r, hr⟩ := hE.exists_mem a
  by_cases hne : G.mateDart (a, r) = a
  swap
  · exact ⟨_, hC.related_mateDart hE hr, fun e => hne (Sum.inl.inj e)⟩
  obtain ⟨b, hb⟩ := hC.exists_related_inr hE hr hne
  exact ⟨_, hb, Sum.inr_ne_inl⟩

omit hC in
/-- A class gives chords joining its stems. -/
theorem reflTransGen_of_related {p q : C.graph.Dart} (h : C.Related E p q)
    {π : C.graph.Dart → G.Dart}
    (hπ : ∀ a, π (.inl a) = a) (hπ' : ∀ r b, π (.inr (r, b)) = G.σ r.1) :
    Relation.ReflTransGen (fun x y => ∃ r, (x, r) ∈ E ∧ G.mateDart (x, r) = y) (π p) (π q) := by
  have step : ∀ {p q}, C.Link E p q → π p = π q ∨
      (∃ r, (π p, r) ∈ E ∧ G.mateDart (π p, r) = π q) := by
    rintro p q (⟨a, r, -, har, rfl, rfl⟩ | ⟨c, hc, i, j, hij, rfl, rfl⟩)
    · exact Or.inr ⟨r, by rw [hπ]; exact har, by rw [hπ, hπ]⟩
    rcases hij with ⟨hi, hlt, hj, hmem⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · refine Or.inr ⟨j - i, ?_, ?_⟩
      · rw [C.pow_σ_start hc hi, hπ]
        exact hmem
      · rw [C.pow_σ_start hc hi, hπ, mateDart_of_le
          (by rw [valence_σ_pow, valence_σ]; omega), ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel hlt.le]
        rcases eq_or_lt_of_le hj with rfl | hj'
        · rw [C.pow_σ_valence hc, hπ', ← valence_σ c, σ_pow_valence]
        · rw [C.pow_σ_start hc hj', hπ]
    · rw [C.pow_σ_valence hc, C.pow_σ_valence_succ hc, hπ', hπ']
      exact Or.inl rfl
    · rw [C.pow_σ_valence_succ hc, hπ', pow_zero]
      exact Or.inl (hπ _)
  induction h with
  | refl => exact .refl
  | @tail x y _ hs ih =>
    rcases hs with hs | hs
    · rcases step hs with e | h'
      exacts [e ▸ ih, ih.tail h']
    · rcases step hs with e | ⟨r, hr, e⟩
      · exact e ▸ ih
      · have hm : (G.mateDart (π y, r), (G.mate (π y, r)).2) ∈ E := hE.mate_mem _ hr
        have hm' : G.mateDart (G.mateDart (π y, r), (G.mate (π y, r)).2) = π y :=
          congrArg Prod.fst (mate_mate (hE.isChordEnd _ hr))
        rw [e] at hm hm'
        exact ih.tail ⟨_, hm, hm'⟩

omit hC hE in
/-- The loop of an uncrossed corner is a class of its own. -/
theorem related_inr_of_not_crossed {c : G.Dart} (hc : c ∈ C.cuts)
    (hn : ¬ G.IsCrossedCorner E c) {b : Bool} {q : C.graph.Dart}
    (h : C.Related E (.inr (⟨c, hc⟩, b)) q) : ∃ b', q = .inr (⟨c, hc⟩, b') := by
  induction h with
  | refl => exact ⟨b, rfl⟩
  | @tail p q _ hs ih =>
    obtain ⟨b', rfl⟩ := ih
    obtain ⟨k, hk, hpk⟩ : ∃ k, (k = G.valence c ∨ k = G.valence c + 1) ∧
        (C.graph.σ ^ k) (.inl (G.σ c)) = .inr (⟨c, hc⟩, b') := by
      cases b'
      exacts [⟨_, Or.inr rfl, C.pow_σ_valence_succ hc⟩, ⟨_, Or.inl rfl, C.pow_σ_valence hc⟩]
    obtain ⟨l, hl, rfl⟩ : ∃ l < C.graph.valence (.inl (G.σ c)),
        (C.graph.σ ^ l) (.inl (G.σ c)) = q :=
      ((hpk ▸ sameVertex_σ_pow (G := C.graph) (.inl (G.σ c)) k).trans hs.sameVertex).exists_pow_lt
    rw [C.valence_start hc] at hl
    rcases lt_trichotomy l k with hlt | rfl | hlt
    · have hp := isPlace_of_arc hc hs.symm hl (by omega) hlt rfl hpk.symm
      rcases hp with ⟨hl', -, hkN, hmem⟩ | ⟨rfl, rfl⟩ | ⟨hcr, -, -⟩
      · rcases hk with rfl | rfl
        · exact absurd ⟨l, G.valence c - l, hl', Nat.sub_le _ _, hmem, by omega⟩ hn
        · omega
      · exact ⟨true, C.pow_σ_valence hc⟩
      · exact absurd hcr hn
    · exact ⟨b', hpk⟩
    · have := (isPlace_of_arc hc hs (by omega) hl hlt hpk.symm rfl).lt
      rcases hk with rfl | rfl
      · exact ⟨false, by rw [show l = G.valence c + 1 by omega]; exact C.pow_σ_valence_succ hc⟩
      · omega

omit hC in
/-- **Chords which do not fill make two classes at a vertex.** -/
theorem exists_not_related
    (hcov : ∀ c ∈ C.cuts, G.IsCrossedCorner E c → ∀ d, G.SameVertex c d → G.IsOverCorner E d)
    (hfill : (∀ a b : G.Dart, G.SameVertex a b → Relation.ReflTransGen
        (fun x y => ∃ r, (x, r) ∈ E ∧ G.mateDart (x, r) = y) a b) →
      ∃ a ∈ G.marked, ¬ G.IsOverCorner E a) :
    ∃ p q, C.graph.SameVertex p q ∧ ¬ C.Related E p q := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  obtain ⟨a, ha, hno⟩ := hfill fun a b hab =>
    reflTransGen_of_related (C := C) hE (hall _ _ (C.sameVertex_inl hab))
      (π := Sum.elim id fun rb => G.σ rb.1.1) (fun _ => rfl)
      fun _ _ => rfl
  obtain ⟨c, hc, hv⟩ := C.exists_mem a ha
  have hn : ¬ G.IsCrossedCorner E c := fun h => hno (hcov c hc h a hv.symm)
  have hr := hall (.inr (⟨c, hc⟩, true)) (.inl c) (C.sameVertex_inl_inr ⟨c, hc⟩ true).symm
  obtain ⟨b', e⟩ := related_inr_of_not_crossed hc hn hr
  exact Sum.inl_ne_inr e

end IsGood

end Cut

end FatGraph

end Surface

end
