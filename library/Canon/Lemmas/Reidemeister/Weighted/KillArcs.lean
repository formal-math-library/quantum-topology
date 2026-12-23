/-
The weights left by the removal of crossings, from the positions of the passages.
-/
import Canon.Lemmas.Reidemeister.ReadOffMoves
import Canon.Lemmas.Reidemeister.Weighted.Hits
import Canon.Lemmas.Reidemeister.Weighted.Kill
import Canon.Lemmas.Reidemeister.Weighted.SkipHead

/-!
# Removed passages on the arcs left

Let the successor permutation of a code send every passage to the next one along its circle.
When the crossings of a list are removed, the weight of a passage goes to the arc on which it
lies, and the weights of a circle without passages left are left behind together.

## Main results

* `Reidemeister.GaussCode.head_eq_of_between`, `Reidemeister.GaussCode.head_eq_iff_arcContains`.
* `Reidemeister.GaussCode.killListLoopWeight_eq_map`.
-/

namespace Reidemeister

/-- A point on a circle with a passage lies on the arc out of some passage. -/
theorem exists_arcContains {κ Q : Type*} [Finite Q] {T : κ → ℝ} {p : Q → κ × ℝ} {y : κ × ℝ}
    (hT : 0 < T y.1) {q₀ : Q} (h₀ : (p q₀).1 = y.1)
    (hy : ∀ q, ¬ SamePoint T (p q) y) : ∃ q, ArcContains T p q y := by
  have hlift : ∀ q : Q, ∃ l : ℤ, y.2 < (p q).2 + l * T y.1 + T y.1 ∧
      (p q).2 + l * T y.1 ≤ y.2 := fun q => by
    obtain ⟨l, h1, h2⟩ := exists_int_lt_add_mul_le hT y.2 (p q).2
    exact ⟨l - 1, by push_cast; linarith, by push_cast; linarith⟩
  choose l hl hl' using hlift
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image {q | (p q).1 = y.1}
    (fun q => (p q).2 + l q * T y.1) (Set.toFinite _) ⟨q₀, h₀⟩
  refine ⟨q, hq.symm, -l q, ?_, fun c j hc => ?_⟩
  · rw [show (p q).1 = y.1 from hq]
    refine lt_of_le_of_ne (by push_cast; linarith [hl' q]) fun e => hy q ⟨hq, l q, ?_⟩
    rw [show (p q).1 = y.1 from hq]
    push_cast at e
    linarith
  · rw [show (p q).1 = y.1 from hq] at hc ⊢
    rintro ⟨h1, h2⟩
    push_cast at h2
    -- a later copy would be a larger lift
    have h3 := hmax c hc
    have h4 : (p c).2 + ((j + l q : ℤ) : ℝ) * T y.1 ≤ (p c).2 + l c * T y.1 := by
      have e : j + l q ≤ l c := by
        by_contra hcon
        have : (l c : ℝ) + 1 ≤ ((j + l q : ℤ) : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hcon)
        have := mul_le_mul_of_nonneg_right this hT.le
        push_cast at this
        linarith [hl c]
      have : ((j + l q : ℤ) : ℝ) ≤ l c := by exact_mod_cast e
      linarith [mul_le_mul_of_nonneg_right this hT.le]
    push_cast at h4
    linarith

namespace GaussCode

variable {κ C A : Type*} [Fintype C] [DecidableEq C] [AddCommGroup A] {G : GaussCode C}
  {T : κ → ℝ} {p : C × Bool → κ × ℝ} {ω : C × Bool → A} {cs : List C} {hd : C × Bool → C × Bool}

/-- **A stretch of removed passages has one head.** -/
theorem head_eq_of_between (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    (hnext : ∀ q, IsNextPassage T p q (G.nxt q))
    (H : IsSkipHead G.nxt ω (passagesOf cs) hd) {a b : C × Bool} (hab : (p b).1 = (p a).1) {j : ℤ}
    (h1 : (p a).2 < (p b).2 + j * T (p a).1)
    (h2 : (p b).2 + j * T (p a).1 ≤ (p a).2 + T (p a).1)
    (hrem : ∀ (c : C × Bool) (l : ℤ), (p c).1 = (p a).1 → (p a).2 < (p c).2 + l * T (p a).1 →
      (p c).2 + l * T (p a).1 ≤ (p b).2 + j * T (p a).1 → c.1 ∈ cs) :
    hd b = hd a := by
  classical
  let M : C × Bool → ℝ → Finset (C × Bool) := fun a x =>
    {c | (p c).1 = (p a).1 ∧ ∃ l : ℤ, (p a).2 < (p c).2 + l * T (p a).1 ∧
      (p c).2 + l * T (p a).1 < x}
  induction hn : (M a ((p b).2 + j * T (p a).1)).card using Nat.strong_induction_on
    generalizing a j with
  | _ n ih =>
    obtain ⟨hs, k, hk1, hk2, hk3⟩ := hnext a
    set s := G.nxt a with hsdef
    have hsx : (p s).2 + k * T (p a).1 ≤ (p b).2 + j * T (p a).1 :=
      not_lt.1 fun hlt => hk3 b j hab ⟨h1, hlt⟩
    have hsl : s ∈ passagesOf cs := mem_passagesOf.2 (hrem s k hs hk1 hsx)
    have hhs : hd s = hd a := H.head_succ a hsl
    rcases eq_or_lt_of_le hsx with heq | hlt
    · obtain rfl : s = b := hinj s b ⟨hs.trans hab.symm, k - j, by
        rw [hs]; push_cast; linarith⟩
      exact hhs
    · rw [← hhs]
      have hTpos : 0 < T (p a).1 := by linarith
      have hj : (p b).2 + ((j - k : ℤ) : ℝ) * T (p s).1 =
          (p b).2 + j * T (p a).1 - k * T (p a).1 := by
        rw [hs]; push_cast; ring
      refine ih (M s ((p b).2 + ((j - k : ℤ) : ℝ) * T (p s).1)).card ?_ (hab.trans hs.symm)
        (by rw [hj]; linarith) (by rw [hj, hs]; linarith) (fun c l hc e1 e2 => ?_) rfl
      · rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2
          ⟨s, ?_, ?_⟩)
        · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hj] at hc ⊢
          obtain ⟨hc, l, e1, e2⟩ := hc
          rw [hs] at hc e1 e2
          exact ⟨hc, l + k, by push_cast; linarith, by push_cast; linarith⟩
        · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hs, k, hk1, hlt⟩
        · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hj]
          rw [hs]
          rintro ⟨l, e1, e2⟩
          have hl : (1 : ℤ) ≤ l := by
            have : (0 : ℝ) < l := by
              by_contra hcon
              have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hTpos.le
              linarith
            exact_mod_cast this
          have : (1 : ℝ) ≤ l := by exact_mod_cast hl
          have := mul_le_mul_of_nonneg_right this hTpos.le
          linarith
      · rw [hj] at e2
        rw [hs] at hc e1 e2
        exact hrem c (l + k) hc (by push_cast; linarith) (by push_cast; linarith)

/-- Along a circle all passages of a stretch have one component. -/
theorem comp_head (hnext : ∀ q, IsNextPassage T p q (G.nxt q))
    (H : IsSkipHead G.nxt ω (passagesOf cs) hd) (r : C × Bool) : (p (hd r)).1 = (p r).1 := by
  have key : ∀ x y, Relation.EqvGen (fun a b => G.nxt a = b ∧ b ∈ passagesOf cs) x y →
      (p x).1 = (p y).1 := by
    intro x y h
    induction h with
    | rel a b h => rw [← h.1, (hnext a).1]
    | refl => rfl
    | symm _ _ _ e => exact e.symm
    | trans _ _ _ _ _ e e' => exact e.trans e'
  exact (key _ _ (H.linked r)).symm

/-- **The head of a removed passage is the passage left on whose arc it lies.** -/
theorem head_eq_iff_arcContains {C₀ : Type*} [Finite C₀] (hT : ∀ i, 0 < T i)
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    (hnext : ∀ q, IsNextPassage T p q (G.nxt q))
    (H : IsSkipHead G.nxt ω (passagesOf cs) hd) {g : C₀ → C} (hg : Function.Injective g)
    (hrange : ∀ c, c ∈ cs ↔ ∀ a, g a ≠ c) {r : C × Bool} (hr : r.1 ∈ cs) (q : C₀ × Bool) :
    hd r = (g q.1, q.2) ↔ ArcContains T (fun q => p (g q.1, q.2)) q (p r) := by
  have hof : ∀ q : C₀ × Bool, ArcContains T (fun q => p (g q.1, q.2)) q (p r) →
      hd r = (g q.1, q.2) := by
    rintro q ⟨h1, j, h2, h3⟩
    have hq : hd (g q.1, q.2) = (g q.1, q.2) := H.apply_of_notMem _ fun hm =>
      (hrange _).1 (mem_passagesOf.1 hm) q.1 rfl
    have hle : (p r).2 + j * T (p (g q.1, q.2)).1 ≤
        (p (g q.1, q.2)).2 + T (p (g q.1, q.2)).1 := by
      by_contra hcon
      exact h3 q 1 rfl ⟨by push_cast; linarith [hT (p (g q.1, q.2)).1],
        by push_cast; linarith [not_le.1 hcon]⟩
    rw [← hq]
    refine head_eq_of_between hinj hnext H h1 h2 hle fun c l hc e1 e2 => ?_
    by_contra hcs
    obtain ⟨a, ha⟩ : ∃ a, g a = c.1 := not_forall_not.1 fun hno => hcs ((hrange _).2 hno)
    exact h3 (a, c.2) l (by simpa [ha] using hc) ⟨by simpa [ha] using e1, by simpa [ha] using e2⟩
  refine ⟨fun h => ?_, hof q⟩
  have hcirc : (p (g q.1, q.2)).1 = (p r).1 := by rw [← h, comp_head hnext H r]
  obtain ⟨q', hq'⟩ := exists_arcContains (p := fun q : C₀ × Bool => p (g q.1, q.2)) (hT (p r).1)
    hcirc fun s hs => (hrange _).1 hr s.1 (congrArg Prod.fst (hinj _ _ hs))
  have e := (hof q' hq').symm.trans h
  obtain rfl : q' = q := Prod.ext (hg (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  exact hq'

/-- **The weights left behind, circle by circle.** -/
theorem killListLoopWeight_eq_map [Fintype κ] [DecidableEq κ] (hT : ∀ i, 0 < T i)
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q')
    (hnext : ∀ q, IsNextPassage T p q (G.nxt q)) (hcs : cs.Nodup) (ω : C × Bool → A) :
    G.killListLoopWeight ω cs =
      ({i | (∃ r, (p r).1 = i) ∧ ∀ r, (p r).1 = i → r.1 ∈ cs} : Finset κ).val.map
        fun i => ∑ r with (p r).1 = i, ω r := by
  classical
  obtain ⟨hd, H⟩ := exists_skipHead G.nxt ω (nodup_passagesOf hcs)
  set F : Finset κ := {i | (∃ r, (p r).1 = i) ∧ ∀ r, (p r).1 = i → r.1 ∈ cs}
  have hbetween : ∀ a b, (p b).1 = (p a).1 → (∀ r, (p r).1 = (p a).1 → r.1 ∈ cs) →
      hd b = hd a := fun a b hab hall => by
    obtain ⟨j, h1, h2⟩ := exists_int_lt_add_mul_le (hT (p a).1) (p a).2 (p b).2
    exact head_eq_of_between hinj hnext H hab h1 h2 fun c _ hc _ _ => hall c hc
  -- the removed heads are on the circles with no passage left
  have hsucc : ∀ r, hd r ∈ passagesOf cs → G.nxt r ∈ passagesOf cs := fun r hr => by
    by_contra hn
    have e := H.succ_head r hn
    rw [H.fixed _ hr] at e
    exact hn (e ▸ hr)
  have hcirc : ∀ r, hd r ∈ passagesOf cs → ∀ r', (p r').1 = (p r).1 → r'.1 ∈ cs := by
    intro r hr r' hr'
    by_contra hn
    set S : Finset (C × Bool) := {c | hd c = hd r}
    have hS : ∀ c ∈ S, G.nxt c ∈ S := fun c hc => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [H.head_succ c (hsucc c (hc ▸ hr)), hc]
    have himage : S.image G.nxt = S := Finset.eq_of_subset_of_card_le
      (fun c hc => by obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 hc; exact hS d hd')
      (Finset.card_image_of_injective _ G.nxt.injective).ge
    have hback : ∀ c, G.nxt c ∈ S → c ∈ S := fun c hc => by
      rw [← himage] at hc
      obtain ⟨d, hd', e⟩ := Finset.mem_image.1 hc
      exact G.nxt.injective e ▸ hd'
    -- the class of `r` holds the whole circle
    have hall : ∀ a ∈ S, ∀ b, (p b).1 = (p a).1 → b ∈ S := by
      intro a ha b hab
      obtain ⟨j, h1, h2⟩ := exists_int_lt_add_mul_le (hT (p a).1) (p a).2 (p b).2
      obtain ⟨hd₀, H₀⟩ := exists_skipHead G.nxt ω
        (nodup_passagesOf (Finset.univ : Finset C).nodup_toList)
      have e := head_eq_of_between hinj hnext H₀ hab h1 h2 fun c _ _ _ _ =>
        Finset.mem_toList.2 (Finset.mem_univ _)
      have key : ∀ x y, Relation.EqvGen
          (fun a b => G.nxt a = b ∧ b ∈ passagesOf (Finset.univ : Finset C).toList) x y →
          (x ∈ S ↔ y ∈ S) := by
        intro x y h
        induction h with
        | rel u v h => exact ⟨fun hu => h.1 ▸ hS u hu, fun hv => hback u (h.1 ▸ hv)⟩
        | refl => rfl
        | symm _ _ _ e => exact e.symm
        | trans _ _ _ _ _ e e' => exact e.trans e'
      exact (key b (hd₀ b) (H₀.linked b)).2 (e ▸ (key a (hd₀ a) (H₀.linked a)).1 ha)
    have hmem := hall r (by simp [S]) r' hr'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [H.apply_of_notMem r' fun hm => hn (mem_passagesOf.1 hm)] at hmem
    exact hn (mem_passagesOf.1 (hmem ▸ hr))
  unfold killListLoopWeight
  rw [H.loopWeight_eq]
  have hrec : ∀ {i : κ}, i ∈ F → ∃ r, (p r).1 = i ∧ hd r = r ∧ r ∈ passagesOf cs := by
    intro i hi
    obtain ⟨⟨r, rfl⟩, hall⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨hd r, comp_head hnext H r, hbetween r (hd r) (comp_head hnext H r) hall,
      mem_passagesOf.2 (hall _ (comp_head hnext H r))⟩
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
    (fun r _ => (p r).1) (fun r hr => ?_) (fun r hr r' hr' e => ?_) (fun i hi => ?_)
    (fun r hr => ?_)
  · obtain ⟨hl, hrr⟩ : r ∈ passagesOf cs ∧ hd r = r := by simpa using hr
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩, hcirc r (by rw [hrr]; exact hl)⟩
  · obtain ⟨hl, hrr⟩ : r ∈ passagesOf cs ∧ hd r = r := by simpa using hr
    obtain ⟨-, hrr'⟩ : r' ∈ passagesOf cs ∧ hd r' = r' := by simpa using hr'
    rw [← hrr, ← hrr']
    exact (hbetween r r' e.symm (hcirc r (by rw [hrr]; exact hl))).symm
  · obtain ⟨r, h1, h2, h3⟩ := hrec hi
    exact ⟨r, by simp [h3, h2], h1⟩
  · obtain ⟨hl, hrr⟩ : r ∈ passagesOf cs ∧ hd r = r := by simpa using hr
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ⟨fun e => ?_, fun e => ?_⟩)
      fun _ _ => rfl
    · rw [← e, comp_head hnext H a]
    · rw [hbetween r a e (hcirc r (by rw [hrr]; exact hl)), hrr]

end GaussCode

end Reidemeister
