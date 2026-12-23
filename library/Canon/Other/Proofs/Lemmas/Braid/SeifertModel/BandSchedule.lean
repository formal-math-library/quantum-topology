import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.BandSteps
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ClosureOn

/-!
# Products of squared bands drawn by schedules

Steps read an element of the braid group when the product of their levels is that element. Squared
bands and their inverses are read by a loop of the strand of the upper position round that of the
lower one, and steps which close up give a closure of what they read.

## Main definitions

* `Canon.BraidSchedule.Reads`: steps reading a braid;
* `Canon.BraidGroup.bandsProd`: the product of a list of squared bands and inverses;
* `Canon.BraidSchedule.bandsSteps`: its steps.

## Main results

* `Canon.BraidSchedule.reads_bandsSteps`;
* `Canon.BraidSchedule.isClosureOn_of_stretch`.
-/

noncomputable section

open Function Set

namespace Canon

namespace BraidGroup

/-- The square of the band between two positions, or its inverse. -/
def signedBand (n : ℕ) (s t : ℕ) (pos : Bool) : BraidGroup n :=
  if pos then natBand n s t ^ 2 else (natBand n s t ^ 2)⁻¹

/-- The product of a list of squared bands and inverses. -/
def bandsProd {n : ℕ} (bs : List (Fin n × Fin n × Bool)) : BraidGroup n :=
  (bs.map fun d => signedBand n d.1 d.2.1 d.2.2).prod

@[simp] theorem bandsProd_nil {n : ℕ} : bandsProd ([] : List (Fin n × Fin n × Bool)) = 1 := rfl

@[simp] theorem bandsProd_cons {n : ℕ} (d : Fin n × Fin n × Bool) (bs) :
    bandsProd (d :: bs) = signedBand n d.1 d.2.1 d.2.2 * bandsProd bs := List.prod_cons

@[simp] theorem bandsProd_append {n : ℕ} (bs bs' : List (Fin n × Fin n × Bool)) :
    bandsProd (bs ++ bs') = bandsProd bs * bandsProd bs' := by
  simp [bandsProd]

/-- Bands renamed by a map of positions. -/
def renameBand {n n' : ℕ} (e : Fin n → Fin n') (d : Fin n × Fin n × Bool) :
    Fin n' × Fin n' × Bool :=
  (e d.1, e d.2.1, d.2.2)

end BraidGroup

namespace BraidSchedule

open BraidGroup

variable {m : ℕ} {Q : ℝ → Fin m → ℝ × ℝ → Prop} {a b : ℝ} {x y z : Fin m → ℝ × ℝ}
  {β γ : BraidGroup m}

/-- The steps read the braid. -/
def Reads (Q : ℝ → Fin m → ℝ × ℝ → Prop) (a b : ℝ) (x y : Fin m → ℝ × ℝ)
    (l : List (Fin m × (ℝ × ℝ))) (β : BraidGroup m) : Prop :=
  ∃ w, IsSteps Q a b x y l w ∧ (∀ g ∈ w, g.1 + 1 < m) ∧ levelProd m w = β

lemma Reads.append {l l' : List (Fin m × (ℝ × ℝ))} (h : Reads Q a b x y l β)
    (h' : Reads Q a b y z l' γ) : Reads Q a b x z (l ++ l') (β * γ) := by
  obtain ⟨w, hw, hb, rfl⟩ := h
  obtain ⟨w', hw', hb', rfl⟩ := h'
  exact ⟨w ++ w', hw.append hw', fun g hg => (List.mem_append.1 hg).elim (hb g) (hb' g),
    levelProd_append ..⟩

lemma Reads.of_isSteps {l : List (Fin m × (ℝ × ℝ))} (h : IsSteps Q a b x y l []) :
    Reads Q a b x y l 1 :=
  ⟨[], h, by simp, rfl⟩

/-- A state in which every strand stands at its place is rest. -/
lemma isSteps_rest (hinj : Injective fun i => (x i).1) (hpos : ∀ i, 0 < (x i).1)
    (hQ : ∀ u ∈ Icc a b, ∀ j, Q u j (x j)) : IsSteps Q a b x x [] [] :=
  .nil hinj hpos hQ

/-- Radii in which each strand stands at least four times further out than the next. -/
structure Spaced (x : Fin m → ℝ × ℝ) : Prop where
  pos : ∀ i, 0 < (x i).1
  mul_le : ∀ i j, i < j → 4 * (x j).1 ≤ (x i).1

lemma Spaced.lt (h : Spaced x) {i j : Fin m} (hij : i < j) : (x j).1 < (x i).1 := by
  linarith [h.mul_le i j hij, h.pos j]

lemma Spaced.injective (h : Spaced x) : Injective fun i => (x i).1 := fun i j e => by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd e.symm (h.lt hij).ne
  · exact hij
  · exact absurd e (h.lt hij).ne

lemma Spaced.le_div (h : Spaced x) {i j : Fin m} (hij : i ≤ j) : (x j).1 ≤ (x i).1 := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.lt hlt).le

/-- Between two neighbouring radii. -/
lemma Spaced.inGap (h : Spaced x) (t : Fin m) {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ)
    (hout : ∀ j : Fin m, j ≠ t → (j : ℕ) < k → ρ < (x j).1)
    (hin : ∀ j : Fin m, j ≠ t → k ≤ (j : ℕ) → (x j).1 < ρ) : InGap x t ρ k := by
  have := h.pos t
  refine ⟨hρ, fun j hj => ?_⟩
  rcases lt_or_ge (j : ℕ) k with hk | hk
  · exact ⟨(hout j hj hk).ne', iff_of_true (hout j hj hk) hk⟩
  · exact ⟨(hin j hj hk).ne, iff_of_false (hin j hj hk).not_gt (not_lt.2 hk)⟩

lemma Spaced.inGap_self (h : Spaced x) (t : Fin m) : InGap x t (x t).1 t :=
  h.inGap t (h.pos t) (fun _ _ hk => h.lt hk) fun _ hj hk =>
    h.lt ((Fin.le_def.2 hk).lt_of_ne hj.symm)

lemma Spaced.inGap_div (h : Spaced x) (t s : Fin m) {c : ℝ} (hc : 1 < c) (hc' : c < 4) :
    InGap x t ((x s).1 / c) (s + 1) := by
  have hs := h.pos s
  refine h.inGap t (div_pos hs (by linarith)) (fun j _ hk => ?_) fun j _ hk => ?_
  · have := h.le_div (show j ≤ s from Nat.le_of_lt_succ hk)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [h.pos j]
  · have := h.mul_le s j (show s < j from hk)
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [h.pos j]

lemma Spaced.inGap_two_mul (h : Spaced x) (t s : Fin m) : InGap x t (2 * (x s).1) s := by
  have hs := h.pos s
  refine h.inGap t (by linarith) (fun j _ hk => ?_) fun j _ hk => ?_
  · linarith [h.mul_le j s (show j < s from hk)]
  · linarith [h.le_div (show s ≤ j from hk)]

/-- The states of rest of the bands: spaced, at height zero apart from strands that are below. -/
def IsLevel (x : Fin m → ℝ × ℝ) : Prop :=
  Spaced x ∧ ∀ i, (x i).2 = 0 ∨ (x i).2 ≤ -1

/-- The steps of the square of a band or of its inverse: the upper strand rises, loops round the
lower one and returns. -/
def bandSteps (x : Fin m → ℝ × ℝ) (d : Fin m × Fin m × Bool) : List (Fin m × (ℝ × ℝ)) :=
  (d.2.1, ((x d.2.1).1, 1)) ::
    (loopSteps d.2.1 (x d.2.1).1 (x d.1).1 1 (if d.2.2 then 1 else -1 / 2)
      (if d.2.2 then -1 / 2 else 1) ++ [(d.2.1, x d.2.1)])

/-- The steps of a band keep the mover above the height minus one half. -/
lemma reads_bandSteps (hx : IsLevel x) (d : Fin m × Fin m × Bool) (hlt : d.1 < d.2.1)
    (hs : (x d.1).2 = 0) (ht : (x d.2.1).2 = 0) (hQo : ∀ u ∈ Icc a b, ∀ j, Q u j (x j))
    (hQ : ∀ u ∈ Icc a b, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ 2 * (x d.1).1 →
      -1 / 2 ≤ p.2 → Q u d.2.1 p) :
    Reads Q a b x x (bandSteps x d) (signedBand m d.1 d.2.1 d.2.2) := by
  obtain ⟨s, t, ov⟩ := d
  obtain ⟨hx, hh⟩ := hx
  simp only at hlt hs ht hQ ⊢
  have hst := hx.lt hlt
  have hpt := hx.pos t
  have hinj : ∀ i j, i ≠ t → j ≠ t → (x i).1 = (x j).1 → i = j :=
    fun i j _ _ e => hx.injective e
  have hgt := hx.inGap_self t
  have hmem : ∀ {u v w : ℝ}, v ∈ uIcc u w → min u w ≤ v ∧ v ≤ max u w := fun hv => hv
  have hrest : update x t (x t) = x := update_eq_self t x
  have e1 := isSteps_lift (Q := Q) (a := a) (b := b) (x := x) (h := (x t).2) (h' := 1) hgt hinj
    (fun j _ => hx.pos j) (fun u hu j _ => hQo u hu j) fun u hu v hv => hQ u hu _ hpt
      (by linarith) (by show _ ≤ (x t).2 + v * _; rw [ht]; nlinarith [hv.1])
  rw [Prod.mk.eta, hrest] at e1
  have hQ' : ∀ u ∈ Icc a b, ∀ r h, (x t).1 ≤ r → r ≤ 2 * (x s).1 → -1 / 2 ≤ h → Q u t (r, h) :=
    fun u hu r h h1 h2 h3 => hQ u hu _ (hpt.trans_le h1) h2 h3
  have ht2 : (x t).1 ≤ (x s).1 / 2 := by linarith [hx.mul_le s t hlt]
  obtain ⟨w, hw, hb, hp⟩ := exists_isSteps_loop (Q := Q) (a := a) (b := b) (x := x) (t := t) ov
    (c := 1) (h₁ := if ov then 1 else -1 / 2) (h₂ := if ov then -1 / 2 else 1) (s := s) hgt hlt
    le_rfl (hx.inGap_div t s one_lt_two (by norm_num)) (hx.inGap_two_mul t s) hinj
    (fun j _ => hx.pos j) (fun j _ _ _ => by rcases hh j with e | e <;> linarith)
    (by cases ov <;> simp [hs] <;> norm_num) (fun u hu j _ => hQo u hu j)
    (fun u hu r hr => by
      have := hmem hr
      rw [min_eq_left ht2, max_eq_right ht2] at this
      exact hQ' u hu r 1 this.1 (by linarith [hx.pos s]) (by norm_num))
    (fun u hu h hh' => hQ' u hu _ h ht2 (by linarith [hx.pos s]) (by
      rcases hh' with hh' | hh' <;> obtain ⟨h1, -⟩ := hmem hh' <;> cases ov <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h1 <;> norm_num at h1 ⊢ <;> linarith))
    (fun u hu h hh' r hr => hQ' u hu r h (ht2.trans hr.1) hr.2 (by
      rcases hh' with rfl | rfl <;> cases ov <;> norm_num))
    (fun u hu h hh' => hQ' u hu _ h (by linarith) le_rfl (by
      obtain ⟨h1, -⟩ := hmem hh'
      cases ov <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;>
        norm_num at h1 ⊢ <;> linarith))
  have e2 := isSteps_lift (Q := Q) (a := a) (b := b) (x := x) (h := 1) (h' := (x t).2) hgt hinj
    (fun j _ => hx.pos j) (fun u hu j _ => hQo u hu j) fun u hu v hv => hQ u hu _ hpt
      (by linarith) (by show _ ≤ 1 + v * _; rw [ht]; nlinarith [hv.2])
  rw [Prod.mk.eta, hrest] at e2
  have hm := t.isLt
  have h3 := (Reads.of_isSteps e1).append
    ((show Reads Q a b _ _ _ (signedBand m s t ov) from
      ⟨w, hw, fun g hg => by have := hb g hg; omega, hp⟩).append (Reads.of_isSteps e2))
  rw [one_mul, mul_one] at h3
  exact h3

/-- The steps of a list of bands. -/
def bandsSteps (x : Fin m → ℝ × ℝ) (bs : List (Fin m × Fin m × Bool)) :
    List (Fin m × (ℝ × ℝ)) :=
  bs.flatMap (bandSteps x)

/-- The steps of a list of bands read their product. -/
lemma reads_bandsSteps (hx : IsLevel x) {bs : List (Fin m × Fin m × Bool)}
    (hbs : ∀ d ∈ bs, d.1 < d.2.1 ∧ (x d.1).2 = 0 ∧ (x d.2.1).2 = 0)
    (hQo : ∀ u ∈ Icc a b, ∀ j, Q u j (x j))
    (hQ : ∀ d ∈ bs, ∀ u ∈ Icc a b, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ 2 * (x d.1).1 →
      -1 / 2 ≤ p.2 → Q u d.2.1 p) :
    Reads Q a b x x (bandsSteps x bs) (bandsProd bs) := by
  induction bs with
  | nil => exact Reads.of_isSteps (isSteps_rest hx.1.injective hx.1.pos hQo)
  | cons d bs ih =>
    obtain ⟨h1, h2, h3⟩ := hbs d (List.mem_cons_self ..)
    rw [bandsProd_cons]
    exact (reads_bandSteps hx d h1 h2 h3 hQo (hQ d (List.mem_cons_self ..))).append
      (ih (fun e he => hbs e (List.mem_cons_of_mem _ he))
        fun e he => hQ e (List.mem_cons_of_mem _ he))

/-- A schedule that closes up and reads a braid gives a closure of it. -/
theorem isClosureOn_of_stretch {c : ℝ} {ms : List (BraidMove m)} {w : List (ℕ × Bool)}
    (h : IsStretch Q 0 c x x ms w) (hc : c < 1) (hx : Spaced x) (hw : ∀ g ∈ w, g.1 + 1 < m)
    (hβ : levelProd m w = β) :
    β.IsClosureOn fun p => range
      ((graphs (h.valid_schedule hc hx.injective hx.pos) h.final_eq).spaceCurve p) := by
  have hv := h.valid_schedule hc hx.injective hx.pos
  have hlev : (graphs hv h.final_eq).word = w := by rw [word_graphs, h.levels_schedule]
  refine (graphs hv h.final_eq).isClosureOn (fun g hg => ?_) (by rwa [hlev]) (fun p q hpq => ?_)
    (by rw [hlev, hβ])
  · exact ((exists_isCrossingList hv).choose_spec.time_mem g hg).1
  · have e : ∀ j, (graphs hv h.final_eq).radius j 0 = (x j).1 := fun j => by
      show periodicPart x ms Prod.fst j 0 = _
      rw [periodicPart_eq Prod.fst j (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp), path_of_le hv le_rfl]
    rw [e, e]
    exact hx.lt hpq

end BraidSchedule

end Canon

end
