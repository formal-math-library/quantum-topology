import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.OrderSign

/-!
# Contractions of forms with named arguments

A contraction along a word is a sum over labellings of a set of arguments with a pairing. The sign
of a labelling is that of rearranging the arguments from their order in the word to an order in
which partners are neighbours. Consequently the arguments may be reordered at the price of the
Koszul signs.
-/

namespace Canon.FiniteType

open Module

variable {R : Type*} [CommRing R] {α : Type*} {m : ℕ}

/-- Partners under `ν` are neighbours in the ranking `Q`. -/
def IsAdjacentRanking {β : Type*} [LinearOrder β] (ν : α → α) (Q : α → β) : Prop :=
  Function.Injective Q ∧ ∀ a c, c ≠ a → c ≠ ν a → (Q a < Q c ↔ Q (ν a) < Q c)

theorem exists_isAdjacentRanking [Fintype α] (ν : α → α) (hν : Function.Involutive ν) :
    ∃ Q : α → ℕ, IsAdjacentRanking ν Q := by
  let f := Fintype.equivFin α
  let n := Fintype.card α
  have hf : ∀ a c, (f a : ℕ) = f c → a = c := fun a c h => f.injective (Fin.ext h)
  refine ⟨fun a => n * min (f a : ℕ) (f (ν a)) + f a, fun a c h => hf a c ?_, fun a c h₁ h₂ => ?_⟩
  · have := congrArg (· % n) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (f a).isLt, Nat.mod_eq_of_lt (f c).isLt, n] using this
  · have hne : min (f a : ℕ) (f (ν a)) ≠ min (f c : ℕ) (f (ν c)) := by
      intro h
      rcases min_choice (f a : ℕ) (f (ν a)) with ha | ha <;>
        rcases min_choice (f c : ℕ) (f (ν c)) with hc | hc <;> rw [ha, hc] at h <;>
        have := hf _ _ h
      · exact h₁ this.symm
      · exact h₂ (by rw [this, hν])
      · exact h₂ this.symm
      · exact h₁ (hν.injective this).symm
    have ha := (f a).isLt
    have hνa := (f (ν a)).isLt
    have hc := (f c).isLt
    simp only [hν a, min_comm (f (ν a) : ℕ) (f a)]
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
      simp only [Nat.mul_succ] at this
      constructor <;> intro _ <;> omega
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
      simp only [Nat.mul_succ] at this
      constructor <;> intro _ <;> omega

/-- The product over a set on which an involution without fixed points acts, taken pair by pair. -/
theorem prod_pairs {M : Type*} [CommMonoid M] [Fintype α] {β : Type*} [LinearOrder β] {ν : α → α}
    (hν : Function.Involutive ν) (hne : ∀ a, ν a ≠ a) {π : α → β} (hπ : Function.Injective π)
    (F : α → M) : ∏ a, F a = ∏ a with π a < π (ν a), F a * F (ν a) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => π a < π (ν a)),
    Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_nbij' ν ν ?_ ?_ (fun a _ => hν a) (fun a _ => hν a) fun a _ => by rw [hν a]
  · intro a ha
    simp only [Finset.mem_filter_univ, not_lt] at ha
    simp only [Finset.mem_filter_univ, hν a]
    exact lt_of_le_of_ne ha fun h => hne a (hπ h)
  · intro a ha
    simp only [Finset.mem_filter_univ] at ha
    simpa only [Finset.mem_filter_univ, hν a, not_lt] using ha.le

/-- For a word read as a pairing, the sign of making partners neighbours is the crossing sign
times one sign for each reversed pair. -/
theorem orderSign_eq_crossingSign {A : Type*} [DecidableEq A] {w : Fin m → A}
    {ν : Fin m → Fin m} (hν : Function.Involutive ν) (hne : ∀ x, ν x ≠ x)
    (hw : ∀ x y, w x = w y ↔ x = y ∨ ν x = y) {β : Type*} [LinearOrder β] {π : Fin m → β}
    (hπ : IsAdjacentRanking ν π) (s : Fin m → ZMod 2) (hs : ∀ x, s (ν x) = s x) :
    orderSign R id π s = crossingSign R w s *
      ∏ x with x < ν x, if π (ν x) < π x then koszulSign R (s x) (s x) else 1 := by
  set S := Finset.univ.filter fun x => x < ν x with hS
  have hmem : ∀ x, x ∈ S ↔ x < ν x := fun x => by simp [hS]
  have hcross : crossingSign R w s = ∏ x ∈ S, ∏ y ∈ S,
      if x < y ∧ y < ν x ∧ ν x < ν y then koszulSign R (s x) (s y) else 1 := by
    have hE : chordEnds w = S.image fun x => (x, ν x) := by
      ext ⟨a, c⟩
      simp only [mem_chordEnds, Finset.mem_image, hmem, hw, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl | rfl⟩
        · exact absurd h (lt_irrefl _)
        · exact ⟨a, h, rfl, rfl⟩
      · rintro ⟨x, h, rfl, rfl⟩
        exact ⟨h, .inr rfl⟩
    have hinj : Function.Injective fun x : Fin m => (x, ν x) := fun a c h => congrArg Prod.fst h
    rw [crossingSign, chordCrossings, hE, Finset.prod_filter, Finset.prod_product,
      Finset.prod_image hinj.injOn]
    exact Finset.prod_congr rfl fun x _ => by rw [Finset.prod_image hinj.injOn]
  have hd : (∏ x ∈ S, if π (ν x) < π x then koszulSign R (s x) (s x) else 1) =
      ∏ x ∈ S, ∏ y ∈ S,
        if y = x then (if π (ν x) < π x then koszulSign R (s x) (s x) else 1) else 1 :=
    Finset.prod_congr rfl fun x hx => by rw [Finset.prod_ite_eq' S x, if_pos hx]
  rw [hcross, hd, ← Finset.prod_mul_distrib]
  simp only [← Finset.prod_mul_distrib, orderSign, id_eq]
  rw [prod_pairs hν hne Function.injective_id]
  simp only [id_eq, ← hS]
  simp only [prod_pairs hν hne Function.injective_id
    (fun y => if _ < y ∧ π y < π _ then koszulSign R (s _) (s y) else 1), id_eq, ← hS,
    ← Finset.prod_mul_distrib]
  refine prod_prod_eq_of_pair S (fun x hx y hy hxy => ?_) fun x hx => ?_
  · rw [hmem] at hx hy
    simp only [hs, hxy, hxy.symm, if_false, mul_one]
    rw [koszulSign_comm (s y) (s x)]
    have hk := koszulSign_mul_self (R := R) (s x) (s y)
    have h₁ : x ≠ ν y := fun h => by rw [h, hν y] at hx; exact lt_asymm hx hy
    have h₂ : ν x ≠ y := fun h => by rw [← h, hν x] at hy; exact lt_asymm hx hy
    have h₃ : ν x ≠ ν y := hν.injective.ne hxy
    have a₁ := hπ.2 x y hxy.symm h₂.symm
    have a₂ := hπ.2 x (ν y) h₁.symm h₃.symm
    have a₃ := hπ.2 y x hxy h₁
    rcases lt_or_gt_of_ne hxy with o₁ | o₁ <;> rcases lt_or_gt_of_ne h₁ with o₂ | o₂ <;>
      rcases lt_or_gt_of_ne h₂ with o₃ | o₃ <;> rcases lt_or_gt_of_ne h₃ with o₄ | o₄ <;>
      first
      | (exfalso; simp only [Fin.lt_def] at *; omega)
      | (rcases lt_or_gt_of_ne (hπ.1.ne hxy) with o | o
         · have p₁ := a₁.1 o
           have p₂ : π x < π (ν y) := (lt_or_gt_of_ne (hπ.1.ne h₁)).resolve_right
             fun h => lt_asymm o (a₃.2 h)
           have p₃ := a₂.1 p₂
           simp [o, p₁, p₂, p₃, o.not_gt, p₁.not_gt, p₂.not_gt, p₃.not_gt, o₁, o₂, o₃, o₄,
             o₁.not_gt, o₂.not_gt, o₃.not_gt, o₄.not_gt, hk]
         · have p₁ := a₃.1 o
           have p₂ : π y < π (ν x) := (lt_or_gt_of_ne (hπ.1.ne h₂)).resolve_left
             fun h => lt_asymm o (a₁.2 h)
           have p₃ : π (ν y) < π (ν x) := (lt_or_gt_of_ne (hπ.1.ne h₃)).resolve_left
             fun h => lt_asymm p₁ (a₂.2 h)
           simp [o, p₁, p₂, p₃, o.not_gt, p₁.not_gt, p₂.not_gt, p₃.not_gt, o₁, o₂, o₃, o₄,
             o₁.not_gt, o₂.not_gt, o₃.not_gt, o₄.not_gt, hk])
  · rw [hmem] at hx
    simp [hs, hx, hx.not_gt]

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {I : Type*} [Fintype I]
  [DecidableEq I] {G : SuperGrading K L} {b : Basis I K L} {p : I → ZMod 2}
  {B : LinearMap.BilinForm K L} {A : Type*} [DecidableEq A]

/-- A contraction as a sum over the labellings of named arguments. -/
theorem contractInBasis_eq_sum_pairing [Fintype α] [DecidableEq α] (hb : IsHomogeneousBasis G b p)
    (hn : B.Nondegenerate)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    (hsym : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
      B x y = koszulSign K i j * B y x)
    {μ : α → α} (hμ : Function.Involutive μ) (hne : ∀ a, μ a ≠ a) (e : Fin m ≃ α) {w : Fin m → A}
    (hw : ∀ x y, w x = w y ↔ e x = e y ∨ μ (e x) = e y) {β : Type*} [LinearOrder β] {Q : α → β}
    (hQ : IsAdjacentRanking μ Q) (F : MultilinearMap K (fun _ : Fin m => L) K) :
    contractInBasis b p B w F = ∑ i : α → I, orderSign K e.symm Q (p ∘ i) *
      (∏ a with Q a < Q (μ a), (LinearMap.BilinForm.toMatrix b B)⁻¹ (i a) (i (μ a))) *
      F (b ∘ i ∘ e) := by
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹ with hC
  set ν : Fin m → Fin m := fun x => e.symm (μ (e x)) with hνdef
  have hν : Function.Involutive ν := fun x => by simp [hνdef, hμ (e x)]
  have hνne : ∀ x, ν x ≠ x := fun x h => hne (e x) (by simpa [hνdef, e.symm_apply_eq] using h)
  have hw' : ∀ x y, w x = w y ↔ x = y ∨ ν x = y := fun x y => by
    rw [hw, e.injective.eq_iff, hνdef, e.symm_apply_eq]
  have hπ : IsAdjacentRanking ν (Q ∘ e) := ⟨hQ.1.comp e.injective, fun x y h₁ h₂ => by
    simpa [hνdef] using hQ.2 (e x) (e y) (e.injective.ne h₁)
      fun h => h₂ (by rw [hνdef]; exact e.eq_symm_apply.2 h)⟩
  rw [contractInBasis, ← hC, ← (e.symm.arrowCongr (Equiv.refl I)).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : e.symm.arrowCongr (Equiv.refl I) i = i ∘ e := rfl
  rw [hi]
  congr 1
  have hE : ∏ q ∈ chordEnds w, C ((i ∘ e) q.1) ((i ∘ e) q.2) =
      ∏ x with x < ν x, C (i (e x)) (i (e (ν x))) := by
    refine Finset.prod_nbij' (fun q => q.1) (fun x => (x, ν x)) ?_ ?_ ?_ (fun x _ => rfl) ?_
    · rintro ⟨a, c⟩ h
      obtain ⟨hac, rfl | rfl⟩ := And.imp_right (hw' a c).1 (mem_chordEnds.1 h)
      · exact absurd hac (lt_irrefl _)
      · simpa using hac
    · intro x hx
      simp only [Finset.mem_filter_univ] at hx
      exact mem_chordEnds.2 ⟨hx, (hw' _ _).2 (.inr rfl)⟩
    · rintro ⟨a, c⟩ h
      obtain ⟨hac, rfl | rfl⟩ := And.imp_right (hw' a c).1 (mem_chordEnds.1 h)
      · exact absurd hac (lt_irrefl _)
      · rfl
    · rintro ⟨a, c⟩ h
      obtain ⟨hac, rfl | rfl⟩ := And.imp_right (hw' a c).1 (mem_chordEnds.1 h)
      · exact absurd hac (lt_irrefl _)
      · rfl
  by_cases hs : ∀ a, p (i (μ a)) = p (i a)
  · have hflip : ∏ a with Q a < Q (μ a), C (i a) (i (μ a)) =
        (∏ x with x < ν x, C (i (e x)) (i (e (ν x)))) *
          ∏ x with x < ν x, if Q (e (ν x)) < Q (e x)
            then koszulSign K (p (i (e x))) (p (i (e x))) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_nbij' (fun a => if e.symm a < ν (e.symm a) then e.symm a else ν (e.symm a))
        (fun x => if Q (e x) < Q (μ (e x)) then e x else μ (e x)) ?_ ?_ ?_ ?_ ?_
      · intro a _
        simp only [Finset.mem_filter_univ]
        split_ifs with h
        · exact h
        · rw [hν]; exact lt_of_le_of_ne (not_lt.1 h) (hνne _)
      · intro x _
        simp only [Finset.mem_filter_univ]
        split_ifs with h
        · exact h
        · rw [hμ]; exact lt_of_le_of_ne (not_lt.1 h) fun h => hne _ (hQ.1 h)
      · intro a ha
        simp only [Finset.mem_filter_univ] at ha
        by_cases h : e.symm a < ν (e.symm a)
        · simp only [if_pos h, e.apply_symm_apply, ha, if_true]
        · have hx : e (ν (e.symm a)) = μ a := by simp [hνdef]
          simp only [if_neg h, hx, hμ a, ha.not_gt, if_false]
      · intro x hx
        simp only [Finset.mem_filter_univ] at hx
        by_cases h : Q (e x) < Q (μ (e x))
        · simp only [if_pos h, e.symm_apply_apply, hx, if_true]
        · have hx' : e.symm (μ (e x)) = ν x := rfl
          simp only [if_neg h, hx', hν x, hx.not_gt, if_false]
      · intro a ha
        simp only [Finset.mem_filter_univ] at ha
        have hx : e (ν (e.symm a)) = μ a := by simp [hνdef]
        by_cases h : e.symm a < ν (e.symm a)
        · simp only [if_pos h, hx, e.apply_symm_apply, ha.not_gt, if_false, mul_one]
        · simp only [if_neg h, hν (e.symm a), hx, e.apply_symm_apply, ha, if_true, hs a]
          simpa only [hs a] using (hb.inv_toMatrix_comm hn hB hsym (i a) (i (μ a))).trans
            (mul_comm _ _)
    have hO : orderSign K e.symm Q (p ∘ i) =
        crossingSign K w (p ∘ (i ∘ e)) * ∏ x with x < ν x, if Q (e (ν x)) < Q (e x)
            then koszulSign K (p (i (e x))) (p (i (e x))) else 1 := by
      rw [← orderSign_comp e, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply]
      exact orderSign_eq_crossingSign hν hνne hw' hπ _ fun x => by simp [hνdef, hs]
    rw [hE, hO, hflip]
    have : (∏ x with x < ν x, if Q (e (ν x)) < Q (e x)
            then koszulSign K (p (i (e x))) (p (i (e x))) else 1) *
        (∏ x with x < ν x, if Q (e (ν x)) < Q (e x)
            then koszulSign K (p (i (e x))) (p (i (e x))) else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun x _ => ?_
      split_ifs <;> simp [koszulSign_mul_self]
    linear_combination (-(crossingSign K w (p ∘ (i ∘ e)) *
      ∏ x with x < ν x, C (i (e x)) (i (e (ν x))))) * this
  · obtain ⟨a, ha⟩ := not_forall.1 hs
    have h0 : C (i a) (i (μ a)) = 0 := hb.inv_toMatrix_eq_zero hn hB (Ne.symm ha)
    have h0' : C (i (μ a)) (i a) = 0 := hb.inv_toMatrix_eq_zero hn hB ha
    rw [hE, Finset.prod_eq_zero (s := Finset.univ.filter fun x => x < ν x)
      (i := if e.symm a < ν (e.symm a) then e.symm a else ν (e.symm a)),
      Finset.prod_eq_zero (s := Finset.univ.filter fun c => Q c < Q (μ c))
      (i := if Q a < Q (μ a) then a else μ a)]
    · simp
    · simp only [Finset.mem_filter_univ]
      split_ifs with h
      · exact h
      · rw [hμ]; exact lt_of_le_of_ne (not_lt.1 h) fun h => hne a (hQ.1 h)
    · split_ifs <;> simp [hμ a, h0, h0']
    · simp only [Finset.mem_filter_univ]
      split_ifs with h
      · exact h
      · rw [hν]; exact lt_of_le_of_ne (not_lt.1 h) (hνne _)
    · split_ifs <;> simp [hνdef, hμ a, h0, h0']

/-- Two forms whose named arguments differ in order contract to the same value if they differ by
the Koszul sign of the reordering. -/
theorem contractInBasis_congr_pairing [Fintype α] [DecidableEq α] (hb : IsHomogeneousBasis G b p)
    (hn : B.Nondegenerate)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    (hsym : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
      B x y = koszulSign K i j * B y x)
    {μ : α → α} (hμ : Function.Involutive μ) (hne : ∀ a, μ a ≠ a) (e : Fin m ≃ α) {w : Fin m → A}
    (hw : ∀ x y, w x = w y ↔ e x = e y ∨ μ (e x) = e y) {m' : ℕ} {A' : Type*} [DecidableEq A']
    (e' : Fin m' ≃ α) {w' : Fin m' → A'}
    (hw' : ∀ x y, w' x = w' y ↔ e' x = e' y ∨ μ (e' x) = e' y)
    (F : MultilinearMap K (fun _ : Fin m => L) K) (F' : MultilinearMap K (fun _ : Fin m' => L) K)
    (hF : ∀ i : α → I, (∀ a, p (i (μ a)) = p (i a)) →
      F' (b ∘ i ∘ e') = orderSign K e.symm e'.symm (p ∘ i) * F (b ∘ i ∘ e)) :
    contractInBasis b p B w' F' = contractInBasis b p B w F := by
  obtain ⟨Q, hQ⟩ := exists_isAdjacentRanking μ hμ
  rw [contractInBasis_eq_sum_pairing hb hn hB hsym hμ hne e hw hQ,
    contractInBasis_eq_sum_pairing hb hn hB hsym hμ hne e' hw' hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : ∀ a, p (i (μ a)) = p (i a)
  · rw [hF i hs, ← orderSign_mul e.symm.injective e'.symm.injective hQ.1]
    ring
  · obtain ⟨a, ha⟩ := not_forall.1 hs
    rw [Finset.prod_eq_zero (s := Finset.univ.filter fun c => Q c < Q (μ c))
      (i := if Q a < Q (μ a) then a else μ a)]
    · simp
    · simp only [Finset.mem_filter_univ]
      split_ifs with h
      · exact h
      · rw [hμ]; exact lt_of_le_of_ne (not_lt.1 h) fun h => hne a (hQ.1 h)
    · split_ifs <;> simp [hμ a, hb.inv_toMatrix_eq_zero hn hB ha,
        hb.inv_toMatrix_eq_zero hn hB (Ne.symm ha)]

end Canon.FiniteType
