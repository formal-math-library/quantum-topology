/-
Twists of doubled strands under gluing.
-/
import Canon.Lemmas.StrandChord.FibreTwist
import Canon.Lemmas.StrandChord.GluePull

/-!
# Twists of doubled strands slide together

When strands are glued end to end, and the strands lying over them are glued in the same way, the
powers of `χ` on the two copies of the pieces of a glued strand slide together to one power.

## Main definitions and results

* `StrandChord.CompletedChordAlgebra.IsCabledGluing`: two gluings, one lying over the other.
* `StrandChord.CompletedChordAlgebra.IsCabledGluing.glue_fibreTwist_mul_pull`.
-/

noncomputable section

namespace StrandChord.CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι ι' κ κ' : Type*}

/-- The strands `ι'` lie over `ι` and are glued to the strands `κ'` over `κ` as `ι` is glued to `κ`:
a strand of `κ'` is made of copies of the pieces of the strand below it. -/
structure IsCabledGluing (p : ι → κ × ℕ) (p' : ι' → κ' × ℕ) (F : ι' → ι) (f : κ' → κ) : Prop where
  /-- Different strands are different pieces. -/
  inj : Function.Injective p
  /-- Different strands are different pieces. -/
  inj' : Function.Injective p'
  /-- A copy of a piece belongs to a copy of its strand. -/
  fst : ∀ a, f (p' a).1 = (p (F a)).1
  /-- A copy of a piece has its number. -/
  snd : ∀ a, (p' a).2 = (p (F a)).2
  /-- Every copy of a strand has a copy of each of its pieces. -/
  lift : ∀ s k, f k = (p s).1 → ∃ a, F a = s ∧ (p' a).1 = k

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] [Fintype ι']
  [Fintype κ'] {p : ι → κ × ℕ} {p' : ι' → κ' × ℕ} {F : ι' → ι} {f : κ' → κ}

namespace IsCabledGluing

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] [Fintype ι'] [Fintype κ'] in
/-- The two copies of a piece are on the two copies of its strand. -/
theorem isFibrePair (h : IsCabledGluing p p' F f) {s : ι} {a b : ι'} (hab : IsFibrePair F s a b) :
    IsFibrePair f (p s).1 (p' a).1 (p' b).1 := by
  have ha := (hab.iff a).mpr (Or.inl rfl)
  have hb := (hab.iff b).mpr (Or.inr rfl)
  refine ⟨fun e => hab.ne (h.inj' (Prod.ext e ?_)), fun c => ⟨fun hc => ?_, ?_⟩⟩
  · rw [h.snd, h.snd, ha, hb]
  · obtain ⟨a', ha', rfl⟩ := h.lift s c hc
    rcases (hab.iff a').mp ha' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · rw [h.fst, ha]
    · rw [h.fst, hb]

omit [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] [Fintype ι'] [Fintype κ'] in
/-- When a strand has two copies, so have its pieces. -/
theorem exists_isFibrePair (h : IsCabledGluing p p' F f) {s : ι}
    (hs : ∃ k l, IsFibrePair f (p s).1 k l) : ∃ a b, IsFibrePair F s a b := by
  obtain ⟨k, l, hkl⟩ := hs
  obtain ⟨a, ha, rfl⟩ := h.lift s k ((hkl.iff k).mpr (Or.inl rfl))
  obtain ⟨b, hb, rfl⟩ := h.lift s l ((hkl.iff l).mpr (Or.inr rfl))
  refine ⟨a, b, fun e => hkl.ne (e ▸ rfl), fun c => ⟨fun hc => ?_, ?_⟩⟩
  · have key : ∀ {d}, F d = s → (p' c).1 = (p' d).1 → c = d := fun {d} hd e =>
      h.inj' (Prod.ext e (by rw [h.snd, h.snd, hc, hd]))
    rcases (hkl.iff (p' c).1).mp (by rw [h.fst, hc]) with e | e
    · exact Or.inl (key ha e)
    · exact Or.inr (key hb e)
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

/-- Gluing and then cabling is cabling and then gluing. -/
theorem pull_glue (h : IsCabledGluing p p' F f) (u : CompletedChordAlgebra R ι) :
    pull R (fun k => some (f k)) (glue R p (fun _ => false) u) =
      glue R p' (fun _ => false) (pull R (fun a => some (F a)) u) := by
  refine CompletedChordAlgebra.pull_glue R h.inj h.inj' (fun a s ha => ?_) (fun s k hk => ?_) u
  · obtain rfl := Option.some.inj ha
    exact ⟨congrArg some (h.fst a), h.snd a, rfl⟩
  · obtain ⟨a, ha, hk'⟩ := h.lift s k (Option.some.inj hk)
    exact ⟨a, congrArg some ha, hk'⟩

end IsCabledGluing

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ'] in
/-- Two strands of a gluing that belong to different glued strands. -/
theorem glue_pull_pairPlace [Fintype κ'] (hp' : Function.Injective p') {a b : ι'}
    (hab : (p' a).1 ≠ (p' b).1) (u : CompletedChordAlgebra R (Fin 2)) :
    glue R p' (fun _ => false) (pull R (pairPlace a b) u) =
      pull R (pairPlace (p' a).1 (p' b).1) u := by
  have hne : a ≠ b := fun e => hab (e ▸ rfl)
  rw [glue_pull_of_injective (e := ![a, b]) (pairPlace_eq_some hne) hp']
  conv_rhs => rw [← glue_self R (fun i => (p' (![a, b] i)).2) u]
  rw [pull_glue_of_injective (e := ![(p' a).1, (p' b).1]) (pairPlace_eq_some hab)
    (fun i j hij => (Prod.mk.inj hij).1)]
  refine congrArg (fun q => glue R q _ u) (funext fun i => ?_)
  fin_cases i <;> rfl

variable {χ : (CompletedChordAlgebra R (Fin 2))ˣ} [Fintype κ]

omit [DecidableEq ι] [DecidableEq ι'] [Fintype ι'] in
/-- A twist of the two copies of a strand commutes with every series cabled from below and twisted
on the copies. -/
theorem commute_fibrePair (hχ : pullU R ![some 1, some 0] χ = χ) {k : κ} {a b : κ'}
    (h : IsFibrePair f k a b) (n : ℤ) (e : κ → ℤ) (u : CompletedChordAlgebra R κ) :
    Commute (pull R (pairPlace a b) (χ ^ n).val)
      ((fibreTwist χ f e).val * pull R (fun c => some (f c)) u) := by
  have h1 : pullU R (pairPlace a b) (χ ^ n) = fibreTwist χ f (Pi.single k n) := by
    rw [fibreTwist_single, fibrePowers_eq hχ h]
    rfl
  rw [← val_pullU, h1]
  refine Commute.mul_right ?_ (commute_fibreTwist_pull χ f _ u)
  have h2 : Commute (fibreTwist χ f (Pi.single k n)) (fibreTwist χ f e) := by
    show _ * _ = _ * _
    rw [← fibreTwist_add, ← fibreTwist_add, add_comm]
  exact h2.units_val

/-- The exponents of the pieces of each glued strand added up. -/
def pushExponent [Fintype ι] (p : ι → κ × ℕ) (e : ι → ℤ) (k : κ) : ℤ :=
  ∑ s with (p s).1 = k, e s

omit [Fintype κ] in
theorem pushExponent_single_add [Fintype ι] (s : ι) (n : ℤ) (e : ι → ℤ) :
    pushExponent p (Pi.single s n + e) = Pi.single (p s).1 n + pushExponent p e := by
  funext k
  simp only [pushExponent, Pi.add_apply, Finset.sum_add_distrib]
  refine congrArg (· + _) ?_
  rcases eq_or_ne k (p s).1 with rfl | h
  · rw [Pi.single_eq_same, Finset.sum_eq_single s, Pi.single_eq_same]
    · exact fun t _ ht => Pi.single_eq_of_ne ht _
    · exact fun hs => (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩)).elim
  · rw [Pi.single_eq_of_ne h]
    refine Finset.sum_eq_zero fun t ht => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact h (Finset.mem_filter.mp ht).2.symm

/-- **Twists of the copies of the pieces of a strand slide together.** -/
theorem IsCabledGluing.glue_fibreTwist_mul_pull [Fintype ι] (hχ : pullU R ![some 1, some 0] χ = χ)
    (h : IsCabledGluing p p' F f) (e : ι → ℤ) (u : CompletedChordAlgebra R ι) :
    glue R p' (fun _ => false) ((fibreTwist χ F e).val * pull R (fun a => some (F a)) u) =
      (fibreTwist χ f (pushExponent p e)).val *
        pull R (fun k => some (f k)) (glue R p (fun _ => false) u) := by
  induction e using exponent_induction generalizing κ κ' with
  | h0 =>
    have e0 : pushExponent p (0 : ι → ℤ) = 0 := by
      funext k
      simp [pushExponent]
    rw [e0, fibreTwist_zero, fibreTwist_zero, Units.val_one, Units.val_one, one_mul, one_mul,
      h.pull_glue]
  | h1 t n e ih =>
    rw [pushExponent_single_add, fibreTwist_add, fibreTwist_add, fibreTwist_single,
      fibreTwist_single, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, ← ih h]
    by_cases hpair : ∃ a b, IsFibrePair F t a b
    · obtain ⟨a, b, hab⟩ := hpair
      have hx := h.isFibrePair hab
      rw [fibrePowers_eq hχ hab, fibrePowers_eq hχ hx, val_pullU, val_pullU, toAdd_ofAdd]
      have ha := (hab.iff a).mpr (Or.inl rfl)
      have hb := (hab.iff b).mpr (Or.inr rfl)
      -- the pieces up to `t` make a lower block of their strand, all others upper blocks
      let β : ι → Bool := fun s => !decide ((p s).1 = (p t).1 ∧ (p s).2 ≤ (p t).2)
      let q : ι → (κ × Bool) × ℕ := fun s => (((p s).1, β s), (p s).2)
      let q' : ι' → (κ' × Bool) × ℕ := fun c => (((p' c).1, β (F c)), (p' c).2)
      let r' : κ' × Bool → κ' × ℕ := fun k => (k.1, k.2.toNat)
      have hβ : ∀ s s', (p s).1 = (p s').1 → (p s).2 ≤ (p s').2 → β s = true → β s' = true := by
        intro s s' h1 h2 hs
        simp only [β, Bool.not_eq_true', decide_eq_false_iff_not] at hs ⊢
        exact fun hc => hs ⟨h1.trans hc.1, h2.trans hc.2⟩
      have hlow : β t = false := by simp [β]
      have hblock : IsCabledGluing q q' F (Prod.map f id) := by
        refine ⟨fun s s' e => h.inj ?_, fun c c' e => h.inj' ?_, fun c => ?_, h.snd,
          fun s k hk => ?_⟩
        · exact Prod.ext (congrArg (fun z => z.1.1) e) (congrArg (fun z => z.2) e)
        · exact Prod.ext (congrArg (fun z => z.1.1) e) (congrArg (fun z => z.2) e)
        · exact Prod.ext (h.fst c) rfl
        · obtain ⟨c, rfl, hc'⟩ := h.lift s k.1 (congrArg Prod.fst hk)
          exact ⟨c, rfl, Prod.ext hc' (congrArg Prod.snd hk).symm⟩
      have hr' : Function.Injective r' := by
        rintro ⟨k, _ | _⟩ ⟨l, _ | _⟩ hkl <;> simp_all [r']
      have hglue : ∀ v : CompletedChordAlgebra R ι', glue R r' (fun _ => false)
          (glue R q' (fun _ => false) v) = glue R p' (fun _ => false) v := fun v => by
        refine glue_glue R hblock.inj' hr' _ _ h.inj' (fun _ => rfl) (fun c c' h1 h2 => ?_)
          (fun _ => rfl) v
        have h1' : (p (F c)).1 = (p (F c')).1 := by rw [← h.fst, ← h.fst, h1]
        have h2' : (p (F c)).2 < (p (F c')).2 := by rwa [← h.snd, ← h.snd]
        have := hβ _ _ h1' h2'.le
        rcases Bool.eq_false_or_eq_true (β (F c)) with hc | hc <;>
          rcases Bool.eq_false_or_eq_true (β (F c')) with hc' | hc'
        · exact Or.inr ⟨Prod.ext h1 (hc.trans hc'.symm), h2⟩
        · exact absurd (this hc) (by simp [hc'])
        · exact Or.inl (by simp [r', q', hc, hc'])
        · exact Or.inr ⟨Prod.ext h1 (hc.trans hc'.symm), h2⟩
      have hq := hblock.isFibrePair hab
      set Y := (fibreTwist χ F e).val * pull R (fun c => some (F c)) u with hY
      have hcomm := commute_fibrePair hχ hq n (pushExponent q e) (glue R q (fun _ => false) u)
      rw [← ih hblock] at hcomm
      have hlast : ∀ c ∈ {c : ι' | pairPlace a b c ≠ none}, (fun _ : ι' => false) c = false ∧
          ∀ d, d ≠ c → (q' d).1 = (q' c).1 → (q' d).2 < (q' c).2 := by
        refine fun c hc => ⟨rfl, fun d hd hdc => ?_⟩
        have hc' : F c = t := not_not.mp (mt (pairPlace_eq_none hab).mpr hc)
        obtain ⟨h1, h2⟩ : (p' d).1 = (p' c).1 ∧ β (F d) = β (F c) := Prod.ext_iff.mp hdc
        rw [hc', hlow] at h2
        simp only [β, Bool.not_eq_false', decide_eq_true_eq, ← h.snd] at h2
        refine lt_of_le_of_ne ?_ fun e' => hd (h.inj' (Prod.ext h1 e'))
        show (p' d).2 ≤ (p' c).2
        rw [h.snd c, hc']
        exact h2.2
      have hfirst : ∀ k ∈ {k : κ' × Bool | pairPlace (q' a).1 (q' b).1 k ≠ none},
          (fun _ : κ' × Bool => false) k = false ∧
          ∀ l, l ≠ k → (r' l).1 = (r' k).1 → (r' k).2 < (r' l).2 := by
        refine fun k hk => ⟨rfl, fun l hl hlk => ?_⟩
        have hk' : k.2 = false := (congrArg Prod.snd
          (not_not.mp (mt (pairPlace_eq_none hq).mpr hk) : Prod.map f id k = (q t).1)).trans hlow
        have hl' : l.2 = true := by
          by_contra hc
          exact hl (Prod.ext hlk ((Bool.eq_false_of_not_eq_true hc).trans hk'.symm))
        simp [r', hk', hl']
      rw [← hglue, glue_mul_of_last hblock.inj' hlast (supportedOn_pull _ _),
        glue_pull_pairPlace hblock.inj' hq.ne, hcomm.eq,
        glue_mul_of_first hr' hfirst _ (supportedOn_pull _ _), hglue,
        glue_pull_pairPlace hr' hx.ne, ih h]
      exact (commute_fibrePair hχ hx n _ _).eq.symm
    · rw [fibrePowers_of_not hpair, fibrePowers_of_not fun hs => hpair (h.exists_isFibrePair hs),
        Units.val_one, Units.val_one, one_mul, one_mul]

omit [DecidableEq κ] [DecidableEq κ'] [Fintype κ] [Fintype κ'] [DecidableEq ι'] [Fintype ι'] in
/-- Cabling along the partial inverse of a one-to-one map moves the strands. -/
theorem pull_eq_glue_of_injective {μ : Type*} [DecidableEq μ] [Fintype μ] {m : ι → μ}
    {g : μ → Option ι} (hg : ∀ k i, g k = some i ↔ m i = k) (u : CompletedChordAlgebra R ι) :
    pull R g u = glue R (fun s => (m s, 0)) (fun _ => false) u := by
  conv_lhs => rw [← glue_self R (fun _ => 0) u]
  exact pull_glue_of_injective hg (fun a b hab => (Prod.mk.inj hab).1) _ _

/-- **Twisted series on two families of strands**, moved to their union. -/
theorem fibreTwist_sum_mul_pull [Fintype ι] (hχ : pullU R ![some 1, some 0] χ = χ) (e : ι → ℤ)
    (e' : κ → ℤ) (u : CompletedChordAlgebra R ι) (v : CompletedChordAlgebra R κ) :
    pull R (Sum.elim some fun _ => none)
        ((fibreTwist χ F e).val * pull R (fun a => some (F a)) u) *
      pull R (Sum.elim (fun _ => none) some)
        ((fibreTwist χ f e').val * pull R (fun a => some (f a)) v) =
      (fibreTwist χ (Sum.map F f) (Sum.elim e e')).val * pull R (fun t => some (Sum.map F f t))
        (pull R (Sum.elim some fun _ => none) u * pull R (Sum.elim (fun _ => none) some) v) := by
  have hl : IsCabledGluing (fun s : ι => ((Sum.inl s : ι ⊕ κ), 0))
      (fun s : ι' => ((Sum.inl s : ι' ⊕ κ'), 0)) F (Sum.map F f) :=
    ⟨fun a b h => Sum.inl_injective (Prod.mk.inj h).1,
      fun a b h => Sum.inl_injective (Prod.mk.inj h).1, fun _ => rfl, fun _ => rfl, by
        rintro s (k | k) hk
        · exact ⟨k, Sum.inl_injective hk, rfl⟩
        · exact absurd hk Sum.inr_ne_inl⟩
  have hr : IsCabledGluing (fun s : κ => ((Sum.inr s : ι ⊕ κ), 0))
      (fun s : κ' => ((Sum.inr s : ι' ⊕ κ'), 0)) f (Sum.map F f) :=
    ⟨fun a b h => Sum.inr_injective (Prod.mk.inj h).1,
      fun a b h => Sum.inr_injective (Prod.mk.inj h).1, fun _ => rfl, fun _ => rfl, by
        rintro s (k | k) hk
        · exact absurd hk Sum.inl_ne_inr
        · exact ⟨k, Sum.inr_injective hk, rfl⟩⟩
  have e1 : pushExponent (fun s : ι => ((Sum.inl s : ι ⊕ κ), 0)) e +
      pushExponent (fun s : κ => ((Sum.inr s : ι ⊕ κ), 0)) e' = Sum.elim e e' := by
    funext t
    rcases t with s | s <;> simp [pushExponent, Finset.filter_eq']
  rw [pull_eq_glue_of_injective (m := Sum.inl) (by rintro (k | k) i <;> simp [eq_comm]),
    pull_eq_glue_of_injective (m := Sum.inr) (by rintro (k | k) i <;> simp [eq_comm]),
    hl.glue_fibreTwist_mul_pull hχ, hr.glue_fibreTwist_mul_pull hχ, ← e1, fibreTwist_add,
    Units.val_mul, map_mul,
    pull_eq_glue_of_injective (m := Sum.inl) (by rintro (k | k) i <;> simp [eq_comm]),
    pull_eq_glue_of_injective (m := Sum.inr) (by rintro (k | k) i <;> simp [eq_comm])]
  exact Commute.mul_mul_mul_comm (commute_fibreTwist_pull _ _ _ _).symm _ _

end StrandChord.CompletedChordAlgebra

end
