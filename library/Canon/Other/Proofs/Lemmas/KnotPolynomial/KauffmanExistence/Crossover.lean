import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.MergedHeight
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Transposition
import Mathlib.Algebra.Ring.Regular

/-!
# Moving a simple circle through the levels of the others

A circle without a crossing of its own is pushed through the passages of the others, one level
after another. Each switch joins two circles, and so a combination of the value and of the writhes
for the two ways to orient the circle only changes its sign.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (switchAt IsSkeinFamilyOn)

variable (D : UnorientedDiagram) {R : Type*} [CommRing R]

/-- The combination of a value and two writhes that a switch between two circles negates up to
`ε`; here `col'` is `col` with one of the circles reversed. -/
noncomputable def crossoverTerm (a : Rˣ) (ε δ : R)
    (F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R)
    (π : Fin D.numCrossings → Fin 3) (col col' : Fin D.numCrossings × Fin 4 → Bool)
    (o : Fin D.numCrossings → Bool) : R :=
  (δ + ε) * F π o - δ ^ (D.resolveCircles π + D.numFreeCircles - 2) *
    ((↑(a ^ D.stateWrithe π col o) : R) + (↑(a ^ D.stateWrithe π col' o) : R))

variable {D} {a : Rˣ} {ε z δ : R} {π : Fin D.numCrossings → Fin 3}
  {col col' : Fin D.numCrossings × Fin 4 → Bool}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}
  {P : Finset (Fin D.numCrossings × Fin 4)} {hK : Fin D.numCrossings × Fin 4 → ℕ}
  {c : Fin D.numCrossings}

/-- The algebra behind switching a crossing between two circles: a skein relation whose smoothings
have values `G * U` and `G * V` negates the crossover combination up to `ε`. -/
theorem crossover_identity {G U V x y : R} (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) (h : x + ε * y = z * (G * (U + ε * V))) :
    (δ + ε) * x - G * (U * a + V * (↑a⁻¹ : R)) +
      ε * ((δ + ε) * y - G * (U * (↑a⁻¹ : R) + V * a)) = 0 := by
  linear_combination (δ + ε) * h - G * (U + ε * V) * hrel + G * V * (↑a⁻¹ : R) * hε

/-- Switching a crossing between two circles. -/
theorem crossoverTerm_switch (hε : ε * ε = 1) (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε))
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F) (hc : π c = 2)
    (hmix : ¬ D.resolveSetoid π (c, 0) (c, 1)) (hcol : D.IsOrientation π col)
    (hcol' : D.IsOrientation π col')
    (hne : D.orientedPairing col' c ≠ D.orientedPairing col c)
    {o : Fin D.numCrossings → Bool} (ho : o c = false)
    (hval : ∀ j : Fin 3, j ≠ 2 → ∀ col, D.IsOrientation (update π c j) col →
      F (update π c j) o = D.stackValue a δ (update π c j) col o) :
    D.crossoverTerm a ε δ F π col col' o +
      ε * D.crossoverTerm a ε δ F π col col' (switchAt o c) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, D.resolveCircles π + D.numFreeCircles = r + 2 := by
    have := resolveCircles_update_of_mixed hc hmix (show (0 : Fin 3) ≠ 2 by decide)
    have := resolveCircles_pos c (update π c 0)
    exact ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have hexp : ∀ j : Fin 3, j ≠ 2 →
      D.resolveCircles (update π c j) + D.numFreeCircles - 1 = r := fun j hj => by
    have := resolveCircles_update_of_mixed hc hmix hj; omega
  have hsk := (hF π fun x hx => absurd (mem_univ x) hx).2 c (mem_univ c) hc o ho
  have hi := D.orientedPairing_ne_two col c
  have hi' := D.orientedPairing_ne_two col' c
  have hsw : ∀ col, D.stateWrithe π col (switchAt o c) =
      D.stateWrithe (update π c (D.orientedPairing col c)) col o - D.crossingSign col o c :=
    fun col => by
    rw [stateWrithe_update hc (D.orientedPairing_ne_two col c), sub_eq_add_neg,
      D.crossingSign_not col (o := o) (by simp)]
    congr 1
    exact stateWrithe_congr fun d hd => SkeinState.switchAt_apply_of_ne fun e : d = c => by
      subst e; simp [D.orientedPairing_ne_two] at hd
  have hs := D.crossingSign_eq_orientedPairing col o c
  have hs' := D.crossingSign_eq_orientedPairing col' o c
  simp only [ho, Bool.bne_false] at hs hs'
  simp only [crossoverTerm, hr, add_tsub_cancel_right,
    stateWrithe_update (col := col) hc hi o, stateWrithe_update (col := col') hc hi' o, hsw]
  have e := hval _ hi col (hcol.update_oriented hc)
  have e' := hval _ hi' col' (hcol'.update_oriented hc)
  rw [stackValue, hexp _ hi] at e
  rw [stackValue, hexp _ hi'] at e'
  obtain ⟨hp, hp'⟩ | ⟨hp, hp'⟩ :
      (D.orientedPairing col c = 0 ∧ D.orientedPairing col' c = 1) ∨
        (D.orientedPairing col c = 1 ∧ D.orientedPairing col' c = 0) := by omega
  · rw [hp] at hs e ⊢
    rw [hp'] at hs' e' ⊢
    rw [e, e'] at hsk
    simp only [hs, hs', decide_true, show ¬ (1 : Fin 3) = 0 by decide, decide_false, if_true,
      Bool.false_eq_true, if_false, zpow_add, zpow_sub, zpow_neg, zpow_one, sub_neg_eq_add,
      Units.val_mul]
    refine crossover_identity hε hrel (hsk.trans ?_)
    ring
  · rw [hp] at hs e ⊢
    rw [hp'] at hs' e' ⊢
    rw [e, e'] at hsk
    simp only [hs, hs', decide_true, show ¬ (1 : Fin 3) = 0 by decide, decide_false, if_true,
      Bool.false_eq_true, if_false, zpow_add, zpow_sub, zpow_neg, zpow_one, sub_neg_eq_add,
      Units.val_mul]
    have := crossover_identity (G := δ ^ r)
      (U := (↑(a ^ D.stateWrithe (update π c 0) col' o) : R))
      (V := (↑(a ^ D.stateWrithe (update π c 1) col o) : R)) hε hrel (hsk.trans (by ring))
    linear_combination this

/-- A circle without crossings of its own has equal values at any two levels that can be read
from unimodal heights. -/
theorem HasStackValue.crossover [IsDomain R] (hD : D.IsPlanar) (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) (hδε : δ + ε ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    (hP : D.IsCircleUnion π P) (hconn : ∀ x ∈ P, ∀ y ∈ P, D.resolveSetoid π x y)
    (hsimple : ∀ d, π d = 2 → ¬ ((d, 0) ∈ P ∧ (d, 1) ∈ P))
    (hhK : D.IsUnimodalOn π Pᶜ hK) {t t' : ℕ} {h h' : Fin D.numCrossings × Fin 4 → ℕ}
    (hh : D.IsUnimodalOn π univ h) (hh' : D.IsUnimodalOn π univ h')
    (hl : ∀ d, π d = 2 → D.heightPattern h d = D.heightPattern (D.levelHeight P hK t) d)
    (hl' : ∀ d, π d = 2 → D.heightPattern h' d = D.heightPattern (D.levelHeight P hK t') d) :
    D.HasStackValue a δ F π h ↔ D.HasStackValue a δ F π h' := by
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  set colP : Fin D.numCrossings × Fin 4 → Bool := fun x => col x ^^ decide (x ∈ P) with hcolPdef
  have hcolP : D.IsOrientation π colP :=
    hcol.flip fun x => ⟨decide_eq_decide.2 hP.edge_mem, decide_eq_decide.2 hP.resolve_mem⟩
  let o : ℕ → Fin D.numCrossings → Bool := fun s => D.heightPattern (D.levelHeight P hK s)
  have hdep := (hF π fun x hx => absurd (mem_univ x) hx).1
  -- the sum of the two writhes does not see the level
  have hsum : ∀ s, D.stateWrithe π col (o s) + D.stateWrithe π colP (o s) =
      D.stateWrithe π col (o 0) + D.stateWrithe π colP (o 0) := fun s => by
    simp only [stateWrithe, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := hsimple d (mem_filter.1 hd).2
    simp only [crossingSign, colP, o, heightPattern, levelHeight]
    by_cases h0 : (d, 0) ∈ P <;> by_cases h1 : (d, 1) ∈ P
    · exact absurd ⟨h0, h1⟩ this
    all_goals
      simp only [h0, h1, if_true, if_false, decide_true, decide_false]
    all_goals
      generalize col (d, 0) = x
      generalize col (d, 1) = y
    · generalize decide (2 * hK (d, 1) + 1 < 2 * s) = u
      generalize decide (2 * hK (d, 1) + 1 < 2 * 0) = u'
      revert x y u u'; decide
    · generalize decide (2 * s < 2 * hK (d, 0) + 1) = u
      generalize decide (2 * 0 < 2 * hK (d, 0) + 1) = u'
      revert x y u u'; decide
  let e : Rˣ := ⟨-ε, -ε, by rw [neg_mul_neg, hε], by rw [neg_mul_neg, hε]⟩
  have he : e * e = 1 := Units.ext (by simpa [e] using hε)
  let Y : ℕ → R := fun s =>
    D.crossoverTerm a ε δ F π col colP (o s) * (↑(e ^ (D.stateWrithe π col (o s) / 2)) : R)
  have hcongr : ∀ {p q : Fin D.numCrossings → Bool}, (∀ d, π d = 2 → p d = q d) →
      D.crossoverTerm a ε δ F π col colP p = D.crossoverTerm a ε δ F π col colP q ∧
        D.stateWrithe π col p = D.stateWrithe π col q := fun {p q} hpq =>
    ⟨by rw [crossoverTerm, crossoverTerm, hdep fun d hd => hpq d hd, stateWrithe_congr hpq,
      stateWrithe_congr hpq], stateWrithe_congr hpq⟩
  have hstep : ∀ s, Y (s + 1) = Y s := by
    intro s
    by_cases hmeet : ∃ d, π d = 2 ∧
        (((d, (0 : Fin 4)) ∈ P ∧ (d, (1 : Fin 4)) ∉ P ∧ hK (d, 1) = s) ∨
          ((d, (1 : Fin 4)) ∈ P ∧ (d, (0 : Fin 4)) ∉ P ∧ hK (d, 0) = s))
    swap
    · have e : ∀ d, π d = 2 → o (s + 1) d = o s d := fun d hd => by
        push Not at hmeet
        obtain ⟨m1, m2⟩ := hmeet d hd
        have := hsimple d hd
        refine decide_eq_decide.2 ?_
        simp only [levelHeight]
        by_cases h0 : (d, 0) ∈ P <;> by_cases h1 : (d, 1) ∈ P <;>
          simp only [h0, h1, if_true, if_false]
        · omega
        · have := m1 h0 h1; omega
        · have := m2 h1 h0; omega
      simp only [Y, (hcongr e).1, (hcongr e).2]
    obtain ⟨c, hc, hmeet⟩ := hmeet
    obtain ⟨v, w, hvw, hv, hw, rfl⟩ : ∃ v w : Fin 4, (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) ∧
        (c, v) ∈ P ∧ (c, w) ∉ P ∧ hK (c, w) = s := by
      rcases hmeet with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩, h1, h2, h3⟩, ⟨1, 0, Or.inr ⟨rfl, rfl⟩, h1, h2, h3⟩]
    have hmix : ¬ D.resolveSetoid π (c, 0) (c, 1) := fun e => by
      have := hP.mem_iff_of_rel e
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hw (this.1 hv), hw (this.2 hv)]
    have hop : D.orientedPairing colP c ≠ D.orientedPairing col c := by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [orientedPairing, colP, hv, hw] <;>
        cases col (c, 0) <;> cases col (c, 1) <;> simp
    have hnext : ∀ d, π d = 2 → o (hK (c, w) + 1) d = switchAt (o (hK (c, w))) c d := fun d hd => by
      rcases eq_or_ne d c with rfl | hne
      · simp only [SkeinState.switchAt_apply_self, o, heightPattern, levelHeight]
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv, hw] <;> omega
      · rw [SkeinState.switchAt_apply_of_ne hne]
        have hne' : ∀ u, (d, u) ∉ P → hK (d, u) ≠ hK (c, w) := fun u hu e => hne (by
          rcases hhK.eq_or (c, w) (by simpa using hw) (d, u) (by simpa using hu) e.symm
              with e | e <;>
            exact congrArg Prod.fst e)
        have := hsimple d hd
        refine decide_eq_decide.2 ?_
        simp only [levelHeight]
        by_cases h0 : (d, 0) ∈ P <;> by_cases h1 : (d, 1) ∈ P <;>
          simp only [h0, h1, if_true, if_false]
        · omega
        · have := hne' 1 h1; omega
        · have := hne' 0 h0; omega
    set o₀ := update (o (hK (c, w))) c false with ho₀
    have hval : ∀ j : Fin 3, j ≠ 2 → ∀ col', D.IsOrientation (update π c j) col' →
        F (update π c j) o₀ = D.stackValue a δ (update π c j) col' o₀ := fun j hj col' hcol' => by
      obtain ⟨H, hH, hpat⟩ := exists_merged hD hP hconn hsimple hhK hvw hc hv hw hj
      have e : ∀ d, update π c j d = 2 → D.heightPattern H d = o₀ d := fun d hd => by
        have hne : d ≠ c := fun e => hj (by simpa [e] using hd)
        rw [hpat d (by rwa [update_of_ne hne] at hd) hne, ho₀, update_of_ne hne]
      rw [← stackValue_congr e, ← ih _ (SkeinState.card_filter_update_lt hc hj) H hH col' hcol']
      exact (hF _ fun x hx => absurd (mem_univ x) hx).1 fun d hd => (e d hd).symm
    have hsw := crossoverTerm_switch hε hrel hF hc hmix hcol hcolP hop (update_self ..) hval
    -- one of the two levels is `o₀`
    have hneg : D.crossoverTerm a ε δ F π col colP (switchAt (o (hK (c, w))) c) =
        -ε * D.crossoverTerm a ε δ F π col colP (o (hK (c, w))) := by
      cases hb : o (hK (c, w)) c
      · have : update (o (hK (c, w))) c false = o (hK (c, w)) := by rw [← hb, update_eq_self]
        rw [this] at hsw
        linear_combination ε * hsw -
          D.crossoverTerm a ε δ F π col colP (switchAt (o (hK (c, w))) c) * hε
      · have e₁ : update (o (hK (c, w))) c false = switchAt (o (hK (c, w))) c := by
          simp [switchAt, hb]
        have e₂ : switchAt (update (o (hK (c, w))) c false) c = o (hK (c, w)) := by
          rw [e₁, SkeinState.switchAt_switchAt]
        rw [e₂, e₁] at hsw
        linear_combination hsw
    have hwr : D.stateWrithe π col (switchAt (o (hK (c, w))) c) =
        D.stateWrithe π col (o (hK (c, w))) - 2 * D.crossingSign col (o (hK (c, w))) c := by
      have h1 : D.stateWrithe (update π c 0) col (switchAt (o (hK (c, w))) c) =
          D.stateWrithe (update π c 0) col (o (hK (c, w))) :=
        stateWrithe_congr fun d hd => SkeinState.switchAt_apply_of_ne fun e : d = c => by
          subst e; simp at hd
      rw [stateWrithe_update hc (show (0 : Fin 3) ≠ 2 by decide),
        stateWrithe_update hc (show (0 : Fin 3) ≠ 2 by decide), h1,
        D.crossingSign_not col (o := o (hK (c, w))) (by simp)]
      ring
    have hpow : e ^ (D.stateWrithe π col (switchAt (o (hK (c, w))) c) / 2) =
        e ^ (D.stateWrithe π col (o (hK (c, w))) / 2) * e := by
      have hinv : e⁻¹ = e := inv_eq_of_mul_eq_one_left he
      rw [hwr]
      unfold crossingSign
      split
      · rw [show (D.stateWrithe π col (o (hK (c, w))) - 2 * 1) / 2 =
          D.stateWrithe π col (o (hK (c, w))) / 2 + -1 by omega, zpow_add, zpow_neg_one, hinv]
      · rw [show (D.stateWrithe π col (o (hK (c, w))) - 2 * -1) / 2 =
          D.stateWrithe π col (o (hK (c, w))) / 2 + 1 by omega, zpow_add, zpow_one]
    simp only [Y, (hcongr hnext).1, (hcongr hnext).2, hneg, hpow, Units.val_mul]
    show -ε * _ * (_ * -ε) = _
    linear_combination D.crossoverTerm a ε δ F π col colP (o (hK (c, w))) *
      (↑(e ^ (D.stateWrithe π col (o (hK (c, w))) / 2)) : R) * hε
  have hY : ∀ s, Y s = Y 0 := fun s => by
    induction s with
    | zero => rfl
    | succ s ih => rw [hstep, ih]
  have w₁ := hh.stateWrithe_eq hD hcol hcolP
  have w₂ := hh'.stateWrithe_eq hD hcol hcolP
  rw [stateWrithe_congr hl, stateWrithe_congr hl] at w₁
  rw [stateWrithe_congr hl', stateWrithe_congr hl'] at w₂
  have hw : D.stateWrithe π col (o t) = D.stateWrithe π col (o t') := by
    have := hsum t; have := hsum t'
    simp only [o] at *
    omega
  have hY' := (hY t).trans (hY t').symm
  simp only [Y, hw] at hY'
  have hterm := (Units.isUnit _).mul_right_cancel hY'
  simp only [crossoverTerm, o] at hterm hw
  rw [← w₁, ← w₂, hw] at hterm
  have hFeq : F π (o t) = F π (o t') := mul_left_cancel₀ hδε (sub_left_inj.1 hterm)
  have e₁ : F π (D.heightPattern h) = F π (D.heightPattern h') :=
    ((hdep fun d hd => hl d hd).trans hFeq).trans (hdep fun d hd => (hl' d hd).symm)
  have e₂ : D.stackValue a δ π col (D.heightPattern h) =
      D.stackValue a δ π col (D.heightPattern h') := by
    rw [stackValue_congr hl, stackValue_congr hl', stackValue, stackValue, hw]
  exact ⟨fun H => HasStackValue.of_exists hD hh' hcol (by rw [← e₁, ← e₂]; exact H col hcol),
    fun H => HasStackValue.of_exists hD hh hcol (by rw [e₁, e₂]; exact H col hcol)⟩

end UnorientedDiagram

end Canon
