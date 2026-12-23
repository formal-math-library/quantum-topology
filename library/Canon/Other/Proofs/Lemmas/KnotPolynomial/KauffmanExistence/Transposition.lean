import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Intersection
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.SkeinFamily
import Mathlib.Algebra.Ring.Basic

/-!
# Values of stacked patterns and the exchange of neighbouring passages

The pattern of a unimodal height should have the value `a ^ w * δ ^ (r - 1)`, for the writhe `w`
and `r` circles, as a stack of unknots with curls has. When two neighbouring passages change
places and only one crossing is switched by this, the skein relation carries the value from one
height to the other.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (switchAt IsSkeinFamilyOn)

variable (D : UnorientedDiagram) {R : Type*} [CommRing R]

/-- The value expected of a descending pattern: `a ^ w * δ ^ (r - 1)`, for `w` the writhe and `r`
the number of circles. -/
noncomputable def stackValue (a : Rˣ) (δ : R) (π : Fin D.numCrossings → Fin 3)
    (col : Fin D.numCrossings × Fin 4 → Bool) (o : Fin D.numCrossings → Bool) : R :=
  (↑(a ^ D.stateWrithe π col o) : R) * δ ^ (D.resolveCircles π + D.numFreeCircles - 1)

/-- The family takes the expected value on the pattern of the height `h`. -/
def HasStackValue (a : Rˣ) (δ : R)
    (F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R)
    (π : Fin D.numCrossings → Fin 3) (h : Fin D.numCrossings × Fin 4 → ℕ) : Prop :=
  ∀ col, D.IsOrientation π col → F π (D.heightPattern h) = D.stackValue a δ π col
    (D.heightPattern h)

/-- The two heights `h q` and `h p` exchanged. -/
def exchange (h : Fin D.numCrossings × Fin 4 → ℕ) (q p : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 → ℕ :=
  fun y => Equiv.swap (h q) (h p) (h y)

variable {D} {a : Rˣ} {ε z δ : R} {π : Fin D.numCrossings → Fin 3}
  {col : Fin D.numCrossings × Fin 4 → Bool} {h : Fin D.numCrossings × Fin 4 → ℕ}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}

/-- A code with a crossing has at least one circle in every resolution. -/
theorem resolveCircles_pos (c : Fin D.numCrossings) (π : Fin D.numCrossings → Fin 3) :
    0 < D.resolveCircles π :=
  have : Nonempty (Quotient (D.resolveSetoid π)) := ⟨Quotient.mk _ (c, 0)⟩
  Nat.card_pos

/-- The writhe depends only on the pattern at straight crossings. -/
theorem stateWrithe_congr {o o' : Fin D.numCrossings → Bool} (ho : ∀ c, π c = 2 → o c = o' c) :
    D.stateWrithe π col o = D.stateWrithe π col o' :=
  sum_congr rfl fun c hc => by simp [crossingSign, ho c (mem_filter.1 hc).2]

/-- The expected value depends only on the pattern at straight crossings. -/
theorem stackValue_congr {o o' : Fin D.numCrossings → Bool} (ho : ∀ c, π c = 2 → o c = o' c) :
    D.stackValue a δ π col o = D.stackValue a δ π col o' := by
  rw [stackValue, stackValue, stateWrithe_congr ho]

/-- A crossing that is smoothed leaves the writhe of the others. -/
theorem stateWrithe_update {c : Fin D.numCrossings} (hc : π c = 2) {j : Fin 3} (hj : j ≠ 2)
    (o : Fin D.numCrossings → Bool) :
    D.stateWrithe π col o =
      D.stateWrithe (update π c j) col o + D.crossingSign col o c := by
  rw [stateWrithe, stateWrithe, ← sum_erase_add _ _ (mem_filter.2 ⟨mem_univ c, hc⟩)]
  congr 2
  ext d
  by_cases h : d = c <;> simp [h, hj]

/-- Heights with the same pattern at straight crossings have the expected value together. -/
theorem HasStackValue.congr {h' : Fin D.numCrossings × Fin 4 → ℕ}
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (hpat : ∀ c, π c = 2 → D.heightPattern h c = D.heightPattern h' c) :
    D.HasStackValue a δ F π h ↔ D.HasStackValue a δ F π h' := by
  have hd := (hF π fun x hx => absurd (mem_univ x) hx).1
  have e : F π (D.heightPattern h) = F π (D.heightPattern h') := hd fun c hc => hpat c hc
  exact forall₂_congr fun col _ => by rw [e, stackValue_congr hpat]

/-- On a planar code it suffices to check the expected value for one orientation. -/
theorem HasStackValue.of_exists (hD : D.IsPlanar) (hh : D.IsUnimodalOn π univ h)
    (hcol : D.IsOrientation π col)
    (e : F π (D.heightPattern h) = D.stackValue a δ π col (D.heightPattern h)) :
    D.HasStackValue a δ F π h := fun col' hcol' => by
  rw [e, stackValue, stackValue, hh.stateWrithe_eq hD hcol hcol']

/-- The defining relation of `a`, `z` and `δ`, mirrored. -/
theorem zpow_add_mul_zpow_neg (hε : ε * ε = 1) (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) :
    (↑a⁻¹ : R) + ε * a = z * (1 + ε * δ) := by
  linear_combination ε * hrel - ((↑a⁻¹ : R) - z) * hε

/-- Where a circle crosses itself the values expected of both patterns and of both smoothings
fit in the skein relation. -/
theorem stackValue_skein (hε : ε * ε = 1) (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε))
    {c : Fin D.numCrossings} (hc : π c = 2) (hcol : D.IsOrientation π col)
    (hself : D.resolveSetoid π (c, 0) (c, 1)) {o : Fin D.numCrossings → Bool} (ho : o c = false)
    (hw : ∀ j col', j ≠ 2 → D.IsOrientation (update π c j) col' →
      D.IsOrientation (update π c (D.orientedPairing col c)) col' →
      D.stateWrithe (update π c j) col' o = D.stateWrithe
        (update π c (D.orientedPairing col c)) col o)
    {col₀ col₁ : Fin D.numCrossings × Fin 4 → Bool}
    (hcol₀ : D.IsOrientation (update π c 0) col₀) (hcol₁ : D.IsOrientation (update π c 1) col₁) :
    D.stackValue a δ π col o + ε * D.stackValue a δ π col (switchAt o c) =
      z * (D.stackValue a δ (update π c 0) col₀ o + ε * D.stackValue a δ (update π c 1)
        col₁ o) := by
  obtain ⟨hi, hj⟩ := resolveCircles_update_of_self hcol hc hself
  obtain ⟨r, hr⟩ : ∃ r, D.resolveCircles π + D.numFreeCircles = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := resolveCircles_pos c π; omega)
  set w := D.stateWrithe (update π c (D.orientedPairing col c)) col o
  have w₀ := hw 0 col₀ (by decide) hcol₀ (hcol.update_orientedPairing hc hself hcol₀)
  have w₁ := hw 1 col₁ (by decide) hcol₁ (hcol.update_orientedPairing hc hself hcol₁)
  have hW : D.stateWrithe π col o = w + D.crossingSign col o c := by
    rw [stateWrithe_update hc (D.orientedPairing_ne_two col c)]
  have hW' : D.stateWrithe π col (switchAt o c) = w - D.crossingSign col o c := by
    rw [stateWrithe_update hc (D.orientedPairing_ne_two col c), sub_eq_add_neg,
      D.crossingSign_not col (o := o) (by simp)]
    congr 1
    exact stateWrithe_congr fun d hd => SkeinState.switchAt_apply_of_ne fun e : d = c => by
      subst e
      simp [D.orientedPairing_ne_two] at hd
  have hs := D.crossingSign_eq_orientedPairing col o c
  simp only [ho, Bool.bne_false] at hs
  simp only [stackValue, hW, hW', w₀, w₁]
  obtain hp | hp : D.orientedPairing col c = 0 ∨ D.orientedPairing col c = 1 := by
    have := D.orientedPairing_ne_two col c; omega
  · rw [hp] at hi hj hs
    rw [hi, hj 1 (by decide) (by decide), hs, hr,
      show D.resolveCircles π + 1 + D.numFreeCircles = r + 1 + 1 by omega]
    simp only [decide_true, if_true, add_tsub_cancel_right, zpow_add, zpow_sub, zpow_one,
      Units.val_mul, pow_succ]
    linear_combination (↑(a ^ w) : R) * δ ^ r * hrel
  · rw [hp] at hi hj hs
    rw [hi, hj 0 (by decide) (by decide), hs, hr,
      show D.resolveCircles π + 1 + D.numFreeCircles = r + 1 + 1 by omega]
    simp only [show ¬ (1 : Fin 3) = 0 by decide, decide_false, Bool.false_eq_true, if_false,
      add_tsub_cancel_right, sub_neg_eq_add, zpow_add, zpow_neg, zpow_one, Units.val_mul, pow_succ]
    linear_combination (↑(a ^ w) : R) * δ ^ r * zpow_add_mul_zpow_neg hε hrel

/-- Exchanging neighbouring heights changes the pattern only at a crossing between them. -/
theorem heightPattern_exchange {q p : Fin D.numCrossings × Fin 4} (hlt : h q < h p)
    (hadj : ∀ y, ¬ (h q < h y ∧ h y < h p)) {c : Fin D.numCrossings}
    (hne : ¬ ((h (c, 0) = h q ∧ h (c, 1) = h p) ∨ (h (c, 0) = h p ∧ h (c, 1) = h q))) :
    D.heightPattern (D.exchange h q p) c = D.heightPattern h c := by
  have h0 := hadj (c, 0)
  have h1 := hadj (c, 1)
  refine decide_eq_decide.2 ?_
  simp only [exchange, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- In a planar code two circles cannot exchange neighbouring passages that cross. -/
theorem IsUnimodalOn.resolveSetoid_of_adjacent (hh : D.IsUnimodalOn π univ h) (hD : D.IsPlanar)
    {c : Fin D.numCrossings} (hc : π c = 2) {s t : Fin 4}
    (hst : s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) (hlt : h (c, s) < h (c, t))
    (hadj : ∀ y, ¬ (h (c, s) < h y ∧ h y < h (c, t)))
    (hh' : D.IsUnimodalOn π univ (D.exchange h (c, s) (c, t))) :
    D.resolveSetoid π (c, 0) (c, 1) := by
  classical
  by_contra hmix
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  have hmix' : ¬ D.resolveSetoid π (c, t) (c, s) := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [fun e => hmix (.symm _ _ e), hmix]
  have hsame : ∀ {x : Fin D.numCrossings × Fin 4} {u}, h x = h (c, u) → x.1 = c := fun {x u} e => by
    rcases hh.eq_or _ (mem_univ _) _ (mem_univ x) e.symm with rfl | rfl <;> rfl
  have single : ∀ u v, (s = u ∧ t = v ∨ s = v ∧ t = u) →
      (∀ x, D.resolveSetoid π (c, u) x → h x = h (c, u)) → False := by
    intro u v huv hu
    have huv' : ¬ D.resolveSetoid π (c, u) (c, v) := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [fun e => hmix' (.symm _ _ e), hmix']
    have hz := hh.sum_crossingSign_pair_eq_zero hD hcol huv'
    rw [show (univ.filter fun d : Fin D.numCrossings => π d = 2 ∧
        (D.resolveSetoid π (c, u) (d, 0) ∧ D.resolveSetoid π (c, v) (d, 1) ∨
          D.resolveSetoid π (c, v) (d, 0) ∧ D.resolveSetoid π (c, u) (d, 1))) = {c} from ?_,
      sum_singleton] at hz
    · unfold crossingSign at hz
      split at hz <;> simp at hz
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨_, hd⟩ => ?_, ?_⟩
    · rcases hd with hd | hd
      exacts [hsame (hu _ hd.1), hsame (hu _ hd.2)]
    · rintro rfl
      refine ⟨hc, ?_⟩
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | exact Or.inl ⟨.refl _, .refl _⟩
        | exact Or.inr ⟨.refl _, .refl _⟩
  obtain ⟨q', hq, hq'⟩ : ∃ q', D.resolveSetoid π (c, s) q' ∧ h q' ≠ h (c, s) := by
    by_contra hno
    push Not at hno
    exact single s t (Or.inl ⟨rfl, rfl⟩) hno
  obtain ⟨p', hp, hp'⟩ : ∃ p', D.resolveSetoid π (c, t) p' ∧ h p' ≠ h (c, t) := by
    by_contra hno
    push Not at hno
    exact single t s (Or.inr ⟨rfl, rfl⟩) hno
  have hp'' : h p' ≠ h (c, s) := fun e => by
    rcases hh.eq_or _ (mem_univ _) p' (mem_univ _) e.symm with rfl | rfl
    exacts [hmix' hp, hmix' (.trans _ _ _ hp (.symm _ _ (.rel _ _ (Or.inr rfl))))]
  have hq'' : h q' ≠ h (c, t) := fun e => by
    rcases hh.eq_or _ (mem_univ _) q' (mem_univ _) e.symm with rfl | rfl
    exacts [hmix' (.symm _ _ hq), hmix' (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (.symm _ _ hq))]
  have a₁ := hadj p'
  have a₂ := hadj q'
  have n₁ : ∀ {x y}, D.resolveSetoid π (c, t) x → D.resolveSetoid π (c, s) y →
      ¬ D.resolveSetoid π x y := fun hx hy e =>
    hmix' (.trans _ _ _ hx (.trans _ _ _ e (.symm _ _ hy)))
  rcases Nat.lt_or_ge (h p') (h (c, s)) with hps | hps
  · rcases Nat.lt_or_ge (h q') (h (c, s)) with hqs | hqs
    · exact hh.not_interleave (.symm _ _ hp) (.symm _ _ hq) (n₁ hp hq)
        (by omega) (by omega) (by omega) (by omega)
    · exact hh.not_interleave (.symm _ _ hp) hq (n₁ hp (.refl _))
        (by omega) (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (h (c, t)) (h q') with hqt | hqt
    · exact hh.not_interleave hp hq hmix' (by omega) (by omega) (by omega) (by omega)
    · have e₁ : D.exchange h (c, s) (c, t) p' = h p' := Equiv.swap_apply_of_ne_of_ne hp'' hp'
      have e₂ : D.exchange h (c, s) (c, t) q' = h q' := Equiv.swap_apply_of_ne_of_ne hq' hq''
      have e₃ : D.exchange h (c, s) (c, t) (c, s) = h (c, t) := Equiv.swap_apply_left _ _
      have e₄ : D.exchange h (c, s) (c, t) (c, t) = h (c, s) := Equiv.swap_apply_right _ _
      exact hh'.not_interleave hp (.symm _ _ hq) (n₁ (.refl _) hq)
        (by omega) (by omega) (by omega) (by omega)

/-- The height after a smoothing at a crossing of two neighbouring passages. -/
theorem IsUnimodalOn.smooth (hh : D.IsUnimodalOn π univ h) {c : Fin D.numCrossings}
    (hc : π c = 2) (hself : D.resolveSetoid π (c, 0) (c, 1)) {s t : Fin 4}
    (hst : s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) (hlt : h (c, s) < h (c, t))
    (hadj : ∀ y, ¬ (h (c, s) < h y ∧ h y < h (c, t))) (j : Fin 3) :
    ∃ h', D.IsUnimodalOn (update π c j) univ h' ∧
      ∀ d, d ≠ c → D.heightPattern h' d = D.heightPattern h d := by
  classical
  set W₀ := (univ : Finset (Fin D.numCrossings × Fin 4)).filter (h · < h (c, s)) with hW₀
  have hopp : ∀ v, D.resolve π (c, v) = (c, v + 2) := fun v => by
    simp only [UnorientedDiagram.resolve, hc, Prod.mk.injEq, true_and]
    revert v; decide
  have hs' : h (c, s + 2) = h (c, s) := by rw [← hopp, hh.resolve _ (mem_univ _)]
  have ht' : h (c, t + 2) = h (c, t) := by rw [← hopp, hh.resolve _ (mem_univ _)]
  have hfour : ∀ v, h (c, v) = h (c, s) ∨ h (c, v) = h (c, t) := by
    intro v
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hst <;> subst h1 <;> subst h2 <;> fin_cases v <;>
      simp_all [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl]
  obtain ⟨u, hu, hu'⟩ : ∃ u, h (c, u) = h (c, s) ∧
      (D.edge (c, u) ∈ W₀ ∨ D.cutCard W₀ = 0) := by
    by_cases hu : ∃ u, h (c, u) = h (c, s) ∧ D.edge (c, u) ∈ W₀
    · exact ⟨hu.choose, hu.choose_spec.1, Or.inl hu.choose_spec.2⟩
    refine ⟨s, rfl, Or.inr ?_⟩
    set Q := (univ : Finset (Fin D.numCrossings × Fin 4)).filter (h · = h (c, s)) with hQ
    have hd : Disjoint W₀ Q := disjoint_left.2 fun x hx hx' => by simp [hW₀, hQ] at hx hx'; omega
    have e : W₀ ∪ Q = univ.filter (h · < h (c, s) + 1) := by
      ext x; simp [hW₀, hQ]; omega
    have hsum := cutCard_union hd fun x hx hx' => hu (by
      have hx'' : h (D.edge x) = h (c, s) := by simpa [hQ] using hx'
      rcases hh.eq_or (c, s) (mem_univ _) _ (mem_univ _) hx''.symm with e | e
      · exact ⟨s, rfl, by rw [← e, D.edge_edge]; exact hx⟩
      · exact ⟨s + 2, hs', by rw [← hopp, ← e, D.edge_edge]; exact hx⟩)
    rw [e] at hsum
    have h2 : 2 ≤ D.cutCard Q := two_le_cutCard (π := π)
      (fun x hx => by simpa [hQ, hh.resolve x (mem_univ x)] using hx)
      (a := (c, s)) (b := (c, t)) (by simp [hQ]) (by simp [hQ]; omega)
      (by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hself, .symm _ _ hself])
    have := hh.cut (h (c, s) + 1)
    omega
  let L : Fin 4 → Bool := fun v => decide (v = u ∨ v = pairing j u)
  let h' : Fin D.numCrossings × Fin 4 → ℕ := fun y =>
    if y.1 = c then if L y.2 then h (c, s) else h (c, t) else h y
  refine ⟨h', ⟨fun y _ => ?_, fun y _ y' _ he => ?_, fun m => ?_⟩, fun d hd => by
    simp [heightPattern, h', hd]⟩
  · obtain ⟨d, v⟩ := y
    by_cases hd : d = c
    · subst hd
      have hdec : ∀ (j : Fin 3) (u v : Fin 4),
          (pairing j v = u ∨ pairing j v = pairing j u) ↔ (v = u ∨ v = pairing j u) := by decide
      have hL : L (pairing j v) = L v := decide_eq_decide.2 (hdec j u v)
      simp [h', UnorientedDiagram.resolve, hL]
    · simpa [h', UnorientedDiagram.resolve, hd] using hh.resolve (d, v) (mem_univ _)
  · obtain ⟨d, v⟩ := y
    obtain ⟨d', v'⟩ := y'
    simp only [h'] at he
    have hne : ∀ {x : Fin D.numCrossings × Fin 4}, x.1 ≠ c → h x ≠ h (c, s) ∧ h x ≠ h (c, t) :=
      fun {x} hx => ⟨fun e => hx (by
        rcases hh.eq_or _ (mem_univ _) x (mem_univ _) e.symm with rfl | rfl <;> rfl),
            fun e => hx (by
        rcases hh.eq_or _ (mem_univ _) x (mem_univ _) e.symm with rfl | rfl <;> rfl)⟩
    by_cases hd : d = c <;> by_cases hd' : d' = c <;> simp only [hd, hd', if_true, if_false] at he
    · subst hd hd'
      have hL : L v = L v' := by
        cases e₁ : L v <;> cases e₂ : L v' <;> simp [e₁, e₂] at he ⊢ <;> omega
      have hdec : ∀ (j : Fin 3) (u v v' : Fin 4),
          ((v = u ∨ v = pairing j u) ↔ (v' = u ∨ v' = pairing j u)) →
            v' = v ∨ v' = pairing j v := by decide
      have : v' = v ∨ v' = pairing j v := hdec j u v v' (decide_eq_decide.1 hL)
      simpa [UnorientedDiagram.resolve] using this
    · have := hne (x := (d', v')) hd'
      split at he <;> omega
    · have := hne (x := (d, v)) hd
      split at he <;> omega
    · rcases hh.eq_or _ (mem_univ _) (d', v') (mem_univ _) he with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa [UnorientedDiagram.resolve, hd] using e)
  · by_cases hm : m ≤ h (c, s) ∨ h (c, t) < m
    · have : univ.filter (h' · < m) = univ.filter (h · < m) := by
        ext ⟨d, v⟩
        simp only [mem_filter, mem_univ, true_and, h']
        by_cases hd : d = c
        · subst hd
          have := hfour v
          simp only [if_true]
          split <;> omega
        · simp [hd]
      rw [this]; exact hh.cut m
    · push Not at hm
      have e : univ.filter (h' · < m) = W₀ ∪ {(c, u), (c, pairing j u)} := by
        ext ⟨d, v⟩
        simp only [hW₀, mem_filter, mem_univ, true_and, h', mem_union, mem_insert, mem_singleton,
          Prod.mk.injEq]
        by_cases hd : d = c
        · subst hd
          have := hfour v
          simp only [if_true, L, decide_eq_true_eq]
          split
          next hv =>
            exact ⟨fun _ => Or.inr (hv.imp (fun e => ⟨trivial, e⟩) fun e => ⟨trivial, e⟩),
              fun _ => by omega⟩
          next hv =>
            refine ⟨fun _ => by omega, ?_⟩
            rintro (_ | ⟨-, e⟩ | ⟨-, e⟩)
            exacts [by omega, absurd (Or.inl e) hv, absurd (Or.inr e) hv]
        · have := hadj (d, v)
          simp only [hd, if_false, false_and, or_false]
          refine ⟨fun h => ?_, fun h => by omega⟩
          by_contra hlt'
          rcases hh.eq_or (c, s) (mem_univ _) (d, v) (mem_univ _) (by omega) with e | e <;>
            exact hd (congrArg Prod.fst e)
      have hd : Disjoint W₀ {(c, u), (c, pairing j u)} := disjoint_right.2 fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hW₀]
        · omega
        · have := hfour (pairing j u); omega
      rw [e]
      rcases hu' with hu' | hu'
      · have := cutCard_union_add_two_le hd.symm (mem_insert_self _ _) hu'
        rw [union_comm] at this
        have := D.cutCard_pair (c, u) (c, pairing j u)
        have : D.cutCard W₀ ≤ 2 := hh.cut _
        omega
      · rw [cutCard_union_of_closed hd (cutCard_eq_zero.1 hu')]
        exact D.cutCard_pair _ _

/-- Exchanging neighbouring passages keeps the expected value, given the values of all
resolutions with fewer straight crossings. -/
theorem HasStackValue.exchange_iff (hD : D.IsPlanar) (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε))
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    {q p : Fin D.numCrossings × Fin 4} (hh : D.IsUnimodalOn π univ h) (hlt : h q < h p)
    (hadj : ∀ y, ¬ (h q < h y ∧ h y < h p)) (hh' : D.IsUnimodalOn π univ (D.exchange h q p)) :
    D.HasStackValue a δ F π h ↔ D.HasStackValue a δ F π (D.exchange h q p) := by
  classical
  by_cases hmeet : ∃ c, π c = 2 ∧
      ((h (c, 0) = h q ∧ h (c, 1) = h p) ∨ (h (c, 0) = h p ∧ h (c, 1) = h q))
  swap
  · push Not at hmeet
    exact HasStackValue.congr hF fun c hc => (heightPattern_exchange hlt hadj fun e => by
      have := hmeet c hc; tauto).symm
  obtain ⟨c, hc, hpq⟩ := hmeet
  obtain ⟨s, t, hst, es, et⟩ : ∃ s t : Fin 4,
      (s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0) ∧ h (c, s) = h q ∧ h (c, t) = h p := by
    rcases hpq with ⟨e, e'⟩ | ⟨e, e'⟩
    exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩, e, e'⟩, ⟨1, 0, Or.inr ⟨rfl, rfl⟩, e', e⟩]
  have ex : D.exchange h q p = D.exchange h (c, s) (c, t) :=
    funext fun y => by simp only [exchange, es, et]
  rw [ex] at hh' ⊢
  rw [← es, ← et] at hlt hadj
  have hself := hh.resolveSetoid_of_adjacent hD hc hst hlt hadj hh'
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  have hoff : ∀ d, π d = 2 → d ≠ c →
      D.heightPattern (D.exchange h (c, s) (c, t)) d = D.heightPattern h d := fun d _ hd =>
    heightPattern_exchange hlt hadj fun e => hd (by
      rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rcases hh.eq_or _ (mem_univ _) (d, 0) (mem_univ _) e.symm with e | e <;>
        exact congrArg Prod.fst e)
  have hon : D.heightPattern (D.exchange h (c, s) (c, t)) c = !D.heightPattern h c := by
    simp only [heightPattern, exchange]
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hlt, hlt.not_gt]
  set o := update (D.heightPattern h) c false with ho
  obtain ⟨h₀, hh₀, hp₀⟩ := hh.smooth hc hself hst hlt hadj 0
  obtain ⟨h₁, hh₁, hp₁⟩ := hh.smooth hc hself hst hlt hadj 1
  have hpo : ∀ {j : Fin 3}, j ≠ 2 → ∀ {h'}, (∀ d, d ≠ c → D.heightPattern h' d =
      D.heightPattern h d) →
      ∀ d, update π c j d = 2 → D.heightPattern h' d = o d := fun {j} hj {h'} hp d hd => by
    have : d ≠ c := fun e => hj (by simpa [e] using hd)
    rw [hp d this, ho, update_of_ne this]
  have hFj : ∀ {j : Fin 3} (_ : j ≠ 2) {h'}, D.IsUnimodalOn (update π c j) univ h' →
      (∀ d, d ≠ c → D.heightPattern h' d = D.heightPattern h d) →
      ∀ col', D.IsOrientation (update π c j) col' →
        F (update π c j) o = D.stackValue a δ (update π c j) col' o :=
          fun {j} hj {h'} hh' hp col' hcol' => by
    have e := ih _ (SkeinState.card_filter_update_lt hc hj) h' hh' col' hcol'
    rw [stackValue_congr (hpo hj hp)] at e
    rw [← e]
    exact ((hF _ fun x hx => absurd (mem_univ x) hx).1 fun d hd => (hpo hj hp d hd).symm)
  obtain ⟨hi, hhi, hpi⟩ :=
    hh.smooth hc hself hst hlt hadj (D.orientedPairing col c)
  have hcoli := hcol.update_orientedPairing hc hself (j := 2)
    (col' := col) (by rwa [← hc, update_eq_self])
  have hw : ∀ j col', j ≠ 2 → D.IsOrientation (update π c j) col' →
      D.IsOrientation (update π c (D.orientedPairing col c)) col' →
      D.stateWrithe (update π c j) col' o =
        D.stateWrithe (update π c (D.orientedPairing col c)) col o := fun j col' hj _ hcol' => by
    rw [stateWrithe_congr fun d hd => (hpo (D.orientedPairing_ne_two col c) hpi d hd).symm,
      hhi.stateWrithe_eq hD hcoli hcol']
    rw [← stateWrithe_congr fun d hd => (hpo (D.orientedPairing_ne_two col c) hpi d hd).symm]
    simp only [stateWrithe]
    congr 1
    ext d
    by_cases hd : d = c <;> simp [hd, hj, D.orientedPairing_ne_two]
  obtain ⟨col₀, hcol₀⟩ := D.exists_isOrientation (update π c 0)
  obtain ⟨col₁, hcol₁⟩ := D.exists_isOrientation (update π c 1)
  have hsk := (hF π fun x hx => absurd (mem_univ x) hx).2 c (mem_univ c) hc o (update_self ..)
  rw [hFj (by decide) hh₀ hp₀ col₀ hcol₀, hFj (by decide) hh₁ hp₁ col₁ hcol₁,
    ← stackValue_skein hε hrel hc hcol hself (update_self ..) hw hcol₀ hcol₁] at hsk
  have key : F π o = D.stackValue a δ π col o ↔
      F π (switchAt o c) = D.stackValue a δ π col (switchAt o c) := by
    refine ⟨fun e => ?_, fun e => by rw [e] at hsk; linear_combination hsk⟩
    rw [e] at hsk
    linear_combination ε * hsk -
      (F π (switchAt o c) - D.stackValue a δ π col (switchAt o c)) * hε
  have hdep := (hF π fun x hx => absurd (mem_univ x) hx).1
  have iff1 : ∀ {h'}, D.IsUnimodalOn π univ h' → ∀ {o'},
      (∀ d, π d = 2 → D.heightPattern h' d = o' d) →
      (D.HasStackValue a δ F π h' ↔ F π o' = D.stackValue a δ π col o') := fun {h'} hu {o'} e => by
    have e1 : F π (D.heightPattern h') = F π o' := hdep fun d hd => e d hd
    have e2 : D.stackValue a δ π col (D.heightPattern h') = D.stackValue a δ π col o' :=
      stackValue_congr e
    rw [← e1, ← e2]
    exact ⟨fun H => H col hcol, HasStackValue.of_exists hD hu hcol⟩
  have hsw : switchAt o c c = true := by simp [ho]
  cases hb : D.heightPattern h c
  · rw [iff1 hh (o' := o), iff1 hh' (o' := switchAt o c)]
    · exact key
    all_goals intro d hd; rcases eq_or_ne d c with rfl | hne
    · rw [hon, hb, hsw]; rfl
    · rw [hoff d hd hne, SkeinState.switchAt_apply_of_ne hne, ho, update_of_ne hne]
    · rw [hb, ho, update_self]
    · rw [ho, update_of_ne hne]
  · rw [iff1 hh (o' := switchAt o c), iff1 hh' (o' := o)]
    · exact key.symm
    all_goals intro d hd; rcases eq_or_ne d c with rfl | hne
    · rw [hon, hb, ho, update_self]; rfl
    · rw [hoff d hd hne, ho, update_of_ne hne]
    · rw [hb, hsw]
    · rw [SkeinState.switchAt_apply_of_ne hne, ho, update_of_ne hne]

end UnorientedDiagram

end Canon
