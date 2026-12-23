import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussOrder

/-!
# Where an arrow of a first move sits

When a Gauss diagram follows the parameters of points on circles, a larger diagram that reduces to
it by a first move follows them too, with two new neighbouring points put into a suitable window
free of the old ones.

## Main result

* `Canon.GaussDiagram.IsFirstMove.exists_window`.
-/

noncomputable section

open Set Filter Function

namespace Canon

namespace GaussDiagram

variable {G H : GaussDiagram} {n : ℕ} {v : Fin G.numArrows × Bool → Fin n × ℝ}

/-- Two new neighbouring places in a window free of the old ones, where the successor asks for
them, keep the order of the parameters. -/
theorem insert_places (hsep : ∀ x y, SameParam (v x) (v y) → x = y)
    (hcomp : ∀ x, (v (G.next x)).1 = (v x).1)
    (hle : ∀ x z, (v z).1 = (v x).1 →
      circleGap (v x).2 (v (G.next x)).2 ≤ circleGap (v x).2 (v z).2)
    {a : Fin H.numArrows} {b : Bool} {e : Fin G.numArrows ↪ Fin H.numArrows}
    (he : ∀ c, c ∈ range e ↔ c ≠ a) (hab : H.next (a, b) = (a, !b))
    (hstep : ∀ x, (H.next (Prod.map e id x)).1 ≠ a →
      H.next (Prod.map e id x) = Prod.map e id (G.next x))
    {i : Fin n} {l r : ℝ} (hlr : r < l + 1)
    (hout : ∀ x, (v x).1 = i → ∀ k : ℤ, (v x).2 + k ∉ Icc l r)
    (hcase : ((∀ x, (v x).1 ≠ i) ∧ H.next (a, !b) = (a, b)) ∨
      ∃ p, H.next (Prod.map e id p) = (a, b) ∧ H.next (a, !b) = Prod.map e id (G.next p) ∧
        (v p).1 = i ∧ (v p).2 < l ∧ r < (v p).2 + circleGap (v p).2 (v (G.next p)).2)
    {w : Fin H.numArrows × Bool → Fin n × ℝ} (hw : ∀ x, w (Prod.map e id x) = v x) {t₁ t₂ : ℝ}
    (h₁ : w (a, b) = (i, t₁)) (h₂ : w (a, !b) = (i, t₂)) (hl : l < t₁) (h₁₂ : t₁ < t₂)
    (hr : t₂ < r) :
    (∀ x y, SameParam (w x) (w y) → x = y) ∧ (∀ x, (w (H.next x)).1 = (w x).1) ∧
      ∀ x z, (w z).1 = (w x).1 →
        circleGap (w x).2 (w (H.next x)).2 ≤ circleGap (w x).2 (w z).2 := by
  have hkind : ∀ z : Fin H.numArrows × Bool,
      z = (a, b) ∨ z = (a, !b) ∨ ∃ x, z = Prod.map e id x := by
    rintro ⟨c, d⟩
    by_cases hc : c = a
    · subst hc
      rcases Bool.eq_or_eq_not d b with rfl | rfl
      exacts [.inl rfl, .inr (.inl rfl)]
    · obtain ⟨x, rfl⟩ := (he c).2 hc
      exact .inr (.inr ⟨(x, d), rfl⟩)
  have hne : ∀ x d, Prod.map e id x ≠ ((a, d) : Fin H.numArrows × Bool) := fun x d h =>
    (he a).1 ⟨x.1, congrArg Prod.fst h⟩ rfl
  have hold : ∀ x, (v x).1 = i → ∀ t ∈ Icc l r, ¬SameParam (v x) (i, t) := fun x hx t ht h => by
    obtain ⟨-, k, hk⟩ := h
    exact hout x hx k (hk ▸ ht)
  have ht₁ : t₁ ∈ Icc l r := ⟨hl.le, by linarith⟩
  have ht₂ : t₂ ∈ Icc l r := ⟨by linarith, hr.le⟩
  have h21 : circleGap t₂ t₁ = 1 - (t₂ - t₁) :=
    circleGap_eq (by linarith) (by linarith) ⟨1, by push_cast; ring⟩
  have h12 : circleGap t₁ t₂ = t₂ - t₁ :=
    circleGap_eq (by linarith) (by linarith) ⟨0, by simp⟩
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun x z hz => ?_⟩
  · have hno : ¬SameParam (i, t₁) (i, t₂) := by
      rintro ⟨-, k, hk⟩
      have h0 : (0 : ℝ) < k := by linarith [show t₂ = t₁ + k from hk]
      have h1 : (k : ℝ) < 1 := by linarith [show t₂ = t₁ + k from hk]
      norm_cast at h0 h1
      omega
    rcases hkind x with rfl | rfl | ⟨x, rfl⟩ <;> rcases hkind y with rfl | rfl | ⟨y, rfl⟩
    · rfl
    · rw [h₁, h₂] at hxy; exact absurd hxy hno
    · rw [h₁, hw] at hxy; exact absurd hxy.symm (hold y hxy.1.symm t₁ ht₁)
    · rw [h₁, h₂] at hxy; exact absurd hxy.symm hno
    · rfl
    · rw [h₂, hw] at hxy; exact absurd hxy.symm (hold y hxy.1.symm t₂ ht₂)
    · rw [h₁, hw] at hxy; exact absurd hxy (hold x hxy.1 t₁ ht₁)
    · rw [h₂, hw] at hxy; exact absurd hxy (hold x hxy.1 t₂ ht₂)
    · rw [hw, hw] at hxy; exact congrArg _ (hsep _ _ hxy)
  -- the successor of an old place is an old one, save at the start of the window
  all_goals
    have hnext : ∀ x, H.next (Prod.map e id x) = Prod.map e id (G.next x) ∨
        H.next (Prod.map e id x) = (a, b) := fun x => by
      by_cases h : (H.next (Prod.map e id x)).1 = a
      · rcases hkind (H.next (Prod.map e id x)) with h' | h' | ⟨y, h'⟩
        · exact .inr h'
        · exact absurd (H.next.injective (h'.trans hab.symm)) (hne x b)
        · rw [h'] at h; exact absurd h ((he _).1 ⟨y.1, rfl⟩)
      · exact .inl (hstep x h)
  · rcases hkind x with rfl | rfl | ⟨x, rfl⟩
    · rw [hab, h₁, h₂]
    · rcases hcase with ⟨-, h⟩ | ⟨p, -, hq, hp, -⟩
      · rw [h, h₁, h₂]
      · rw [hq, hw, h₂, hcomp, hp]
    · rcases hnext x with h | h
      · rw [h, hw, hw, hcomp]
      · rcases hcase with ⟨-, h'⟩ | ⟨p, hp', -, hp, -⟩
        · exact absurd (H.next.injective (h.trans h'.symm)) (hne x _)
        · obtain rfl : x = p := (e.injective.prodMap injective_id)
            (H.next.injective (h.trans hp'.symm))
          rw [h, h₁, hw, hp]
  · rcases hkind x with rfl | rfl | ⟨x, rfl⟩
    · rw [hab, h₁, h₂]
      rcases hkind z with rfl | rfl | ⟨z, rfl⟩
      · rw [h₁, circleGap_self]; exact circleGap_le_one _ _
      · rw [h₂]
      · rw [hw] at hz ⊢
        exact (circleGap_lt_of_window hl.le h₁₂ hr.le hlr (hout z (by rw [hz, h₁]))).le
    · rcases hcase with ⟨hi, h⟩ | ⟨p, -, hq, hp, hpl, hpr⟩
      · rw [h, h₁, h₂]
        rcases hkind z with rfl | rfl | ⟨z, rfl⟩
        · rw [h₁]
        · rw [h₂, circleGap_self]; exact circleGap_le_one _ _
        · rw [hw, h₂] at hz; exact absurd hz (hi z)
      · rw [hq, hw, h₂]
        set d := circleGap (v p).2 (v (G.next p)).2
        have hd := circleGap_le_one (v p).2 (v (G.next p)).2
        obtain ⟨k, hk⟩ := exists_add_circleGap (v p).2 (v (G.next p)).2
        rw [circleGap_eq (d := d - (t₂ - (v p).2)) (by linarith) (by linarith) ⟨k, by linarith⟩]
        rcases hkind z with rfl | rfl | ⟨z, rfl⟩
        · rw [h₁, h21]; linarith
        · rw [h₂, circleGap_self]; linarith
        · rw [hw, h₂] at hz
          rw [hw]
          have hdz := hle p z (hz.trans hp.symm)
          obtain ⟨m, hm⟩ := exists_add_circleGap (v p).2 (v z).2
          rw [circleGap_eq (a := t₂) (b := (v z).2)
            (d := circleGap (v p).2 (v z).2 - (t₂ - (v p).2)) (by linarith)
            (by linarith [circleGap_le_one (v p).2 (v z).2]) ⟨m, by linarith⟩]
          linarith
    · rw [hw] at hz
      rcases hcase with ⟨hi, h'⟩ | ⟨p, hp', hq, hp, hpl, hpr⟩
      · rcases hnext x with h | h
        swap
        · exact absurd (H.next.injective (h.trans h'.symm)) (hne x _)
        rw [h, hw, hw]
        rcases hkind z with rfl | rfl | ⟨z, rfl⟩
        · rw [h₁] at hz; exact absurd hz.symm (hi x)
        · rw [h₂] at hz; exact absurd hz.symm (hi x)
        · rw [hw] at hz ⊢; exact hle x z hz
      · set d := circleGap (v p).2 (v (G.next p)).2
        have hd := circleGap_le_one (v p).2 (v (G.next p)).2
        by_cases hxp : x = p
        · subst hxp
          rw [hp', h₁, hw, circleGap_eq (d := t₁ - (v x).2) (by linarith) (by linarith)
            ⟨0, by simp⟩]
          rcases hkind z with rfl | rfl | ⟨z, rfl⟩
          · rw [h₁, circleGap_eq (d := t₁ - (v x).2) (by linarith) (by linarith) ⟨0, by simp⟩]
          · rw [h₂, circleGap_eq (d := t₂ - (v x).2) (by linarith) (by linarith) ⟨0, by simp⟩]
            linarith
          · rw [hw] at hz ⊢
            linarith [hle x z hz]
        rcases hnext x with h | h
        swap
        · exact absurd ((e.injective.prodMap injective_id)
            (H.next.injective (h.trans hp'.symm))) hxp
        rw [h, hw, hw]
        have hkey : (v x).1 = i → ∀ t ∈ Ioo l r,
            circleGap (v x).2 (v (G.next x)).2 ≤ circleGap (v x).2 t := fun hxi t ht => by
          have hD := hle x p (hp.trans hxi.symm)
          have hno : ¬∃ k : ℤ, (v x).2 = (v p).2 + k := fun ⟨k, hk⟩ =>
            hxp (hsep p x ⟨hp.trans hxi.symm, k, hk⟩).symm
          obtain ⟨k, hk⟩ := exists_add_circleGap (v x).2 (v p).2
          have hback := hle p x (hxi.trans hp.symm)
          rw [circleGap_swap hno] at hback
          rw [circleGap_eq (a := (v x).2) (b := t)
            (d := circleGap (v x).2 (v p).2 + (t - (v p).2))
            (by linarith [circleGap_pos (v x).2 (v p).2, ht.1]) (by linarith [ht.2])
            ⟨k, by linarith⟩]
          linarith [ht.1]
        rcases hkind z with rfl | rfl | ⟨z, rfl⟩
        · rw [h₁] at hz ⊢; exact hkey hz.symm t₁ ⟨hl, by linarith⟩
        · rw [h₂] at hz ⊢; exact hkey hz.symm t₂ ⟨by linarith, hr⟩
        · rw [hw] at hz ⊢; exact hle x z hz

/-- The arrow that a first move erases has its ends side by side in some window free of the
places of the smaller diagram. -/
theorem IsFirstMove.exists_window (h : H.IsFirstMove G) (hv : G.FollowsParameters v) :
    ∃ (a : Fin H.numArrows) (b : Bool) (e : Fin G.numArrows ↪ Fin H.numArrows) (i : Fin n)
      (l r : ℝ), (∀ c, c ∈ range e ↔ c ≠ a) ∧ (∀ c, G.isPositive c = H.isPositive (e c)) ∧
      l < r ∧ r < l + 1 ∧ (∀ x, (v x).1 = i → ∀ k : ℤ, (v x).2 + k ∉ Icc l r) ∧
      ∀ (w : Fin H.numArrows × Bool → Fin n × ℝ) (t₁ t₂ : ℝ),
        (∀ x, w (Prod.map e id x) = v x) → w (a, b) = (i, t₁) → w (a, !b) = (i, t₂) →
        l < t₁ → t₁ < t₂ → t₂ < r → H.FollowsParameters w := by
  obtain ⟨a, b, hab, hnum, e, he, hsign, hfirst⟩ := h
  simp only [Finset.mem_singleton] at he hfirst
  have hne : ∀ x d, Prod.map e id x ≠ ((a, d) : Fin H.numArrows × Bool) := fun x d h =>
    (he a).1 ⟨x.1, congrArg Prod.fst h⟩ rfl
  have hstep : ∀ x, (H.next (Prod.map e id x)).1 ≠ a →
      H.next (Prod.map e id x) = Prod.map e id (G.next x) := fun x hx => by
    obtain ⟨k, hk, hkx, hlow⟩ := hfirst x
    obtain rfl | hk1 := eq_or_lt_of_le (show 1 ≤ k from hk)
    · simpa using hkx
    · exact absurd (by simpa using hlow 1 one_pos hk1) hx
  -- the number of circles without ends is forced
  have hH : ∀ {m : ℕ} {u : Fin H.numArrows × Bool → Fin m × ℝ},
      (∀ x y, SameParam (u x) (u y) → x = y) → (∀ x, (u (H.next x)).1 = (u x).1) →
      (∀ x z, (u z).1 = (u x).1 →
        circleGap (u x).2 (u (H.next x)).2 ≤ circleGap (u x).2 (u z).2) →
      numClassesUnder H.next id + Nat.card {j : Fin m // ∀ x, (u x).1 ≠ j} = m :=
    fun {m u} h₁ h₂ h₃ => FollowsParameters.numCircles_eq (G := { H with
      numEmptyCircles := Nat.card {j : Fin m // ∀ x, (u x).1 ≠ j} }) ⟨h₁, h₂, h₃, rfl⟩
  have hn : numClassesUnder H.next id + H.numEmptyCircles = n :=
    hnum.symm.trans hv.numCircles_eq
  have hfin : ∀ {i : Fin n} {l r : ℝ}, r < l + 1 →
      (∀ x, (v x).1 = i → ∀ k : ℤ, (v x).2 + k ∉ Icc l r) →
      ((∀ x, (v x).1 ≠ i) ∧ H.next (a, !b) = (a, b)) ∨
        (∃ p, H.next (Prod.map e id p) = (a, b) ∧ H.next (a, !b) = Prod.map e id (G.next p) ∧
          (v p).1 = i ∧ (v p).2 < l ∧ r < (v p).2 + circleGap (v p).2 (v (G.next p)).2) →
      ∀ (w : Fin H.numArrows × Bool → Fin n × ℝ) (t₁ t₂ : ℝ),
        (∀ x, w (Prod.map e id x) = v x) → w (a, b) = (i, t₁) → w (a, !b) = (i, t₂) →
        l < t₁ → t₁ < t₂ → t₂ < r → H.FollowsParameters w := by
    intro i l r hlr hout hcase w t₁ t₂ hw h₁ h₂ hl h₁₂ hr
    obtain ⟨hsep, hcomp, hle⟩ := insert_places hv.eq_of_sameParam hv.next_component hv.next_le
      he hab hstep hlr hout hcase hw h₁ h₂ hl h₁₂ hr
    refine ⟨hsep, hcomp, hle, ?_⟩
    have := hH hsep hcomp hle
    omega
  by_cases hp : H.next (a, !b) = (a, b)
  · -- the arrow has a circle of its own
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ x, (v x).1 ≠ i := by
      by_contra! hall
      let u : Fin H.numArrows × Bool → Fin (n + 1) × ℝ := fun y =>
        if hy : y.1 = a then (Fin.last n, if y.2 = b then 1 / 8 else 1 / 4)
        else ((v (((he y.1).2 hy).choose, y.2)).1.castSucc, (v (((he y.1).2 hy).choose, y.2)).2)
      let v' : Fin G.numArrows × Bool → Fin (n + 1) × ℝ := fun x => ((v x).1.castSucc, (v x).2)
      have hu : ∀ x, u (Prod.map e id x) = v' x := fun ⟨c, d⟩ => by
        have hc : e c ≠ a := (he _).1 ⟨c, rfl⟩
        simp [u, v', hc]
      obtain ⟨h₁, h₂, h₃⟩ := insert_places (v := v') (w := u) (i := Fin.last n) (l := 0)
        (r := 1 / 2) (fun x y hxy => hv.eq_of_sameParam x y
          ⟨Fin.castSucc_injective _ hxy.1, hxy.2⟩)
        (fun x => by simp [v', hv.next_component])
        (fun x z hz => hv.next_le x z (Fin.castSucc_injective _ hz)) he hab hstep (by norm_num)
        (fun x hx => absurd hx (Fin.castSucc_ne_last _))
        (.inl ⟨fun x => Fin.castSucc_ne_last _, hp⟩) hu (t₁ := 1 / 8) (t₂ := 1 / 4)
        (by simp [u]) (by simp [u]) (by norm_num) (by norm_num) (by norm_num)
      have h0 : IsEmpty {j : Fin (n + 1) // ∀ x, (u x).1 ≠ j} := ⟨fun ⟨j, hj⟩ => by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · obtain ⟨x, hx⟩ := hall j
          exact hj (Prod.map e id x) (by rw [hu]; simp [v', hx])
        · exact hj (a, b) (by simp [u])⟩
      have := hH h₁ h₂ h₃
      rw [Nat.card_eq_zero.2 (.inl h0)] at this
      omega
    exact ⟨a, b, e, i, 0, 1 / 2, he, hsign, by norm_num, by norm_num,
      fun x hx => absurd hx (hi x), hfin (by norm_num) (fun x hx => absurd hx (hi x))
        (.inl ⟨hi, hp⟩)⟩
  · -- the arrow follows another end
    set y := H.next.symm (a, b)
    have hy : H.next y = (a, b) := H.next.apply_symm_apply _
    have hy1 : y.1 ≠ a := fun h => by
      rcases Bool.eq_or_eq_not y.2 b with hb | hb
      · rw [show y = (a, b) from Prod.ext h hb, hab] at hy
        simpa using congrArg Prod.snd hy
      · exact hp (by rw [show ((a, !b) : Fin H.numArrows × Bool) = y from
          (Prod.ext h hb).symm, hy])
    obtain ⟨c, hc⟩ := (he _).2 hy1
    set p : Fin G.numArrows × Bool := (c, y.2)
    have hep : Prod.map e id p = y := Prod.ext hc rfl
    obtain ⟨k, hk, hkx, hlow⟩ := hfirst p
    have h2 : H.next^[2] (Prod.map e id p) = (a, !b) := by simp [hep, hy, hab]
    have h3 : H.next^[3] (Prod.map e id p) = H.next (a, !b) := by
      rw [iterate_succ_apply' H.next 2, h2]
    have h3a : (H.next (a, !b)).1 ≠ a := fun h => by
      rcases Bool.eq_or_eq_not (H.next (a, !b)).2 b with hb | hb
      · exact hp (Prod.ext h hb)
      · have := H.next.injective
          ((show H.next (a, !b) = (a, !b) from Prod.ext h hb).trans hab.symm)
        simpa using congrArg Prod.snd this
    have hq : H.next (a, !b) = Prod.map e id (G.next p) := by
      obtain rfl : k = 3 := by
        by_contra hk3
        rcases Nat.lt_or_ge k 3 with hk' | hk'
        · interval_cases k
          · rw [hep, iterate_one, hy] at hkx; exact hne _ _ hkx.symm
          · rw [h2] at hkx; exact hne _ _ hkx.symm
        · exact h3a (by simpa [h3] using hlow 3 (by norm_num) (by omega))
      rw [← h3, hkx]
    set d := circleGap (v p).2 (v (G.next p)).2
    have hd0 : 0 < d := circleGap_pos _ _
    have hd1 : d ≤ 1 := circleGap_le_one _ _
    have hout : ∀ x, (v x).1 = (v p).1 → ∀ m : ℤ,
        (v x).2 + m ∉ Icc ((v p).2 + d / 4) ((v p).2 + d / 2) := fun x hx m hm => by
      have h1 := hv.next_le p x hx
      rw [circleGap_eq (a := (v p).2) (b := (v x).2) (d := (v x).2 + m - (v p).2)
        (by linarith [hm.1]) (by linarith [hm.2]) ⟨m, by ring⟩] at h1
      linarith [hm.2]
    exact ⟨a, b, e, (v p).1, _, _, he, hsign, by linarith, by linarith, hout,
      hfin (by linarith) hout (.inr ⟨p, hep.symm ▸ hy, hq, rfl, by linarith, by linarith⟩)⟩

end GaussDiagram

end Canon
