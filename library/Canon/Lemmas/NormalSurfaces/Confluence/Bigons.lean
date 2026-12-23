/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Flip
import Canon.Lemmas.NormalSurfaces.Pattern.BandExists
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs
import Canon.Lemmas.NormalSurfaces.Confluence.EndPair

/-!
# Bigons

A state with an arc that returns to its edge has a bigon of one of the two sides: an innermost
return.

* `NormalSurfaces.State.exists_bigonFill_of_not_hasNoReturn`: returns give bigons.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

-- six placements of the side, with up to twenty-seven placements of the three places in each
set_option maxHeartbeats 1000000 in
/-- A place inside an interval of one side of a triangle has its number between those of the
ends, or outside where the numbers start again. -/
theorem rimNumber_between {M : ℕ} {u v w : Fin 3 → ℕ} {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (huw : u j ≠ w j) (hu : u k = 0) (hw : w k = 0) (hu' : u 0 + u 1 + u 2 = M)
    (hw' : w 0 + w 1 + w 2 = M) (hv' : v 0 + v 1 + v 2 = M) (hv : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0)
    (huv : Point.rimNumber M v ≠ Point.rimNumber M u)
    (hwv : Point.rimNumber M v ≠ Point.rimNumber M w) :
    v k = 0 ∧ (u j < v j ∧ v j < w j ∨ w j < v j ∧ v j < u j) ↔
      ((Point.rimNumber M v < Point.rimNumber M u ↔ Point.rimNumber M v < Point.rimNumber M w) ↔
        k = 1 ∧ (Point.rimNumber M u = 0 ∨ Point.rimNumber M w = 0)) := by
  have key : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      i = 0 ∧ j = 1 ∧ k = 2 ∨ i = 1 ∧ j = 0 ∧ k = 2 ∨ i = 1 ∧ j = 2 ∧ k = 0 ∨
        i = 2 ∧ j = 1 ∧ k = 0 ∨ i = 0 ∧ j = 2 ∧ k = 1 ∨ i = 2 ∧ j = 0 ∧ k = 1 := by decide
  unfold Point.rimNumber at *
  rcases key i j k hij hki hkj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
    simp only [hu, hw, if_true, Fin.isValue, Fin.reduceEq, false_and, iff_false, true_and]
      at hu' hw' huv hwv ⊢ <;>
    split_ifs at huv hwv ⊢ <;> omega

/-- **The sides of a chord from an interval of an edge**: two points off the ends are on one side
exactly when both lie inside or both outside. -/
theorem Point.sameSide_edge_iff {a p q : Fin 4} {x y z w : Point N} (hpq : p ≠ q) (hap : a ≠ p)
    (haq : a ≠ q) (hx : x.OnEdge p q) (hy : y.OnEdge p q) (hxy : x.1 q < y.1 q)
    (hz : z.OnFace a) (hw : w.OnFace a) (hzx : z ≠ x) (hzy : z ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) :
    SameSide (z.key a) (w.key a) (x.key a) (y.key a) ↔
      (Point.StrictBetween x z y ↔ Point.StrictBetween x w y) := by
  have hbt : ∀ {v : Point N},
      Point.StrictBetween x v y ↔ v.OnEdge p q ∧ x.1 q < v.1 q ∧ v.1 q < y.1 q := fun {v} =>
    Point.strictBetween_iff_of_lt hpq (fun c hp hq => ⟨hx c hp hq, hy c hp hq⟩) hxy
  have hxa := hx.onFace hap haq
  have hya := hy.onFace hap haq
  have key : ∀ a p q : Fin 4, p ≠ q → a ≠ p → a ≠ q → ∃ i j k : Fin 3,
      a.succAbove i = p ∧ a.succAbove j = q ∧ i ≠ j ∧ k ≠ i ∧ k ≠ j := by
    decide
  obtain ⟨i, j, k, rfl, rfl, hij, hki, hkj⟩ := key a p q hpq hap haq
  have hk : a.succAbove k ≠ a.succAbove i ∧ a.succAbove k ≠ a.succAbove j :=
    ⟨fun e => hki (Fin.succAbove_right_injective e), fun e => hkj (Fin.succAbove_right_injective e)⟩
  have hall : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l = k := by decide
  have hon : ∀ {v : Point N}, v.OnFace a →
      (v.OnEdge (a.succAbove i) (a.succAbove j) ↔ v.1 (a.succAbove k) = 0) := fun hv =>
    ⟨fun h => h _ hk.1 hk.2, fun h c hp hq => by
      rcases eq_or_ne c a with rfl | hc
      · exact hv
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
      rwa [hall i j k l hij hki hkj (fun e => hp (e ▸ rfl)) fun e => hq (e ▸ rfl)]⟩
  have hx' := hx _ hk.1 hk.2
  have hy' := hy _ hk.1 hk.2
  obtain ⟨x₁, x₂⟩ := hxa.weights
  obtain ⟨y₁, y₂⟩ := hya.weights
  -- an inner point is one whose number lies between, or outside where the rim starts
  have side : ∀ {v : Point N}, v.OnFace a → v ≠ x → v ≠ y →
      (Point.StrictBetween x v y ↔ ((v.key a < x.key a ↔ v.key a < y.key a) ↔
        (k = 1 ∧ (x.key a = 0 ∨ y.key a = 0)))) := by
    intro v hv hvx hvy
    have k₁ : v.key a ≠ x.key a := fun e => hvx (Point.key_injective hv hxa e)
    have k₂ : v.key a ≠ y.key a := fun e => hvy (Point.key_injective hv hya e)
    refine Iff.trans ?_ (rimNumber_between (M := N + 1) (u := fun l => x.1 (a.succAbove l))
      (v := fun l => v.1 (a.succAbove l)) (w := fun l => y.1 (a.succAbove l)) hij hki hkj hxy.ne hx'
          hy'
      x₁ y₁ hv.weights.1 hv.weights.2 k₁ k₂)
    rw [hbt, hon hv]
    exact and_congr_right fun _ => ⟨Or.inl, fun h => h.elim id fun h => by omega⟩
  rw [side hz hzx hzy, side hw hwx hwy]
  unfold SameSide
  generalize (k = 1 ∧ (x.key a = 0 ∨ y.key a = 0)) = C
  by_cases h₁ : z.key a < x.key a <;> by_cases h₂ : z.key a < y.key a <;>
    by_cases h₃ : w.key a < x.key a <;> by_cases h₄ : w.key a < y.key a <;> simp [h₁, h₂, h₃, h₄]

namespace State

variable {Q R : State g N}

/-- Bigon fills are the same on both sides. -/
theorem BigonFill.dual (h : BigonFill Q R) : BigonFill Q.dual R.dual := by
  rcases h with ⟨f, p, r, hb, e⟩ | h
  · exact Or.inr ⟨f, p, r, Q.dual_dual.symm ▸ hb, by rw [dual_dual, dual_dual, e]⟩
  · exact Or.inl h

/-- A bigon has a fill. -/
theorem IsBigon.bigonFill {f : τ × Fin 4} {p r : Point N} (h : Q.IsBigon f p r) :
    BigonFill Q (Q.fillGap f.1 p r) :=
  Or.inl ⟨f, p, r, h, rfl⟩

/-- A coloured point between two points of another region lies in a run of the colour whose ends
are strictly between them. -/
private theorem exists_run {f : τ × Fin 4} {p q : Fin 4} (hpq : p ≠ q) (hfp : f.2 ≠ p)
    (hfq : f.2 ≠ q) {x y c : Point N} (hx : x.OnEdge p q) (hy : y.OnEdge p q)
    (hxy : Q.rel f x y) (hc0 : c.OnEdge p q) (hcY : c ∈ Q.pts f.1) (hxc : x.1 q < c.1 q)
    (hcy : c.1 q < y.1 q) (hcx : ¬ Q.rel f c x) (hcy' : ¬ Q.rel f c y) :
    ∃ u v : Point N, u.OnEdge p q ∧ v.OnEdge p q ∧ u ∉ Q.pts f.1 ∧ v ∉ Q.pts f.1 ∧
      x.1 q < u.1 q ∧ u.1 q < c.1 q ∧ c.1 q < v.1 q ∧ v.1 q < y.1 q ∧
      ∀ w : Point N, w.OnEdge p q → u.1 q < w.1 q → w.1 q < v.1 q → w ∈ Q.pts f.1 := by
  obtain ⟨-, -, hxY, hyY⟩ := Q.rel_mem' hxy
  classical
  let P : ℕ → Prop := fun j => ∃ w : Point N, w.OnEdge p q ∧ w.1 q = j ∧ w ∉ Q.pts f.1
  have hmem : ∀ {w : Point N}, w.OnEdge p q → ¬ P (w.1 q) → w ∈ Q.pts f.1 := fun hw h =>
    by_contra fun e => h ⟨_, hw, rfl, e⟩
  have hup : ∃ j, c.1 q < j ∧ j < y.1 q ∧ P j := by
    by_contra h
    push Not at h
    refine hcy' (rel_of_edge hpq hfp hfq hc0 hy hcy.le fun w hw h₁ h₂ => ?_)
    rcases h₁.lt_or_eq with h₁ | h₁
    · rcases h₂.lt_or_eq with h₂ | h₂
      · exact hmem hw (h _ h₁ h₂)
      · exact Point.eq_of_edge hpq hw hy h₂ ▸ hyY
    · exact Point.eq_of_edge hpq hc0 hw h₁ ▸ hcY
  have hdown : ∃ j, j < c.1 q - x.1 q ∧ P (c.1 q - j) := by
    by_contra h
    push Not at h
    refine hcx (Q.rel_symm _ _ _ (rel_of_edge hpq hfp hfq hx hc0 hxc.le fun w hw h₁ h₂ => ?_))
    rcases h₁.lt_or_eq with h₁ | h₁
    · refine hmem hw fun e => h (c.1 q - w.1 q) (by omega) ?_
      rwa [Nat.sub_sub_self h₂]
    · exact Point.eq_of_edge hpq hx hw h₁ ▸ hxY
  obtain ⟨hcv, hvy, v, hv0, hvq, hvX⟩ := Nat.find_spec hup
  obtain ⟨hux, u, hu0, huq, huX⟩ := Nat.find_spec hdown
  have huc : u.1 q < c.1 q := by
    rcases Nat.eq_zero_or_pos (Nat.find hdown) with e | e
    · rw [e, Nat.sub_zero] at huq
      exact absurd (Point.eq_of_edge hpq hu0 hc0 huq ▸ hcY) huX
    · omega
  have hrun : ∀ w : Point N, w.OnEdge p q → u.1 q < w.1 q → w.1 q < v.1 q → w ∈ Q.pts f.1 := by
    intro w hw h₁ h₂
    refine hmem hw fun e => ?_
    rcases le_or_gt (w.1 q) (c.1 q) with h | h
    · exact Nat.find_min hdown (m := c.1 q - w.1 q) (by omega)
        ⟨by omega, by rwa [Nat.sub_sub_self h]⟩
    · exact Nat.find_min hup (m := w.1 q) (by omega) ⟨h, by omega, e⟩
  exact ⟨u, v, hu0, hv0, huX, hvX, by omega, huc, by omega, by omega, hrun⟩

/-- Two points of one region on an edge of a face with the other colour between them enclose a
bigon. -/
theorem exists_bigonFill_of_rel {f : τ × Fin 4} {p q : Fin 4} (hpq : p ≠ q) (hfp : f.2 ≠ p)
    (hfq : f.2 ≠ q) {x y z : Point N} (hx : x.OnEdge p q) (hy : y.OnEdge p q)
    (hxy : Q.rel f x y) (hlt : x.1 q < y.1 q) (hz : Point.StrictBetween x z y)
    (hzX : z ∉ Q.pts f.1) : ∃ R, BigonFill Q R := by
  induction hn : y.1 q - x.1 q using Nat.strong_induction_on generalizing Q x y z with
  | _ n ih =>
    subst hn
    obtain ⟨-, -, hxY, hyY⟩ := Q.rel_mem' hxy
    have hbt : ∀ {u v : Point N}, u.OnEdge p q → v.OnEdge p q → u.1 q < v.1 q → ∀ {w : Point N},
        Point.StrictBetween u w v ↔ w.OnEdge p q ∧ u.1 q < w.1 q ∧ w.1 q < v.1 q :=
      fun hu hv h => Point.strictBetween_iff_of_lt hpq (fun c hp hq => ⟨hu c hp hq, hv c hp hq⟩) h
    by_cases hall : ∀ w, Point.StrictBetween x w y → w ∉ Q.pts f.1
    · exact ⟨_, IsBigon.bigonFill ⟨⟨hxY, hyY, ⟨z, hz⟩, hall⟩, hxy⟩⟩
    push Not at hall
    obtain ⟨c, hc, hcY⟩ := hall
    obtain ⟨hc0, hxc, hcy⟩ := (hbt hx hy hlt).1 hc
    obtain ⟨hz0, hxz, hzy⟩ := (hbt hx hy hlt).1 hz
    by_cases hcx : Q.rel f c x
    · rcases lt_trichotomy (z.1 q) (c.1 q) with h | h | h
      · exact ih _ (by omega) hx hc0 (Q.rel_symm _ _ _ hcx) hxc
          ((hbt hx hc0 hxc).2 ⟨hz0, hxz, h⟩) hzX rfl
      · exact absurd (Point.eq_of_edge hpq hz0 hc0 h ▸ hcY) hzX
      · exact ih _ (by omega) hc0 hy (Q.rel_trans _ _ _ _ hcx hxy) hcy
          ((hbt hc0 hy hcy).2 ⟨hz0, h, hzy⟩) hzX rfl
    have hcy' : ¬ Q.rel f c y := fun e =>
      hcx (Q.rel_trans _ _ _ _ e (Q.rel_symm _ _ _ hxy))
    obtain ⟨u, v, hu0, hv0, huX, hvX, hxu, huc, hcv, hvy, hrun⟩ :=
      exists_run hpq hfp hfq hx hy hxy hc0 hcY hxc hcy hcx hcy'
    have hrel : ∀ w : Point N, Point.StrictBetween u w v → Q.rel f c w := fun w hw => by
      obtain ⟨hw0, h₁, h₂⟩ := (hbt hu0 hv0 (by omega)).1 hw
      rcases le_total (c.1 q) (w.1 q) with h | h
      · exact rel_of_edge hpq hfp hfq hc0 hw0 h fun e he h₃ h₄ =>
          hrun e he (by omega) (by omega)
      · exact Q.rel_symm _ _ _ (rel_of_edge hpq hfp hfq hw0 hc0 h fun e he h₃ h₄ =>
          hrun e he (by omega) (by omega))
    by_cases hsep : Q.dualRel f u v
    · obtain ⟨R, hR⟩ := ih (v.1 q - u.1 q) (by omega) (Q := Q.dual) hu0 hv0 hsep (by omega)
        ((hbt hu0 hv0 (by omega)).2 ⟨hc0, huc, by omega⟩) (fun e => e hcY) rfl
      exact ⟨R.dual, Q.dual_dual ▸ hR.dual⟩
    -- otherwise a chord leaves the run, and stays inside the interval
    simp only [dualRel, hu0.onFace hfp hfq, hv0.onFace hfp hfq, huX, hvX, not_false_eq_true,
      true_and, not_forall] at hsep
    obtain ⟨a, b, hab, hs⟩ := hsep
    have key : ∀ {a b : Point N}, Q.rel f a b → Point.StrictBetween u a v →
        ¬ Point.StrictBetween u b v → ∃ R, BigonFill Q R := by
      intro a b hab ha hb
      obtain ⟨-, hbF, -, hbY⟩ := Q.rel_mem' hab
      have hcb := Q.rel_trans _ _ _ _ (hrel a ha) hab
      by_cases hin : Point.StrictBetween x b y
      · obtain ⟨hb0, hxb, hby⟩ := (hbt hx hy hlt).1 hin
        rcases lt_or_ge (v.1 q) (b.1 q) with h | h
        · exact ih _ (by omega) hc0 hb0 hcb (by omega)
            ((hbt hc0 hb0 (by omega)).2 ⟨hv0, by omega, h⟩) hvX rfl
        · have hbv : b.1 q ≠ v.1 q := fun e => hvX (Point.eq_of_edge hpq hb0 hv0 e ▸ hbY)
          have hbu : b.1 q ≠ u.1 q := fun e => huX (Point.eq_of_edge hpq hb0 hu0 e ▸ hbY)
          have : b.1 q < u.1 q := by
            by_contra e
            exact hb ((hbt hu0 hv0 (by omega)).2 ⟨hb0, by omega, by omega⟩)
          exact ih _ (by omega) hb0 hc0 (Q.rel_symm _ _ _ hcb) (by omega)
            ((hbt hb0 hc0 (by omega)).2 ⟨hu0, this, huc⟩) huX rfl
      have hbx : b ≠ x := fun e => hcx (e ▸ hcb)
      have hby : b ≠ y := fun e => hcy' (e ▸ hcb)
      exact absurd (Q.noncrossing f c b x y hcb hxy fun e => hin
        (((Point.sameSide_edge_iff hpq hfp hfq hx hy hlt (hc0.onFace hfp hfq) hbF
          (fun e => hxc.ne (by rw [e])) (fun e => hcy.ne (by rw [e])) hbx hby).1 e).1 hc)) hcx
    obtain ⟨haF, hbF, haY, hbY⟩ := Q.rel_mem' hab
    rw [Point.sameSide_edge_iff hpq hfp hfq hu0 hv0 (by omega) haF hbF (fun e => huX (e ▸ haY))
      (fun e => hvX (e ▸ haY)) (fun e => huX (e ▸ hbY)) fun e => hvX (e ▸ hbY)] at hs
    by_cases ha : Point.StrictBetween u a v
    · exact key hab ha fun hb => hs (iff_of_true ha hb)
    · exact key (Q.rel_symm _ _ _ hab) (by_contra fun hb => hs (iff_of_false ha hb)) ha

/-- **A state with a returning arc has a bigon.** -/
theorem exists_bigonFill_of_not_hasNoReturn (h : ¬ Q.HasNoReturn) : ∃ R, BigonFill Q R := by
  simp only [HasNoReturn, not_forall, not_not] at h
  obtain ⟨φ, p, q, hφ, hψ⟩ := h
  obtain ⟨hne, ht, ha, hrel, hdual⟩ := φ.isOtherEnd_endFlip
  generalize φ.endFlip = ψ at hne ht ha hrel hdual hψ
  have hface := hφ.face_ne
  have hstep := hφ.step
  have hstep' := hψ.step
  have s₁ := hφ.2.1.add_eq hφ.1
  have s₂ := hφ.2.2.add_eq hφ.1
  have s₃ := hψ.2.1.add_eq hψ.1
  have s₄ := hψ.2.2.add_eq hψ.1
  have hψX : ψ.far ∉ Q.pts φ.tetrahedron := ht ▸ ψ.far_notMem
  have hψY : ψ.near ∈ Q.pts φ.tetrahedron := ht ▸ ψ.near_mem
  have d₁ : φ.near.1 q ≠ ψ.far.1 q := fun e =>
    hψX (Point.eq_of_edge hφ.1 hφ.2.1 hψ.2.2 e ▸ φ.near_mem)
  have d₂ : ψ.near.1 q ≠ φ.far.1 q := fun e =>
    φ.far_notMem (Point.eq_of_edge hφ.1 hψ.2.1 hφ.2.2 e ▸ hψY)
  have d₃ : ¬ (φ.near.1 q = ψ.near.1 q ∧ φ.far.1 q = ψ.far.1 q) := fun e =>
    hne (Crossing.ext ht ha (Point.eq_of_edge hψ.1 hψ.2.1 hφ.2.1 e.1.symm)
      (Point.eq_of_edge hψ.1 hψ.2.2 hφ.2.2 e.2.symm))
  let f : τ × Fin 4 := (φ.tetrahedron, φ.face)
  have btw : ∀ {u v w : Point N}, u.OnEdge p q → v.OnEdge p q → w.OnEdge p q →
      u.1 q < w.1 q → w.1 q < v.1 q → Point.StrictBetween u w v := fun hu hv hw h₁ h₂ =>
    ⟨p, q, hφ.1, fun c hp hq => ⟨hu c hp hq, hw c hp hq, hv c hp hq⟩, h₁, h₂⟩
  have near : ∀ {u v w : Point N}, u.OnEdge p q → v.OnEdge p q → w.OnEdge p q →
      Q.rel f u v → w ∉ Q.pts φ.tetrahedron →
      (u.1 q < w.1 q ∧ w.1 q < v.1 q ∨ v.1 q < w.1 q ∧ w.1 q < u.1 q) →
      ∃ R, BigonFill Q R := by
    rintro u v w hu hv hw huv hwX (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact exists_bigonFill_of_rel hφ.1 hface.1 hface.2 hu hv huv (by omega)
        (btw hu hv hw h₁ h₂) hwX
    · exact exists_bigonFill_of_rel hφ.1 hface.1 hface.2 hv hu (Q.rel_symm _ _ _ huv) (by omega)
        (btw hv hu hw h₁ h₂) hwX
  have far : ∀ {u v w : Point N}, u.OnEdge p q → v.OnEdge p q → w.OnEdge p q →
      Q.dualRel f u v → w ∈ Q.pts φ.tetrahedron →
      (u.1 q < w.1 q ∧ w.1 q < v.1 q ∨ v.1 q < w.1 q ∧ w.1 q < u.1 q) →
      ∃ R, BigonFill Q R := by
    intro u v w hu hv hw huv hwY h
    suffices ∃ R, BigonFill Q.dual R by
      obtain ⟨R, hR⟩ := this
      exact ⟨R.dual, Q.dual_dual ▸ hR.dual⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact exists_bigonFill_of_rel (Q := Q.dual) hφ.1 hface.1 hface.2 hu hv huv (by omega)
        (btw hu hv hw h₁ h₂) fun e => e hwY
    · exact exists_bigonFill_of_rel (Q := Q.dual) hφ.1 hface.1 hface.2 hv hu
        (Q.dual.rel_symm _ _ _ huv) (by omega) (btw hv hu hw h₁ h₂) fun e => e hwY
  by_cases hnf : φ.near.1 q < φ.far.1 q ∧ φ.far.1 q < ψ.near.1 q ∨
      ψ.near.1 q < φ.far.1 q ∧ φ.far.1 q < φ.near.1 q
  · exact near hφ.2.1 hψ.2.1 hφ.2.2 hrel φ.far_notMem hnf
  by_cases hnf' : φ.near.1 q < ψ.far.1 q ∧ ψ.far.1 q < ψ.near.1 q ∨
      ψ.near.1 q < ψ.far.1 q ∧ ψ.far.1 q < φ.near.1 q
  · exact near hφ.2.1 hψ.2.1 hψ.2.2 hrel hψX hnf'
  exact far hφ.2.2 hψ.2.2 hφ.2.1 hdual φ.near_mem (by omega)

end State

end NormalSurfaces
