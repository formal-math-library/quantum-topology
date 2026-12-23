import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.AlongOrbit
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Straightened

/-!
# An innermost loop with a single crossing

Let a strand system on `k + 2` points be one on `k + 1` points with a new innermost point that
changes places with its neighbour once, at a time when that neighbour rests. Their links are
isotopic: the heights along the loop are made increasing, and then the loop is removed.

## Main results

* `Canon.StrandSystem.InnermostLoop.isIsotopicMatching`: the two links are isotopic.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.StrandSystem

variable {k : ℕ} {P : StrandSystem (k + 1)} {Q : StrandSystem (k + 2)} {ε θ₀ θ₁ θ₂ : ℝ}

/-- The system `Q` is `P` with a new innermost point; between `θ₁` and `θ₂` it changes places
with the point that `P` leaves innermost at rest from `θ₀` to `1`, the sign of the crossing being
that of `ε`. -/
structure InnermostLoop (P : StrandSystem (k + 1)) (Q : StrandSystem (k + 2)) (ε θ₀ θ₁ θ₂ : ℝ) :
    Prop where
  ε_ne : ε ≠ 0
  pos : 0 < θ₀
  lt₀ : θ₀ < θ₁
  lt : θ₁ < θ₂
  lt_one : θ₂ < 1
  perm_castSucc : ∀ p, p ≠ loopStart P → Q.perm p.castSucc = (P.perm p).castSucc
  perm_loop : Q.perm (loopStart P).castSucc = Fin.last (k + 1)
  perm_last : Q.perm (Fin.last (k + 1)) = (Fin.last k).castSucc
  le : ∀ p, ∀ t ∈ Ico (0 : ℝ) 1, (P.point p t).1 ≤ (k : ℝ) + 1
  lt_of_ne : ∀ p, p ≠ loopStart P → ∀ t ∈ Ioo θ₀ 1, (P.point p t).1 < (k : ℝ) + 1
  rest : ∀ t ∈ Icc θ₀ 1, P.point (loopStart P) t = ((k : ℝ) + 1, 0)
  same : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, p ≠ loopStart P ∨ t ≤ θ₁ →
    Q.point p.castSucc t = P.point p t
  last_before : ∀ t ∈ Icc (0 : ℝ) θ₁, Q.point (Fin.last (k + 1)) t = ((k : ℝ) + 2, 0)
  loop_after : ∀ t ∈ Icc θ₂ 1, Q.point (loopStart P).castSucc t = ((k : ℝ) + 2, 0)
  last_after : ∀ t ∈ Icc θ₂ 1, Q.point (Fin.last (k + 1)) t = ((k : ℝ) + 1, 0)
  inside : ∀ t ∈ Ioo θ₁ θ₂, (k : ℝ) + 1 < (Q.point (loopStart P).castSucc t).1 ∧
    (k : ℝ) + 1 < (Q.point (Fin.last (k + 1)) t).1
  meet : ∀ t ∈ Ioo θ₁ θ₂,
    (Q.point (loopStart P).castSucc t).1 = (Q.point (Fin.last (k + 1)) t).1 →
      0 < ε * ((Q.point (Fin.last (k + 1)) t).2 - (Q.point (loopStart P).castSucc t).2)

/-- The height given to the straightened loop, at a time of the smaller system. -/
def straightHeight (ε θ₀ θ₁ θ₂ φ : ℝ) : ℝ :=
  ε * (smoothCutOff θ₀ ((θ₀ + θ₁) / 2) ((θ₂ + 1) / 2) 1 φ * φ)

/-- The displacement of the innermost point of the smaller system. -/
def straightBump (ε θ₀ θ₁ θ₂ φ : ℝ) : ℝ × ℝ :=
  (smoothCutOff θ₁ ((θ₁ + θ₂) / 2) ((θ₁ + θ₂) / 2) θ₂ φ, straightHeight ε θ₀ θ₁ θ₂ φ)

/-- The displacement along the loop of the larger system. -/
def loopBump (P : StrandSystem (k + 1)) (Q : StrandSystem (k + 2)) (ε θ₀ θ₁ θ₂ s : ℝ) : ℝ × ℝ :=
  (0, straightHeight ε θ₀ θ₁ θ₂ (loopTime θ₁ θ₂ s) -
    smoothCutOff θ₀ θ₁ (1 + θ₂) 2 s * (Q.point (loopStart P).castSucc s).2)

namespace InnermostLoop

variable (h : InnermostLoop P Q ε θ₀ θ₁ θ₂)
include h

/-- The straight height vanishes outside the window. -/
lemma straightHeight_eq_zero {φ : ℝ} (hφ : φ ≤ θ₀ ∨ 1 ≤ φ) :
    straightHeight ε θ₀ θ₁ θ₂ φ = 0 := by
  rw [straightHeight,
    smoothCutOff_eq_zero (by linarith [h.lt₀]) (by linarith [h.lt_one]) hφ, zero_mul,
    mul_zero]

/-- Inside the window the straight height is a multiple of the time. -/
lemma straightHeight_eq {φ : ℝ} (hφ : φ ∈ Icc ((θ₀ + θ₁) / 2) ((θ₂ + 1) / 2)) :
    straightHeight ε θ₀ θ₁ θ₂ φ = ε * φ := by
  rw [straightHeight,
    smoothCutOff_eq_one (by linarith [h.lt₀]) (by linarith [h.lt_one]) hφ, one_mul]

/-- The displacement of the smaller system vanishes outside the window. -/
lemma straightBump_eq_zero (x : ℝ) (hx : x ≤ θ₀ ∨ 1 ≤ x) :
    straightBump ε θ₀ θ₁ θ₂ x = 0 := by
  have h0 := h.lt₀
  have h1 := h.lt
  have h2 := h.lt_one
  rw [straightBump, h.straightHeight_eq_zero hx, smoothCutOff_eq_zero (by linarith) (by linarith)
    (hx.imp (fun _ => by linarith) fun _ => by linarith)]
  rfl

/-- The displacement of the larger system vanishes outside two turns. -/
lemma loopBump_eq_zero (x : ℝ) (hx : x ≤ θ₀ ∨ 2 ≤ x) : loopBump P Q ε θ₀ θ₁ θ₂ x = 0 := by
  have hc := smoothCutOff_eq_zero (a := θ₀) (a' := θ₁) (b' := 1 + θ₂) (b := 2) h.lt₀
    (by linarith [h.lt_one]) hx
  rw [loopBump, hc, zero_mul, sub_zero]
  rcases hx with hx | hx
  · rw [loopTime_of_le h.lt (by linarith [h.lt₀]), h.straightHeight_eq_zero (.inl hx)]
    rfl
  · rw [loopTime_of_ge h.lt (by linarith [h.lt_one]), h.straightHeight_eq_zero (.inr (by linarith))]
    rfl

omit h in
/-- The displacement of the smaller system is smooth. -/
lemma contDiff_straightBump : ContDiff ℝ ∞ (straightBump ε θ₀ θ₁ θ₂) :=
  contDiff_smoothCutOff.prodMk (contDiff_const.mul (contDiff_smoothCutOff.mul contDiff_id))

omit h in
/-- The displacement of the larger system is smooth. -/
lemma contDiff_loopBump : ContDiff ℝ ∞ (loopBump P Q ε θ₀ θ₁ θ₂) :=
  contDiff_const.prodMk (((contDiff_const.mul (contDiff_smoothCutOff.mul contDiff_id)).comp
    contDiff_loopTime).sub (contDiff_smoothCutOff.mul
      (contDiff_snd.comp (Q.contDiff (loopStart P).castSucc))))

omit h in
/-- The second turn of the loop is the new sheet. -/
lemma loop_add_one (hperm : Q.perm (loopStart P).castSucc = Fin.last (k + 1)) (s : ℝ) :
    Q.point (loopStart P).castSucc s = Q.point (Fin.last (k + 1)) (s - 1) := by
  rw [← hperm, ← Q.point_add_one, sub_add_cancel]

/-- The strand of the loop rests innermost among the old ones before the crossing. -/
lemma loop_eq_before {s : ℝ} (hs : s ∈ Icc θ₀ θ₁) :
    Q.point (loopStart P).castSucc s = ((k : ℝ) + 1, 0) := by
  have h1 := h.lt
  have h2 := h.lt_one
  rw [h.same _ s ⟨h.pos.le.trans hs.1, by linarith [hs.2]⟩ (.inr hs.2)]
  exact h.rest s ⟨hs.1, by linarith [hs.2]⟩

/-- The loop has come back after the second crossing. -/
lemma loop_eq_after {s : ℝ} (hs : s ∈ Icc (1 + θ₂) 2) :
    Q.point (loopStart P).castSucc s = ((k : ℝ) + 1, 0) := by
  rw [loop_add_one h.perm_loop]
  exact h.last_after _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Where the loop is not cut off, the heights of the displaced loop are the straight ones. -/
lemma loop_height {s : ℝ} (hs : s ∈ Icc θ₀ 2) :
    (Q.point (loopStart P).castSucc s).2 + (loopBump P Q ε θ₀ θ₁ θ₂ s).2 =
      straightHeight ε θ₀ θ₁ θ₂ (loopTime θ₁ θ₂ s) := by
  simp only [loopBump]
  rcases le_or_gt s θ₁ with h1 | h1
  · rw [h.loop_eq_before ⟨hs.1, h1⟩]; ring
  rcases le_or_gt (1 + θ₂) s with h2 | h2
  · rw [h.loop_eq_after ⟨h2, hs.2⟩]; ring
  · rw [smoothCutOff_eq_one h.lt₀ (by linarith [h.lt_one]) ⟨h1.le, h2.le⟩]; ring

/-- The change of time sends the long window into the short one. -/
lemma loopTime_mem {s : ℝ} (hs : s ∈ Icc ((θ₀ + θ₁) / 2) (1 + (θ₂ + 1) / 2)) :
    loopTime θ₁ θ₂ s ∈ Icc ((θ₀ + θ₁) / 2) ((θ₂ + 1) / 2) := by
  have h0 := h.lt₀
  have h1 := h.lt_one
  constructor
  · exact (loopTime_of_le h.lt (by linarith)).ge.trans ((strictMono_loopTime h.lt).monotone hs.1)
  · refine ((strictMono_loopTime h.lt).monotone hs.2).trans ?_
    rw [loopTime_of_ge h.lt (by linarith)]; linarith

/-- The displacements of the smaller system keep its points apart. -/
lemma injective_straight : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, Injective fun p =>
    P.point p t + u • alongOrbit P.perm (loopStart P) (straightBump ε θ₀ θ₁ θ₂) p t := by
  intro u hu t ht
  have hz : straightBump ε θ₀ θ₁ θ₂ (t + 1) = 0 :=
    h.straightBump_eq_zero _ (.inr (by linarith [ht.1]))
  have hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → straightBump ε θ₀ θ₁ θ₂ x = 0 := fun x hx =>
    h.straightBump_eq_zero x (hx.imp (·.trans h.pos.le) fun hx => by linarith)
  have e : ∀ p, alongOrbit P.perm (loopStart P) (straightBump ε θ₀ θ₁ θ₂) p t =
      if p = loopStart P then straightBump ε θ₀ θ₁ θ₂ t else 0 := fun p => by
    rw [alongOrbit_of_mem hG p ⟨ht.1, ht.2.le⟩, hz]
    simp
  intro p q hpq
  simp only [e] at hpq
  rcases le_or_gt t θ₀ with h0 | h0
  · simp only [h.straightBump_eq_zero t (.inl h0), ite_self, smul_zero, add_zero] at hpq
    exact P.injective t hpq
  · have key : ∀ r, r ≠ loopStart P → P.point r t ≠
        P.point (loopStart P) t + u • straightBump ε θ₀ θ₁ θ₂ t := fun r hr hr' => by
      have := congrArg Prod.fst hr'
      rw [h.rest t ⟨h0.le, ht.2.le⟩] at this
      simp only [straightBump, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
      nlinarith [h.lt_of_ne r hr t ⟨h0, ht.2⟩,
        smoothCutOff_nonneg (a := θ₁) (a' := (θ₁ + θ₂) / 2) (b' := (θ₁ + θ₂) / 2) (b := θ₂)
          (x := t),
        hu.1]
    by_cases hp : p = loopStart P <;> by_cases hq : q = loopStart P <;>
      simp only [hp, hq, if_true, if_false, smul_zero, add_zero] at hpq
    · rw [hp, hq]
    · exact (key q hq hpq.symm).elim
    · exact (key p hp hpq).elim
    · exact P.injective t hpq

/-- The displacements of the larger system keep its points apart. -/
lemma injective_loop : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, Injective fun r =>
    Q.point r t +
      u • alongOrbit Q.perm (loopStart P).castSucc (loopBump P Q ε θ₀ θ₁ θ₂) r t := by
  intro u hu t ht
  have h0 := h.pos
  have h01 := h.lt₀
  have h12 := h.lt
  have h2 := h.lt_one
  have hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → loopBump P Q ε θ₀ θ₁ θ₂ x = 0 := fun x hx =>
    h.loopBump_eq_zero x (hx.imp_left (·.trans h0.le))
  have hne : (loopStart P).castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
  set D := fun r => alongOrbit Q.perm (loopStart P).castSucc (loopBump P Q ε θ₀ θ₁ θ₂) r t
  have e : ∀ r, D r = (if r = (loopStart P).castSucc then loopBump P Q ε θ₀ θ₁ θ₂ t else 0) +
      if r = Fin.last (k + 1) then loopBump P Q ε θ₀ θ₁ θ₂ (t + 1) else 0 := fun r => by
    simp only [D, alongOrbit_of_mem hG r ⟨ht.1, ht.2.le⟩, h.perm_loop]
  have hD₁ : ∀ r, (D r).1 = 0 := fun r => by
    rw [e]
    split_ifs <;> simp [loopBump]
  have hplain : ∀ p, p ≠ loopStart P → D p.castSucc = 0 := fun p hp => by simp [e, hp]
  intro r r' hrr
  change Q.point r t + u • D r = Q.point r' t + u • D r' at hrr
  have hx : (Q.point r t).1 = (Q.point r' t).1 := by
    simpa [hD₁] using congrArg Prod.fst hrr
  by_contra hne'
  have sep₁ : ∀ p, p ≠ loopStart P →
      (Q.point p.castSucc t).1 ≠ (Q.point (Fin.last (k + 1)) t).1 := fun p hp => by
    rw [h.same p t ⟨ht.1, ht.2.le⟩ (.inl hp)]
    rcases le_or_gt t θ₁ with h1 | h1
    · rw [h.last_before t ⟨ht.1, h1⟩]
      linarith [h.le p t ht]
    · refine ne_of_lt ((h.lt_of_ne p hp t ⟨by linarith, ht.2⟩).trans_le ?_)
      rcases lt_or_ge t θ₂ with h2' | h2'
      · exact (h.inside t ⟨h1, h2'⟩).2.le
      · rw [h.last_after t ⟨h2', ht.2.le⟩]
  have sep₂ : ∀ p, p ≠ loopStart P → θ₀ < t →
      (Q.point p.castSucc t).1 ≠ (Q.point (loopStart P).castSucc t).1 := fun p hp h0' => by
    rw [h.same p t ⟨ht.1, ht.2.le⟩ (.inl hp)]
    refine ne_of_lt ((h.lt_of_ne p hp t ⟨h0', ht.2⟩).trans_le ?_)
    rcases le_or_gt t θ₁ with h1 | h1
    · rw [h.loop_eq_before ⟨h0'.le, h1⟩]
    rcases lt_or_ge t θ₂ with h2' | h2'
    · exact (h.inside t ⟨h1, h2'⟩).1.le
    · rw [h.loop_after t ⟨h2', ht.2.le⟩]; linarith
  have sep₃ : ∀ {a b : Fin (k + 2)}, a = (loopStart P).castSucc → b = Fin.last (k + 1) →
      Q.point a t + u • D a = Q.point b t + u • D b →
      (Q.point a t).1 ≠ (Q.point b t).1 := fun {a b} ha hb hab hxx => by
    subst ha hb
    rcases le_or_gt t θ₁ with h1 | h1
    · rw [h.last_before t ⟨ht.1, h1⟩] at hxx
      rw [h.same _ t ⟨ht.1, ht.2.le⟩ (.inr h1)] at hxx
      linarith [h.le (loopStart P) t ht]
    rcases le_or_gt θ₂ t with h2' | h2'
    · rw [h.last_after t ⟨h2', ht.2.le⟩, h.loop_after t ⟨h2', ht.2.le⟩] at hxx
      linarith
    have hy := congrArg Prod.snd hab
    simp only [e, hne, hne.symm, if_true, if_false, add_zero, zero_add, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] at hy
    have hf : ∀ s ∈ Icc θ₁ (1 + θ₂), (Q.point (loopStart P).castSucc s).2 +
        (loopBump P Q ε θ₀ θ₁ θ₂ s).2 = ε * loopTime θ₁ θ₂ s := fun s hs => by
      rw [h.loop_height ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        h.straightHeight_eq (h.loopTime_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    have hb := hf t ⟨h1.le, by linarith⟩
    have hl := hf (t + 1) ⟨by linarith, by linarith⟩
    rw [loop_add_one h.perm_loop (t + 1), add_sub_cancel_right] at hl
    have hmono := strictMono_loopTime h.lt (show t < t + 1 by linarith)
    have hpos := h.meet t ⟨h1, h2'⟩ hxx
    have : (1 - u) * (ε * ((Q.point (Fin.last (k + 1)) t).2 -
        (Q.point (loopStart P).castSucc t).2)) +
        u * (ε * ε * (loopTime θ₁ θ₂ (t + 1) - loopTime θ₁ θ₂ t)) = 0 := by
      linear_combination (-ε) * hy - ε * u * hl + ε * u * hb
    rcases hu.2.eq_or_lt with rfl | hu1
    · nlinarith [mul_pos (mul_self_pos.2 h.ε_ne) (sub_pos.2 hmono)]
    · nlinarith [mul_pos (sub_pos.2 hu1) hpos,
        mul_nonneg hu.1 (mul_nonneg (mul_self_nonneg ε) (sub_pos.2 hmono).le)]
  have hb0 : t ≤ θ₀ → D (loopStart P).castSucc = 0 := fun ht0 => by
    rw [e, if_pos rfl, if_neg hne, h.loopBump_eq_zero t (.inl ht0), add_zero]
  rcases Fin.eq_castSucc_or_eq_last r with ⟨p, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last r' with ⟨q, rfl⟩ | rfl
  · rcases le_or_gt t θ₀ with ht0 | ht0
    · have hz : ∀ p : Fin (k + 1), D p.castSucc = 0 := fun p => by
        rcases eq_or_ne p (loopStart P) with rfl | hp
        exacts [hb0 ht0, hplain p hp]
      simp only [hz, smul_zero, add_zero] at hrr
      exact hne' (Q.injective t hrr)
    by_cases hp : p = loopStart P <;> by_cases hq : q = loopStart P
    · exact hne' (by rw [hp, hq])
    · subst hp; exact sep₂ q hq ht0 hx.symm
    · subst hq; exact sep₂ p hp ht0 hx
    · simp only [hplain p hp, hplain q hq, smul_zero, add_zero] at hrr
      exact hne' (Q.injective t hrr)
  · by_cases hp : p = loopStart P
    · subst hp; exact sep₃ rfl rfl hrr hx
    · exact sep₁ p hp hx
  · by_cases hq : q = loopStart P
    · subst hq; exact sep₃ rfl rfl hrr.symm hx.symm
    · exact sep₁ q hq hx.symm
  · exact hne' rfl

/-- The two links are isotopic, the component through an old point going to the component through
that point. -/
theorem isIsotopicMatching :
    Q.toLink.IsIsotopicMatching P.toLink (Q.componentOf ∘ Fin.castSucc) P.componentOf := by
  have h0 := h.pos
  have h01 := h.lt₀
  have h12 := h.lt
  have h2 := h.lt_one
  have hP : ∀ x, x ≤ 0 ∨ 2 ≤ x → straightBump ε θ₀ θ₁ θ₂ x = 0 := fun x hx =>
    h.straightBump_eq_zero x (hx.imp (·.trans h0.le) fun hx => by linarith)
  have hQ : ∀ x, x ≤ 0 ∨ 2 ≤ x → loopBump P Q ε θ₀ θ₁ θ₂ x = 0 := fun x hx =>
    h.loopBump_eq_zero x (hx.imp_left (·.trans h0.le))
  obtain ⟨P', hPp, hPt, hPi⟩ :=
    P.exists_isIsotopicMatching_displaced contDiff_straightBump hP h.injective_straight
  obtain ⟨Q', hQp, hQt, hQi⟩ :=
    Q.exists_isIsotopicMatching_displaced contDiff_loopBump hQ h.injective_loop
  refine (hQi.comp Fin.castSucc).trans (Link.IsIsotopicMatching.trans ?_ hPi.symm)
  have hb : loopStart P' = loopStart P := by rw [loopStart, loopStart, hPp]
  have hne : (loopStart P).castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
  have eP : ∀ t ∈ Icc (0 : ℝ) 1, P'.point (loopStart P) t =
      P.point (loopStart P) t + straightBump ε θ₀ θ₁ θ₂ t := fun t ht => by
    rw [hPt, alongOrbit_self hP ⟨ht.1, by linarith [ht.2]⟩ (.inl ht.2)
      fun _ x hx => h.straightBump_eq_zero x (.inr hx)]
  have eQ : ∀ s ∈ Icc (0 : ℝ) 2, Q'.point (loopStart P).castSucc s =
      Q.point (loopStart P).castSucc s + loopBump P Q ε θ₀ θ₁ θ₂ s := fun s hs => by
    rw [hQt, alongOrbit_self hQ hs (.inr (by rw [h.perm_loop]; exact hne.symm))
      fun e => absurd (h.perm_loop.symm.trans e) hne.symm]
  have xQ : ∀ r t, t ∈ Icc (0 : ℝ) 1 → (Q'.point r t).1 = (Q.point r t).1 := fun r t ht => by
    rw [hQt, alongOrbit_of_mem hQ r ht, Prod.fst_add]
    split_ifs <;> simp [loopBump]
  have hst : Straightened P' Q' ε θ₁ θ₂ :=
  { ε_ne := h.ε_ne
    pos := h0.trans h01
    lt := h12
    lt_one := h2
    perm_castSucc := fun p hp => by rw [hQp, hPp]; exact h.perm_castSucc p (hb ▸ hp)
    perm_loop := by rw [hQp, hb]; exact h.perm_loop
    perm_last := by rw [hQp]; exact h.perm_last
    same := fun p t ht hp => by
      rw [hb] at hp
      rcases eq_or_ne p (loopStart P) with rfl | hpne
      · have ht₁ : t ≤ θ₁ := hp.resolve_left fun h' => h' rfl
        rw [eP t ht, eQ t ⟨ht.1, by linarith⟩, h.same _ t ht (.inr ht₁)]
        congr 1
        simp only [loopBump, straightBump, loopTime_of_le h12 ht₁,
          smoothCutOff_eq_zero (show θ₁ < (θ₁ + θ₂) / 2 by linarith)
            (show (θ₁ + θ₂) / 2 < θ₂ by linarith) (.inl ht₁)]
        rcases le_or_gt t θ₀ with ht₀ | ht₀
        · simp [smoothCutOff_eq_zero h01 (show 1 + θ₂ < 2 by linarith) (.inl ht₀)]
        · simp [h.loop_eq_before ⟨ht₀.le, ht₁⟩]
      · rw [hPt, hQt, alongOrbit_of_mem hP p ht, alongOrbit_of_mem hQ _ ht, h.perm_loop,
          h.same p t ht (.inl hpne), h.straightBump_eq_zero (t + 1) (.inr (by linarith [ht.1]))]
        simp [hpne]
    height_loop := fun s hs => by
      rw [hb]
      filter_upwards [Ioo_mem_nhds (show (θ₀ + θ₁) / 2 < s by linarith [hs.1])
        (show s < 1 + (θ₂ + 1) / 2 by linarith [hs.2])] with x hx
      rw [eQ x ⟨by linarith [hx.1], by linarith [hx.2]⟩, Prod.snd_add,
        h.loop_height ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        h.straightHeight_eq (h.loopTime_mem ⟨hx.1.le, hx.2.le⟩)]
    height := fun s hs => by
      rw [hb]
      filter_upwards [Ioo_mem_nhds (show (θ₀ + θ₁) / 2 < s by linarith [hs.1])
        (show s < (θ₂ + 1) / 2 by linarith [hs.2])] with x hx
      rw [eP x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        h.rest x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      simp [straightBump, h.straightHeight_eq ⟨hx.1.le, hx.2.le⟩]
    tail := fun s hs => by
      rw [hb, eQ s ⟨by linarith [hs.1], hs.2⟩, eP (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        h.rest (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩, h.loop_eq_after hs]
      congr 1
      simp only [loopBump, straightBump, loopTime_of_ge h12 hs.1,
        smoothCutOff_eq_zero (show θ₁ < (θ₁ + θ₂) / 2 by linarith)
          (show (θ₁ + θ₂) / 2 < θ₂ by linarith) (.inr (show θ₂ ≤ s - 1 by linarith [hs.1]))]
      simp [h.loop_eq_after hs]
    loop_gt := fun s hs => by
      rw [hb, eQ s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simp only [Prod.fst_add, loopBump, add_zero]
      rcases le_or_gt s 1 with hs1 | hs1
      · rcases lt_or_ge s θ₂ with h' | h'
        · exact (h.inside s ⟨hs.1, h'⟩).1
        · rw [h.loop_after s ⟨h', hs1⟩]; linarith
      · rw [loop_add_one h.perm_loop]
        rcases le_or_gt (s - 1) θ₁ with h' | h'
        · rw [h.last_before _ ⟨by linarith, h'⟩]; linarith
        · exact (h.inside _ ⟨h', by linarith [hs.2]⟩).2
    gt := fun s hs => by
      rw [hb, eP s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        h.rest s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simpa [straightBump] using smoothCutOff_pos (show θ₁ < (θ₁ + θ₂) / 2 by linarith)
        (show (θ₁ + θ₂) / 2 < θ₂ by linarith) hs
    of_gt := fun r t ht hr => by
      rw [xQ r t ⟨ht.1, ht.2.le⟩] at hr
      rw [hb]
      rcases Fin.eq_castSucc_or_eq_last r with ⟨p, rfl⟩ | rfl
      · by_cases hp : p = loopStart P ∧ θ₁ < t
        · exact .inl ⟨by rw [hp.1], hp.2⟩
        · rw [h.same p t ⟨ht.1, ht.2.le⟩ ((not_and_or.1 hp).imp_right le_of_not_gt)] at hr
          linarith [h.le p t ht]
      · refine .inr ⟨rfl, lt_of_not_ge fun h' => ?_⟩
        rw [h.last_after t ⟨h', ht.2.le⟩] at hr
        exact lt_irrefl _ hr }
  exact hst.isIsotopicMatching

end InnermostLoop

end Canon.StrandSystem
