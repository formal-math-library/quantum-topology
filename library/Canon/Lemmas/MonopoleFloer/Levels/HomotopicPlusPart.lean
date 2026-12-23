/-
Homotopic actions on the part of a complex that belongs to a Heegaard diagram.
-/
import Canon.Lemmas.MonopoleFloer.Levels.HomotopicAction
import Canon.Lemmas.MonopoleFloer.Levels.PlusPart
import Canon.Lemmas.MonopoleFloer.Levels.Twist
import Mathlib.Tactic.LinearCombination

/-!
# The action on the plus complex, by homotopies

The generators of a monopole complex of bounded levels may have the differential of the plus complex
of a Heegaard diagram. For each generator `x` of the diagram let the action be homotopic to a map
which takes `(y, n + 1)` to a multiple of `(y, n)`, with the correct sign for `y = x`. As these maps
commute with the differential, they have the correct signs on the whole component of `x`.

## Main result

* `MonopoleFloer.LevelComplex.IsCounterpart.exists_isPlusPart`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

/-- A smaller bound of the action. -/
theorem IsCounterpart.mono {N : ℕ} {R G : Type*} [CommRing R] {A : G → ℝ} {n : G → G → R}
    {d : G → ZMod N} {S : Set ℤ} {a b η : ℝ} {K : LevelComplex N R} {w : G → K.Generator}
    {ε : G → Rˣ} (h : IsCounterpart A n d S b η K w ε) (hab : a ≤ b)
    (hn : ∀ l m, A l ≤ a → A m ≤ b → a < A m → n l m = 0) : IsCounterpart A n d S a η K w ε where
  injOn := h.injOn.mono fun _ hm => le_trans hm hab
  degree_eq hm := h.degree_eq (hm.trans hab)
  abs_level_sub_le hm := h.abs_level_sub_le (hm.trans hab)
  exists_eq {k} hk x hx hxk := by
    obtain ⟨m, hm, rfl⟩ := h.exists_eq hk hx (by linarith)
    refine ⟨m, ?_, rfl⟩
    linarith [neg_le_of_abs_le (h.abs_level_sub_le hm hk ((h.degree_eq hm).symm.trans hx))]
  differential_apply hp hm := h.differential_apply (hp.trans hab) (hm.trans hab)
  differential_eq_zero {p} hp x hx := by
    by_cases h1 : ∀ m, A m ≤ b → w m ≠ x
    · exact h.differential_eq_zero (hp.trans hab) h1
    · push Not at h1
      obtain ⟨m, hm, rfl⟩ := h1
      have h1 : a < A m := lt_of_not_ge fun h1 => hx m h1 rfl
      rw [h.differential_apply (hp.trans hab) hm, hn p m hp hm h1, mul_zero]

/-- A choice for each component of a relation. -/
private theorem exists_choice {Λ G : Type*} {r : Λ → Λ → Prop} {P : G → Λ → Prop} (f : Λ → G)
    (hr : ∀ x l m, r l m → (P x l ↔ P x m)) (hf : ∀ l, P (f l) l) :
    ∃ χ : Λ → G, (∀ l m, r l m → χ l = χ m) ∧ ∀ l, P (χ l) l := by
  refine ⟨fun l => f (Quot.mk r l).out, fun l m h =>
    congrArg (fun q : Quot r => f q.out) (Quot.sound h), fun l => ?_⟩
  have h := congrArg (Quot.lift (P (f (Quot.mk r l).out)) fun l m h => propext (hr _ l m h))
    (Quot.out_eq (Quot.mk r l))
  exact h.mp (hf _)

/-- Equations of signs. -/
private theorem eq_mul_iff_eq_mul {R : Type*} [CommRing R] [Fact (∀ u : Rˣ, u * u = 1)] {u v : R}
    {a b c d : Rˣ} (h : u * (b * d) = v * (a * c)) : u = a * b ↔ v = c * d := by
  have ha := sign_mul_self a
  have hb := sign_mul_self b
  have hc := sign_mul_self c
  have hd := sign_mul_self d
  refine ⟨fun hu => ?_, fun hv => ?_⟩
  · linear_combination -(a * c : R) * h + (a * b * c * d : R) * hu - v * c * c * ha - v * hc +
      (b * b * c * d : R) * ha + (c * d : R) * hb
  · linear_combination (b * d : R) * h + (a * b * c * d : R) * hv - u * d * d * hb - u * hd +
      (d * d * a * b : R) * hc + (a * b : R) * hd

variable {N : ℕ} {R : Type*} [CommRing R] [IsDomain R] {G : Type} {A : G → ℝ} {c : G → G → ℤ → R}
  {d : G × ℕ → ZMod N} {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w : G × ℕ → K.Generator}
  {σ : ZMod N → Rˣ} {ε : G × ℕ → Rˣ}

/-- The entries of a map that commutes with the differential. -/
private theorem mul_eq_mul (hσ : Function.Periodic σ 2)
    (hK : IsCounterpart (fun m : G × ℕ => A m.1 + m.2) (fun l m => c l.1 m.1 (l.2 - m.2)) d S
      (a + 1) η (K.twist hσ) w ε) (hd : ∀ x n, d (x, n + 1) = d (x, n) + 2)
    {V : Module.End R (K.Generator →₀ R)} (hVδ : ∀ l : G × ℕ, A l.1 + l.2 ≤ a + 1 →
      V (K.differential (single (w l) 1)) = K.differential (V (single (w l) 1)))
    (hV : ∀ l : G × ℕ, A l.1 + l.2 ≤ a + 1 → ∀ r, V (single (w l) 1) r ≠ 0 →
      ∃ m, w m = r ∧ l = (m.1, m.2 + 1)) {l m : G × ℕ} (hl : A l.1 + l.2 ≤ a)
    (hm : A m.1 + m.2 ≤ a) (hlm : K.differential (single (w l) 1) (w m) ≠ 0) :
    V (single (w (l.1, l.2 + 1)) 1) (w l) * (ε l * ε m) =
      V (single (w (m.1, m.2 + 1)) 1) (w m) * (ε (l.1, l.2 + 1) * ε (m.1, m.2 + 1)) := by
  have hl' : A l.1 + (l.2 + 1 : ℕ) ≤ a + 1 := by push_cast; linarith
  have hm' : A m.1 + (m.2 + 1 : ℕ) ≤ a + 1 := by push_cast; linarith
  have h1 : V (K.differential (single (w (l.1, l.2 + 1)) 1)) (w m) =
      K.differential (single (w (l.1, l.2 + 1)) 1) (w (m.1, m.2 + 1)) *
        V (single (w (m.1, m.2 + 1)) 1) (w m) := by
    rw [← smul_eq_mul, ← smul_apply, ← map_smul, ← sub_eq_zero, ← sub_apply, ← map_sub]
    refine apply_eq_zero_of_forall fun r h1 => by_contra fun h2 => h1 ?_
    obtain rfl | h3 := eq_or_ne r (w (m.1, m.2 + 1))
    · simp
    rw [sub_apply, smul_apply, single_eq_of_ne h3, smul_zero, sub_zero]
    by_contra h4
    obtain ⟨l', hl'', rfl⟩ : ∃ l' : G × ℕ, A l'.1 + l'.2 ≤ a + 1 ∧ w l' = r := by
      by_contra! h5
      have h6 := hK.differential_eq_zero (p := (l.1, l.2 + 1)) hl' h5
      rw [twist_differential_single] at h6
      exact (mul_eq_zero.1 h6).elim (σ _).ne_zero h4
    obtain ⟨m', h5, rfl⟩ := hV l' hl'' _ h2
    have h6 : A m'.1 + m'.2 ≤ a + 1 := by
      push_cast at hl''
      linarith
    exact h3 (by rw [hK.injOn h6 (show A m.1 + m.2 ≤ a + 1 by linarith) h5])
  have h2 : K.differential (V (single (w (l.1, l.2 + 1)) 1)) (w m) =
      V (single (w (l.1, l.2 + 1)) 1) (w l) * K.differential (single (w l) 1) (w m) := by
    rw [← smul_eq_mul, ← smul_apply, ← map_smul]
    congr 2
    ext r
    obtain rfl | h3 := eq_or_ne r (w l)
    · simp
    rw [smul_apply, single_eq_of_ne h3, smul_zero]
    by_contra h4
    obtain ⟨m', rfl, h5⟩ := hV _ hl' r h4
    simp only [Prod.mk.injEq, add_left_inj] at h5
    exact h3 (congrArg w (Prod.ext h5.1 h5.2).symm)
  have hD {l m : G × ℕ} (hl : A l.1 + l.2 ≤ a + 1) (hm : A m.1 + m.2 ≤ a + 1) :
      σ (d l) * K.differential (single (w l) 1) (w m) = ε l * ε m * c l.1 m.1 (l.2 - m.2) := by
    rw [← hK.degree_eq hl]
    exact (twist_differential_single hσ _ _).symm.trans (hK.differential_apply hl hm)
  have h3 := hD (l := (l.1, l.2 + 1)) (m := (m.1, m.2 + 1)) hl' hm'
  have h4 := hD (l := l) (m := m) (by linarith) (by linarith)
  have h5 := congr($(hVδ (l.1, l.2 + 1) hl') (w m))
  rw [h1, h2] at h5
  rw [hd, hσ] at h3
  push_cast at h3
  rw [add_sub_add_right_eq_sub] at h3
  have h6 : c l.1 m.1 (l.2 - m.2) ≠ 0 := fun h6 => by
    rw [h6, mul_zero] at h4
    exact (mul_eq_zero.1 h4).elim (σ _).ne_zero hlm
  refine mul_right_cancel₀ h6 ?_
  linear_combination V (single (w (m.1, m.2 + 1)) 1) (w m) * h3 -
    V (single (w (l.1, l.2 + 1)) 1) (w l) * h4 - σ (d l) * h5

/-- **The action of the plus complex, by homotopies.** The part of `K` of bounded levels has the
differential of the plus complex, and for each `x` the action is homotopic there to a map `V x` that
takes `(y, n + 1)` to a multiple of `(y, n)`, and `(x, n + 1)` to `(x, n)` with the correct sign. -/
theorem IsCounterpart.exists_isPlusPart [Fact (∀ u : Rˣ, u * u = 1)] [Finite G]
    (hσ : Function.Periodic σ 2)
    (hK : IsCounterpart (fun m : G × ℕ => A m.1 + m.2) (fun l m => c l.1 m.1 (l.2 - m.2)) d S
      (a + 1) η (K.twist hσ) w ε)
    (hA : ∀ l m : G × ℕ, A l.1 + l.2 ≤ a → A m.1 + m.2 ≤ a + 1 →
      K.differential (single (w l) 1) (w m) ≠ 0 → A m.1 + m.2 ≤ a)
    (hd : ∀ x n, d (x, n + 1) = d (x, n) + 2) {V W : G → Module.End R (K.Generator →₀ R)}
    (hVW : ∀ x (l : G × ℕ), A l.1 + l.2 ≤ a + 1 →
      K.action (single (w l) 1) - V x (single (w l) 1) =
        K.differential (W x (single (w l) 1)) + W x (K.differential (single (w l) 1)))
    (hV : ∀ x (l : G × ℕ), A l.1 + l.2 ≤ a + 1 → ∀ r, V x (single (w l) 1) r ≠ 0 →
      ∃ m, w m = r ∧ l = (m.1, m.2 + 1))
    (hVx : ∀ x (n : ℕ), A x + n ≤ a →
      V x (single (w (x, n + 1)) 1) (w (x, n)) = ε (x, n + 1) * ε (x, n))
    (hW : ∀ x (l : G × ℕ), A l.1 + l.2 ≤ a → ∀ r, W x (single (w l) 1) r ≠ 0 →
      ∃ m, A m.1 + m.2 ≤ a ∧ w m = r)
    (ha : ∃ x, A x ≤ a) :
    ∃ K', (∀ q, IsClose S q 0 K K') ∧ ∃ w, IsPlusPart A c d S a η (K'.twist hσ) w ε := by
  obtain ⟨x₀, hx₀⟩ := ha
  have : Nonempty (G × ℕ) := ⟨(x₀, 0)⟩
  have hδ {l : G × ℕ} (hl : A l.1 + l.2 ≤ a + 1) {r : K.Generator}
      (hr : K.differential (single (w l) 1) r ≠ 0) :
      ∃ m : G × ℕ, A m.1 + m.2 ≤ a + 1 ∧ w m = r := by
    by_contra! h1
    have h2 := hK.differential_eq_zero (p := l) hl h1
    rw [twist_differential_single] at h2
    exact (mul_eq_zero.1 h2).elim (σ _).ne_zero hr
  have hVδ (x) (l : G × ℕ) (hl : A l.1 + l.2 ≤ a + 1) :
      V x (K.differential (single (w l) 1)) = K.differential (V x (single (w l) 1)) := by
    have h1 := eqOn_supported (f := K.action - V x)
      (g := K.differential ∘ₗ W x + W x ∘ₗ K.differential)
      (s := {r | ∃ m : G × ℕ, A m.1 + m.2 ≤ a + 1 ∧ w m = r}) (fun _ ⟨m, hm, h1⟩ => h1 ▸ hVW x m hm)
      fun r hr => hδ hl (mem_support_iff.1 hr)
    have h2 := congrArg K.differential (hVW x l hl)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      K.differential_differential, K.action_differential, map_zero, add_zero, zero_add] at h1 h2
    exact sub_right_injective (h1.trans h2.symm)
  -- the choice of `x` for each component
  obtain ⟨χ, hχ, hχ'⟩ := exists_choice
    (r := fun l m : G × ℕ => A l.1 + l.2 ≤ a ∧ A m.1 + m.2 ≤ a ∧
      K.differential (single (w l) 1) (w m) ≠ 0)
    (P := fun x m => A m.1 + m.2 ≤ a →
      V x (single (w (m.1, m.2 + 1)) 1) (w m) = ε (m.1, m.2 + 1) * ε m) Prod.fst
    (fun x l m ⟨hl, hm, hlm⟩ => by
      have h1 := mul_eq_mul hσ hK hd (hVδ x) (hV x) hl hm hlm
      simp only [hl, hm, true_imp_iff]
      exact eq_mul_iff_eq_mul h1)
    fun l hl => hVx l.1 l.2 hl
  have hinj : Set.InjOn w {m | A m.1 + m.2 ≤ a} := hK.injOn.mono fun m hm => by
    have hm : A m.1 + m.2 ≤ a := hm
    change A m.1 + m.2 ≤ a + 1
    linarith
  have hχw {m : G × ℕ} (hm : A m.1 + m.2 ≤ a) :
      χ (Function.invFunOn w {m | A m.1 + m.2 ≤ a} (w m)) = χ m :=
    congrArg χ (hinj.leftInvOn_invFunOn hm)
  obtain ⟨Y, hY, h⟩ := exists_changeAction_apply (V := V) (W := W)
    (T := w '' {m | A m.1 + m.2 ≤ a}) (χ := χ ∘ Function.invFunOn w {m | A m.1 + m.2 ≤ a})
    (fun x q ⟨l, hl, h⟩ => h ▸ hVW x l (le_trans hl (by linarith))) (fun x q ⟨l, hl, h⟩ r hr => by
      subst h
      exact hW x l hl r (mem_support_iff.1 hr)) (fun q ⟨l, hl, h⟩ r hr => by
      subst h
      obtain ⟨m, hm, rfl⟩ := hδ (hl.trans (by linarith)) hr
      have hm' := hA l m hl hm hr
      exact (hχw hm').trans ((hχ l m ⟨hl, hm', hr⟩).symm.trans (hχw hl).symm))
  -- the entries of the new action
  have h1 {m : G × ℕ} (hm : A m.1 + (m.2 + 1) ≤ a) :
      (changeAction hY).action (single (w (m.1, m.2 + 1)) 1) (w m) = ε (m.1, m.2 + 1) * ε m := by
    have hm' : A m.1 + m.2 ≤ a := by linarith
    have h1 : K.degree (w m) = d m := hK.degree_eq (hm'.trans (by linarith))
    have h2 : K.degree (w (m.1, m.2 + 1)) = d (m.1, m.2 + 1) :=
      hK.degree_eq (m := (m.1, m.2 + 1)) (by push_cast; linarith)
    rw [h _ ⟨(m.1, m.2 + 1), show A m.1 + (m.2 + 1 : ℕ) ≤ a by push_cast; exact hm, rfl⟩ _ (by
      rw [h1, h2, hd, add_sub_cancel_right]), Function.comp_apply, hχw hm', hχ' m hm']
  have h2 {l : G × ℕ} (hl : A l.1 + l.2 ≤ a) {r : K.Generator}
      (hr : (changeAction hY).action (single (w l) 1) r ≠ 0) :
      ∃ m : G × ℕ, w m = r ∧ l = (m.1, m.2 + 1) := by
    rw [h _ ⟨l, hl, rfl⟩ r ((changeAction hY).action_mem _ (mem_support_iff.2 hr))] at hr
    exact hV _ l (by linarith) r hr
  refine ⟨changeAction hY, isClose_changeAction hY, w, ⟨?_, fun {x} hx => ?_, fun {x n} hx => ?_⟩⟩
  · have h3 := hK.mono (a := a) (by linarith) fun l m hl hm ham => by
      have h3 := hK.differential_apply (hl.trans (by linarith)) hm
      rw [twist_differential_single, by_contra fun h4 => ham.not_ge (hA l m hl hm h4),
        mul_zero] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero (ε l).ne_zero (ε m).ne_zero)
    exact ⟨h3.1, h3.2, h3.3, h3.4, h3.5, h3.6⟩
  · refine Finsupp.ext fun r => by_contra fun hr => ?_
    obtain ⟨m, -, hm⟩ := h2 (l := (x, 0)) (by simpa using hx) hr
    exact absurd (congrArg Prod.snd hm) (Nat.succ_ne_zero _).symm
  · refine Finsupp.ext fun (r : K.Generator) => ?_
    obtain rfl | hr := eq_or_ne r (w (x, n))
    · exact (h1 (m := (x, n)) hx).trans single_eq_same.symm
    · refine Eq.trans (by_contra fun h3 => hr ?_) (single_eq_of_ne hr).symm
      obtain ⟨m, rfl, hm⟩ := h2 (l := (x, n + 1)) (by push_cast; exact hx) h3
      simp only [Prod.mk.injEq, add_left_inj] at hm
      rw [hm.1, hm.2]

end MonopoleFloer.LevelComplex
