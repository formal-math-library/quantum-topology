/-
A plane graph cut along the graph of a function.
-/
import Canon.Lemmas.Jordan.GraphCut
import Canon.Lemmas.Skein.Spider.StarGraph.Basic

/-!
# A plane graph cut along the graph of a function

The legs of a plane graph which cross the graph of a function once are cut there. The part below is
a plane graph again, and becomes one in the lower half plane when the graph of the function is moved
up to the real axis.

## Main results

* `Skein.IsStarGraph.cut`
-/

open Set Jordan

namespace Skein.IsStarGraph

variable {Λ Λ' : Type*} {N N' : ℕ} {V V' : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- **Cutting a plane graph along the graph of a function.** -/
theorem cut (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N V a c f) {e : Λ' → Λ}
    (he : Function.Injective e) {g u : ℝ → ℝ} {q : Λ' → ℂ} (hg : Continuous g) (hg0 : ∀ t, g t < 0)
    (hu : Continuous u) (hui : Function.Injective u) (hus : Function.Surjective u)
    (hV : V' ⊆ V) (hVg : ∀ z ∈ V', z.im < g z.re)
    (hcut : ∀ n, (∀ z ∈ a (e n), z.im < g z.re) ∧ q n = f (e n) ∧
        (∀ m, f m = f (e n) → m ∈ range e) ∨
      ∃ τ, IsArc τ (f (e n)) (q n) ∧ a (e n) ∩ {z | g z.re ≤ z.im} = τ ∧
        (∀ z ∈ τ, z.im = g z.re ↔ z = q n) ∧ c (e n) ∉ τ ∧ ∃ k : ℕ, k < N' ∧ u (q n).re = k)
    (hplace : ∀ k < N', ∃ n, (q n).im = g (q n).re ∧ u (q n).re = k)
    (hcentre : ∀ n m, c m = c (e n) → m ∈ range e) (hcV : ∀ n, c (e n) ∈ V → c (e n) ∈ V') :
    IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) N'
      ((fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ)) '' V')
      (fun n => (fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ)) '' (a (e n) ∩ {z | z.im ≤ g z.re}))
      ((fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ)) ∘ c ∘ e)
      ((fun z : ℂ => (⟨u z.re, z.im - g z.re⟩ : ℂ)) ∘ q) := by
  set F : ℂ → ℂ := fun z => ⟨u z.re, z.im - g z.re⟩ with hF
  have hFc : Continuous F := by
    have : F = fun z => (u z.re : ℂ) + ((z.im - g z.re : ℝ) : ℂ) * Complex.I := by
      funext z
      exact Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  have hFi : Function.Injective F := fun z w e => by
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    have h3 : z.re = w.re := hui h1
    simp only [hF, h3] at h2
    exact Complex.ext h3 (by linarith)
  set P : ℕ → ℂ := fun k => ⟨Function.surjInv hus k, g (Function.surjInv hus k)⟩ with hP
  have hPq : ∀ z : ℂ, ∀ k : ℕ, z.im = g z.re → u z.re = k → z = P k := fun z k h1 h2 => by
    have h3 : z.re = Function.surjInv hus k := hui (h2.trans (Function.surjInv_eq hus _).symm)
    exact Complex.ext h3 (by rw [h1, h3])
  -- the two kinds of legs
  have hcU : ∀ n, (c (e n)).im < g (c (e n)).re := fun n => by
    rcases hcut n with ⟨h1, -⟩ | ⟨τ, -, h1, -, h2, -⟩
    · exact h1 _ (h.isArc _).left_mem
    · exact not_le.1 fun h3 => h2 (h1.subset ⟨(h.isArc _).left_mem, h3⟩)
  have hfU : ∀ n, (f (e n)).im ≤ g (f (e n)).re → q n = f (e n) ∧ (∀ z ∈ a (e n), z.im < g z.re) ∧
      ∀ m, f m = f (e n) → m ∈ range e := fun n h1 => by
    rcases hcut n with ⟨h2, h3, h4⟩ | ⟨τ, h2, h3, h4, -⟩
    · exact ⟨h3, h2, h4⟩
    · have h5 := h3.symm.subset h2.left_mem
      exact absurd ((h4 _ h2.left_mem).1 (le_antisymm h1 h5.2)) h2.ne
  have hqU : ∀ n, (q n).im < g (q n).re → q n = f (e n) := fun n h1 => by
    rcases hcut n with ⟨-, h2, -⟩ | ⟨τ, h2, -, h3, -⟩
    · exact h2
    · exact absurd ((h3 _ h2.right_mem).2 rfl) h1.ne
  have hqa : ∀ n, q n ∈ a (e n) := fun n => by
    rcases hcut n with ⟨-, h1, -⟩ | ⟨τ, h1, h2, -⟩
    · exact h1 ▸ (h.isArc _).right_mem
    · exact (h2.symm.subset h1.right_mem).1
  have key : IsStarGraph {z | z.im < g z.re} P N' V' (fun n => a (e n) ∩ {z | z.im ≤ g z.re})
      (c ∘ e) q := by
    refine ⟨h.finite.subset hV, hVg, fun n => ?_, fun n z hz hzq => ?_, fun n m hnm z hz hz' => ?_,
      fun n m hnm => ?_, fun n z hz hzV => h.vertex _ z hz.1 (hV hzV), fun n => ?_, fun k hk => ?_,
      fun n => ?_⟩
    · rcases hcut n with ⟨h1, h2, -⟩ | ⟨τ, h1, h2, h3, h4, -⟩
      · have h3 : a (e n) ∩ {z | z.im ≤ g z.re} = a (e n) :=
          inter_eq_left.2 fun z hz => (h1 z hz).le
        simp only [h3, h2]
        exact h.isArc _
      · exact (h.isArc _).inter_below h1 h2 h3 h4
    · refine lt_of_le_of_ne (show z.im ≤ g z.re from hz.2) fun h1 => ?_
      rcases hcut n with ⟨h2, -⟩ | ⟨τ, -, h2, h3, -⟩
      · exact (h2 z hz.1).ne h1
      · exact hzq ((h3 z (h2.subset ⟨hz.1, h1.ge⟩)).1 h1)
    · refine (h.inter (e n) (e m) (he.ne hnm) z hz.1 hz'.1).imp id fun ⟨h1, h2⟩ => ⟨?_, ?_⟩
      · rw [(hfU n (h1 ▸ hz.2)).1, h1]
      · rw [(hfU m (h2 ▸ hz.2)).1, h2]
    · have h1 := hcU n
      rw [show c (e n) = q m from hnm] at h1
      exact h.centre_ne (e n) (e m) (hnm.trans (hqU m h1))
    · rcases hcut n with ⟨h1, h2, h3⟩ | ⟨τ, h1, h2, h3, h4, k, h5, h6⟩
      · have h4 : (q n).im < g (q n).re := h2 ▸ h1 _ (h.isArc _).right_mem
        rcases h.foot (e n) with ⟨-, m, hm, hfm, huniq⟩ | ⟨k, -, hk, -⟩
        · obtain ⟨m, rfl⟩ := h3 m hfm
          refine Or.inl ⟨h4, m, fun e' => hm (congrArg e e'), ?_, fun k hk => ?_⟩
          · rw [(hfU m (by rw [hfm, ← h2]; exact h4.le)).1, hfm, h2]
          · exact (huniq (e k) ((hqU k (hk ▸ h4)).symm.trans (hk.trans h2))).imp (he ·) (he ·)
        · rw [h2, hk] at h4
          exact absurd ((hg0 _).trans' h4) (by simp)
      · refine Or.inr ⟨k, h5, hPq _ _ ((h3 _ h1.right_mem).2 rfl) h6, fun m hm => ?_⟩
        by_contra hmn
        have h7 : q n ∈ a (e n) := (h2.symm.subset h1.right_mem).1
        rcases h.inter (e m) (e n) (he.ne hmn) (q n) (hm ▸ hqa m) h7 with h8 | h8
        · exact h4 (h8.2 ▸ h1.right_mem)
        · exact h1.ne h8.2.symm
    · obtain ⟨n, h1, h2⟩ := hplace k hk
      exact ⟨n, hPq _ _ h1 h2⟩
    · refine (h.centre (e n)).imp (hcV n) fun ⟨m, h1, h2, h3⟩ => ?_
      obtain ⟨m, rfl⟩ := hcentre n m h2
      exact ⟨m, fun e' => h1 (congrArg e e'), h2, fun i hi => (h3 (e i) hi).imp (he ·) (he ·)⟩
  refine key.image hFc hFi (fun z hz => ?_) fun k _ => ?_
  · exact sub_neg.2 (show z.im < g z.re from hz)
  · exact Complex.ext (by simp [hF, hP, Function.surjInv_eq]) (by simp [hF, hP])

end Skein.IsStarGraph
