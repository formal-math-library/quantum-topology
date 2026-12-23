/-
The classes of a splitting and the non-split sublinks.
-/
import Canon.Knot.HopfChain
import Canon.Knot.SplitLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SumPosition
import Canon.StandardForms.SplitAlong

/-!
# Non-split sublinks lie in one class of every splitting

A non-split sublink of a link that is split along a colouring has one colour, since a ball about
one class would split it otherwise.  A Hopf chain has one colour because components in disjoint
balls have linking number zero and the components of a Hopf chain are joined by non-zero linking
numbers, which a connected sum keeps.

## Main results

* `StandardForms.KhovanovTorsion.eq_colour_of_not_isSplitLink`: non-split sublinks.
* `StandardForms.KhovanovTorsion.eq_colour_of_isHopfChain`: Hopf chains.
-/

open scoped Manifold ContDiff
open Metric

namespace StandardForms.KhovanovTorsion

open Knot Knot.Link

variable {n m : ℕ} {ι : Type*}

/-- Components in disjoint balls have linking number zero: one shrinks to a point in its ball. -/
theorem linkingNumber_eq_zero_of_mem_closedBall (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} {p q : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
    (h : Disjoint (closedBall p r) (closedBall q s))
    (hi : ∀ t, L i t ∈ closedBall p r) (hj : ∀ t, L j t ∈ closedBall q s) :
    L.linkingNumber i j = 0 := by
  refine linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
  have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hq : q ∈ closedBall q s := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 (hj 0)))
  have := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun _ u => L i u)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • L j t + Real.smoothTransition u • q)
    (((L.contDiff i).comp contDiff_snd).of_le h2)
    ((((contDiff_const.sub hφ).smul ((L.contDiff j).comp contDiff_snd)).add
      (hφ.smul contDiff_const)).of_le h2)
    (fun _ => L.periodic i) (fun u t => by show _ = _; simp [L.periodic j t])
    (fun u a b e => Set.disjoint_left.1 h (hi a) (e ▸ convex_closedBall q s (hj b) hq
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _))) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at this
  rw [this, linkingIntegral_const_right]

/-- Curves that differ only on the far side of the plane `x = 0` from a third closed curve have
the same linking integral with it. -/
theorem linkingIntegral_eq_of_side {a b c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (pa : Function.Periodic a (2 * Real.pi))
    (pb : Function.Periodic b (2 * Real.pi)) (pc : Function.Periodic c (2 * Real.pi)) (e : ℝ)
    (hac : ∀ s t, a s ≠ c t) (hab : ∀ s, a s = b s ∨ 0 ≤ e * a s 0 ∧ 0 ≤ e * b s 0)
    (hc0 : ∀ t, e * c t 0 < 0) : linkingIntegral a c = linkingIntegral b c := by
  have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (1 - Real.smoothTransition u) • a s + Real.smoothTransition u • b s)
    (g₂ := fun _ t => c t)
    ((((contDiff_const.sub hφ).smul (ha.comp contDiff_snd)).add
      (hφ.smul (hb.comp contDiff_snd))).of_le h2)
    ((hc.comp contDiff_snd).of_le h2)
    (fun u s => by show _ = _; simp [pa s, pb s]) (fun _ => pc)
    (fun u s t h => by
      rcases hab s with hs | ⟨h₁, h₂⟩
      · exact hac s t (by rw [← h, ← hs, ← add_smul, sub_add_cancel, one_smul])
      · have hx := congrArg (fun z => e * z 0) h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
        have := hc0 t
        nlinarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u)) h₁,
          mul_nonneg (Real.smoothTransition.nonneg u) h₂]) 0 1
  simpa using this

/-- A colouring of the components that gives one colour to linked components is constant on a
Hopf chain. -/
theorem eq_colour_of_linked {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsHopfChain) :
    ∀ c : Fin n → ι, (∀ x y, L.linkingNumber x y ≠ 0 → c x = c y) → ∀ x y, c x = c y := by
  induction h with
  | hopf h =>
    obtain ⟨σ, ε, e⟩ := h.symm
    intro c hc x y
    by_cases hxy : x = y
    · rw [hxy]
    · refine hc x y ?_
      rw [← e.linkingNumber_eq, linkingNumber_reorient, linkingNumber_reindex,
        linkingNumber_hopfLink fun h => hxy (σ.injective h)]
      cases ε x <;> cases ε y <;> simp
  | @connectedSum n₁ n₂ k L₁ L₂ L' M _ _ hs he ih₁ ih₂ =>
    obtain ⟨σ, ε, e⟩ := he
    intro c hc
    obtain ⟨l₁, l₂, l, i₁, i₂, i, g₁, g₂, g, ⟨hc₁, hc₂, hpos, hneg⟩, hl, hr, hall⟩ := hs
    -- the colouring, read on the sum position
    set d : Fin k → ι := fun a => c (σ.symm a) with hd
    have hlk : ∀ x y, l.linkingNumber x y ≠ 0 → d x = d y := fun x y hxy => by
      refine hc _ _ ?_
      rw [← e.linkingNumber_eq, linkingNumber_reorient, linkingNumber_reindex,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← g.linkingNumber_eq]
      cases ε (σ.symm x) <;> cases ε (σ.symm y) <;> simpa using hxy
    -- a summand has the colour of the joined component
    have key : ∀ {q : ℕ} (M₀ k₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q) (i₀ : Fin q),
        k₀.IsotopicB M₀ →
        (∀ f : Fin q → ι, (∀ x y, M₀.linkingNumber x y ≠ 0 → f x = f y) → ∀ x y, f x = f y) →
        (∀ j, j ≠ i₀ → ∃ j', j' ≠ i ∧ l j' = k₀ j) →
        (∀ j, j ≠ i₀ → ∀ j', j' ≠ i → l j' = k₀ j →
          linkingIntegral (l i) (k₀ j) = linkingIntegral (k₀ i₀) (k₀ j)) →
        ∀ j, j ≠ i₀ → ∀ j', j' ≠ i → l j' = k₀ j → d j' = d i := by
      intro q M₀ k₀ i₀ hiso ih hex heq
      choose f hfi hfe using hex
      classical
      set d₀ : Fin q → ι := fun x => if hx : x = i₀ then d i else d (f x hx) with hd₀
      have hcross : ∀ y (hy : y ≠ i₀),
          l.linkingNumber i (f y hy) = k₀.linkingNumber i₀ y := fun y hy => by
        rw [linkingNumber_of_ne _ (Ne.symm (hfi y hy)), linkingNumber_of_ne _ (Ne.symm hy),
          hfe y hy, heq y hy _ (hfi y hy) (hfe y hy)]
      have hconst : ∀ x y, d₀ x = d₀ y := by
        refine ih d₀ fun x y hxy => ?_
        rw [← hiso.linkingNumber_eq] at hxy
        have hne : x ≠ y := fun h => hxy (by simp [h])
        by_cases hx : x = i₀
        · have hy : y ≠ i₀ := fun h => hne (hx.trans h.symm)
          simp only [hd₀, hx, hy, dite_true, dite_false]
          exact hlk _ _ (by rw [hcross y hy, ← hx]; exact hxy)
        · by_cases hy : y = i₀
          · simp only [hd₀, hx, hy, dite_true, dite_false]
            refine (hlk _ _ ?_).symm
            rw [hcross x hx, linkingNumber_symm, ← hy]
            exact hxy
          · simp only [hd₀, hx, hy, dite_false]
            have hff : f x hx ≠ f y hy := fun h => hne
              (k₀.injective (congrFun ((hfe x hx).symm.trans
                ((congrArg l h).trans (hfe y hy))) 0)).1
            refine hlk _ _ ?_
            rw [linkingNumber_of_ne _ hff, hfe x hx, hfe y hy, ← linkingNumber_of_ne _ hne]
            exact hxy
      intro j hj j' hj' ej
      have h := hconst j i₀
      simp only [hd₀, hj, dite_true, dite_false] at h
      rwa [(l.injective (congrFun ((hfe j hj).trans ej.symm) 0)).1] at h
    have h₁ := key L₁ l₁ i₁ g₁ ih₁ (fun j hj => (hl j hj).2) fun j hj j' hj' ej =>
      linkingIntegral_eq_of_side (l.contDiff i) (l₁.contDiff i₁) (l₁.contDiff j) (l.periodic i)
        (l₁.periodic i₁) (l₁.periodic j) 1
        (fun s t he => Ne.symm hj' (l.injective (he.trans (congrFun ej t).symm)).1)
        (fun s => (le_or_gt (Real.cos s) 0).imp (hneg s) fun hs => ⟨by
          rw [one_mul, hpos s hs.le]; exact (hc₂.apply_zero_pos hs).le, by
          rw [one_mul, hc₁.eq_circle hs.le]; simpa using hs.le⟩)
        fun t => by simpa using (hl j hj).1 t
    have h₂ := key L₂ l₂ i₂ g₂ ih₂ (fun j hj => (hr j hj).2) fun j hj j' hj' ej =>
      linkingIntegral_eq_of_side (l.contDiff i) (l₂.contDiff i₂) (l₂.contDiff j) (l.periodic i)
        (l₂.periodic i₂) (l₂.periodic j) (-1)
        (fun s t he => Ne.symm hj' (l.injective (he.trans (congrFun ej t).symm)).1)
        (fun s => (le_or_gt 0 (Real.cos s)).imp (hpos s) fun hs => ⟨by
          rw [neg_one_mul, hneg s hs.le]; linarith [hc₁.apply_zero_neg hs], by
          rw [neg_one_mul, hc₂.eq_circle hs.le]; simpa using hs.le⟩)
        fun t => by simpa using (hr j hj).1 t
    have hdi : ∀ a, d a = d i := fun a => by
      by_cases ha : a = i
      · rw [ha]
      · rcases hall a ha with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩
        · exact h₁ j hj a ha ej.symm
        · exact h₂ j hj a ha ej.symm
    intro x y
    have hx := (hdi (σ x)).trans (hdi (σ y)).symm
    simpa [hd] using hx

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : Fin n → ι}

/-- A Hopf chain among the sublinks of a split link has one colour. -/
theorem eq_colour_of_isHopfChain (hc : IsSplitAlong L c) {f : Fin m ↪ Fin n}
    (hf : (L.sublink f).IsHopfChain) (x y : Fin m) : c (f x) = c (f y) := by
  obtain ⟨L', p, r, hiso, hdisj, hball⟩ := hc
  refine eq_colour_of_linked hf (fun z => c (f z)) (fun a b hab => ?_) x y
  by_contra hne
  apply hab
  rw [← (hiso.sublink f).symm.linkingNumber_eq]
  exact linkingNumber_eq_zero_of_mem_closedBall _ (hdisj ⟨_, rfl⟩ ⟨_, rfl⟩ hne)
    (fun t => hball (f a) t) fun t => hball (f b) t

/-- A non-split sublink of a split link has one colour. -/
theorem eq_colour_of_not_isSplitLink (hc : IsSplitAlong L c) {f : Fin m ↪ Fin n}
    (hf : ¬(L.sublink f).IsSplitLink) (x y : Fin m) : c (f x) = c (f y) := by
  classical
  obtain ⟨L', p, r, hiso, hdisj, hball⟩ := hc
  by_contra hxy
  apply hf
  set a := c (f x) with ha
  set S : Set (Fin m) := {z | c (f z) = a} with hS
  have hr : ∀ z, 0 ≤ r (c (f z)) := fun z => dist_nonneg.trans (mem_closedBall.1 (hball (f z) 0))
  -- one radius separates the class from all the others
  have hsep : ∀ z : {z // z ∉ S}, ∃ ρ, (∀ w ∈ closedBall (p a) (r a), dist w (p a) < ρ) ∧
      ∀ w ∈ closedBall (p (c (f z))) (r (c (f z))), ρ < dist w (p a) := fun z =>
    exists_forall_dist_lt_of_disjoint_closedBall
      (hdisj ⟨_, rfl⟩ ⟨_, rfl⟩ (Ne.symm z.2)) (hr x) (hr z)
  choose ρ hρ₁ hρ₂ using hsep
  have : Nonempty {z // z ∉ S} := ⟨⟨y, fun hy => hxy (Eq.symm hy)⟩⟩
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_min_image (Finset.univ : Finset {z // z ∉ S}) ρ
    Finset.univ_nonempty
  refine ⟨L'.sublink f, p a, ρ z₀, S, hiso.sublink f, ⟨x, rfl⟩, ⟨y, fun hy => hxy (Eq.symm hy)⟩,
    fun z hz t => hρ₁ z₀ _ ?_, fun z hz t => ?_⟩
  · have h := hball (f z) t
    rwa [show c (f z) = a from hz] at h
  · exact (hz₀ ⟨z, hz⟩ (Finset.mem_univ _)).trans_lt (hρ₂ ⟨z, hz⟩ _ (hball (f z) t))

end StandardForms.KhovanovTorsion
