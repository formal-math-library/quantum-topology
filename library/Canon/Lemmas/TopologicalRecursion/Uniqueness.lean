/-
The invariants of the topological recursion are unique away from the ramification points.
-/
import Canon.Lemmas.TopologicalRecursion.Residue
import Canon.Lemmas.TopologicalRecursion.DeckInvolution

/-!
# Uniqueness of the invariants

The bracket of the recursion involves only invariants of a lower level `2 g + n ≥ 1`, evaluated
near a ramification point but not at one.  Hence two families of invariants of the same curve
agree at the points outside the ramification points, and the invariants do not depend on the
representatives of the germs of the conjugations.

## Main results

* `TopologicalRecursion.bracket_eq_bracket`: the bracket sees only the lower levels.
* `TopologicalRecursion.IsGenusZeroInvariants.apply_eq`: uniqueness.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Metric Real
open scoped Topology

/-- Only the values near `a`, away from `a`, matter for a residue. -/
theorem HasResidue.congr {f g : ℂ → ℂ} {a v : ℂ} (h : HasResidue f a v)
    (he : ∀ᶠ z in 𝓝[≠] a, g z = f z) : HasResidue g a v := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 he
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine congrArg _ (circleIntegral.integral_congr hr.1.le fun z hz => (hb ⟨?_, ?_⟩).symm)
  · rw [mem_ball, mem_sphere.1 hz]
    exact hr.2
  · intro hza
    rw [hza, mem_sphere, dist_self] at hz
    exact hr.1.ne hz

/-- The bracket at points outside `R` sees only the invariants of lower level outside `R`. -/
theorem bracket_eq_bracket {R : Set ℂ} {ω ω' : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ} {g n : ℕ}
    (h : ∀ g' n', 1 ≤ 2 * g' + n' → 2 * g' + n' + 1 ≤ 2 * g + n →
      ∀ q : Fin (n' + 1) → ℂ, (∀ i, q i ∉ R) → (∀ i : Fin n', q 0 ≠ q i.succ) →
        ω g' (n' + 1) q = ω' g' (n' + 1) q)
    {p : Fin n → ℂ} (hp : ∀ i, p i ∉ R) {z w : ℂ} (hz : z ∉ R) (hw : w ∉ R) (hzw : z ≠ w)
    (hzp : ∀ i, z ≠ p i) (hwp : ∀ i, w ≠ p i) :
    bracket ω g p z w = bracket ω' g p z w := by
  classical
  unfold bracket
  congr 1
  · rcases g with _ | g
    · simp
    · rw [if_neg (Nat.succ_ne_zero g), if_neg (Nat.succ_ne_zero g), Nat.add_sub_cancel,
        h g (n + 1) (by omega) (by omega) _ (Fin.cases hz (Fin.cases hw hp))
          (Fin.cases hzw hzp)]
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hc
    · rfl
    · rw [not_or, not_and, not_and] at hc
      have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsum : J.card + Jᶜ.card = n := by simp
      have h0 : m = 0 → J.card ≠ 0 := fun hm0 hJ => hc.1 hm0 (Finset.card_eq_zero.1 hJ)
      have hg : m = g → J.card ≠ n := fun hmg hJ =>
        hc.2 hmg (Finset.eq_univ_of_card J (by simpa using hJ))
      rw [h m J.card (by omega) (by omega) _ (Fin.cases hz fun i => hp _) fun i => hzp _,
        h (g - m) Jᶜ.card (by omega) (by omega) _ (Fin.cases hw fun i => hp _) fun i => hwp _]

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ σ' : ℂ → ℂ → ℂ}
  {ω ω' : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- Near a ramification point, but not at it, a point and its conjugate avoid all ramification
points. -/
theorem IsDeckInvolution.eventually_notMem {a : ℂ} (hσ : IsDeckInvolution dx a (σ a))
    (R : Finset ℂ) : ∀ᶠ z in 𝓝[≠] a, z ∉ R ∧ σ a z ∉ R := by
  have hR : ∀ᶠ z in 𝓝 a, z ∉ (R : Set ℂ) \ {a} :=
    (R.finite_toSet.sdiff (t := {a})).isClosed.isOpen_compl.eventually_mem (by simp)
  have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds hR, mem_nhdsWithin_of_mem_nhds (hlim.eventually hR),
    hσ.eventually_ne, self_mem_nhdsWithin] with z h1 h2 h3 (h4 : z ≠ a)
  exact ⟨fun h => h1 ⟨h, h4⟩, fun h => h2 ⟨h, h3.2⟩⟩

/-- **Uniqueness**: two families of invariants of a curve, for conjugations that agree as germs,
agree at the points outside the ramification points, at the level `(0, 2)` off the diagonal. -/
theorem IsGenusZeroInvariants.apply_eq (h : IsGenusZeroInvariants dx dy R σ ω)
    (h' : IsGenusZeroInvariants dx dy R σ' ω') (heq : ∀ a ∈ R, σ' a =ᶠ[𝓝 a] σ a) :
    ∀ g n, 1 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ, (∀ i, p i ∉ R) →
      (2 * g + n = 1 → ∀ i : Fin n, p 0 ≠ p i.succ) →
      ω g (n + 1) p = ω' g (n + 1) p := by
  intro g n
  induction hL : 2 * g + n using Nat.strong_induction_on generalizing g n with
  | _ L ih =>
  intro hpos p hp hd
  rcases Nat.lt_or_ge L 2 with hlt | hge
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 1 := by omega
    rw [h.2.2.1 p (hd (by omega) 0), h'.2.2.1 p (hd (by omega) 0)]
  obtain ⟨v, hv, hval⟩ := h.2.2.2 g n (by omega) p hp
  obtain ⟨v', hv', hval'⟩ := h'.2.2.2 g n (by omega) p hp
  rw [hval, hval']
  refine Finset.sum_congr rfl fun a ha => ((hv' a ha).unique ((hv a ha).congr ?_)).symm
  have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
    have := (h.2.1 a ha).2.1.continuousAt.tendsto
    rwa [(h.2.1 a ha).1] at this
  have hne : ∀ᶠ z in 𝓝 a, ∀ i, z ≠ Fin.tail p i :=
    eventually_all.2 fun i => eventually_ne_nhds fun e =>
        hp i.succ (show Fin.tail p i ∈ R from e ▸ ha)
  filter_upwards [(h.2.1 a ha).eventually_notMem R, (h.2.1 a ha).eventually_ne,
    mem_nhdsWithin_of_mem_nhds (hne.and (hlim.eventually hne)),
    mem_nhdsWithin_of_mem_nhds (heq a ha).eventually_nhds] with z hz hne' hzp he
  rw [Filter.EventuallyEq.deriv_eq he, he.self_of_nhds]
  congr 1
  exact (bracket_eq_bracket (R := (R : Set ℂ)) (fun g' n' h1 h2 q hq hq' =>
    ih (2 * g' + n') (by omega) g' n' rfl h1 q hq fun _ => hq') (fun i => hp _) hz.1 hz.2
    hne'.1.symm hzp.1 hzp.2).symm

end TopologicalRecursion
