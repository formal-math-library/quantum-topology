/-
From one system of heights of an arc system to all of them, by exchanges of consecutive ends.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem

/-!
# The orders of the ends of an arc system

The stated tangle of an arc system depends, up to isotopy, only on the orders in which its
heights put the ends on each edge.  Two such families of orders differ by finitely many
exchanges of two ends of one edge that are consecutive in height, and every family of orders is
the one of admissible heights.  So a property of admissible heights that depends only on the
orders, and that is kept by the exchange of two consecutive ends, holds for all admissible
heights as soon as it holds for one.

## Main results

* `Skein.forall_of_exchange_consecutive`: the combinatorial statement, for heights on a finite
  set of ends that is divided into edges.
* `Skein.forall_isArcParam_of_exchange`: the statement for the admissible heights of
  an arc system.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **Sorting by exchanges of consecutive ends.**  Let the finite set `P` of ends be divided
into edges by `edge`, and let each `ζ : H` give heights `ht ζ` on the ends that separate the ends
of every edge.  Let `A` be a property of the elements of `H` such that

* `A ζ` depends only on the orders of the heights on the edges;
* if `A ζ` holds and the ends `a`, `b` of one edge are consecutive in `ζ`-height, there is `ζ'`
  with `A ζ'` whose heights are those of `ζ` with `a` and `b` exchanged.

Then `A` holds for all elements of `H` if it holds for one.  Induction on the number of pairs
of ends of one edge that the two systems of heights order differently: among such pairs, one
with the least difference of heights is a pair of consecutive ends, and its exchange removes
this pair and adds none. -/
theorem forall_of_exchange_consecutive {P ι H : Type*} [Finite P] [DecidableEq P]
    (edge : P → ι) (ht : H → P → ℝ)
    (hne : ∀ ζ p q, edge p = edge q → p ≠ q → ht ζ p ≠ ht ζ q) (A : H → Prop)
    (hiso : ∀ ζ ζ', (∀ p q, edge p = edge q → (ht ζ p < ht ζ q ↔ ht ζ' p < ht ζ' q)) →
      A ζ → A ζ')
    (hswap : ∀ ζ a b, edge a = edge b → ht ζ a < ht ζ b →
      (∀ c, edge c = edge a → ¬(ht ζ a < ht ζ c ∧ ht ζ c < ht ζ b)) → A ζ →
      ∃ ζ', A ζ' ∧ ∀ p, ht ζ' p = ht ζ (Equiv.swap a b p))
    (η η' : H) (h : A η) : A η' := by
  -- the pairs of ends of one edge that `ζ` and `η'` order differently
  let inv : H → Set (P × P) := fun ζ =>
    {pq | edge pq.1 = edge pq.2 ∧ ht ζ pq.1 < ht ζ pq.2 ∧ ht η' pq.2 < ht η' pq.1}
  suffices key : ∀ n ζ, (inv ζ).ncard = n → A ζ → A η' from key _ η rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ζ hn hζ
    by_cases hemp : inv ζ = ∅
    · refine hiso ζ η' (fun p q hpq => ⟨fun hlt => ?_, fun hlt => ?_⟩) hζ
      · by_contra hnot
        have hpq' : q ≠ p := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        have hmem : (p, q) ∈ inv ζ :=
          ⟨hpq, hlt, lt_of_le_of_ne (not_lt.1 hnot) (hne η' q p hpq.symm hpq')⟩
        rw [hemp] at hmem
        exact hmem
      · by_contra hnot
        have hpq' : q ≠ p := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        have hmem : (q, p) ∈ inv ζ :=
          ⟨hpq.symm, lt_of_le_of_ne (not_lt.1 hnot) (hne ζ q p hpq.symm hpq'), hlt⟩
        rw [hemp] at hmem
        exact hmem
    · obtain ⟨⟨a, b⟩, ⟨hedge, hlt, hlt'⟩, hmin⟩ := Set.exists_min_image (inv ζ)
        (fun pq => ht ζ pq.2 - ht ζ pq.1) (Set.toFinite _) (Set.nonempty_iff_ne_empty.2 hemp)
      have hcons : ∀ c, edge c = edge a → ¬(ht ζ a < ht ζ c ∧ ht ζ c < ht ζ b) := by
        rintro c hc ⟨h1, h2⟩
        have hca : c ≠ a := fun e => by rw [e] at h1; exact lt_irrefl _ h1
        rcases lt_or_gt_of_ne (hne η' c a hc hca) with h3 | h3
        · have h4 := hmin (a, c) ⟨hc.symm, h1, h3⟩
          simp only at h4
          linarith
        · have h4 := hmin (c, b) ⟨hc.trans hedge, h2, hlt'.trans h3⟩
          simp only at h4
          linarith
      obtain ⟨ζ', hζ', hht⟩ := hswap ζ a b hedge hlt hcons hζ
      refine ih (inv ζ').ncard ?_ ζ' rfl hζ'
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)
      · rintro ⟨u, v⟩ ⟨huv, h1, h2⟩
        refine ⟨huv, ?_, h2⟩
        simp only at huv h1 h2 ⊢
        rw [hht, hht] at h1
        by_cases hua : u = a
        · rw [hua] at h1 huv ⊢
          by_cases hvb : v = b
          · rw [hvb, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
            exact absurd h1 (lt_asymm hlt)
          · by_cases hva : v = a
            · rw [hva] at h1
              exact absurd h1 (lt_irrefl _)
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb] at h1
              exact hlt.trans h1
        · by_cases hub : u = b
          · rw [hub] at h1 h2 huv ⊢
            by_cases hva : v = a
            · rw [hva] at h2
              exact absurd h2 (lt_asymm hlt')
            · by_cases hvb : v = b
              · rw [hvb] at h1
                exact absurd h1 (lt_irrefl _)
              · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb] at h1
                have hv : edge v = edge a := huv.symm.trans hedge.symm
                rcases lt_or_gt_of_ne (hne ζ v b huv.symm hvb) with h3 | h3
                · exact absurd ⟨h1, h3⟩ (hcons v hv)
                · exact h3
          · by_cases hva : v = a
            · rw [hva] at h1 huv ⊢
              rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_left] at h1
              rcases lt_or_gt_of_ne (hne ζ u a huv hua) with h3 | h3
              · exact h3
              · exact absurd ⟨h3, h1⟩ (hcons u huv)
            · by_cases hvb : v = b
              · rw [hvb] at h1 ⊢
                rw [Equiv.swap_apply_of_ne_of_ne hua hub, Equiv.swap_apply_right] at h1
                exact h1.trans hlt
              · rwa [Equiv.swap_apply_of_ne_of_ne hua hub,
                  Equiv.swap_apply_of_ne_of_ne hva hvb] at h1
      · obtain ⟨-, h1, -⟩ := hsub (show (a, b) ∈ inv ζ from ⟨hedge, hlt, hlt'⟩)
        simp only at h1
        rw [hht, hht, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
        exact lt_asymm hlt h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {m : ℕ} {lam : Surface.IdealTriangulation S F E} {f : Fin m → F}
  {x : Fin m → ℝ → Fin 3 → ℝ}

/-- **From one system of admissible heights to all of them.**  Let every end of an arc system
lie on exactly one edge, let admissible heights separate the ends of every edge, and let smooth
heights that separate the ends of every edge by more than twice the half-width be admissible.
Let `A` be a property of admissible heights that depends only on the orders of the ends on the
edges, and that passes from `η` to `η'` whenever `η'` orders the ends as `η` does after the
exchange of two ends of one edge that are consecutive in `η`-height.  Then `A` holds for all
admissible heights if it holds for one.  The heights with two ends exchanged are taken affine
in the parameter of each arc. -/
theorem forall_isArcParam_of_exchange
    (hedge : ∀ p : Fin m × Bool, ∃! e : E, EndOn lam f x p e)
    (hne : ∀ (η : Fin m → ℝ → ℝ) (r : ℝ), IsArcParam lam f x η r →
      ∀ (p q : Fin m × Bool) (e : E), p ≠ q → EndOn lam f x p e → EndOn lam f x q e →
        arcEndHeight η p ≠ arcEndHeight η q)
    (hparam : ∀ (η : Fin m → ℝ → ℝ) (r : ℝ), (∀ j, ContDiff ℝ ∞ (η j)) → 0 < r →
      (∀ (p q : Fin m × Bool) (e : E), p ≠ q → EndOn lam f x p e → EndOn lam f x q e →
        2 * r < |arcEndHeight η p - arcEndHeight η q|) → IsArcParam lam f x η r)
    (A : ∀ (η : Fin m → ℝ → ℝ) (r : ℝ), IsArcParam lam f x η r → Prop)
    (hiso : ∀ (η η' : Fin m → ℝ → ℝ) (r r' : ℝ) (hη : IsArcParam lam f x η r)
      (hη' : IsArcParam lam f x η' r'),
      (∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
        (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) →
      A η r hη → A η' r' hη')
    (hswap : ∀ (η η' : Fin m → ℝ → ℝ) (r r' : ℝ) (hη : IsArcParam lam f x η r)
      (hη' : IsArcParam lam f x η' r') (a b : Fin m × Bool) (e : E), EndOn lam f x a e →
      EndOn lam f x b e → arcEndHeight η a < arcEndHeight η b →
      (∀ c, EndOn lam f x c e →
        ¬(arcEndHeight η a < arcEndHeight η c ∧ arcEndHeight η c < arcEndHeight η b)) →
      (∀ (p q : Fin m × Bool) (e' : E), EndOn lam f x p e' → EndOn lam f x q e' →
        (arcEndHeight η p < arcEndHeight η q ↔
          arcEndHeight η' (Equiv.swap a b p) < arcEndHeight η' (Equiv.swap a b q))) →
      A η r hη → A η' r' hη')
    {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} (hη : IsArcParam lam f x η r)
    (hη' : IsArcParam lam f x η' r') (h : A η r hη) : A η' r' hη' := by
  -- the edge of an end
  let edge : Fin m × Bool → E := fun p => (hedge p).exists.choose
  have hspec : ∀ p, EndOn lam f x p (edge p) := fun p => (hedge p).exists.choose_spec
  have huniq : ∀ p e, EndOn lam f x p e → edge p = e := fun p e he =>
    (hedge p).unique (hspec p) he
  -- the admissible heights
  let H : Type := {ζ : (Fin m → ℝ → ℝ) × ℝ // IsArcParam lam f x ζ.1 ζ.2}
  let ht : H → Fin m × Bool → ℝ := fun ζ => arcEndHeight ζ.1.1
  have hne' : ∀ (ζ : H) p q, edge p = edge q → p ≠ q → ht ζ p ≠ ht ζ q := fun ζ p q hpq hpq' =>
    hne ζ.1.1 ζ.1.2 ζ.2 p q (edge p) hpq' (hspec p) (hpq ▸ hspec q)
  refine forall_of_exchange_consecutive edge ht hne' (fun ζ : H => A ζ.1.1 ζ.1.2 ζ.2)
    (fun ζ ζ' hord hζ => hiso _ _ _ _ ζ.2 ζ'.2 (fun p q e hp hq =>
      hord p q ((huniq p e hp).trans (huniq q e hq).symm)) hζ) ?_ ⟨(η, r), hη⟩ ⟨(η', r'), hη'⟩ h
  intro ζ a b hab hlt hcons hζ
  -- the exchange keeps the edges
  have hsw : ∀ p, edge (Equiv.swap a b p) = edge p := fun p => by
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left, hab]
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  -- heights affine in the parameter, with the end values of `ζ` exchanged
  let η'' : Fin m → ℝ → ℝ := fun j τ =>
    (1 - τ) * arcEndHeight ζ.1.1 (Equiv.swap a b (j, false)) +
      τ * arcEndHeight ζ.1.1 (Equiv.swap a b (j, true))
  have hval : ∀ p, arcEndHeight η'' p = arcEndHeight ζ.1.1 (Equiv.swap a b p) := by
    rintro ⟨j, c⟩
    cases c
    · show (1 - endParam false) * _ + endParam false * _ = _
      simp [endParam]
    · show (1 - endParam true) * _ + endParam true * _ = _
      simp [endParam]
  have hsmooth : ∀ j, ContDiff ℝ ∞ (η'' j) := fun j =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hpos : ∀ pq : {pq : (Fin m × Bool) × (Fin m × Bool) // pq.1 ≠ pq.2 ∧
      edge pq.1 = edge pq.2}, 0 < |arcEndHeight η'' pq.1.1 - arcEndHeight η'' pq.1.2| / 2 :=
    fun pq => by
      rw [hval, hval]
      refine half_pos (abs_pos.2 (sub_ne_zero.2 (hne' ζ _ _ ?_ ?_)))
      · rw [hsw, hsw]
        exact pq.2.2
      · exact fun e => pq.2.1 ((Equiv.swap a b).injective e)
  obtain ⟨r'', hr'', hsep⟩ : ∃ r'' > 0, ∀ pq : {pq : (Fin m × Bool) × (Fin m × Bool) //
      pq.1 ≠ pq.2 ∧ edge pq.1 = edge pq.2},
      r'' < |arcEndHeight η'' pq.1.1 - arcEndHeight η'' pq.1.2| / 2 := by
    rcases isEmpty_or_nonempty {pq : (Fin m × Bool) × (Fin m × Bool) //
      pq.1 ≠ pq.2 ∧ edge pq.1 = edge pq.2} with hι | hι
    · exact ⟨1, one_pos, fun pq => isEmptyElim pq⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun pq : {pq : (Fin m × Bool) × (Fin m × Bool) //
        pq.1 ≠ pq.2 ∧ edge pq.1 = edge pq.2} =>
        |arcEndHeight η'' pq.1.1 - arcEndHeight η'' pq.1.2| / 2
      exact ⟨_, half_pos (hpos i₀), fun pq => (half_lt_self (hpos i₀)).trans_le (hi₀ pq)⟩
  have hη'' : IsArcParam lam f x η'' r'' := hparam η'' r'' hsmooth hr'' fun p q e hpq hp hq => by
    have h1 := hsep ⟨(p, q), hpq, (huniq p e hp).trans (huniq q e hq).symm⟩
    simp only at h1
    linarith
  refine ⟨⟨(η'', r''), hη''⟩, ?_, hval⟩
  refine hswap ζ.1.1 η'' ζ.1.2 r'' ζ.2 hη'' a b (edge a) (hspec a) (hab ▸ hspec b) hlt
    (fun c hc => hcons c (huniq c _ hc)) (fun p q e' _ _ => ?_) hζ
  rw [hval, hval, Equiv.swap_apply_self, Equiv.swap_apply_self]

end Skein
