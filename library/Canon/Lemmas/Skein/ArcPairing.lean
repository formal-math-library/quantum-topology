/-
A functional on the skein module of a marked surface which tells apart the two orders of a
product of two arcs with a common end point.
-/
import Canon.Skein.Muller
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.SmoothingEnds

/-!
# The pairing functional on the skein module of a marked surface

Fix three different isolated marked points `x₁`, `x₂`, `x₃`.  A tangle with exactly four ends,
one over `x₁`, one over `x₂` and two over `x₃`, joins the end over `x₁` to one of the three
other ends.  Its *pairing value* is `1` if this is the higher end over `x₃`, `-1` if it is the
lower end over `x₃`, and `0` if it is the end over `x₂`; the pairing value of every other tangle
is `0`.

The pairing value is invariant under isotopy, unchanged by a trivial loop, and `0` for a tangle
with a trivial arc.  For a skein triple the three tangles have the same ends, and either the
same pairing, or the three different pairings.  Hence over a ring where `3 = 0`, at `q = -1`,
the pairing value respects all the defining relations of the skein module of the marked surface,
and induces a linear functional on it.  On the stack of an arc from `x₁` to `x₃` above an arc
from `x₂` to `x₃` its value is `1`, and on the stack in the other order it is `-1`: the two
products of the classes of the arcs are different.

## Main definitions and statements

* `Skein.StatedTangle.pairingValue`: the pairing value of a tangle.
* `Skein.StatedTangle.IsotopicB.pairingValue_eq`,
  `Skein.StatedTangle.IsSkeinTriple.pairingValue_add`,
  `Skein.StatedTangle.IsTrivialLoopUnion.pairingValue_eq`,
  `Skein.StatedTangle.IsContractibleArcUnion.pairingValue_eq_zero`: its behaviour under isotopy
  and under the three relations.
* `Skein.MullerSkein.pairingFunctional`: the functional.
* `Skein.StatedTangle.pairingValue_stack`: the
  values on the two stacks of two arcs.
* `Skein.MullerSkein.mk_stack_ne_mk_stack_swap`: the two stacks have different classes.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Pairings of four ends -/

/-- Two fixed-point free involutions of a set of four elements which agree at one point are
equal. -/
theorem eq_of_involutive_of_apply_eq {p q : Fin 4 → Fin 4} (hp : ∀ k, p k ≠ k)
    (hpp : ∀ k, p (p k) = k) (hq : ∀ k, q k ≠ k) (hqq : ∀ k, q (q k) = k) {k₀ : Fin 4}
    (h : p k₀ = q k₀) : p = q := by
  funext k
  by_cases h1 : k = k₀
  · rw [h1, h]
  by_cases h2 : k = p k₀
  · rw [h2, hpp, h, hqq]
  have key : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → e ≠ a →
      e ≠ b → e ≠ c → d = e := by decide
  refine key k k₀ (p k₀) (p k) (q k) h1 h2 (hp k₀).symm (hp k) ?_ ?_ (hq k) ?_ ?_
  · intro h3
    exact h2 (by rw [← h3, hpp])
  · intro h3
    exact h1 (by rw [← hpp k, h3, hpp])
  · intro h3
    exact h2 (by rw [h, ← h3, hqq])
  · intro h3
    exact h1 (by rw [← hqq k, h3, h, hqq])

/-- The value attached to the end joined to the end over `x₁`: `1` for the higher end over `x₃`,
`-1` for the lower end over `x₃`, and `0` for the end over `x₂`. -/
def pairingSign (R : Type*) [CommRing R] (k : Fin 4) : R :=
  if k = 2 then 1 else if k = 3 then -1 else 0

/-- The values attached to the three ends other than the end over `x₁` add up to zero. -/
theorem pairingSign_add_of_ne (R : Type*) [CommRing R] {a b c : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairingSign R a + pairingSign R b + pairingSign R c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [pairingSign]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

section Value

variable [T2Space S] {T T' : StatedTangle I X L} {x₁ x₂ x₃ : S} {e : Fin 4 → Set (S × ℝ)}

open Classical in
variable (x₁ x₂ x₃) in
/-- The *pairing value* of a stated boundary tangle, for three points `x₁`, `x₂`, `x₃` of the
surface.  If the tangle has exactly four ends, one over `x₁`, one over `x₂` and two over `x₃`,
the value is `1` if a component joins the end over `x₁` to the higher end over `x₃`, it is `-1`
if a component joins it to the lower end over `x₃`, and `0` otherwise.  For every other tangle
the value is `0`. -/
def StatedTangle.pairingValue (R : Type*) [CommRing R] (T : StatedTangle I X L) : R :=
  if h : ∃ e, T.HasFourEnds x₁ x₂ x₃ e then
    if T.EndsJoined (h.choose 0) (h.choose 2) then 1
    else if T.EndsJoined (h.choose 0) (h.choose 3) then -1 else 0
  else 0

omit [T2Space S] in
/-- The pairing value of a tangle which does not have four ends over the three points is `0`. -/
theorem StatedTangle.pairingValue_of_not (R : Type*) [CommRing R]
    (h : ¬∃ e, T.HasFourEnds x₁ x₂ x₃ e) : T.pairingValue x₁ x₂ x₃ R = 0 :=
  dif_neg h

/-- The pairing value of a tangle with four ends is the value attached to the end joined to the
end over `x₁`. -/
theorem StatedTangle.HasFourEnds.exists_partner_pairingValue (hF : T.HasFourEnds x₁ x₂ x₃ e)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (R : Type*) [CommRing R] :
    ∃ p : Fin 4 → Fin 4, (∀ k, p k ≠ k) ∧ (∀ k, p (p k) = k) ∧
      (∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k) ∧
      T.pairingValue x₁ x₂ x₃ R = pairingSign R (p 0) := by
  classical
  obtain ⟨p, hp1, hp2, hp3⟩ := hF.exists_partner h12 h13 h23
  refine ⟨p, hp1, hp2, hp3, ?_⟩
  have hex : ∃ e, T.HasFourEnds x₁ x₂ x₃ e := ⟨e, hF⟩
  have he : hex.choose = e := hex.choose_spec.unique hF h12 h13 h23
  unfold StatedTangle.pairingValue pairingSign
  rw [dif_pos hex, he]
  have e2 : T.EndsJoined (e 0) (e 2) ↔ p 0 = 2 := by
    rw [hp3]
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · exact h.symm
    · exact fun h => Or.inr h.symm
  have e3 : T.EndsJoined (e 0) (e 3) ↔ p 0 = 3 := by
    rw [hp3]
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · exact h.symm
    · exact fun h => Or.inr h.symm
  simp only [e2, e3]

/-- The pairing value of a tangle with four ends one of which is joined to the end over `x₁`. -/
theorem StatedTangle.HasFourEnds.pairingValue_eq (hF : T.HasFourEnds x₁ x₂ x₃ e)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (R : Type*) [CommRing R] {k : Fin 4}
    (hk : k ≠ 0) (hj : T.EndsJoined (e 0) (e k)) :
    T.pairingValue x₁ x₂ x₃ R = pairingSign R k := by
  obtain ⟨p, -, -, hp3, hv⟩ := hF.exists_partner_pairingValue h12 h13 h23 R
  rcases (hp3 0 k).1 hj with h | h
  · exact absurd h hk
  · rw [hv, h]

/-! ### Invariance under isotopy -/

/-- **The four ends of a tangle follow a deformation.**  Let `c u`, `a u` be a smooth family of
parametrisations of boundary tangles, and let the points `x₁`, `x₂`, `x₃` be isolated in the end
locus.  If the tangle at the time `u₀` has four ends over these points, so has the tangle at the
time `u₁`, and the same pairs of ends are joined by components. -/
theorem StatedTangle.HasFourEnds.of_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hT : T.1.1 = bandSystemSet (c u₀) (a u₀)) (hT' : T'.1.1 = bandSystemSet (c u₁) (a u₁))
    (hx₁ : connectedComponentIn X x₁ = {x₁}) (hx₂ : connectedComponentIn X x₂ = {x₂})
    (hx₃ : connectedComponentIn X x₃ = {x₃}) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hF : T.HasFourEnds x₁ x₂ x₃ e) :
    ∃ e', T'.HasFourEnds x₁ x₂ x₃ e' ∧
      ∀ k k', T.EndsJoined (e k) (e k') ↔ T'.EndsJoined (e' k) (e' k') := by
  obtain ⟨ε, hε⟩ := hF.exists_ends (hpar u₀ hu₀) hT h12 h13 h23
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hX : ∀ k : Fin 4,
      connectedComponentIn X (![x₁, x₂, x₃, x₃] k) = {![x₁, x₂, x₃, x₃] k} := by
    intro k
    fin_cases k
    exacts [hx₁, hx₂, hx₃, hx₃]
  -- the points under the ends do not move
  have hbase : ∀ (k : Fin 4) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      (a u (ε k).1 (endParam (ε k).2, s)).1 = ![x₁, x₂, x₃, x₃] k := by
    intro k u hu s hs
    have hcont : ContinuousOn (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, 0)).1)
        (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact (hsm.2 (ε k).1).continuousOn.comp
        (f := fun u : ℝ => (u, (endParam (ε k).2, (0 : ℝ)))) (by fun_prop)
        fun u _ => ⟨mem_univ _, endParam_mem_bandRect (ε k).2 h0⟩
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem (ε k)
    have hstart : (a u₀ (ε k).1 (endParam (ε k).2, 0)).1 = ![x₁, x₂, x₃, x₃] k :=
      hF.2.2.1 k _ (hε k ▸ ⟨0, h0, rfl⟩)
    have hmem : (a u (ε k).1 (endParam (ε k).2, 0)).1 ∈
        connectedComponentIn X (a u₀ (ε k).1 (endParam (ε k).2, 0)).1 :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ hu₀) hsub (mem_image_of_mem _ hu)
    rw [hstart, hX k] at hmem
    rw [((hpar u hu).2.1 (ε k).1 _ (endParam_mem (ε k).2) s hs).2]
    exact hmem
  have hcont : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u : ℝ => (a u (ε k).1 (endParam (ε k).2, s)).2) (Icc 0 1) := by
    intro k s hs
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 (ε k).1).continuousOn.comp (f := fun u : ℝ => (u, (endParam (ε k).2, s)))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect (ε k).2 hs⟩
  refine ⟨fun k => endSegment (a u₁) (ε k), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst (hpar u₁ hu₁) hT', mem_iUnion]
    exact ⟨fun ⟨ε', h⟩ => ⟨ε.symm ε', by rwa [Equiv.apply_symm_apply]⟩, fun ⟨k, h⟩ => ⟨ε k, h⟩⟩
  · intro k
    exact ⟨(hpar u₁ hu₁).isCompact_endSegment (ε k), ⟨_, 0, h0, rfl⟩,
      (hpar u₁ hu₁).isPreconnected_endSegment (ε k)⟩
  · rintro k _ ⟨s, hs, rfl⟩
    exact hbase k u₁ hu₁ s hs
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, (a u (ε 2).1 (endParam (ε 2).2, s)).2 -
        (a u (ε 3).1 (endParam (ε 3).2, s')).2 ≠ 0 := by
      intro u hu hzero
      have hp := hpar u hu
      have hr := endParam_mem_bandRect (ε 2).2 hs
      have hr' := endParam_mem_bandRect (ε 3).2 hs'
      have hmem : a u (ε 2).1 (endParam (ε 2).2, s) ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨(ε 2).1, _, hr, rfl⟩)
      have hmem' : a u (ε 3).1 (endParam (ε 3).2, s') ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨(ε 3).1, _, hr', rfl⟩)
      have hb := (hp.1.2.2.2.2.1 (ε 2).1 _ hr).2 (endParam_mem (ε 2).2)
      have hb' := (hp.1.2.2.2.2.1 (ε 3).1 _ hr').2 (endParam_mem (ε 3).2)
      have hsame : (a u (ε 2).1 (endParam (ε 2).2, s)).1 =
          (a u (ε 3).1 (endParam (ε 3).2, s')).1 :=
        (hbase 2 u hu s hs).trans (hbase 3 u hu s' hs').symm
      have heq := hp.2.2.2 _ hmem _ hmem' hb hb' (by rw [hsame]) (sub_eq_zero.1 hzero)
      obtain ⟨hj, hq⟩ := hp.1.2.2.2.1 (ε 2).1 (ε 3).1 _ hr _ hr' heq
      have hee : ε 2 = ε 3 := Prod.ext hj (endParam_injective (congrArg Prod.fst hq))
      exact absurd (ε.injective hee) (by decide)
    have hstart : 0 < (a u₀ (ε 2).1 (endParam (ε 2).2, s)).2 -
        (a u₀ (ε 3).1 (endParam (ε 3).2, s')).2 := by
      rw [sub_pos]
      exact hF.2.2.2 _ (hε 2 ▸ ⟨s, hs, rfl⟩) _ (hε 3 ▸ ⟨s', hs', rfl⟩)
    exact sub_pos.1 (pos_of_continuousOn_of_ne_zero ((hcont 2 s hs).sub (hcont 3 s' hs')) hne
      hu₀ hu₁ hstart)
  · intro k k'
    rw [hε k, hε k', StatedTangle.endsJoined_endSegment_iff (hpar u₀ hu₀) hT,
      StatedTangle.endsJoined_endSegment_iff (hpar u₁ hu₁) hT']

/-- **The pairing value is invariant under isotopy**, when the three points are isolated in the
end locus. -/
theorem StatedTangle.IsotopicB.pairingValue_eq (h : T.IsotopicB T')
    (hx₁ : connectedComponentIn X x₁ = {x₁}) (hx₂ : connectedComponentIn X x₂ = {x₂})
    (hx₃ : connectedComponentIn X x₃ = {x₃}) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (R : Type*) [CommRing R] :
    T.pairingValue x₁ x₂ x₃ R = T'.pairingValue x₁ x₂ x₃ R := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst hT
  have hB' : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst hT'
  by_cases hF : ∃ e, T.HasFourEnds x₁ x₂ x₃ e
  · obtain ⟨e, hF⟩ := hF
    obtain ⟨e', hF', hJ⟩ := hF.of_deformation hsm hpar h0 h1 hB hB' hx₁ hx₂ hx₃ h12 h13 h23
    obtain ⟨p, hp1, -, hp3, hv⟩ := hF.exists_partner_pairingValue h12 h13 h23 R
    rw [hv]
    exact (hF'.pairingValue_eq h12 h13 h23 R (hp1 0)
      ((hJ 0 (p 0)).1 ((hp3 0 (p 0)).2 (Or.inr rfl)))).symm
  · rw [StatedTangle.pairingValue_of_not R hF, StatedTangle.pairingValue_of_not R]
    rintro ⟨e', hF'⟩
    obtain ⟨e, hFT, -⟩ := hF'.of_deformation hsm hpar h1 h0 hB' hB hx₁ hx₂ hx₃ h12 h13 h23
    exact hF ⟨e, hFT⟩

/-! ### The three relations -/

/-- **A tangle with a trivial arc has pairing value zero**, when the three points are isolated in
the end locus: the two ends of the trivial arc lie over one point, so they are the two ends over
`x₃`, and the end over `x₁` is joined to the end over `x₂`. -/
theorem StatedTangle.IsContractibleArcUnion.pairingValue_eq_zero
    (h : T.IsContractibleArcUnion T')
    (hx₁ : connectedComponentIn X x₁ = {x₁}) (hx₂ : connectedComponentIn X x₂ = {x₂})
    (hx₃ : connectedComponentIn X x₃ = {x₃}) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (R : Type*) [CommRing R] : T'.pairingValue x₁ x₂ x₃ R = 0 := by
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', -, hD, htop, hside, -, -⟩ := h
  by_cases hF : ∃ e, T'.HasFourEnds x₁ x₂ x₃ e
  · obtain ⟨e, hF⟩ := hF
    have hB : T'.1.1 = bandSystemSet c a := congrArg Prod.fst hT'
    obtain ⟨ε, hε⟩ := hF.exists_ends hca hB h12 h13 h23
    obtain ⟨p, hp1, hp2, hp3, hv⟩ := hF.exists_partner_pairingValue h12 h13 h23 R
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hX : ∀ k : Fin 4,
        connectedComponentIn X (![x₁, x₂, x₃, x₃] k) = {![x₁, x₂, x₃, x₃] k} := by
      intro k
      fin_cases k
      exacts [hx₁, hx₂, hx₃, hx₃]
    have hmid : ∀ ε' : Fin m × Bool, a ε'.1 (endParam ε'.2, 0) ∈ e (ε.symm ε') := by
      intro ε'
      rw [hε, Equiv.apply_symm_apply]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = ε.symm (j, false) := ⟨_, rfl⟩
    obtain ⟨k', hk'⟩ : ∃ k', k' = ε.symm (j, true) := ⟨_, rfl⟩
    have hkk' : k' ≠ k := by
      rw [hk, hk']
      intro h'
      have := ε.symm.injective h'
      simp at this
    have hb : (a j (0, 0)).1 = ![x₁, x₂, x₃, x₃] k := hF.2.2.1 k _ (hk ▸ hmid (j, false))
    have hb' : (a j (1, 0)).1 = ![x₁, x₂, x₃, x₃] k' := hF.2.2.1 k' _ (hk' ▸ hmid (j, true))
    -- the bottom path of the disc joins the points under the two ends of the arc
    have hcont : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, h0⟩
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨t, ht, rfl⟩
      exact (htop t ht).2
    have hmem : (D (1, 0)).1 ∈ connectedComponentIn X (D (0, 0)).1 :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub (mem_image_of_mem _ h1)
    rw [(hside 0 h0).1, (hside 0 h0).2, hb, hb', hX k] at hmem
    have hcase := fourBase_eq_cases h12 h13 h23 (k := k) (q := k') (mem_singleton_iff.1 hmem).symm
    have hj : T'.EndsJoined (e k) (e k') := by
      rw [hε k, hε k', StatedTangle.endsJoined_endSegment_iff hca hB, hk, hk',
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hpk : p k = k' := by
      rcases (hp3 k k').1 hj with h' | h'
      · exact absurd h' hkk'
      · exact h'.symm
    rw [hv]
    have key : ∀ k k' : Fin 4, p k = k' → (k = 2 ∧ k' = 3) ∨ (k = 3 ∧ k' = 2) →
        p 0 ≠ 2 ∧ p 0 ≠ 3 := by
      intro k k' hpk hc
      have h23 : p 2 = 3 := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpk
        · rw [← hpk, hp2]
      have h32 : p 3 = 2 := by rw [← h23, hp2]
      constructor
      · intro h'
        have := hp2 0
        rw [h', h23] at this
        exact absurd this (by decide)
      · intro h'
        have := hp2 0
        rw [h', h32] at this
        exact absurd this (by decide)
    rcases hcase with h' | h'
    · exact absurd h' hkk'
    · obtain ⟨n2, n3⟩ := key k k' hpk h'
      simp [pairingSign, n2, n3]
  · exact StatedTangle.pairingValue_of_not R hF

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **A trivial loop does not change the pairing value.** -/
theorem StatedTangle.IsTrivialLoopUnion.pairingValue_eq {o : Manifold.Orientation I S}
    (h : StatedTangle.IsTrivialLoopUnion o T T') (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (R : Type*) [CommRing R] :
    T'.pairingValue x₁ x₂ x₃ R = T.pairingValue x₁ x₂ x₃ R := by
  obtain ⟨φ, -, -, hset, hends⟩ := h
  by_cases hF : ∃ e, T.HasFourEnds x₁ x₂ x₃ e
  · obtain ⟨e, hF⟩ := hF
    have hF' : T'.HasFourEnds x₁ x₂ x₃ e := (StatedTangle.hasFourEnds_congr hends).2 hF
    obtain ⟨p, hp1, -, hp3, hv⟩ := hF.exists_partner_pairingValue h12 h13 h23 R
    rw [hv]
    refine hF'.pairingValue_eq h12 h13 h23 R (hp1 0) ?_
    obtain ⟨y, hy, y', hy', hj⟩ := (hp3 0 (p 0)).2 (Or.inr rfl)
    exact ⟨y, hy, y', hy', hj.mono (hset ▸ subset_union_left)⟩
  · rw [StatedTangle.pairingValue_of_not R hF, StatedTangle.pairingValue_of_not R]
    rintro ⟨e, hF'⟩
    exact hF ⟨e, (StatedTangle.hasFourEnds_congr hends).1 hF'⟩

/-- **The pairing values of a skein triple add up to zero**, over a ring where `3 = 0`.  The
three tangles have the same ends.  If they have four ends over the three points, then either
some component with two ends of the crossing is contained in both smoothings, and the three
tangles join the ends in the same way, so that the sum is three times one value; or the two
strands of the crossing lie on the two components, the three tangles join the ends in the three
different ways, and the three values are `0`, `1` and `-1`. -/
theorem StatedTangle.IsSkeinTriple.pairingValue_add {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) :
    Tp.pairingValue x₁ x₂ x₃ R + T0.pairingValue x₁ x₂ x₃ R + Ti.pairingValue x₁ x₂ x₃ R
      = 0 := by
  have ⟨_, _, _, _, _, _, _, _, he0, hei⟩ := h
  by_cases hF : ∃ e, Tp.HasFourEnds x₁ x₂ x₃ e
  · obtain ⟨e, hFp⟩ := hF
    have hF0 : T0.HasFourEnds x₁ x₂ x₃ e := (StatedTangle.hasFourEnds_congr he0).1 hFp
    have hFi : Ti.HasFourEnds x₁ x₂ x₃ e := (StatedTangle.hasFourEnds_congr hei).1 hFp
    obtain ⟨pp, hpp1, hpp2, hpp3, hvp⟩ := hFp.exists_partner_pairingValue h12 h13 h23 R
    obtain ⟨p0, hp01, hp02, hp03, hv0⟩ := hF0.exists_partner_pairingValue h12 h13 h23 R
    obtain ⟨pi, hpi1, hpi2, hpi3, hvi⟩ := hFi.exists_partner_pairingValue h12 h13 h23 R
    obtain ⟨n, m, c, a, hpar, hB, hcase⟩ := h.exists_param_joined
    obtain ⟨ε, hε⟩ := hFp.exists_ends hpar hB h12 h13 h23
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid : ∀ ε' : Fin m × Bool, a ε'.1 (endParam ε'.2, 0) ∈ e (ε.symm ε') := by
      intro ε'
      rw [hε, Equiv.apply_symm_apply]
      exact ⟨0, h0, rfl⟩
    -- one joined pair of ends determines the image of an end under the pairing
    have hpart : ∀ {T : StatedTangle I X L} {p : Fin 4 → Fin 4},
        (∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k) →
        ∀ {ε₁ ε₂ : Fin m × Bool}, ε₁ ≠ ε₂ →
        Joined T.1.1 (a ε₁.1 (endParam ε₁.2, 0)) (a ε₂.1 (endParam ε₂.2, 0)) →
        p (ε.symm ε₁) = ε.symm ε₂ := by
      intro T p hp ε₁ ε₂ hne hj
      rcases (hp _ _).1 ⟨_, hmid ε₁, _, hmid ε₂, hj⟩ with h' | h'
      · exact absurd (ε.symm.injective h') hne.symm
      · exact h'.symm
    rcases hcase with ⟨j₁, hN⟩ | ⟨j, j', β, hjj, hD⟩
    · have hm : ∃ j₂ : Fin m, some j₂ ≠ j₁ := by
        have hcard : m = 2 := by
          have := Fintype.card_congr ε
          simp at this
          omega
        subst hcard
        cases j₁ with
        | none => exact ⟨0, Option.some_ne_none 0⟩
        | some j =>
          obtain ⟨j₂, hj₂⟩ := exists_ne j
          exact ⟨j₂, fun h' => hj₂ (Option.some_injective _ h')⟩
      obtain ⟨j₂, hj₂⟩ := hm
      obtain ⟨hsub0, hsubi⟩ := hN j₂ hj₂
      have hJ : ∀ T : StatedTangle I X L, a j₂ '' bandRect ⊆ T.1.1 →
          Joined T.1.1 (a j₂ (endParam false, 0)) (a j₂ (endParam true, 0)) := fun T hT =>
        Joined.of_isPreconnected (hpar.isPreconnected_strip j₂ le_rfl le_rfl) hT
          ⟨_, endParam_mem_bandRect false h0, rfl⟩ ⟨_, endParam_mem_bandRect true h0, rfl⟩
      have hne : ((j₂, false) : Fin m × Bool) ≠ (j₂, true) := by simp
      have e1 := hpart hpp3 hne
        (hJ Tp (by rw [hB]; exact fun y hy => Or.inr (mem_iUnion.2 ⟨j₂, hy⟩)))
      have e2 := hpart hp03 hne (hJ T0 hsub0)
      have e3 := hpart hpi3 hne (hJ Ti hsubi)
      have E0 : pp = p0 := eq_of_involutive_of_apply_eq hpp1 hpp2 hp01 hp02 (e1.trans e2.symm)
      have Ei : pp = pi := eq_of_involutive_of_apply_eq hpp1 hpp2 hpi1 hpi2 (e1.trans e3.symm)
      rw [hvp, hv0, hvi, ← E0, ← Ei]
      linear_combination pairingSign R (pp 0) * h3
    · have hJp : Joined Tp.1.1 (a j (endParam false, 0)) (a j (endParam true, 0)) := by
        rw [hB]
        exact hpar.joined_of_mem_arc ⟨_, endParam_mem_bandRect false h0, rfl⟩
          ⟨_, endParam_mem_bandRect true h0, rfl⟩
      have e1 := hpart hpp3 (ε₁ := (j, false)) (ε₂ := (j, true)) (by simp) hJp
      have e2 := hpart hp03 (ε₁ := (j, false)) (ε₂ := (j', xor false β)) (by simp [hjj])
        (hD false).1
      have e3 := hpart hpi3 (ε₁ := (j, false)) (ε₂ := (j', xor false !β)) (by simp [hjj])
        (hD false).2
      have n12 : ε.symm (j, true) ≠ ε.symm (j', xor false β) := fun h' =>
        hjj (congrArg Prod.fst (ε.symm.injective h'))
      have n13 : ε.symm (j, true) ≠ ε.symm (j', xor false !β) := fun h' =>
        hjj (congrArg Prod.fst (ε.symm.injective h'))
      have n23 : ε.symm (j', xor false β) ≠ ε.symm (j', xor false !β) := fun h' => by
        have := congrArg Prod.snd (ε.symm.injective h')
        simp at this
      have d1 : pp 0 ≠ p0 0 := fun h' =>
        n12 (by rw [← e1, ← e2, eq_of_involutive_of_apply_eq hpp1 hpp2 hp01 hp02 h'])
      have d2 : pp 0 ≠ pi 0 := fun h' =>
        n13 (by rw [← e1, ← e3, eq_of_involutive_of_apply_eq hpp1 hpp2 hpi1 hpi2 h'])
      have d3 : p0 0 ≠ pi 0 := fun h' =>
        n23 (by rw [← e2, ← e3, eq_of_involutive_of_apply_eq hp01 hp02 hpi1 hpi2 h'])
      rw [hvp, hv0, hvi]
      exact pairingSign_add_of_ne R (hpp1 0) (hp01 0) (hpi1 0) d1 d2 d3
  · have hF0 : ¬∃ e, T0.HasFourEnds x₁ x₂ x₃ e := fun ⟨e, he⟩ =>
      hF ⟨e, (StatedTangle.hasFourEnds_congr he0).2 he⟩
    have hFi : ¬∃ e, Ti.HasFourEnds x₁ x₂ x₃ e := fun ⟨e, he⟩ =>
      hF ⟨e, (StatedTangle.hasFourEnds_congr hei).2 he⟩
    rw [StatedTangle.pairingValue_of_not R hF, StatedTangle.pairingValue_of_not R hF0,
      StatedTangle.pairingValue_of_not R hFi]
    simp

end Value

/-! ### The functional -/

section Functional

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] {x₁ x₂ x₃ : S}

/-- The pairing value as a function on isotopy classes of stated boundary tangles, for three
different points which are isolated in the end locus. -/
def StatedTangle.pairingWeight (hx₁ : connectedComponentIn X x₁ = {x₁})
    (hx₂ : connectedComponentIn X x₂ = {x₂}) (hx₃ : connectedComponentIn X x₃ = {x₃})
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (R : Type*) [CommRing R] :
    StatedTangle.Class I X L → R :=
  Quot.lift (fun T => T.pairingValue x₁ x₂ x₃ R) fun _ _ h =>
    h.pairingValue_eq hx₁ hx₂ hx₃ h12 h13 h23 R

namespace MullerSkein

variable (o : Manifold.Orientation I S) {P : Set S} (hx₁ : connectedComponentIn P x₁ = {x₁})
  (hx₂ : connectedComponentIn P x₂ = {x₂}) (hx₃ : connectedComponentIn P x₃ = {x₃})
  (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) {R : Type*} [CommRing R] {q : Rˣ}

include hx₁ hx₂ hx₃ h12 h13 h23 in
/-- Over a ring where `3 = 0`, at `q = -1`, the pairing value kills every generator of the
submodule of relations of the skein module of a marked surface. -/
theorem linearCombination_pairingWeight (hq : (q : R) = -1) (h3 : (3 : R) = 0)
    {ρ : StatedTangle.Class I P Unit →₀ R} (hρ : ρ ∈ mullerRelators o P R q) :
    Finsupp.linearCombination R (StatedTangle.pairingWeight hx₁ hx₂ hx₃ h12 h13 h23 R) ρ
      = 0 := by
  have hqi : ((q⁻¹ : Rˣ) : R) = -1 := by
    have hqq : q * q = 1 := by
      ext
      rw [Units.val_mul, hq]
      simp
    rw [inv_eq_of_mul_eq_one_left hqq, hq]
  rcases hρ with (⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩
  · refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    rw [hq, hqi]
    have := h.pairingValue_add h12 h13 h23 h3
    change Tp.pairingValue x₁ x₂ x₃ R - -1 * T0.pairingValue x₁ x₂ x₃ R -
      -1 * Ti.pairingValue x₁ x₂ x₃ R = 0
    linear_combination this
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [hq, hqi]
    have := h.pairingValue_eq h12 h13 h23 R
    change T'.pairingValue x₁ x₂ x₃ R + (-1 * -1 + -1 * -1) * T.pairingValue x₁ x₂ x₃ R = 0
    linear_combination this + T.pairingValue x₁ x₂ x₃ R * h3
  · refine (Finsupp.linearCombination_single R
      (v := StatedTangle.pairingWeight hx₁ hx₂ hx₃ h12 h13 h23 R) (1 : R) (Quot.mk _ T')).trans ?_
    rw [one_smul]
    exact h.pairingValue_eq_zero hx₁ hx₂ hx₃ h12 h13 h23 R

/-- The pairing functional on the skein module of a marked surface, over a ring where `3 = 0`,
at `q = -1`, for three different isolated marked points `x₁`, `x₂`, `x₃`: it sends the class of a
tangle to its pairing value. -/
def pairingFunctional (hq : (q : R) = -1) (h3 : (3 : R) = 0) : MullerSkein o P R q →ₗ[R] R :=
  RelatorFunctional.lift (mullerRelators o P R q)
    (StatedTangle.pairingWeight hx₁ hx₂ hx₃ h12 h13 h23 R)
    fun _ hρ => linearCombination_pairingWeight o hx₁ hx₂ hx₃ h12 h13 h23 hq h3 hρ

/-- The value of the pairing functional on the class of a tangle. -/
theorem pairingFunctional_mk (hq : (q : R) = -1) (h3 : (3 : R) = 0)
    (T : StatedTangle I P Unit) :
    pairingFunctional o hx₁ hx₂ hx₃ h12 h13 h23 hq h3 (mk o P R q T) =
      T.pairingValue x₁ x₂ x₃ R := by
  refine (RelatorFunctional.lift_mk_single _ (Quot.mk _ T) 1).trans ?_
  rw [one_mul]
  rfl

end MullerSkein

end Functional

/-! ### The two stacks of two arcs with a common end point -/

section Stack

variable {x₁ x₂ x₃ : S}

/-- The end points of a stack are the end points of its two layers. -/
theorem StatedTangle.endPoints_stack (T₁ T₂ : StatedTangle I X L) :
    (T₁.stack T₂).endPoints =
      Prod.map id Height.up '' T₁.endPoints ∪ Prod.map id Height.down '' T₂.endPoints := by
  ext p
  constructor
  · rintro ⟨l, ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · exact Or.inl ⟨y, ⟨l, hy⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨l, hy⟩, rfl⟩
  · rintro (⟨y, ⟨l, hy⟩, rfl⟩ | ⟨y, ⟨l, hy⟩, rfl⟩)
    · exact ⟨l, Or.inl ⟨y, hy, rfl⟩⟩
    · exact ⟨l, Or.inr ⟨y, hy, rfl⟩⟩

/-- A tangle whose end points form four compact connected sets, over `x₁`, over `x₂`, and two
over `x₃` with the first above the second, has these four ends. -/
theorem StatedTangle.hasFourEnds_of_union {T : StatedTangle I X L} {G₀ G₁ G₂ G₃ : Set (S × ℝ)}
    (hend : T.endPoints = G₀ ∪ G₁ ∪ G₂ ∪ G₃)
    (h₀ : IsCompact G₀ ∧ IsConnected G₀ ∧ ∀ y ∈ G₀, y.1 = x₁)
    (h₁ : IsCompact G₁ ∧ IsConnected G₁ ∧ ∀ y ∈ G₁, y.1 = x₂)
    (h₂ : IsCompact G₂ ∧ IsConnected G₂ ∧ ∀ y ∈ G₂, y.1 = x₃)
    (h₃ : IsCompact G₃ ∧ IsConnected G₃ ∧ ∀ y ∈ G₃, y.1 = x₃)
    (hlt : ∀ y ∈ G₂, ∀ y' ∈ G₃, y'.2 < y.2) :
    T.HasFourEnds x₁ x₂ x₃ ![G₀, G₁, G₂, G₃] := by
  refine ⟨?_, ?_, ?_, hlt⟩
  · rw [hend]
    ext p
    constructor
    · rintro (((h | h) | h) | h)
      exacts [mem_iUnion.2 ⟨0, h⟩, mem_iUnion.2 ⟨1, h⟩, mem_iUnion.2 ⟨2, h⟩, mem_iUnion.2 ⟨3, h⟩]
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      fin_cases k
      exacts [Or.inl (Or.inl (Or.inl hk)), Or.inl (Or.inl (Or.inr hk)), Or.inl (Or.inr hk),
        Or.inr hk]
  · intro k
    fin_cases k
    exacts [⟨h₀.1, h₀.2.1⟩, ⟨h₁.1, h₁.2.1⟩, ⟨h₂.1, h₂.2.1⟩, ⟨h₃.1, h₃.2.1⟩]
  · intro k
    fin_cases k
    exacts [h₀.2.2, h₁.2.2, h₂.2.2, h₃.2.2]

variable [T2Space S]

/-- **The pairing values of the two stacks of two arcs with a common end point.**  Let the
tangle `A` have one component with two ends, from `x₁` to `x₃`, and the tangle `B` one component
with two ends, from `x₂` to `x₃`, the three points being different.  Then the pairing value of
`A` stacked above `B` is `1`, and the pairing value of `B` stacked above `A` is `-1`: the end
over `x₁` belongs to `A`, and the end of `A` over `x₃` is the higher one in the first stack and
the lower one in the second. -/
theorem StatedTangle.pairingValue_stack {A B : StatedTangle I X L} {n n' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I X c (fun _ : Fin 1 => a))
    (hA : A.1.1 = bandSystemSet c (fun _ : Fin 1 => a))
    (hb : IsTangleParam I X c' (fun _ : Fin 1 => b))
    (hB : B.1.1 = bandSystemSet c' (fun _ : Fin 1 => b))
    (ha0 : (a (0, 0)).1 = x₁) (ha1 : (a (1, 0)).1 = x₃) (hb0 : (b (0, 0)).1 = x₂)
    (hb1 : (b (1, 0)).1 = x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (R : Type*) [CommRing R] :
    (A.stack B).pairingValue x₁ x₂ x₃ R = 1 ∧ (B.stack A).pairingValue x₁ x₂ x₃ R = -1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hU : Continuous (Prod.map (id : S → S) Height.up) :=
    continuous_id.prodMap Height.contDiff_up.continuous
  have hD : Continuous (Prod.map (id : S → S) Height.down) :=
    continuous_id.prodMap Height.contDiff_down.continuous
  -- the two ends of each arc
  have hends : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ}
      {A : StatedTangle I X L}, IsTangleParam I X c (fun _ : Fin 1 => a) →
      A.1.1 = bandSystemSet c (fun _ : Fin 1 => a) →
      A.endPoints = endSegment (fun _ : Fin 1 => a) (0, false) ∪
        endSegment (fun _ : Fin 1 => a) (0, true) := by
    intro n c a A ha hA
    ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst ha hA]
    constructor
    · rintro ⟨⟨i, β⟩, hp⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases β
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨_, hp⟩
      · exact ⟨_, hp⟩
  have hseg : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ},
      IsTangleParam I X c (fun _ : Fin 1 => a) → ∀ (F : S × ℝ → S × ℝ), Continuous F →
      (∀ y, (F y).1 = y.1) → ∀ β : Bool,
      IsCompact (F '' endSegment (fun _ : Fin 1 => a) (0, β)) ∧
        IsConnected (F '' endSegment (fun _ : Fin 1 => a) (0, β)) ∧
        ∀ y ∈ F '' endSegment (fun _ : Fin 1 => a) (0, β), y.1 = (a (endParam β, 0)).1 := by
    intro n c a ha F hF hF1 β
    refine ⟨(ha.isCompact_endSegment (0, β)).image hF, ?_, ?_⟩
    · have hcon : IsConnected (endSegment (fun _ : Fin 1 => a) (0, β)) :=
        ⟨⟨_, 0, h0, rfl⟩, ha.isPreconnected_endSegment (0, β)⟩
      exact hcon.image F hF.continuousOn
    · rintro _ ⟨y, hy, rfl⟩
      rw [hF1]
      exact ha.fst_eq_of_mem_endSegment hy
  -- an arc joins its two ends inside each layer of a stack
  have hjoin : ∀ {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : ℝ × ℝ → S × ℝ}
      {A : StatedTangle I X L}, IsTangleParam I X c (fun _ : Fin 1 => a) →
      A.1.1 = bandSystemSet c (fun _ : Fin 1 => a) → ∀ (F : S × ℝ → S × ℝ), Continuous F →
      ∀ T : StatedTangle I X L, F '' A.1.1 ⊆ T.1.1 →
      T.EndsJoined (F '' endSegment (fun _ : Fin 1 => a) (0, false))
        (F '' endSegment (fun _ : Fin 1 => a) (0, true)) := by
    intro n c a A ha hA F hF T hT
    have m0 : a (endParam false, 0) ∈ endSegment (fun _ : Fin 1 => a) (0, false) :=
      ⟨0, h0, rfl⟩
    have m1 : a (endParam true, 0) ∈ endSegment (fun _ : Fin 1 => a) (0, true) := ⟨0, h0, rfl⟩
    refine ⟨_, mem_image_of_mem F m0, _, mem_image_of_mem F m1, ?_⟩
    refine Joined.of_isPreconnected
      ((ha.isPreconnected_strip 0 le_rfl le_rfl).image F hF.continuousOn) ?_
      (mem_image_of_mem F ⟨_, endParam_mem_bandRect false h0, rfl⟩)
      (mem_image_of_mem F ⟨_, endParam_mem_bandRect true h0, rfl⟩)
    refine (image_mono ?_).trans hT
    rw [hA]
    exact strip_subset_bandSystemSet c _ 0 le_rfl le_rfl
  have hUD : ∀ y ∈ Prod.map (id : S → S) Height.up '' (univ : Set (S × ℝ)),
      ∀ y' ∈ Prod.map (id : S → S) Height.down '' (univ : Set (S × ℝ)), y'.2 < y.2 := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩
    exact (Height.down_neg y'.2).trans (Height.up_pos y.2)
  have hsubU : ∀ G : Set (S × ℝ), Prod.map (id : S → S) Height.up '' G ⊆
      Prod.map (id : S → S) Height.up '' univ := fun G => image_mono (subset_univ G)
  have hsubD : ∀ G : Set (S × ℝ), Prod.map (id : S → S) Height.down '' G ⊆
      Prod.map (id : S → S) Height.down '' univ := fun G => image_mono (subset_univ G)
  constructor
  · have hF : (A.stack B).HasFourEnds x₁ x₂ x₃
        ![Prod.map id Height.up '' endSegment (fun _ : Fin 1 => a) (0, false),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => b) (0, false),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => a) (0, true),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => b) (0, true)] := by
      refine StatedTangle.hasFourEnds_of_union ?_ (ha0 ▸ hseg ha _ hU (fun _ => rfl) false)
        (hb0 ▸ hseg hb _ hD (fun _ => rfl) false) (ha1 ▸ hseg ha _ hU (fun _ => rfl) true)
        (hb1 ▸ hseg hb _ hD (fun _ => rfl) true)
        (fun y hy y' hy' => hUD y (hsubU _ hy) y' (hsubD _ hy'))
      rw [StatedTangle.endPoints_stack, hends ha hA, hends hb hB, image_union, image_union]
      ext p
      simp only [mem_union]
      tauto
    have hj := hjoin ha hA _ hU (A.stack B) subset_union_left
    rw [hF.pairingValue_eq h12 h13 h23 R (k := 2) (by decide) hj]
    simp [pairingSign]
  · have hF : (B.stack A).HasFourEnds x₁ x₂ x₃
        ![Prod.map id Height.down '' endSegment (fun _ : Fin 1 => a) (0, false),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => b) (0, false),
          Prod.map id Height.up '' endSegment (fun _ : Fin 1 => b) (0, true),
          Prod.map id Height.down '' endSegment (fun _ : Fin 1 => a) (0, true)] := by
      refine StatedTangle.hasFourEnds_of_union ?_ (ha0 ▸ hseg ha _ hD (fun _ => rfl) false)
        (hb0 ▸ hseg hb _ hU (fun _ => rfl) false) (hb1 ▸ hseg hb _ hU (fun _ => rfl) true)
        (ha1 ▸ hseg ha _ hD (fun _ => rfl) true)
        (fun y hy y' hy' => hUD y (hsubU _ hy) y' (hsubD _ hy'))
      rw [StatedTangle.endPoints_stack, hends ha hA, hends hb hB, image_union, image_union]
      ext p
      simp only [mem_union]
      tauto
    have hj := hjoin ha hA _ hD (B.stack A) subset_union_right
    rw [hF.pairingValue_eq h12 h13 h23 R (k := 3) (by decide) hj]
    simp [pairingSign]

/-- **The two stacks of two arcs with a common end point have different classes** in the skein
module of a marked surface, over a nontrivial ring where `3 = 0`, at `q = -1`.  Here the tangle
`A` has one component with two ends, from `x₁` to `x₃`, and the tangle `B` one component with two
ends, from `x₂` to `x₃`, for three different isolated marked points. -/
theorem MullerSkein.mk_stack_ne_mk_stack_swap [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {P : Set S} {A B : StatedTangle I P Unit} {n n' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I P c (fun _ : Fin 1 => a))
    (hA : A.1.1 = bandSystemSet c (fun _ : Fin 1 => a))
    (hb : IsTangleParam I P c' (fun _ : Fin 1 => b))
    (hB : B.1.1 = bandSystemSet c' (fun _ : Fin 1 => b))
    (ha0 : (a (0, 0)).1 = x₁) (ha1 : (a (1, 0)).1 = x₃) (hb0 : (b (0, 0)).1 = x₂)
    (hb1 : (b (1, 0)).1 = x₃) (hx₁ : connectedComponentIn P x₁ = {x₁})
    (hx₂ : connectedComponentIn P x₂ = {x₂}) (hx₃ : connectedComponentIn P x₃ = {x₃})
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) {R : Type*} [CommRing R] [Nontrivial R]
    {q : Rˣ} (hq : (q : R) = -1) (h3 : (3 : R) = 0) :
    MullerSkein.mk o P R q (A.stack B) ≠ MullerSkein.mk o P R q (B.stack A) := by
  intro h
  have h' := congrArg (MullerSkein.pairingFunctional o hx₁ hx₂ hx₃ h12 h13 h23 hq h3) h
  obtain ⟨v1, v2⟩ := StatedTangle.pairingValue_stack ha hA hb hB ha0 ha1 hb0 hb1 h12 h13 h23 R
  rw [MullerSkein.pairingFunctional_mk, MullerSkein.pairingFunctional_mk, v1, v2] at h'
  have : (1 : R) = 0 := by linear_combination h3 - h'
  exact one_ne_zero this

end Stack

end Skein
