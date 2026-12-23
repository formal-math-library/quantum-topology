/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PeriodicQuotientCode
import Canon.Lemmas.StandardForms.PeriodicCongruence.Circles

/-!
# The code of the quotient of a periodic diagram of any order

A plane diagram with a symmetry of order `q`, not necessarily prime, projected onto a plane diagram
by a map whose fibres are the orbits has a code that is a cyclic covering of that of the second,
if every component without crossings is carried to itself or has an orbit of `q` components.  This
is `Diagram.PD.IsMarking.exists_cyclicCover` with that hypothesis in place of the primality.

## Main results

* `StandardForms.PeriodicCongruence.natCard_add_fixed`: counting the orbits.
* `StandardForms.PeriodicCongruence.exists_cyclicCover`: the covering.
-/

open Diagram Diagram.PD

namespace StandardForms.PeriodicCongruence

/-- Points, with `q - 1` times the fixed ones, are `q` times the orbits of a map of order `q` all of
whose orbits have one or `q` points. -/
theorem natCard_add_fixed {X Y : Type*} [Finite X] [Finite Y] {q : ℕ} (hq : 0 < q) {σ : X → X}
    {f : X → Y} (hσ : ∀ x, σ^[q] x = x) (hf : Function.Surjective f) (hfσ : ∀ x, f (σ x) = f x)
    (hfib : ∀ x y, f x = f y → ∃ k, σ^[k] x = y)
    (hX : ∀ x m, σ^[m] x = x → σ x = x ∨ q ∣ m) :
    Nat.card X + (q - 1) * Nat.card {x // σ x = x} = q * Nat.card Y := by
  have h := natCard_quotient_add_fixed (α := @id X) (τ := @id X) (α' := @id Y) (τ' := @id Y)
    (σ := σ) (π := f) hq (fun _ => rfl) (fun _ => rfl) hσ (fun _ => rfl) (fun _ => rfl) hf hfσ
    hfib fun x m e => (hX x m (eq_of_circleSetoid_id e)).imp_left fun (hx : σ x = x) => by
      rw [hx]
  have eX : Function.Bijective (Quotient.mk (StateCircles.circleSetoid (@id X) id)) :=
    ⟨fun a b h => eq_of_circleSetoid_id (Quotient.exact h), Quotient.mk_surjective⟩
  have eY : Function.Bijective (Quotient.mk (StateCircles.circleSetoid (@id Y) id)) :=
    ⟨fun a b h => eq_of_circleSetoid_id (Quotient.exact h), Quotient.mk_surjective⟩
  have hfix : ∀ x, (∃ d, (⟦d⟧ : Quotient (StateCircles.circleSetoid (@id X) id)) = ⟦x⟧ ∧
      (⟦σ d⟧ : Quotient (StateCircles.circleSetoid (@id X) id)) = ⟦x⟧) ↔ σ x = x :=
    fun x => ⟨fun ⟨d, hd, hd'⟩ => by obtain rfl := eX.1 hd; exact eX.1 hd',
      fun hx => ⟨x, rfl, congrArg _ hx⟩⟩
  rw [StateCircles.numCircles, StateCircles.numCircles,
    ← Nat.card_congr (Equiv.ofBijective _ eX), ← Nat.card_congr (Equiv.ofBijective _ eY),
    ← Nat.card_congr ((Equiv.ofBijective _ eX).subtypeEquiv fun x => (hfix x).symm)] at h
  exact h

variable {k k' q : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k'} {par' : P'.Dart → ℝ}

/-- **The code of a periodic diagram covers the code of its quotient, for a symmetry of any
order `q`**, if only the multiples of `q` bring a point of the diagram back, and a component without
crossings that a power of the symmetry brings back is carried to itself or the exponent is a
multiple of `q`.  The symmetry `R` acts on the components by `π` and on the parameters by `φ`; the
projection `F` is `κ` on the components and `ψ` on the parameters.  The covering keeps directions
and lies over the two maps. -/
theorem exists_cyclicCover (hq1 : 1 < q) (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par')
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hR : ∀ u v, 0 < planeDet (R u) (R v) ↔ 0 < planeDet u v)
    (hover : ∀ i t, D.IsOver (π i) (φ i t) ↔ D.IsOver i t)
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hRp : (⇑R)^[q] = id) (hfix : ∀ m i t, (⇑R)^[m] (D i t) = D i t → q ∣ m) (hπ : π ^ q = 1)
    (hX : ∀ i, (∀ t, D i t ∉ D.crossings) → ∀ m, (⇑π)^[m] i = i → π i = i ∨ q ∣ m)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hFR : ∀ x, F (R x) = F x)
    (κ : Fin k → Fin k') (hκ : Function.Surjective κ) (hκπ : ∀ i, κ (π i) = κ i)
    (hκfib : ∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j)
    (ψ : Fin k → ℝ → ℝ) (hF : ∀ i t, F (D i t) = D' (κ i) (ψ i t))
    (hψ : ∀ i, Continuous (ψ i)) (hψmono : ∀ i, StrictMono (ψ i))
    (hψper : ∀ i, ∃ n : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + n * (2 * Real.pi))
    (hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings)
    (hloop : ∀ i, (∀ t, D' (κ i) t ∉ D'.crossings) ↔ ∀ t, D i t ∉ D.crossings)
    (hsurj : D'.crossings ⊆ F '' D.crossings)
    (hfib : ∀ x ∈ D.crossings, ∀ y ∈ D.crossings, F x = F y → ∃ m, (⇑R)^[m] x = y)
    (hover' : ∀ i t, D'.IsOver (κ i) (ψ i t) ↔ D.IsOver i t)
    (hdet : ∀ i j s t, D i s = D j t →
      (0 < planeDet (deriv (D' (κ i)) (ψ i s)) (deriv (D' (κ j)) (ψ j t)) ↔
        0 < planeDet (deriv (D i) s) (deriv (D j) t))) :
    ∃ C : CyclicCover P P' q, (∀ d, o'.out (C.proj d) = o.out d) ∧
      (∀ d, R (D (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
        D (comp (d.1, 0)) (par (d.1, 0))) ∧
      (∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d)) (par' (C.proj d))) ∧
      C.fixedLoops = Nat.card {i : {i : Fin k // ∀ t, D i t ∉ D.crossings} // π i.1 = i.1} := by
  classical
  obtain ⟨e, r, hiso, hout, hep, -, hpt⟩ :=
    h.exists_periodic_relabelling hD hR hover hφ hpos hper hRp fun i t hit =>
      hq1.ne' (Nat.dvd_one.1 (hfix 1 i t hit))
  obtain ⟨-, hedge, hisover⟩ := hiso
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  -- the marking pushed down
  let comp'' : P.Dart → Fin k' := fun d => κ (comp d)
  let par'' : P.Dart → ℝ := fun d => ψ (comp d) (par d)
  have g1 : ∀ d, comp'' (P.opp d) = comp'' d ∧ par'' (P.opp d) = par'' d := fun d =>
    ⟨congrArg κ (h1 d).1, by simp only [par'', (h1 d).1, (h1 d).2]⟩
  have g2 : ∀ c, D' (comp'' (c, 0)) (par'' (c, 0)) = D' (comp'' (c, 1)) (par'' (c, 1)) ∧
      ¬ SameParam (comp'' (c, 0)) (comp'' (c, 1)) (par'' (c, 0)) (par'' (c, 1)) := by
    intro c
    refine ⟨(hF _ _).symm.trans ((congrArg F (h2 c).1).trans (hF _ _)), fun hs => ?_⟩
    have e0 : ∀ u : EuclideanSpace ℝ (Fin 2), planeDet u u = 0 := fun u => by
      simp [planeDet]; ring
    have a := hdet _ _ _ _ (h2 c).1
    have b := hdet _ _ _ _ (h2 c).1.symm
    have hd := D'.deriv_eq_of_sameParam hs
    simp only [comp'', par''] at hd
    rw [hd, e0] at a b
    have hne := D.planeDet_deriv_ne_zero (h2 c).1 (h2 c).2
    have hsw := planeDet_swap (deriv (D (comp (c, 0))) (par (c, 0)))
      (deriv (D (comp (c, 1))) (par (c, 1)))
    simp only [lt_irrefl, false_iff, not_lt] at a b
    exact hne (le_antisymm a (by linarith))
  have g4 : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D' (comp'' (c, 0))) (par'' (c, 0)))
        (deriv (D' (comp'' (c, 1))) (par'' (c, 1))) := fun c =>
    (h4 c).trans (hdet _ _ _ _ (h2 c).1).symm
  have g5 : Set.MapsTo (fun c => D' (comp'' (c, 0)) (par'' (c, 0))) Set.univ D'.crossings :=
    fun c hc => (hcross _ _).2 (h5.mapsTo hc)
  have g6 : ∀ d, o.out d = true → ∃ δ > 0,
      SameParam (comp'' (P.edge d)) (comp'' d) (par'' (P.edge d)) (par'' d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D' (comp'' d) (par'' d + θ) ∉ D'.crossings := by
    intro d hd
    obtain ⟨δ, hδ, ⟨hc, m, hm⟩, hno⟩ := h6 d hd
    refine ⟨ψ (comp d) (par d + δ) - ψ (comp d) (par d), sub_pos.2 (hψmono _ (by linarith)),
      ?_, fun θ hθ => ?_⟩
    · obtain ⟨n, hn⟩ := hψper (comp d)
      refine ⟨congrArg κ hc, m * n, ?_⟩
      have hz : ∀ (j : ℤ) t, ψ (comp d) (t + j * (2 * Real.pi)) =
          ψ (comp d) t + (j * n : ℤ) * (2 * Real.pi) := by
        intro j
        induction j using Int.induction_on with
        | zero => intro t; simp
        | succ a ih =>
          intro t
          push_cast at ih ⊢
          rw [add_mul, one_mul, ← add_assoc, hn, ih]
          ring
        | pred a ih =>
          intro t
          have h := hn (t + ((-a : ℤ) - 1 : ℤ) * (2 * Real.pi))
          push_cast at ih h ⊢
          rw [show t + (-(a : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            t + -(a : ℝ) * (2 * Real.pi) by ring, ih] at h
          linarith
      have hm' : par d + δ = par (P.edge d) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      simp only [par'']
      rw [add_sub_cancel, hc, hm', hz]
      push_cast
      ring
    · obtain ⟨x, hx, hxe⟩ : ψ (comp d) (par d) + θ ∈
          ψ (comp d) '' Set.Ioo (par d) (par d + δ) :=
        intermediate_value_Ioo (by linarith) (hψ _).continuousOn
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      show D' (κ (comp d)) (ψ (comp d) (par d) + θ) ∉ _
      rw [← hxe, hcross, show x = par d + (x - par d) by ring]
      exact hno _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- partners downstairs
  choose f hfs hfo using
    fun d => marking_exists_partner (o := o) (o' := o') g2 g1 g5 h1' h2' h5' d
  have huniq : ∀ d (d' : P'.Dart), SameParam (comp'' d) (comp' d') (par'' d) (par' d') →
      o.out d = o'.out d' → f d = d' := fun d d' hs ho =>
    marking_injective (o := o') h1' h2' h5' ((hfs d).symm.trans hs) ((hfo d).symm.trans ho)
  have frot : ∀ d, f (P.rot d) = P'.rot (f d) := by
    rintro ⟨c, a⟩
    have hh := marking_partner_rot (o := o) (o' := o') g1 g2 g4 h1' h2' h4'
      (c' := (f (c, a)).1) (a' := (f (c, a)).2) (hfs (c, a)) (hfo (c, a))
    exact huniq _ _ hh.1 hh.2
  have fedge : ∀ d, f (P.edge d) = P'.edge (f d) := by
    intro d
    by_cases hd : o.out d = true
    · have hh := marking_partner_edge g1 g2 g5 g6 h1' h2' h5'.mapsTo h6' (hfs d) (hfo d) hd
      exact huniq _ _ hh.1 hh.2
    · have hd' : o.out (P.edge d) = true := by rw [o.out_edge]; simpa using hd
      have hh := marking_partner_edge g1 g2 g5 g6 h1' h2' h5'.mapsTo h6' (hfs _) (hfo _) hd'
      rw [P.edge_edge] at hh
      rw [huniq _ _ hh.1 hh.2, P'.edge_edge]
  have fover : ∀ d, P'.isOver (f d) = P.isOver d := fun d => by
    rw [Bool.eq_iff_iff, marking_isOver_iff h1' h2' h3', marking_isOver_iff h1 h2 h3,
      ← D'.over_iff_of_sameParam (hfs d), hover']
  have fpt : ∀ d, F (D (comp (d.1, 0)) (par (d.1, 0))) =
      D' (comp' ((f d).1, 0)) (par' ((f d).1, 0)) := fun d => by
    rw [← marking_point h1 h2 d.1 d.2, ← marking_point h1' h2' (f d).1 (f d).2, hF]
    exact D'.apply_eq_of_sameParam (hfs d)
  have fcr : ∀ d d', F (D (comp (d.1, 0)) (par (d.1, 0))) = F (D (comp (d'.1, 0)) (par (d'.1, 0))) →
      P.isOver d = P.isOver d' → o.out d = o.out d' → f d = f d' := fun d d' hF' hv ho => by
    refine eq_of_isOver_of_out o' ?_ (by rw [fover, fover, hv]) (by rw [← hfo, ← hfo, ho])
    exact h5'.injOn (Set.mem_univ _) (Set.mem_univ _) ((fpt d).symm.trans (hF'.trans (fpt d')))
  -- the symmetry on darts
  let g : P.Dart → P.Dart := fun d => (e d.1, d.2 + r d.1)
  have gq : ∀ d, F (D (comp ((g d).1, 0)) (par ((g d).1, 0))) =
      F (D (comp (d.1, 0)) (par (d.1, 0))) := fun d => by rw [← hpt d.1, hFR]
  have gv : ∀ d, P.isOver (g d) = P.isOver d := fun d => hisover d.1 d.2
  have go : ∀ d, o.out (g d) = o.out d := fun d => hout d.1 d.2
  have giter : ∀ m d, ((g^[m]) d).1 = (e ^ m : Equiv.Perm P.Crossing) d.1 ∧
      P.isOver (g^[m] d) = P.isOver d ∧ o.out (g^[m] d) = o.out d := by
    intro m
    induction m with
    | zero => exact fun d => ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro d
      obtain ⟨a, b, c⟩ := ih d
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← a]
      exact ⟨rfl, (gv _).trans b, (go _).trans c⟩
  have gp : ∀ d, g^[q] d = d := fun d => by
    obtain ⟨a, b, c⟩ := giter q d
    exact eq_of_isOver_of_out o (by rw [a, hep]; rfl) b c
  have hRiter : ∀ (m : ℕ) c, (⇑R)^[m] (D (comp ((e ^ m : Equiv.Perm P.Crossing) c, 0))
      (par ((e ^ m : Equiv.Perm P.Crossing) c, 0))) = D (comp (c, 0)) (par (c, 0)) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ', Function.comp_apply, pow_succ, Equiv.Perm.mul_apply, ih, hpt]
  have fsurj : Function.Surjective f := by
    rintro ⟨c', a'⟩
    obtain ⟨x, hx, hxq⟩ := hsurj (h5'.mapsTo (Set.mem_univ c'))
    obtain ⟨c, -, rfl⟩ := h5.surjOn hx
    have hc : (f (c, 0)).1 = c' := h5'.injOn (Set.mem_univ _) (Set.mem_univ _)
      ((fpt (c, 0)).symm.trans hxq)
    refine ⟨(c, a' - (f (c, 0)).2), ?_⟩
    have hrot : ∀ i : ℕ, f (c, (i : ZMod 4)) = (c', (f (c, 0)).2 + i) := fun i => by
      induction i with
      | zero => simp [← hc]
      | succ i ih =>
        have := frot (c, (i : ZMod 4))
        rw [ih] at this
        simpa [rot, add_assoc] using this
    have := hrot (a' - (f (c, 0)).2).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  have ffib : ∀ d d', f d = f d' → ∃ m, g^[m] d = d' := by
    intro d d' hf
    have hF' : F (D (comp (d'.1, 0)) (par (d'.1, 0))) = F (D (comp (d.1, 0)) (par (d.1, 0))) := by
      rw [fpt, fpt, hf]
    obtain ⟨m, hm⟩ := hfib _ (h5.mapsTo (Set.mem_univ _)) _ (h5.mapsTo (Set.mem_univ _)) hF'
    refine ⟨m, eq_of_isOver_of_out o ?_ ?_ ?_⟩
    · rw [(giter m d).1]
      refine h5.injOn (Set.mem_univ _) (Set.mem_univ _) ((R.injective.iterate m) ?_)
      rw [hRiter, hm]
    · rw [(giter m d).2.1, ← fover d, hf, fover]
    · rw [(giter m d).2.2, hfo d, hf, ← hfo]
  -- the components without crossings
  let X := {i : Fin k // ∀ t, D i t ∉ D.crossings}
  let Y := {i : Fin k' // ∀ t, D' i t ∉ D'.crossings}
  have hπX : ∀ i, (∀ t, D i t ∉ D.crossings) → ∀ t, D (π i) t ∉ D.crossings := fun i hi =>
    (hloop (π i)).1 (by rw [hκπ]; exact (hloop i).2 hi)
  let σX : X → X := fun i => ⟨π i.1, hπX i.1 i.2⟩
  let fX : X → Y := fun i => ⟨κ i.1, (hloop i.1).2 i.2⟩
  have hσval : ∀ m (i : X), ((σX^[m]) i).1 = (⇑π)^[m] i.1 := fun m i =>
    Function.Semiconj.iterate_right (f := Subtype.val) (ga := σX) (gb := ⇑π) (fun _ => rfl) m i
  have hXfib : ∀ i j, fX i = fX j → ∃ m, σX^[m] i = j := fun i j hij =>
    (hκfib _ _ (congrArg Subtype.val hij)).imp fun m hm => Subtype.ext ((hσval m i).trans hm)
  have hL := natCard_add_fixed (Nat.zero_lt_of_lt hq1) (σ := σX) (f := fX)
    (fun i => Subtype.ext (by rw [hσval, Equiv.Perm.iterate_eq_pow, hπ]; rfl))
    (fun ⟨j, hj⟩ => by
      obtain ⟨i, rfl⟩ := hκ j
      exact ⟨⟨i, (hloop i).1 hj⟩, rfl⟩)
    (fun i => Subtype.ext (hκπ i.1)) hXfib
    (fun i m hm => (hX i.1 i.2 m ((hσval m i).symm.trans (congrArg Subtype.val hm))).imp_left
      fun e => Subtype.ext e)
  refine ⟨{
    deck := g
    proj := f
    deck_iterate_eq_iff := fun m d => by
      refine ⟨fun hm => ?_, fun ⟨j, hj⟩ => hj ▸ Function.IsPeriodicPt.mul_const (gp d) j⟩
      have hd := hRiter m d.1
      rw [← (giter m d).1, hm] at hd
      exact hfix m _ _ hd
    deck_edge := fun d => (hedge d.1 d.2).symm
    deck_rot := fun d => Prod.ext rfl (add_right_comm _ _ _)
    proj_edge := fedge
    proj_rot := frot
    proj_isOver := fover
    proj_surjective := fsurj
    proj_deck := fun d => fcr _ _ (gq d) (gv d) (go d)
    exists_iterate := ffib
    fixedLoops := Nat.card {i : X // σX i = i}
    fixedLoops_le := (natCard_fixed_le hXfib).trans_eq h7'.symm
    loops_add := by rw [h7, h7']; exact hL }, fun d => (hfo d).symm, fun d => hpt d.1, hfs,
    Nat.card_congr (Equiv.subtypeEquivRight fun i => Subtype.ext_iff)⟩

end StandardForms.PeriodicCongruence
