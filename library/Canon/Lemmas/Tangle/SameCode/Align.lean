/-
Two tangles with one code, parametrised alike.
-/
import Canon.Lemmas.Analysis.PointOrder
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.SameCode.Course
import Canon.Lemmas.Tangle.SameCode.OfCode
import Canon.Lemmas.Tangle.SameCode.StandardEnds

/-!
# Aligning two tangles with one code

Two tangles with one code pass through the crossings in the same order.  After a numbering of the
components and changes of parameter they pass through them at the same times.

## Main results

* `TangleB.exists_perm_apply_eq`: two maps with the same fibres to a finite set differ by a
  permutation.
* `TangleB.RawPD.IsMarking.exists_numbering`: the numbering of the components.
* `TangleB.RawPD.IsMarking.eventually_exists_arc`, `TangleB.RawPD.IsMarking.exists_circle`: the
  changes of parameter.
* `TangleB.RawPD.IsMarking.exists_aligned`: the two tangles aligned.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace TangleB

/-- Two maps of one set to a finite set with the same fibres differ by a permutation. -/
theorem exists_perm_apply_eq {D α : Type*} [Finite α] {f g : D → α}
    (h : ∀ d e, f d = f e ↔ g d = g e) : ∃ σ : Equiv.Perm α, ∀ d, σ (f d) = g d := by
  classical
  let F : range f → range g := fun x => ⟨g x.2.choose, mem_range_self _⟩
  have hF : ∀ d, (F ⟨f d, d, rfl⟩ : α) = g d := fun d =>
    (h _ _).1 (⟨d, rfl⟩ : ∃ e, f e = f d).choose_spec
  have hb : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, d, rfl⟩ ⟨_, e, rfl⟩ hde
      have := congrArg Subtype.val hde
      rw [hF, hF] at this
      exact Subtype.ext ((h _ _).2 this)
    · rintro ⟨_, d, rfl⟩
      exact ⟨⟨f d, d, rfl⟩, Subtype.ext (hF d)⟩
  refine ⟨(Equiv.ofBijective F hb).extendSubtype, fun d => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨d, rfl⟩]
  exact hF d

namespace RawPD.IsMarking

variable {a b k l : ℕ} {P : RawPD a b} {o : P.Orientation} {S R : TangleB k l}
  {comp comp' : P.Dart → Fin k ⊕ Fin l} {par par' : P.Dart → ℝ} {d e : P.Dart} {ε : ℝ}

/-- The two ends of an arc of the code lie on one component. -/
theorem comp_edge (hm : P.IsMarking o S comp par) (d : P.Dart) : comp (P.edge d) = comp d := by
  cases ho : o.out d
  · obtain ⟨-, -, hc, -⟩ := hm.exists_edge (d := P.edge d) (by rw [o.out_edge, ho]; rfl)
    rw [← hc, P.edge_edge]
  · obtain ⟨-, -, hc, -⟩ := hm.exists_edge ho
    exact hc

/-- Every component with a dart has a base dart. -/
theorem exists_isBase_of_dart (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (d : P.Dart) : ∃ e, IsBase o comp e ∧ comp e = comp d ∧ comp' e = comp' d := by
  -- a leaving dart of the same arc
  obtain ⟨f, hf, hc, hc'⟩ : ∃ f, o.out f = true ∧ comp f = comp d ∧ comp' f = comp' d := by
    cases ho : o.out d
    · exact ⟨P.edge d, by rw [o.out_edge, ho]; rfl, hm.comp_edge d, hm'.comp_edge d⟩
    · exact ⟨d, ho, rfl, rfl⟩
  rcases hx : comp f with i | j
  · obtain ⟨p, hp, hi⟩ := hm.exists_isBase i
    have h := hx.trans hi.symm
    exact ⟨_, hp, h.symm.trans hc, (hm.comp_eq_comp hm' hp hf h).symm.trans hc'⟩
  · exact ⟨f, ⟨hf, fun i hi => absurd (hx.symm.trans hi) (by simp)⟩, hc, hc'⟩

/-- Darts on one component of a tangle are on one component of every other tangle with the same
code. -/
theorem comp_eq_iff (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (d e : P.Dart) : comp d = comp e ↔ comp' d = comp' e := by
  suffices key : ∀ {S R : TangleB k l} {comp comp' : P.Dart → Fin k ⊕ Fin l}
      {par par' : P.Dart → ℝ}, P.IsMarking o S comp par → P.IsMarking o R comp' par' →
        comp d = comp e → comp' d = comp' e from
    ⟨key hm hm', key hm' hm⟩
  intro S R comp comp' par par' hm hm' h
  obtain ⟨f, hf, h1, h1'⟩ := hm.exists_isBase_of_dart hm' d
  obtain ⟨g, hg, h2, h2'⟩ := hm.exists_isBase_of_dart hm' e
  rw [← h1', ← h2']
  exact (hm.comp_eq_comp hm' hf hg.out (h2.trans (h.symm.trans h1.symm))).symm

/-- A dart is on an arc of one tangle when it is on an arc of every other tangle with the same
code. -/
theorem isLeft_comp (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par') {i : Fin k}
    (h : comp d = Sum.inl i) : ∃ j, comp' d = Sum.inl j := by
  obtain ⟨p, hp, hi⟩ := hm.exists_isBase i
  rw [(hm.comp_eq_iff hm' d _).1 (h.trans hi.symm)]
  exact (hm'.par_inr_eq_zero hp.out).1

/-- **The numbering of the components.**  Two tangles with one code have their darts on the same
components, up to a numbering. -/
theorem exists_numbering (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par') :
    ∃ (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)), ∀ d, Sum.map σ τ (comp' d) = comp d := by
  obtain ⟨σ, hσ⟩ := exists_perm_apply_eq (D := {x : P.Dart × Fin k × Fin k //
      comp' x.1 = Sum.inl x.2.1 ∧ comp x.1 = Sum.inl x.2.2}) (f := fun x => x.1.2.1)
    (g := fun x => x.1.2.2) fun x y => by
      have := hm'.comp_eq_iff hm x.1.1 y.1.1
      rwa [x.2.1, x.2.2, y.2.1, y.2.2, Sum.inl.injEq, Sum.inl.injEq] at this
  obtain ⟨τ, hτ⟩ := exists_perm_apply_eq (D := {x : P.Dart × Fin l × Fin l //
      comp' x.1 = Sum.inr x.2.1 ∧ comp x.1 = Sum.inr x.2.2}) (f := fun x => x.1.2.1)
    (g := fun x => x.1.2.2) fun x y => by
      have := hm'.comp_eq_iff hm x.1.1 y.1.1
      rwa [x.2.1, x.2.2, y.2.1, y.2.2, Sum.inr.injEq, Sum.inr.injEq] at this
  refine ⟨σ, τ, fun d => ?_⟩
  rcases h : comp d with i | j <;> rcases h' : comp' d with i' | j'
  · exact congrArg Sum.inl (hσ ⟨(d, i', i), h', h⟩)
  · obtain ⟨q, hq⟩ := hm.isLeft_comp hm' h
    exact absurd (hq.symm.trans h') (by simp)
  · obtain ⟨q, hq⟩ := hm'.isLeft_comp hm h'
    exact absurd (hq.symm.trans h) (by simp)
  · exact congrArg Sum.inr (hτ ⟨(d, j', j), h', h⟩)

/-- The way from a base dart to another dart of its component is between `0` and `1`. -/
theorem wayTo_mem_Ioo (hm : P.IsMarking o S comp par) (hd : IsBase o comp d) (he : o.out e = true)
    (hc : comp e = comp d) (hne : e ≠ d) : wayTo par d e ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => hne (hm.eq_of_wayTo_eq (d := d) he hd.out hc
    (by rw [← h, wayTo, sub_self, Int.fract_zero])), Int.fract_lt_one _⟩

/-- Of the two ends of a strand one leaves; it is at the same place. -/
theorem exists_leaving (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (x : P.Crossing × ZMod 4) : ∃ y, o.out (Sum.inl y) = true ∧
      (comp (Sum.inl y) = comp (Sum.inl x) ∧ par (Sum.inl y) = par (Sum.inl x)) ∧
        par' (Sum.inl y) = par' (Sum.inl x) := by
  cases ho : o.out (Sum.inl x)
  · exact ⟨P.opp x, by rw [o.out_opp, ho]; rfl, hm.1 x, (hm'.1 x).2⟩
  · exact ⟨x, ho, ⟨rfl, rfl⟩, rfl⟩

/-- **The change of parameter of an arc** which takes the crossings of one tangle to those of the
other and does nothing near the ends. -/
theorem eventually_exists_arc (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (i : Fin k) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ δ → φ t = t) ∧ (∀ t, 1 - δ ≤ t → φ t = t) ∧
        ∀ x, comp (Sum.inl x) = Sum.inl i → φ (par (Sum.inl x)) = par' (Sum.inl x) := by
  obtain ⟨p, hp, hi⟩ := hm.exists_isBase i
  have hp' := hm.isBase hm' hp
  let ι := {x : P.Crossing × ZMod 4 // o.out (Sum.inl x) = true ∧
    comp (Sum.inl x) = comp (Sum.inr p)}
  have hc' : ∀ x : ι, comp' (Sum.inl x.1) = comp' (Sum.inr p) := fun x =>
    (hm.comp_eq_iff hm' _ _).1 x.2.2
  have hI : ∀ x : ι, par (Sum.inl x.1) ∈ Ioo (0 : ℝ) 1 := fun x =>
    hm.par_mem_Ioo x.1 (x.2.2.trans hi)
  have hI' : ∀ x : ι, par' (Sum.inl x.1) ∈ Ioo (0 : ℝ) 1 := fun x => by
    obtain ⟨j, hj⟩ := (hm'.par_inr_eq_zero hp.out).1
    exact hm'.par_mem_Ioo x.1 ((hc' x).trans hj)
  have hw : ∀ x : ι, wayTo par (Sum.inr p) (Sum.inl x.1) = par (Sum.inl x.1) := fun x => by
    rw [wayTo, (hm.par_inr_eq_zero hp.out).2, sub_zero]
    exact Int.fract_eq_self.2 ⟨(hI x).1.le, (hI x).2⟩
  have hw' : ∀ x : ι, wayTo par' (Sum.inr p) (Sum.inl x.1) = par' (Sum.inl x.1) := fun x => by
    rw [wayTo, (hm'.par_inr_eq_zero hp.out).2, sub_zero]
    exact Int.fract_eq_self.2 ⟨(hI' x).1.le, (hI' x).2⟩
  filter_upwards [SmoothReparam.eventually_forall_mem_Ioo hI,
    SmoothReparam.eventually_forall_mem_Ioo hI'] with δ h1 h2
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := SmoothReparam.exists_forall_apply_eq (fun x y h => by
    rw [← hw', ← hw']
    rw [← hw, ← hw] at h
    exact hm.wayTo_lt_wayTo hm' hp y.2.1 y.2.2 x.2.1 x.2.2 h) (fun x y h => by
      rw [← hw, ← hw] at h
      rw [hm.eq_of_wayTo_eq x.2.1 y.2.1 (x.2.2.trans y.2.2.symm) h]) h1 h2
  refine ⟨φ, a1, a2, a3, a4, fun x hx => ?_⟩
  obtain ⟨y, hy, ⟨h3, h4⟩, h5⟩ := hm.exists_leaving hm' x
  rw [← h4, ← h5]
  exact a5 ⟨y, hy, h3.trans (hx.trans hi.symm)⟩

/-- **The change of parameter of a closed component** which takes the crossings of one tangle to
those of the other. -/
theorem exists_circle (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (j : Fin l) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ x, comp (Sum.inl x) = Sum.inr j → ∃ n : ℤ, ψ (par (Sum.inl x)) = par' (Sum.inl x) + n := by
  by_cases hj : ∃ x, comp (Sum.inl x) = Sum.inr j
  swap
  · exact ⟨id, contDiff_id, fun t => by simp, fun t => rfl, fun x hx => absurd ⟨x, hx⟩ hj⟩
  obtain ⟨x₀, hx₀⟩ := hj
  obtain ⟨y₀, hy₀, ⟨hc₀, -⟩, -⟩ := hm.exists_leaving hm' x₀
  replace hc₀ := hc₀.trans hx₀
  set d : P.Dart := Sum.inl y₀
  have hd : IsBase o comp d := ⟨hy₀, fun i hi => absurd (hc₀.symm.trans hi) (by simp)⟩
  have hd' := hm.isBase hm' hd
  let ι := {x : P.Crossing × ZMod 4 // (o.out (Sum.inl x) = true ∧ comp (Sum.inl x) = comp d) ∧
    Sum.inl x ≠ d}
  obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := SmoothReparam.exists_periodic_forall_apply_eq
    (p := fun x : ι => wayTo par d (Sum.inl x.1)) (q := fun x : ι => wayTo par' d (Sum.inl x.1))
    (fun x y h => hm.wayTo_lt_wayTo hm' hd y.2.1.1 y.2.1.2 x.2.1.1 x.2.1.2 h)
    (fun x y h => by rw [hm.eq_of_wayTo_eq x.2.1.1 y.2.1.1 (x.2.1.2.trans y.2.1.2.symm) h])
    (fun x => hm.wayTo_mem_Ioo hd x.2.1.1 x.2.1.2 x.2.2)
    fun x => hm'.wayTo_mem_Ioo hd' x.2.1.1 ((hm.comp_eq_iff hm' _ _).1 x.2.1.2) x.2.2
  refine ⟨fun t => ψ (t - par d) + par' d,
    (a1.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
    fun t => ?_, fun t => ?_, fun x hx => ?_⟩
  · rw [deriv_add_const, deriv_comp_sub_const]
    exact a2 _
  · show ψ (t + 1 - par d) + par' d = ψ (t - par d) + par' d + 1
    rw [add_sub_right_comm, a3]
    ring
  · obtain ⟨y, hy, ⟨h3, h4⟩, h5⟩ := hm.exists_leaving hm' x
    show ∃ n : ℤ, ψ (par (Sum.inl x) - par d) + par' d = par' (Sum.inl x) + n
    rw [← h4, ← h5]
    by_cases hyd : Sum.inl y = d
    · exact ⟨0, by rw [hyd, sub_self, a4]; simp⟩
    · refine ⟨⌊par (Sum.inl y) - par d⌋ - ⌊par' (Sum.inl y) - par' d⌋, ?_⟩
      have h6 := a5 ⟨y, ⟨hy, h3.trans (hx.trans hc₀.symm)⟩, hyd⟩
      simp only [wayTo] at h6
      rw [← Int.fract_add_floor (par (Sum.inl y) - par d), SmoothReparam.apply_add_intCast a3, h6]
      have h7 := Int.fract_add_floor (par' (Sum.inl y) - par' d)
      have h8 := Int.fract_add_floor (par (Sum.inl y) - par d)
      rw [h8]
      push_cast
      linarith

/-- **Aligned tangles.**  Of two tangles with one code, the second having standard ends, the second
can be parametrised so that it passes through the crossings at the same times as the first; its ends
remain standard. -/
theorem exists_aligned (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp' par')
    (hε : 0 < ε) (hR : R.HasStandardEnds ε) : ∃ (U : TangleB k l) (q : P.Dart → ℝ), R.IsReparam U ∧
      P.IsMarking o U comp q ∧ (∀ x, SamePlace (place comp q x) (place comp par x)) ∧
        ∃ δ, 0 < δ ∧ δ ≤ ε ∧ U.HasStandardEnds δ := by
  obtain ⟨σ, τ, hστ⟩ := hm.exists_numbering hm'
  -- the changes of parameter
  obtain ⟨δ, hφ, hδ, hδε⟩ := ((eventually_all.2 fun i => hm.eventually_exists_arc hm' i).and
    (Ioc_mem_nhdsGT hε)).exists
  choose φ a1 a2 a3 a4 a5 using hφ
  choose ψ b1 b2 b3 b4 using fun j => hm.exists_circle hm' j
  have hφ : ∀ i, IsIncrDiffeo (φ (σ i)) ∧ φ (σ i) 0 = 0 ∧ φ (σ i) 1 = 1 := fun i => by
    refine ⟨⟨a1 _, a2 _, (a1 _).continuous.surjective ?_ ?_⟩, a3 _ _ hδ.le, a4 _ _ (by linarith)⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop (1 - δ)).mono fun t ht => (a4 _ t ht).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot δ).mono fun t ht => (a3 _ t ht).symm)
  have hψ : ∀ j, IsIncrDiffeo (ψ (τ j)) ∧ ∀ t, ψ (τ j) (t + 1) = ψ (τ j) t + 1 := fun j =>
    ⟨isIncrDiffeo_of_add_one (b1 _) (b2 _) (b3 _), b3 _⟩
  obtain ⟨U, hU, harc⟩ := R.exists_isReparamVia σ τ hφ hψ
  have hmU := hm'.of_isReparamVia hU
  rw [funext hστ] at hmU
  refine ⟨U, _, ⟨_, _, _, _, hU⟩, hmU, fun x => ⟨rfl, ?_⟩, δ, hδ, hδε, ?_⟩
  · -- the times of the crossings
    have h1 := hστ (Sum.inl x)
    show SameParam (comp (Sum.inl x)) (reparamPar (fun i => φ (σ i)) (fun j => ψ (τ j))
      (comp' (Sum.inl x)) (par' (Sum.inl x))) (par (Sum.inl x))
    rcases h : comp' (Sum.inl x) with i | j
    · rw [h] at h1
      rw [← h1]
      show Function.invFun (φ (σ i)) (par' (Sum.inl x)) = par (Sum.inl x)
      rw [← a5 (σ i) x h1.symm]
      exact (hφ i).1.invFun_apply _
    · rw [h] at h1
      rw [← h1]
      obtain ⟨n, hn⟩ := b4 (τ j) x h1.symm
      have h2 : par' (Sum.inl x) = ψ (τ j) (par (Sum.inl x) + (-n : ℤ)) := by
        rw [SmoothReparam.apply_add_intCast (b3 _), hn]
        push_cast
        ring
      refine ⟨-n - ⌊par (Sum.inl x) + (-n : ℤ)⌋, ?_⟩
      show Int.fract (Function.invFun (ψ (τ j)) (par' (Sum.inl x))) - _ = _
      rw [h2, (hψ j).1.invFun_apply, Int.fract]
      push_cast
      ring
  · -- the ends
    rintro ⟨i, s⟩ t ht
    obtain ⟨i, rfl⟩ := σ.surjective i
    have h1 : φ (σ i) (if s then 1 - t else t) = if s then 1 - t else t := by
      have h2 := (le_abs_self t).trans ht
      split_ifs
      · exact a4 _ _ (by linarith)
      · exact a3 _ _ h2
    rw [harc, h1, hU.endPoint_eq (i, s), ← hU.height_eq]
    exact hR (i, s) t (ht.trans hδε)

end RawPD.IsMarking

end TangleB
