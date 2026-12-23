/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PeriodicSheets
import Canon.Lemmas.StandardForms.PeriodicCongruence.Circles

/-!
# The sheets of a periodic diagram of any order

For a periodic diagram off the origin over its quotient by the `q`th power of the complex
coordinate, the branches of the `q`th root number the sheets.  Hence the circles of a lifted state
with `q - 1` times the invariant ones are `q` times those below, and the invariant ones have the
parity of the total cut number with the invariant components without crossings.

## Main results

* `StandardForms.PeriodicCongruence.numCircles_add_fixedCircles_of_marking`: the count and the
  parity.
-/

open Diagram

namespace StandardForms.PeriodicCongruence

variable {k k' q : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {D : PlaneDiagram k} {D' : PlaneDiagram k'} {P P' : PD} {o : P.Orientation}
  {o' : P'.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k'}
  {par' : P'.Dart → ℝ} (C : PD.CyclicCover P P' q)

/-- **The invariant circles of a periodic diagram of order `q`.**  The covering lies over the `q`th
power of the complex coordinate and over the maps `κ`, `ψ` of components and parameters; `u` are
the cut numbers of the quotient drawing. -/
theorem numCircles_add_fixedCircles_of_marking (hq : 1 < q) (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (ho : ∀ d, o'.out (C.proj d) = o.out d)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / q) * planeToComplex x)
    (hdeck : ∀ d, R (D (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
      D (comp (d.1, 0)) (par (d.1, 0)))
    (κ : Fin k → Fin k') (ψ : Fin k → ℝ → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (hψ' : ∀ i, Continuous (deriv (ψ i))) (hψmono : ∀ i, StrictMono (ψ i))
    (hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ q)
    (hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings)
    (h0 : ∀ i t, D i t ≠ 0) (h0' : ∀ i t, D' i t ≠ 0)
    (hproj : ∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d))
      (par' (C.proj d)))
    (A' : P'.toRaw.ComplexDrawing o'.toRaw k')
    (hA' : ∀ i t, A'.curve i t = planeToComplex (D' i t)) (hAc : A'.comp = comp')
    (hAp : A'.par = par') {u : P'.Dart → ℤ} (hu : ∀ d, u (P'.edge d) = -u d)
    (hlog : ∀ d, o'.out d = true →
      A'.arcIntegral d 0 = Complex.log (A'.point (P'.edge d)) - Complex.log (A'.point d) +
        u d * (2 * Real.pi * Complex.I))
    (s : P'.State) :
    P.numCircles (s ∘ C.crossing) + (q - 1) * C.fixedCircles s = q * P'.numCircles s ∧
      (C.fixedCircles s : ZMod 2) =
        (((∑ d, if o'.out d = true then u d else 0) + C.fixedLoops : ℤ) : ZMod 2) := by
  classical
  obtain ⟨A, hAcurve, -, hAc₀, hAp₀⟩ := (PD.IsMarking.toRaw h).exists_complexDrawing
  have hz : ∀ v : EuclideanSpace ℝ (Fin 2), planeToComplex v = 0 → v = 0 := fun v hv =>
    planeToComplex_injective (hv.trans (map_zero _).symm)
  have hA0 : (0 : ℂ) ∉ A.support := by
    rintro ⟨i, t, hit⟩
    exact h0 i t (hz _ (by rw [← hAcurve, hit]))
  have hA0' : (0 : ℂ) ∉ A'.support := by
    rintro ⟨i, t, hit⟩
    exact h0' i t (hz _ (by rw [← hA', hit]))
  obtain ⟨pt, hpt⟩ : ∃ pt : P.Dart → ℂ, ∀ d, pt d = planeToComplex (D (comp d) (par d)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨pt', hpt'⟩ : ∃ pt' : P'.Dart → ℂ,
      ∀ d, pt' d = planeToComplex (D' (comp' d) (par' d)) := ⟨_, fun _ => rfl⟩
  have hA : ∀ d : P.Dart, A.point d = pt d := fun d => by
    show A.curve (A.comp d) (A.par d) = _
    rw [hAcurve, hAc₀, hAp₀, hpt]
  have hA'' : ∀ d : P'.Dart, A'.point d = pt' d := fun d => by
    show A'.curve (A'.comp d) (A'.par d) = _
    rw [hA', hAc, hAp, hpt']
  have hne : ∀ d, pt d ≠ 0 := fun d e => hA0 ((hA d).trans e ▸ A.point_mem_support d)
  have hne' : ∀ d, pt' d ≠ 0 := fun d e => hA0' ((hA'' d).trans e ▸ A'.point_mem_support d)
  have hcr : ∀ c i, pt (c, i) = pt (c, 0) := fun c i => by
    rw [← hA, ← hA]
    exact A.point_eq c i
  have hroot : ∀ d, pt d ^ q = pt' (C.proj d) := fun d => by
    rw [hpt, hpt', ← hpow, D'.apply_eq_of_sameParam (hproj d)]
  -- the branches of the root
  have hbranch : ∀ d, ∃ j : ℤ, (q : ℂ) * Complex.log (pt d) =
      Complex.log (pt' (C.proj d)) + j * (2 * Real.pi * Complex.I) := fun d => by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [Complex.exp_nat_mul, Complex.exp_log (hne d), hroot, Complex.exp_log (hne' _)]
  choose j hj using hbranch
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hj0 : ∀ d : P.Dart, j d = j (d.1, 0) := fun d => by
    have a := hj d
    have b := hj (d.1, 0)
    have e1 : pt d = pt (d.1, 0) := hcr d.1 d.2
    have e2 : pt' (C.proj d) = pt' (C.proj (d.1, 0)) := by rw [← hroot, ← hroot, e1]
    rw [e1, e2, b, add_right_inj] at a
    exact_mod_cast (mul_right_cancel₀ hpi a).symm
  let sheet : P.Dart → ZMod q := fun d => -(j (d.1, 0) : ZMod q)
  have hshift : ∀ d, sheet (C.deck d) = sheet d + 1 := fun d => by
    have a := hj d
    have b := hj (C.deck d)
    rw [C.proj_deck] at b
    have e : pt d = Complex.exp (2 * Real.pi * Complex.I / q) * pt (C.deck d) := by
      rw [show pt d = pt (d.1, 0) from hcr d.1 d.2,
        show pt (C.deck d) = pt ((C.deck d).1, 0) from hcr _ _, hpt, hpt, ← hR, hdeck]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (Complex.log (pt d)) =
        Complex.exp (2 * Real.pi * Complex.I / q + Complex.log (pt (C.deck d))) by
      rw [Complex.exp_add, Complex.exp_log (hne d), Complex.exp_log (hne _), e])
    have hp0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt hq).ne'
    have hJ : ((j d : ℤ) : ℂ) = (j (C.deck d) + 1 + q * n : ℤ) := by
      refine mul_right_cancel₀ hpi ?_
      rw [hn] at a
      push_cast
      field_simp at a
      linear_combination -a + b
    have hJ' : j d = j (C.deck d) + 1 + q * n := by exact_mod_cast hJ
    simp only [sheet]
    rw [← hj0, ← hj0, hJ']
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hout_edge : ∀ d, o.out d = true →
      sheet (P.edge d) = sheet d + ((-u (C.proj d) : ℤ) : ZMod q) := by
    intro d hd
    have hd' : o'.out (C.proj d) = true := (ho d).trans hd
    have hI : A'.arcIntegral (C.proj d) 0 = Complex.log (pt' (P'.edge (C.proj d))) -
        Complex.log (pt' (C.proj d)) + u (C.proj d) * (2 * Real.pi * Complex.I) := by
      rw [← hA'', ← hA'']
      exact hlog _ hd'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (A.arcIntegral d 0 + Complex.log (pt d)) =
        Complex.exp (Complex.log (pt (P.edge d))) by
      have h1 : Complex.exp (A.arcIntegral d 0) * (A.point d - 0) = A.point (P.edge d) - 0 :=
        A.exp_arcIntegral hd hA0
      rw [hA, hA, sub_zero, sub_zero] at h1
      rw [Complex.exp_add, Complex.exp_log (hne _), Complex.exp_log (hne _), h1])
    have hint : A'.arcIntegral (C.proj d) 0 = q * A.arcIntegral d 0 :=
      C.arcIntegral_proj h h' ho κ ψ hψ hψ' hψmono hpow hcross h0 h0' hproj A hAcurve hAc₀ hAp₀
        A' hA' hAc hAp hd
    have hJ : ((u (C.proj d) : ℤ) : ℂ) = (j (P.edge d) - j d + q * n : ℤ) := by
      refine mul_right_cancel₀ hpi ?_
      rw [hint] at hI
      have a := hj d
      have b := hj (P.edge d)
      rw [C.proj_edge] at b
      push_cast
      linear_combination -hI + (q : ℂ) * hn + b - a
    have hJ' : u (C.proj d) = j (P.edge d) - j d + q * n := by exact_mod_cast hJ
    simp only [sheet]
    rw [← hj0, ← hj0, hJ']
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hedge : ∀ d, sheet (P.edge d) = sheet d + ((-u (C.proj d) : ℤ) : ZMod q) := fun d => by
    by_cases hd : o.out d = true
    · exact hout_edge d hd
    · have e := hout_edge (P.edge d) (by rw [o.out_edge]; simpa using hd)
      rw [P.edge_edge, C.proj_edge, hu] at e
      rw [e]
      push_cast
      ring
  obtain ⟨χ, h1, h2⟩ := P'.isPlanar.exists_checkerboard
  have hle : ∀ (s : P'.State) (C' : P'.Circle s),
      |P'.crossingNumber χ (fun d => -u d) s C'| ≤ 1 := fun s C' => by
    refine le_of_eq_of_le ?_
      (PD.abs_crossingNumber_cutNumber_le_one A' hA0' h1 h2 hu hlog s C')
    rw [← abs_neg]
    refine congrArg abs ?_
    rw [PD.crossingNumber, PD.crossingNumber, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  obtain ⟨hcount, hpar⟩ := numCircles_add_fixedCircles_of_sheets C hq sheet hshift (fun d => rfl)
    h1 h2 (fun d => -u d) hedge hle s
  refine ⟨hcount, hpar.trans ?_⟩
  have h2u : ∀ f : P'.Dart → Bool, (∀ d, f (P'.edge d) = !f d) →
      ((∑ d, if f d = true then u d else 0 : ℤ) : ZMod 2) =
        ∑ d, if o'.out d = true then (u d : ZMod 2) else 0 := by
    intro f hf
    push_cast
    have hu2 : ∀ d, (u (P'.edge d) : ZMod 2) = u d := fun d => by
      rw [hu, Int.cast_neg, ZMod.neg_eq_self_mod_two]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => if o'.out d = true then d else P'.edge d)
      (fun d _ => ?_) (fun a ha b hb e => ?_) (fun d hd => ?_) (fun d _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hd
      · exact hd
      · rw [o'.out_edge]; simpa using hd
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      split_ifs at e
      · exact e
      · rw [e, hf, hb] at ha; exact absurd ha (by decide)
      · rw [← e, hf, ha] at hb; exact absurd hb (by decide)
      · simpa [P'.edge_edge] using congrArg P'.edge e
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      by_cases hfd : f d = true
      · exact ⟨d, hfd, if_pos hd⟩
      · refine ⟨P'.edge d, by rw [hf]; simpa using hfd, ?_⟩
        rw [o'.out_edge, hd, P'.edge_edge]
        rfl
    · split_ifs
      · rfl
      · exact (hu2 d).symm
  push_cast
  have a := h2u χ h2
  push_cast at a
  rw [← a, ← Finset.sum_congr rfl fun d (_ : d ∈ Finset.univ) =>
    show (if χ d = true then ((-u d : ℤ) : ZMod 2) else 0) =
      if χ d = true then (u d : ZMod 2) else 0 by
        rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]]
  push_cast
  rfl

end StandardForms.PeriodicCongruence
