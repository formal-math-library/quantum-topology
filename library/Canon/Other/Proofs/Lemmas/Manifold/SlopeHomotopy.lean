import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Topology.CircleWinding

/-!
# Curves of one slope are freely homotopic

Two embedded circles of the same slope on the torus are freely homotopic, possibly after one of
them is run backwards.
-/

noncomputable section

open Topology unitInterval

namespace Circle

/-- An injective loop of the circle goes round once. -/
theorem eq_one_or_neg_one_of_injective_lift {L : C(I, ℝ)} {k : ℤ}
    (hinj : Set.InjOn (fun s => Circle.exp (L s)) {1}ᶜ) (hk : L 1 - L 0 = 2 * Real.pi * k) :
    k = 1 ∨ k = -1 := by
  have h0 : k ≠ 0 := fun h => Circle.lift_zero_ne_lift_one hinj (by subst h; simp at hk; linarith)
  by_contra hne
  push Not at hne
  obtain ⟨e, he, hmem⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      L 0 + 2 * Real.pi * e ∈ Set.uIoo (L 0) (L 1) := by
    rcases (show 2 ≤ k ∨ k ≤ -2 by omega) with h | h
    · have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
      refine ⟨1, .inl rfl, Set.mem_uIoo_of_lt ?_ ?_⟩ <;> push_cast <;> nlinarith [Real.pi_pos]
    · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
      refine ⟨-1, .inr rfl, Set.mem_uIoo_of_gt ?_ ?_⟩ <;> push_cast <;> nlinarith [Real.pi_pos]
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (0 : I)) (b := 1)
    L.continuous.continuousOn (Set.uIoo_subset_uIcc_self hmem)
  have hd : L s - L 0 = 2 * Real.pi * e := by rw [hs]; ring
  have hs1 : s ≠ 1 := fun h => by
    rw [h, hk] at hd
    rcases he with rfl | rfl <;> push_cast at hd
    · have hk1 : (k : ℝ) = 1 := mul_left_cancel₀ Real.two_pi_pos.ne' hd
      exact hne.1 (by exact_mod_cast hk1)
    · have hk1 : (k : ℝ) = -1 := mul_left_cancel₀ Real.two_pi_pos.ne' hd
      exact hne.2 (by exact_mod_cast hk1)
  have hs0 := hinj (x₁ := s) (x₂ := 0) hs1 (zero_ne_one (α := I))
    (Circle.exp_eq_exp.2 ⟨e, by linarith⟩)
  rw [hs0, sub_self] at hd
  rcases he with rfl | rfl <;> simp [Real.pi_ne_zero] at hd

end Circle

namespace Canon

/-- Two embedded circles of the same slope are joined by a free homotopy, up to direction. -/
theorem Slope.IsRepresentedBy.exists_free_homotopy {s : Slope} {c c' : C(Circle, Torus)}
    (hc : IsEmbedding c) (hc' : IsEmbedding c') (hs : s.IsRepresentedBy (Set.range c))
    (hs' : s.IsRepresentedBy (Set.range c')) :
    ∃ T : C(I × I, Torus), (∀ u, T (u, 0) = T (u, 1)) ∧
      (∀ t : I, T (0, t) = c (Circle.exp (2 * Real.pi * t))) ∧
      ((∀ t : I, T (1, t) = c' (Circle.exp (2 * Real.pi * t))) ∨
        ∀ t : I, T (1, t) = c' (Circle.exp (2 * Real.pi * σ t))) := by
  obtain ⟨_, hq⟩ := hs
  obtain ⟨_, hq'⟩ := hs'
  obtain ⟨f, ⟨F, -, hF0, hF1⟩, hC⟩ := Quotient.exact (hq.trans hq'.symm)
  have hmem : ∀ z, f (c z) ∈ Set.range c' := fun z =>
    hC.subset ⟨c z, Set.mem_range_self z, rfl⟩
  let ν : C(Circle, Circle) := ⟨fun z => hc'.toHomeomorph.symm ⟨f (c z), hmem z⟩, by fun_prop⟩
  have hν : ∀ z, c' (ν z) = f (c z) := fun z =>
    congrArg Subtype.val (hc'.toHomeomorph.apply_symm_apply ⟨f (c z), hmem z⟩)
  let ex : C(I, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (ν (ex 0))
  let L : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath (ν.comp ex) a ha.symm
  have hL : ∀ t, Circle.exp (L t) = ν (ex t) :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts (ν.comp ex) a ha.symm)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 1) = Circle.exp (L 0) by
    rw [hL, hL]; simp [ex])
  have hinj : Set.InjOn (fun t => Circle.exp (L t)) {1}ᶜ := by
    intro x hx y hy hxy
    simp only [hL] at hxy
    have h : ex x = ex y := hc.injective (f.injective (by rw [← hν, ← hν, hxy]))
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
    have hj' : (x : ℝ) = y + j := by nlinarith [Real.two_pi_pos]
    have hx' : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => hx (Subtype.ext h)
    have hy' : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h => hy (Subtype.ext h)
    have h1 : j < 1 := by exact_mod_cast (by linarith [y.2.1] : (j : ℝ) < 1)
    have h2 : -1 < j := by exact_mod_cast (by linarith [x.2.1] : (-1 : ℝ) < j)
    exact Subtype.ext (by rw [hj', show j = 0 by omega]; simp)
  have hsquare : ∀ g : C(I, ℝ), g 1 = g 0 + k * (2 * Real.pi) →
      ∃ T : C(I × I, Torus), (∀ u, T (u, 0) = T (u, 1)) ∧
        (∀ t, T (0, t) = c (ex t)) ∧ ∀ t, T (1, t) = c' (Circle.exp (g t)) := fun g hg => by
    refine ⟨⟨fun x => (F (x.1, c (ex x.2))).2 * ((c' (Circle.exp (L x.2)))⁻¹ *
      c' (Circle.exp ((1 - (x.1 : ℝ)) * L x.2 + x.1 * g x.2))), by fun_prop⟩,
      fun u => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [ContinuousMap.coe_mk]
      rw [show ex 1 = ex 0 by simp [ex], show Circle.exp (L 1) = Circle.exp (L 0) by
        rw [hL, hL]; simp [ex], show Circle.exp ((1 - (u : ℝ)) * L 1 + u * g 1) =
        Circle.exp ((1 - (u : ℝ)) * L 0 + u * g 0) from
        Circle.exp_eq_exp.2 ⟨k, by rw [hk, hg]; ring⟩]
    · simp [hF0]
    · simp [hF1, hL, hν, ← mul_assoc]
  rcases Circle.eq_one_or_neg_one_of_injective_lift hinj (k := k) (by rw [hk]; ring) with rfl | rfl
  · obtain ⟨T, h, h0, h1⟩ := hsquare ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (by simp)
    exact ⟨T, h, h0, Or.inl h1⟩
  · obtain ⟨T, h, h0, h1⟩ := hsquare ⟨fun t => 2 * Real.pi * σ t, by fun_prop⟩ (by simp)
    exact ⟨T, h, h0, Or.inr h1⟩

end Canon
