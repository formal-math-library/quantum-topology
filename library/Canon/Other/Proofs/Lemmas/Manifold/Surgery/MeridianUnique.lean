import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# A component of a link has one meridian class

Also beside a closed set that the link misses, every component has a meridian, and any two are
homologous in the complement of both.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_isMeridianLoop_union`
* `Canon.Link.IsOpenTubeFamily.loopHomologyClass_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.Link

/-- The link with every component started at the parameter `t₀`. -/
private def started (L : Link) (t₀ : ℝ) : Link where
  numComponents := L.numComponents
  curve j t := L.curve j (t + t₀)
  smooth j := (L.smooth j).comp (contDiff_id.add contDiff_const)
  periodic j t := by
    show L.curve j (t + 1 + t₀) = L.curve j (t + t₀)
    rw [add_right_comm]
    exact L.periodic j _
  deriv_ne_zero j t := by rw [deriv_comp_add_const]; exact L.deriv_ne_zero j _
  eq_imp i j s t h := by
    obtain ⟨rfl, k, hk⟩ := L.eq_imp i j _ _ h
    exact ⟨rfl, k, by linarith⟩

private lemma image_started (L : Link) (t₀ : ℝ) : (L.started t₀).image = L.image :=
  iUnion_congr fun j => (Equiv.addRight t₀).surjective.range_comp (L.curve j)

namespace IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Every point of a component is on the axis of a copy of space that misses `C`. -/
theorem exists_isMeridianChart (hτ : L.IsOpenTubeFamily τ) (hC : IsClosed C)
    (hd : Disjoint L.image C) (i : Fin L.numComponents) (t₀ : ℝ) :
    ∃ φ s, IsMeridianChart (standardOrientation 3) (L.image ∪ C) (L.curve i) φ s ∧ s 0 = t₀ := by
  have hT : (L.started t₀).IsOpenTubeFamily fun j p => τ j (p.1 + t₀, p.2) :=
    { smooth := fun j => (hτ.smooth j).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
      periodic := fun j t z => by
        show τ j (t + 1 + t₀, z) = τ j (t + t₀, z)
        rw [add_right_comm]
        exact hτ.periodic j _ z
      deriv_bijective := fun j p => by
        have e : (fun p : ℝ × ℂ => τ j (p.1 + t₀, p.2)) = fun p => τ j (p + (t₀, 0)) :=
          funext fun p => congrArg (τ j) (Prod.ext rfl (add_zero p.2).symm)
        rw [e, fderiv_comp_add_right]
        exact hτ.deriv_bijective j _
      eq_imp := fun j k p q h => by
        obtain ⟨h1, h2, m, hm⟩ := hτ.eq_imp j k _ _ h
        exact ⟨h1, h2, m, by linarith⟩
      core := fun j t => hτ.core j _ }
  obtain ⟨ε, hε, hdet⟩ := hT.exists_det_pos i
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hT.axisChart_tube i
    (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hdet
  have h : IsMeridianChart (standardOrientation 3) L.image (L.curve i)
      (fun x => τ i (Real.arctan (x 2) / (2 * π) + t₀, ⟨x 0, ε * x 1⟩))
      (fun z => Real.arctan z / (2 * π) + t₀) :=
    ⟨hloc, hinj, hor, fun x => by rw [← image_started L t₀]; exact hmem x,
      (Real.arctan_strictMono.div_const Real.two_pi_pos).add_const t₀, by fun_prop, haxis⟩
  obtain ⟨φ, s, hs, h0, -⟩ := h.exists_union hC fun hm => disjoint_left.1 hd
    ((h.mem_iff 0).2 (by simp)) hm
  exact ⟨φ, s, hs, by simpa using h0⟩

/-- Every component has a meridian beside a closed set that the link misses. -/
theorem exists_isMeridianLoop_union (hτ : L.IsOpenTubeFamily τ) (hC : IsClosed C)
    (hd : Disjoint L.image C) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥(L.image ∪ C)ᶜ),
      IsMeridianLoop (standardOrientation 3) (L.image ∪ C) (L.curve i) univ γ :=
  let ⟨_, _, h, _⟩ := hτ.exists_isMeridianChart hC hd i 0
  let ⟨γ, hγ, _⟩ := h.exists_loop
  ⟨γ, hγ⟩

/-- Any two meridians of a component beside a closed set that the link misses are homologous in
the complement. -/
theorem loopHomologyClass_eq (hτ : L.IsOpenTubeFamily τ) (hC : IsClosed C)
    (hd : Disjoint L.image C) {i : Fin L.numComponents}
    {γ₁ γ₂ : C(Circle, ↥(L.image ∪ C)ᶜ)}
    (h₁ : IsMeridianLoop (standardOrientation 3) (L.image ∪ C) (L.curve i) univ γ₁)
    (h₂ : IsMeridianLoop (standardOrientation 3) (L.image ∪ C) (L.curve i) univ γ₂) :
    loopHomologyClass γ₁ = loopHomologyClass γ₂ :=
  h₁.loopHomologyClass_eq (fun t t' e => (L.eq_imp i i t t' e).2)
    (hτ.exists_isMeridianChart hC hd i) h₂

end IsOpenTubeFamily

end Canon.Link

end
