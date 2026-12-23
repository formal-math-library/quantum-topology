import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Orientation

/-!
# Collapses pulled back by two homeomorphisms

Two homeomorphisms carry the positive and the negative parts of a function alike outside a compact
set. Then the collapse of the function, squeezed into a small open set, with two circle maps
there, is pulled back by both to homotopic maps, provided the circle maps extend up to homotopy
to a larger open set and pull back alike near the small one.

## Main results

* `homotopic_pairCollapse_comp`.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

private theorem not_mem_Ioo_of_sides {u v : ℝ} (h : 1 ≤ u ∧ 1 ≤ v ∨ u ≤ -1 ∧ v ≤ -1) (t : I) :
    (1 - (t : ℝ)) * u + t * v ∉ Ioo (-1 : ℝ) 1 := by
  rintro ⟨h1, h2⟩
  rcases h with h | h <;> nlinarith [t.2.1, t.2.2, h.1, h.2]

/-- Two homeomorphisms alike on the sides of a function pull the squeezed collapse back to
homotopic maps when they pull the circle maps back alike. -/
theorem homotopic_pairCollapse_comp (h Φ : M ≃ₜ M') {W' C' : Set M'} (hW' : IsOpen W')
    (hC' : IsOpen C') (hCW : C' ⊆ W') (hΦC : ∀ x, Φ x ∈ C' → h x ∈ W') {g gδ : C(M', ℝ)} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hgδ : ∀ x, gδ x = g x / δ) {K : Set M'} (hK : IsClosed K)
    (hKW : K ⊆ W') (hgK : ∀ x, g x ∈ Ioo (-1 : ℝ) 1 → x ∈ K) {L : Set M} (hL : IsClosed L)
    (hLW : ∀ x ∈ L, h x ∈ W')
    (hsides : ∀ x ∉ L, 1 ≤ g (h x) ∧ 1 ≤ gδ (Φ x) ∨ g (h x) ≤ -1 ∧ gδ (Φ x) ≤ -1)
    (hcl : closure (gδ ⁻¹' Ioo (-1) 1) ⊆ C') (α β : C(W', Circle)) (A B : C(C', Circle))
    (hαA : (α.comp ⟨inclusion hCW, continuous_inclusion _⟩).Homotopic A)
    (hβB : (β.comp ⟨inclusion hCW, continuous_inclusion _⟩).Homotopic B)
    (hα : (α.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨h x, hΦC x x.2⟩, by fun_prop⟩).Homotopic
      (A.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨Φ x, x.2⟩, by fun_prop⟩))
    (hβ : (β.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨h x, hΦC x x.2⟩, by fun_prop⟩).Homotopic
      (B.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨Φ x, x.2⟩, by fun_prop⟩)) :
    ((pairCollapse hC' gδ A B hcl).comp (h : C(M, M'))).Homotopic
      ((pairCollapse hC' gδ A B hcl).comp (Φ : C(M, M'))) := by
  have hgW : closure (g ⁻¹' Ioo (-1) 1) ⊆ W' := (closure_minimal hgK hK).trans hKW
  have hgδW : closure (gδ ⁻¹' Ioo (-1) 1) ⊆ W' := hcl.trans hCW
  -- the squeezed collapse is that of the function with the extended maps
  have h₁ : (pairCollapse hC' gδ A B hcl).Homotopic (pairCollapse hW' g α β hgW) := by
    have e := pairCollapse_comp (hW := hW') (g := gδ) (a := α) (b := β) (ContinuousMap.id M') hC'
      (u := α.comp ⟨inclusion hCW, continuous_inclusion _⟩)
      (v := β.comp ⟨inclusion hCW, continuous_inclusion _⟩) (fun _ hy ↦ hCW hy) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hgδW (by simpa using hcl)
    simp only [ContinuousMap.comp_id] at e
    have hA := homotopic_pairCollapse (hW := hC') (g := gδ) (g' := gδ)
      ⟨fun q : I × M' ↦ gδ q.2, by fun_prop⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) isClosed_closure hcl
      (fun _ _ hx ↦ subset_closure hx) hαA hβB hcl hcl
    rw [← e] at hA
    refine hA.symm.trans (homotopic_pairCollapse (g := gδ) (g' := g)
      ⟨fun q : I × M' ↦ g q.2 / ((1 - (q.1 : ℝ)) * δ + q.1),
        (g.continuous.comp continuous_snd).div₀ (by fun_prop) fun q ↦ ne_of_gt (by
          nlinarith [q.1.2.1, q.1.2.2])⟩
      (fun x ↦ by simp [hgδ]) (fun x ↦ by simp) hK hKW (fun t x hx ↦ hgK x ?_)
      (ContinuousMap.Homotopic.refl α) (ContinuousMap.Homotopic.refl β) hgδW hgW)
    have hd : 0 < (1 - (t : ℝ)) * δ + t := by nlinarith [t.2.1, t.2.2]
    have hd1 : (1 - (t : ℝ)) * δ + t ≤ 1 := by nlinarith [t.2.1, t.2.2]
    have hx' : g x / ((1 - (t : ℝ)) * δ + t) ∈ Ioo (-1 : ℝ) 1 := hx
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  -- pulled back by the first homeomorphism the function may be replaced
  have hW : IsOpen (h ⁻¹' W') := hW'.preimage h.continuous
  have hU : IsOpen (Φ ⁻¹' C') := hC'.preimage Φ.continuous
  let j : C(h ⁻¹' W', W') := ⟨fun x ↦ ⟨h x, x.2⟩, by fun_prop⟩
  let k : C(Φ ⁻¹' C', h ⁻¹' W') := ⟨inclusion fun x hx ↦ hΦC x hx, continuous_inclusion _⟩
  have hgh : closure ((g.comp (h : C(M, M'))) ⁻¹' Ioo (-1) 1) ⊆ h ⁻¹' W' :=
    (closure_minimal (t := h ⁻¹' K) (fun x hx ↦ hgK _ hx) (hK.preimage h.continuous)).trans
      (preimage_mono hKW)
  have hgΦ : closure ((gδ.comp (Φ : C(M, M'))) ⁻¹' Ioo (-1) 1) ⊆ Φ ⁻¹' C' :=
    (closure_minimal (t := Φ ⁻¹' closure (gδ ⁻¹' Ioo (-1) 1)) (fun x hx ↦ subset_closure hx)
      (isClosed_closure.preimage Φ.continuous)).trans (preimage_mono hcl)
  have hgΦW : closure ((gδ.comp (Φ : C(M, M'))) ⁻¹' Ioo (-1) 1) ⊆ h ⁻¹' W' :=
    hgΦ.trans fun x hx ↦ hΦC x hx
  have e₁ : (pairCollapse hW' g α β hgW).comp (h : C(M, M')) =
      pairCollapse hW (g.comp (h : C(M, M'))) (α.comp j) (β.comp j) hgh :=
    pairCollapse_comp _ hW (fun _ hy ↦ hy) (fun _ ↦ rfl) (fun _ ↦ rfl) hgW hgh
  have h₂ := homotopic_pairCollapse (hW := hW) (g := g.comp (h : C(M, M')))
    (g' := gδ.comp (Φ : C(M, M')))
    ⟨fun q : I × M ↦ (1 - (q.1 : ℝ)) * g (h q.2) + q.1 * gδ (Φ q.2), by fun_prop⟩
    (fun x ↦ by simp) (fun x ↦ by simp) hL hLW
    (fun t x hx ↦ by_contra fun hxL ↦ not_mem_Ioo_of_sides (hsides x hxL) t hx)
    (ContinuousMap.Homotopic.refl (α.comp j)) (ContinuousMap.Homotopic.refl (β.comp j)) hgh hgΦW
  have e₂ : pairCollapse hW (gδ.comp (Φ : C(M, M'))) (α.comp j) (β.comp j) hgΦW =
      pairCollapse hU (gδ.comp (Φ : C(M, M'))) ((α.comp j).comp k) ((β.comp j).comp k) hgΦ := by
    have e := pairCollapse_comp (hW := hW) (g := gδ.comp (Φ : C(M, M'))) (a := α.comp j)
      (b := β.comp j) (ContinuousMap.id M) hU (u := (α.comp j).comp k) (v := (β.comp j).comp k)
      (fun x hx ↦ hΦC x hx) (fun _ ↦ rfl) (fun _ ↦ rfl) hgΦW (by simpa using hgΦ)
    simpa using e
  have h₃ := homotopic_pairCollapse (hW := hU) (g := gδ.comp (Φ : C(M, M')))
    (g' := gδ.comp (Φ : C(M, M'))) ⟨fun q : I × M ↦ gδ (Φ q.2), by fun_prop⟩ (fun _ ↦ rfl)
    (fun _ ↦ rfl) isClosed_closure hgΦ (fun _ _ hx ↦ subset_closure hx)
    (a := (α.comp j).comp k) (b := (β.comp j).comp k) hα hβ hgΦ hgΦ
  have e₃ : (pairCollapse hC' gδ A B hcl).comp (Φ : C(M, M')) =
      pairCollapse hU (gδ.comp (Φ : C(M, M')))
        (A.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨Φ x, x.2⟩, by fun_prop⟩)
        (B.comp ⟨fun x : Φ ⁻¹' C' ↦ ⟨Φ x, x.2⟩, by fun_prop⟩) hgΦ :=
    pairCollapse_comp _ hU (fun _ hy ↦ hy) (fun _ ↦ rfl) (fun _ ↦ rfl) hcl hgΦ
  rw [e₂] at h₂
  rw [e₃]
  exact ((h₁.comp (ContinuousMap.Homotopic.refl _)).trans (e₁ ▸ h₂)).trans h₃

end Canon

end
