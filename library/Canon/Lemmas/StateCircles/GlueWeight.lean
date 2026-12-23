import Canon.Lemmas.StateCircles.CableSlide

/-!
# Groups of ends closed up by projector weights

Several groups of ends are closed up, each by a projector weight, and the ends are joined outside
by a pairing `π`.  If `π` turns back in one group, the weighted sum of the closed curves is `0`.

* `StateCircles.sum_prod_weight_mul_pow_numCircles_eq_zero`.
-/

namespace StateCircles

open TemperleyLiebB

/-- **A turn-back at a projector weight.** -/
theorem sum_prod_weight_mul_pow_numCircles_eq_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {N : ℕ}
    {K : Type*} [CommRing K] {δ : K} {w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K}
    (hw : IsProjectorWeight δ w) {π : Γ × (Fin N ⊕ Fin N) → Γ × (Fin N ⊕ Fin N)}
    (hπ : ∀ p, π (π p) = p) (hπ' : ∀ p, π p ≠ p) {g : Γ} {x y : Fin N ⊕ Fin N}
    (hxy : IsTurnback x y) (h : π (g, x) = (g, y)) :
    ∑ κs : Γ → (Fin N ⊕ Fin N → Fin N ⊕ Fin N),
      (∏ k, w (κs k)) * δ ^ numCircles (glueCuts κs) π = 0 := by
  classical
  rw [← (Equiv.piSplitAt g fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ => ?_
  set κs₀ := (Equiv.piSplitAt g fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm (Sum.swap, rest)
    with hκs₀
  have hupd : ∀ κ, (Equiv.piSplitAt g fun _ => Fin N ⊕ Fin N → Fin N ⊕ Fin N).symm (κ, rest) =
      Function.update κs₀ g κ := fun κ => by
    funext k
    by_cases hk : k = g
    · subst hk
      simp [Equiv.piSplitAt]
    · simp [hκs₀, Equiv.piSplitAt, hk]
  simp only [hupd]
  have hprod : ∀ κ, ∏ k, w (Function.update κs₀ g κ k) =
      w κ * ∏ k ∈ Finset.univ.erase g, w (κs₀ k) := fun κ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g), Function.update_self,
      Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  simp only [hprod]
  by_cases hc : ∏ k ∈ Finset.univ.erase g, w (κs₀ k) = 0
  · simp [hc]
  -- the ends at `g` are paired by the rest
  have hswap : IsPairing (Sum.swap : Fin N ⊕ Fin N → Fin N ⊕ Fin N) ∅ := isPairing_idPartner N
  have hpair : ∀ k, IsPairing (κs₀ k) ∅ := fun k => by
    by_cases hk : k = g
    · subst hk
      simpa [hκs₀, Equiv.piSplitAt] using hswap
    · refine Diagram.isPairing ⟨_, hw.isDiagram _ fun h0 => hc ?_⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) h0
  set α := glueCuts (Function.update κs₀ g Sum.swap)
  have hp : ∀ k, IsPairing (Function.update κs₀ g Sum.swap k) ∅ := fun k => by
    by_cases hk : k = g
    · subst hk
      rw [Function.update_self]
      exact hswap
    · rw [Function.update_of_ne hk]
      exact hpair k
  have hatt : Function.Injective fun z : Fin N ⊕ Fin N => (g, z) := Prod.mk_right_injective g
  obtain ⟨ρ, hρne, hρρ, hρ, -⟩ := exists_rewirePartner (α := α) (τ := π)
    (att := fun z => (g, z)) (glueCuts_glueCuts fun k => (hp k).1)
    (glueCuts_ne fun k z e => (Set.notMem_empty _) (((hp k).2 z).1 e)) hπ hπ' hatt
    fun z => ⟨z.swap, by simp [α, glueCuts]⟩
  obtain ⟨c, hc'⟩ := exists_numCircles_rewire hatt hρ
  have hcount : ∀ κ, numCircles (glueCuts (Function.update κs₀ g κ)) π = numCircles κ ρ + c := by
    intro κ
    rw [← hc' κ]
    congr 1
    funext z
    obtain ⟨k, z⟩ := z
    by_cases hk : k = g
    · subst hk
      rw [rewire_att α hatt κ z]
      simp [glueCuts]
    · rw [rewire_of_forall_ne α κ fun q hq => hk (congrArg Prod.fst hq).symm]
      simp [α, glueCuts, hk]
  have hρxy : ρ x = y := by
    have hr := circleSetoid_apply_right (rewire α (fun z => (g, z)) id) π (g, x)
    rw [h] at hr
    rcases (hρ x y).1 hr with e | e
    · exact absurd (h.trans (congrArg (Prod.mk g) e)) (hπ' (g, x))
    · exact e.symm
  calc ∑ κ, w κ * (∏ k ∈ Finset.univ.erase g, w (κs₀ k)) *
        δ ^ numCircles (glueCuts (Function.update κs₀ g κ)) π
      = (∏ k ∈ Finset.univ.erase g, w (κs₀ k)) * δ ^ c * ∑ κ, w κ * δ ^ numCircles κ ρ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [hcount, pow_add]
        ring
    _ = 0 := by
        rw [hw.killed ρ ⟨hρρ, fun z => iff_of_false (hρne z) (Set.notMem_empty z)⟩ x y hxy hρxy,
          mul_zero]

end StateCircles
