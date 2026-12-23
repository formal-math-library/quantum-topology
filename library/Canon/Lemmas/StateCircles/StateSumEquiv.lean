import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.StateCircles.Bigon

/-!
# State sums along a bijection of darts

A bijection of darts that commutes with two smoothings carries crossings to crossings.  If it
commutes with the arcs too, the state sums over all crossings agree.

* `StateCircles.stateSumAt_univ_eq_of_equiv`.
-/

namespace StateCircles

variable {H H' C C' : Type*} [Fintype C] [Fintype C'] [DecidableEq C] [DecidableEq C']

/-- **The state sum over all crossings along a bijection of darts.** -/
theorem stateSumAt_univ_eq_of_equiv {R : Type*} [CommRing R] (A : Rˣ) (Φ : H ≃ H')
    {α₀ α a b : H → H} {cr : H → C} {α₀' α' a' b' : H' → H'} {cr' : H' → C'}
    (hS : IsSmoothingPair α₀ a b cr) (hS' : IsSmoothingPair α₀' a' b' cr')
    (hcr : Function.Surjective cr) (hcr' : Function.Surjective cr')
    (hα : ∀ x, Φ (α x) = α' (Φ x)) (ha : ∀ x, Φ (a x) = a' (Φ x)) (hb : ∀ x, Φ (b x) = b' (Φ x)) :
    stateSumAt A α a b cr (fun _ => 0) Finset.univ =
      stateSumAt A α' a' b' cr' (fun _ => 0) Finset.univ := by
  classical
  have hf : ∀ x y, cr x = cr y → cr' (Φ x) = cr' (Φ y) := fun x y hxy => by
    rcases hS.fibre x y hxy.symm with rfl | rfl | rfl | rfl
    · rfl
    · rw [ha, hS'.cr_a]
    · rw [hb, hS'.cr_b]
    · rw [ha, hb, hS'.cr_a, hS'.cr_b]
  have hg : ∀ x y, cr' (Φ x) = cr' (Φ y) → cr x = cr y := fun x y hxy => by
    rcases hS'.fibre (Φ x) (Φ y) hxy.symm with h | h | h | h
    · rw [Φ.injective h]
    · rw [Φ.injective (h.trans (ha x).symm), hS.cr_a]
    · rw [Φ.injective (h.trans (hb x).symm), hS.cr_b]
    · rw [← hb, ← ha] at h
      rw [Φ.injective h, hS.cr_a, hS.cr_b]
  set f : C → C' := fun c => cr' (Φ (Function.surjInv hcr c))
  have hfx : ∀ x, f (cr x) = cr' (Φ x) := fun x => hf _ _ (Function.surjInv_eq hcr _)
  have hbij : Function.Bijective f := by
    refine ⟨fun c c' h => ?_, fun c' => ?_⟩
    · have := hg _ _ h
      rwa [Function.surjInv_eq hcr, Function.surjInv_eq hcr] at this
    · obtain ⟨x', rfl⟩ := hcr' c'
      exact ⟨cr (Φ.symm x'), by rw [hfx, Φ.apply_symm_apply]⟩
  let ψ := Equiv.ofBijective f hbij
  have hcard : (Finset.univ : Finset C).card = (Finset.univ : Finset C').card :=
    Fintype.card_congr ψ
  unfold stateSumAt
  refine Finset.sum_equiv (Equiv.finsetCongr ψ) (fun T => by simp) fun T _ => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map, hcard]
  congr 2
  refine numCircles_eq_of_equiv Φ hα fun x => ?_
  have hmem : cr' (Φ x) ∈ T.map ψ.toEmbedding ↔ cr x ∈ T := by
    rw [← hfx]
    exact Finset.mem_map' _
  by_cases h : cr x ∈ T
  · rw [triPairing_zero (liveState_of_mem (Finset.mem_univ _) h),
      triPairing_zero (liveState_of_mem (Finset.mem_univ _) (hmem.2 h)), ha]
  · rw [triPairing_one (liveState_of_notMem (Finset.mem_univ _) h),
      triPairing_one (liveState_of_notMem (Finset.mem_univ _) fun h' => h (hmem.1 h')), hb]

end StateCircles
