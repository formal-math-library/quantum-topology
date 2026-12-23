import Canon.Lemmas.Port.Topology.Plane.JordanAnnulus

/-!
# An enclosing curve among finitely many

If finitely many disjoint compact sets together cut a point off from infinity, one of them does it
alone. A Jordan curve which cuts a point off bounds an embedded closed disc centred at the point.
-/

noncomputable section

open Complex Set Metric Bornology Function
open scoped Topology

namespace Port

variable {γ : Circle → ℂ} {a : ℂ}

/-- A Jordan curve which cuts `a` off from infinity bounds an embedded closed disc centred
at `a`. -/
theorem exists_jordan_disc_centred (hγ : Continuous γ) (hinj : Injective γ) (ha : a ∉ range γ)
    (hb : IsBounded (connectedComponentIn (range γ)ᶜ a)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ F '' ball 0 1 = connectedComponentIn (range γ)ᶜ a ∧
      F 0 = a := by
  obtain ⟨F, hFc, hFi, hFS, hFB, -⟩ := exists_jordan_disc_of_isBounded hγ hinj ha hb
  obtain ⟨w, hw, hwa⟩ : a ∈ F '' ball 0 1 := hFB ▸ mem_connectedComponentIn ha
  rw [mem_ball_zero_iff] at hw
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hmap : ∀ {v : ℂ}, ‖v‖ < 1 → ∀ z, ‖z‖ < 1 → ‖discShift v z‖ < 1 := fun hv z hz ↦
    norm_discShift_lt_one hv hz
  have hcb : MapsTo (discShift (-w)) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rcases hz.lt_or_eq with h | h
    · exact (hmap hw' z h).le
    · exact (norm_discShift_eq_one hw' h).le
  have hleft : ∀ z, ‖z‖ ≤ 1 → discShift (-w) (discShift w z) = z :=
    fun z hz ↦ discShift_neg_discShift hw hz
  have hright : ∀ z, ‖z‖ ≤ 1 → discShift w (discShift (-w) z) = z := fun z hz ↦ by
    simpa using discShift_neg_discShift hw' hz
  refine ⟨F ∘ discShift (-w), hFc.comp (continuousOn_discShift hw') hcb,
    hFi.comp (fun x hx y hy h ↦ ?_) hcb, ?_, ?_, ?_⟩
  · rw [← hright x (mem_closedBall_zero_iff.1 hx), h, hright y (mem_closedBall_zero_iff.1 hy)]
  · rw [image_comp, ← hFS]
    refine congrArg _ (Subset.antisymm ?_ fun z hz ↦ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      simpa using norm_discShift_eq_one hw' (mem_sphere_zero_iff_norm.1 hz)
    · rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_discShift_eq_one hw hz), hleft z hz.le⟩
  · rw [image_comp, ← hFB]
    refine congrArg _ (Subset.antisymm ?_ fun z hz ↦ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      simpa using hmap hw' z (mem_ball_zero_iff.1 hz)
    · rw [mem_ball_zero_iff] at hz
      exact ⟨_, mem_ball_zero_iff.2 (hmap hw z hz), hleft z hz.le⟩
  · simp [discShift, hwa]

end Port
