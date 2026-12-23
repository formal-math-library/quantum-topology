/-
The map of a low level which exchanges the crossing points of two side flows.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Extension
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet

/-!
# The exchange of two side flows on a low level

Two side flows with one middle level and the same circles, whose heights agree at the bottom, have
the same low level.  Climbing along the first to the middle level and descending along the second
gives a homeomorphism of the low level without the two finite sets of feet, and near a foot of the
first it is near the feet of the second.  So it extends to a homeomorphism of the low level.

## Main results

* `Sutured.Slides.IsSideFlow.exists_homeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g g' : M → ℝ} {Θ Θ' : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a a' : Fin d → M} {c : ℝ} {F : Set M}

/-- Two heights with the same zero set in the interior which agree at the bottom have the same
lower side. -/
theorem height_nonpos (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ') {b : ℝ}
    (hb : -1 < b) (hgg : ∀ q, g q ≤ b → g' q = g q) {q : M} (hq : q ∈ (𝓡∂ 3).interior M)
    (h0 : g q ≤ 0) : g' q ≤ 0 := by
  refine H.flow.height_nonpos_of_le H'.flow.contMDiff_height.continuous (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx h1 h2 => ?_) hq h0
  · have := Set.ext_iff.1 (H'.range_eq.symm.trans H.range_eq) x
    exact ⟨fun e => (this.1 ⟨hx, e⟩).2, fun e => (this.2 ⟨hx, e⟩).2⟩
  · rw [hgg x (hx.trans hb.le)]
    exact hx.trans_lt (by norm_num)
  · obtain ⟨i, rfl⟩ := H.mem_range x hx h1 h2.le
    exact ⟨H.mem_interior i, H.frequently_lt i⟩

/-- The exchange of crossings, extended over the feet of the first flow. -/
theorem exists_continuous_exchange (H : IsSideFlow ι C a v g Θ)
    (H' : IsSideFlow ι C a' v' g' Θ') (hc : -1 < c) (hc0 : c ≤ 0) (hca : ∀ i, c < g (a i))
    (hca' : ∀ i, c < g' (a' i)) (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hsad' : ∀ i, ∃ k Φ, IsSaddleChart v' (a' i) k Φ)
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c)
    (hF' : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g' q = c) [ChartedSpace ℂ F] :
    ∃ ψ : F → F, Continuous ψ ∧ ∀ y : F, (∃ t, g (Θ t y) = 0) →
      (ψ y : M) = levelPoint g' Θ' c (levelPoint g Θ 0 y) := by
  classical
  have h := H.flow
  have h' := H'.flow
  set f : F → F := fun y => if hy : levelPoint g' Θ' c (levelPoint g Θ 0 y) ∈ F then
    ⟨_, hy⟩ else y
  have hfv : ∀ y : F, (∃ t, g (Θ t y) = 0) →
      (f y : M) = levelPoint g' Θ' c (levelPoint g Θ 0 y) := fun y hy => by
    obtain ⟨w, hw, hwy, -⟩ := H.exists_crossing hc hc0 hca ((hF y).1 y.2).1 ((hF y).1 y.2).2 hy
    have hlow := H'.levelPoint_low hc hc0 hca' hw
    rw [hwy] at hlow
    simp only [f, dif_pos ((hF' _).2 ⟨hlow.1, hlow.2.1⟩)]
  set P : Set F := {y | ¬∃ t, g (Θ t y) = 0}
  set P' : Set F := {y | ¬∃ t, g' (Θ' t y) = 0}
  have hP : P.Finite := ((H.finite_feet hc hc0 hca hsad).preimage
    Subtype.val_injective.injOn).subset fun y hy => ⟨((hF y).1 y.2).2, hy⟩
  have hP' : P'.Finite := ((H'.finite_feet hc hc0 hca' hsad').preimage
    Subtype.val_injective.injOn).subset fun y hy => ⟨((hF' y).1 y.2).2, hy⟩
  -- off the feet
  have hmid : ∀ y : F, y ∉ P → ContinuousAt (fun x : F => levelPoint g Θ 0 x) y ∧
      ∀ᶠ x : F in 𝓝 y, ∃ t, g (Θ t x) = 0 := fun y hy => by
    have hv : v y ≠ 0 := H.field_ne_zero_of_exists_time hc hca (((hF y).1 y.2).2.trans_le hc0)
      ⟨0, by rw [h.map_zero]; exact ((hF y).1 y.2).2⟩
    exact ⟨(h.continuousAt_flow_levelTime hv (not_not.1 hy)).comp
        continuous_subtype_val.continuousAt,
      (continuous_subtype_val.continuousAt.eventually
        (h.eventually_levelTime_mem hv (not_not.1 hy) one_pos)).mono fun _ hx => hx.1⟩
  have hf : ∀ y ∉ P, ContinuousAt f y := by
    intro y hy
    obtain ⟨hyc, hye⟩ := hmid y hy
    obtain ⟨w, hw, hwy, -⟩ :=
      H.exists_crossing hc hc0 hca ((hF y).1 y.2).1 ((hF y).1 y.2).2 (not_not.1 hy)
    have hv' : v' (levelPoint g Θ 0 y) ≠ 0 :=
      hwy ▸ H'.field_ne_zero_of_eq_zero (H'.range_eq.subset (mem_range_self w)).2
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine (ContinuousAt.comp (g := levelPoint g' Θ' c) (f := fun x : F => levelPoint g Θ 0 x)
      (h'.continuousAt_flow_levelTime hv'
        (hwy ▸ (H'.exists_time_iff_not_mem_range hc hc0 hca' w).2 hw)) hyc).congr ?_
    exact hye.mono fun x hx => (hfv x hx).symm
  -- near the feet
  have hnear : ∀ p ∈ P, ∀ O, IsOpen O → P' ⊆ O → ∀ᶠ x in 𝓝[Pᶜ] p, f x ∈ O := by
    intro p hp O hO hP'O
    obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO
    have hfeet : {q | q ∈ (𝓡∂ 3).interior M ∧ g' q = c ∧ ¬∃ t, g' (Θ' t q) = 0} ⊆ O₁ :=
      fun q hq => hP'O (show (⟨q, (hF' q).2 ⟨hq.1, hq.2.1⟩⟩ : F) ∈ P' from hq.2.2)
    set O₂ := interior {z : M | c ≤ g' z ∧ g' z ≤ 0 →
      (∃ t, g' (Θ' t z) = c) → levelPoint g' Θ' c z ∈ O₁}
    have hcircle : ∀ i, ι '' range (C i) ⊆ O₂ := by
      rintro i _ ⟨w, hw, rfl⟩
      refine mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1
        (H'.eventually_levelPoint_mem_bottom hc hc0 hca' (y₀ := ι w) (fun hex => ?_) hO₁ hfeet))
      exact (H'.exists_time_iff_not_mem_range hc hc0 hca' w).1 hex i hw
    have hpc := (hF p).1 p.2
    have hO₂ := H.eventually_levelPoint_mem hpc.1 hp isOpen_interior hcircle
    rw [eventually_nhdsWithin_iff] at hO₂ ⊢
    filter_upwards [continuous_subtype_val.continuousAt.eventually hO₂] with x hx hxP
    have hxc := (hF x).1 x.2
    obtain ⟨w, hw, hwx, -⟩ := H.exists_crossing hc hc0 hca hxc.1 hxc.2 (not_not.1 hxP)
    obtain ⟨hwi, hw0⟩ := H'.range_eq.subset (mem_range_self w)
    have hz := interior_subset (hx ⟨hxc.1, hxc.2.trans_le hc0⟩ (not_not.1 hxP))
    rw [← hwx] at hz
    show (f x : M) ∈ O₁
    rw [hfv x (not_not.1 hxP), ← hwx]
    exact hz ⟨hw0.symm ▸ hc0, hw0.le⟩ ((H'.exists_time_iff_not_mem_range hc hc0 hca' w).2 hw)
  obtain ⟨ψ, hψ, hψf, -⟩ := exists_continuous_extension hP hP' hf hnear
  exact ⟨ψ, hψ, fun y hy => by rw [hψf y (not_not.2 hy), hfv y hy]⟩

/-- **The exchange is a homeomorphism of the low level.** -/
theorem exists_homeomorph (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hc : -1 < c) (hc0 : c ≤ 0) (hca : ∀ i, c < g (a i)) (hca' : ∀ i, c < g' (a' i))
    (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hsad' : ∀ i, ∃ k Φ, IsSaddleChart v' (a' i) k Φ)
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c)
    (hF' : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g' q = c) [ChartedSpace ℂ F] :
    ∃ ψ : F ≃ₜ F, ∀ y : F, (∃ t, g (Θ t y) = 0) →
      (ψ y : M) = levelPoint g' Θ' c (levelPoint g Θ 0 y) := by
  obtain ⟨ψ, hψ, hψv⟩ := H.exists_continuous_exchange H' hc hc0 hca hca' hsad hsad' hF hF'
  obtain ⟨χ, hχ, hχv⟩ := H'.exists_continuous_exchange H hc hc0 hca' hca hsad' hsad hF' hF
  suffices hinv : ∀ {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g g' : M → ℝ} {Θ Θ' : ℝ → M → M}
      {a a' : Fin d → M}, IsSideFlow ι C a v g Θ → IsSideFlow ι C a' v' g' Θ' →
      (∀ i, c < g (a i)) → (∀ i, c < g' (a' i)) → (∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ) →
      (∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c) → ∀ {ψ χ : F → F}, Continuous ψ →
      Continuous χ →
      (∀ y : F, (∃ t, g (Θ t y) = 0) →
        (ψ y : M) = levelPoint g' Θ' c (levelPoint g Θ 0 y)) →
      (∀ y : F, (∃ t, g' (Θ' t y) = 0) →
        (χ y : M) = levelPoint g Θ c (levelPoint g' Θ' 0 y)) → χ ∘ ψ = id from
    ⟨⟨⟨ψ, χ, congr_fun (hinv H H' hca hca' hsad hF hψ hχ hψv hχv),
      congr_fun (hinv H' H hca' hca hsad' hF' hχ hψ hχv hψv)⟩, hψ, hχ⟩, hψv⟩
  intro v v' g g' Θ Θ' a a' H H' hca hca' hsad hF ψ χ hψ hχ hψv hχv
  have hP : {y : F | ¬∃ t, g (Θ t y) = 0}.Finite :=
    ((H.finite_feet hc hc0 hca hsad).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨((hF y).1 y.2).2, hy⟩
  refine Continuous.ext_on (dense_compl_of_finite hP) (hχ.comp hψ) continuous_id fun y hy => ?_
  obtain ⟨w, hw, hwy, hlow⟩ :=
    H.exists_crossing hc hc0 hca ((hF y).1 y.2).1 ((hF y).1 y.2).2 (not_not.1 hy)
  have hψy : (ψ y : M) = levelPoint g' Θ' c (ι w) := by rw [hwy]; exact hψv y (not_not.1 hy)
  obtain ⟨-, -, hr', hback⟩ := H'.levelPoint_low hc hc0 hca' hw
  rw [← hψy] at hr' hback
  refine Subtype.ext ?_
  show (χ (ψ y) : M) = y
  rw [hχv _ hr', hback, hlow]

end Sutured.Slides.IsSideFlow

end
