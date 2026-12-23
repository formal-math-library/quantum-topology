/-
Capping a punctured-space end of an open part of a manifold by a ball.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Capping an end by a ball

An end of an open part `W` of a compact manifold, parametrised by a punctured model space, is
filled in by the missing point.  When `W` less the punctured unit ball of the end is closed in the
manifold, the result is a closed manifold; it is connected when `W` is, and it is oriented when the
end is.

* `Manifold.exists_filled_orientation`: the manifold with the missing point.
* `Manifold.exists_capped`, `Manifold.exists_capped_orientation`: the capped manifold with the chart
  at the new point.
-/

open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

universe v

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {P : Type v} [TopologicalSpace P] [T2Space P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

/-- An end of an open part of a manifold, parametrised by the punctured model space, is filled in by
the missing point.  If the end is parametrised by a positive map the orientation extends. -/
theorem exists_filled_orientation {W : Opens P} {κ : E → P}
    (hκ : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ {0}ᶜ) (hκi : InjOn κ {0}ᶜ)
    (hκW : ∀ x, x ≠ 0 → κ x ∈ W)
    (hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ) :
    ∃ (A : Type v) (_ : TopologicalSpace A) (_ : ChartedSpace E A)
      (_ : IsManifold 𝓘(ℝ, E) ∞ A) (i : E → A) (j : A → P),
      T2Space A ∧ (IsCompact ((W : Set P) \ κ '' (ball 0 1 \ {0})) → CompactSpace A) ∧
        (IsPreconnected (W : Set P) → ConnectedSpace A) ∧
        IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i ∧ Injective i ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j {i 0}ᶜ ∧ InjOn j {i 0}ᶜ ∧
        j '' {i 0}ᶜ = W ∧ (∀ x, x ≠ 0 → j (i x) = κ x) ∧
        ∀ (oE : Orientation 𝓘(ℝ, E) E) (oP : Orientation 𝓘(ℝ, E) P),
          (∀ x, x ≠ 0 → oE.PreservesAt oP κ x) → ∃ oA : Orientation 𝓘(ℝ, E) A,
            oE.Preserves oA i ∧ ∀ z, z ≠ i 0 → oA.PreservesAt oP j z := by
  classical
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let σ : E → W := fun x => if h : κ x ∈ W then ⟨κ x, h⟩ else ⟨κ e, hκW e he⟩
  have hσ : ∀ x, x ≠ 0 → (σ x : P) = κ x := fun x hx => by simp [σ, hκW x hx]
  let U₀ : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hσi : InjOn σ U₀ := fun x hx y hy h =>
    hκi hx hy ((hσ x hx).symm.trans ((congrArg Subtype.val h).trans (hσ y hy)))
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) W
  have hσl : ∀ x ∈ U₀, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ x := fun x hx =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hκ ⟨x, hx⟩) (by
        filter_upwards [isOpen_compl_singleton.mem_nhds (show x ≠ 0 from hx)] with z hz
        exact (hσ z hz).symm))
  obtain ⟨D, hU, hV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U₀ σ hσi hσl
  have h0 : (0 : E) ∉ D.U := fun h => by
    rw [hU] at h
    exact h rfl
  have hne : ∀ x : E, x ≠ 0 → x ∈ D.U := fun x hx => by
    rw [hU]
    exact hx
  have : IsManifold 𝓘(ℝ, E) ∞ D.Space := OpenGluing.isManifold hD
  -- the new point is the only one outside the open part
  have hpts : ∀ z : D.Space, z ≠ D.inl 0 ↔ ∃ w, D.inr w = z := by
    refine fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨x | w, rfl⟩ := D.surjective_proj z
      · exact ⟨D.σ x, D.inr_σ (hne x fun hx => hz (hx ▸ rfl))⟩
      · exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩ h
      exact h0 (D.inl_eq_inr_iff.1 h.symm).1
  let j : D.Space → P := fun z => if h : ∃ w, D.inr w = z then (h.choose : P) else κ e
  have hj : ∀ w : W, j (D.inr w) = w := fun w => by
    have h : ∃ w', D.inr w' = D.inr w := ⟨w, rfl⟩
    simp only [j, dif_pos h]
    exact congrArg Subtype.val (D.inr_injective h.choose_spec)
  have hjl : ∀ w : W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j (D.inr w) := fun w => by
    refine isLocalDiffeomorphAt_of_comp_right (OpenGluing.isLocalDiffeomorphAt_inr hD w) ?_
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hval w)
      (Eventually.of_forall fun y => (hj y).symm)
  have hVmem : ∀ w : W, w ∈ D.V ↔ (w : P) ∈ κ '' {0}ᶜ := fun w => by
    rw [← SetLike.mem_coe, hV]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hσ x hx).symm⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, Subtype.ext ((hσ x hx).trans h)⟩
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, D.inl, j, ?_, ?_, ?_,
    fun x => OpenGluing.isLocalDiffeomorphAt_inl hD x, D.inl_injective, ?_, ?_, ?_, fun x hx => ?_,
    fun oE oP hκo => ?_⟩
  · refine D.t2Space fun x w hx hw => ?_
    obtain rfl : x = 0 := by
      by_contra h
      exact hx (hne x h)
    have hw' : (w : P) ∉ closure (κ '' (ball 0 1 \ {0})) := fun h =>
      hw ((hVmem w).2 (hend ⟨h, w.2⟩))
    refine ⟨ball 0 1, Subtype.val ⁻¹' (closure (κ '' (ball 0 1 \ {0})))ᶜ, isOpen_ball,
      isClosed_closure.isOpen_compl.preimage continuous_subtype_val, mem_ball_self one_pos, hw',
      fun z hz hzU hzB => hzB (subset_closure ⟨z, ⟨hz, ?_⟩, ?_⟩)⟩
    · rintro rfl
      exact h0 hzU
    · rw [hDσ]
      exact (hσ z fun h => h0 (h ▸ hzU)).symm
  · intro hcompact
    have hK : IsCompact (Subtype.val ⁻¹' ((W : Set P) \ κ '' (ball 0 1 \ {0})) : Set W) := by
      refine IsInducing.subtypeVal.isCompact_preimage' hcompact fun p hp => ?_
      exact ⟨⟨p, hp.1⟩, rfl⟩
    refine D.compactSpace (isCompact_closedBall (0 : E) 1) hK (fun x => ?_) fun w => ?_
    · by_cases hx : ‖x‖ ≤ 1
      · exact .inl (mem_closedBall_zero_iff.2 hx)
      · have hx0 : x ≠ 0 := fun h => hx (by simp [h])
        refine .inr ⟨hne x hx0, (D.σ x).2, ?_⟩
        rw [hDσ, hσ x hx0]
        rintro ⟨y, ⟨hy, hy0⟩, hxy⟩
        exact hx ((hκi hy0 hx0 hxy) ▸ (mem_ball_zero_iff.1 hy).le)
    · by_cases hw : (w : P) ∈ κ '' (ball 0 1 \ {0})
      · obtain ⟨x, ⟨hx, hx0⟩, hxw⟩ := hw
        have hwV := (hVmem w).2 ⟨x, hx0, hxw⟩
        refine .inr ⟨hwV, ?_⟩
        have hσx : D.σ x = w := Subtype.ext (by rw [hDσ, hσ x hx0, hxw])
        rw [← hσx, D.τ_σ x (hne x hx0)]
        exact ball_subset_closedBall hx
      · exact .inl ⟨w.2, hw⟩
  · intro hW
    have : PreconnectedSpace W := Subtype.preconnectedSpace hW
    have hu : range D.inl ∪ range D.inr = univ :=
      eq_univ_of_forall fun z => by
        obtain ⟨x | w, rfl⟩ := D.surjective_proj z
        exacts [.inl ⟨x, rfl⟩, .inr ⟨w, rfl⟩]
    refine { toPreconnectedSpace := ⟨hu ▸ ?_⟩, toNonempty := ⟨D.inl 0⟩ }
    exact (isPreconnected_range D.continuous_inl).union (D.inl e) (mem_range_self _)
      ⟨D.σ e, D.inr_σ (hne e he)⟩ (isPreconnected_range D.continuous_inr)
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (hpts z).1 hz
    exact hjl w
  · intro z hz z' hz' h
    obtain ⟨w, rfl⟩ := (hpts z).1 hz
    obtain ⟨w', rfl⟩ := (hpts z').1 hz'
    rw [hj, hj] at h
    rw [Subtype.ext h]
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := (hpts z).1 hz
      rw [hj]
      exact w.2
    · intro hp
      exact ⟨D.inr ⟨p, hp⟩, (hpts _).2 ⟨_, rfl⟩, hj _⟩
  · rw [← D.inr_σ (hne x hx), hj, hDσ]
    exact hσ x hx
  · have hD1 : D.IsSmooth 𝓘(ℝ, E) 1 :=
      ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
    obtain ⟨oA, hl, hr⟩ := OpenGluing.exists_orientation hD1 oE (oP.restrictOpens W)
      (fun x hx => by
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        rw [hDσ]
        refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : W → P))
          (oP.restrictOpens_preserves W _) ((hκo x hx0).congr_of_eventuallyEq ?_)
          ((hval _).mdifferentiableAt (by simp)) ((hσl x hx0).mdifferentiableAt (by simp))
        filter_upwards [isOpen_compl_singleton.mem_nhds (show x ≠ 0 from hx0)] with z hz
        exact (hσ z hz).symm)
    refine ⟨oA, hl, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := (hpts z).1 hz
    exact Orientation.PreservesAt.of_comp_right (hr w)
      ((oP.restrictOpens_preserves W w).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (hj y).symm))
      ((hjl w).mdifferentiableAt (by simp))
      ((OpenGluing.isLocalDiffeomorphAt_inr hD w).mdifferentiableAt (by simp))

/-- An end of an open part of a manifold, parametrised by the punctured model space, can be capped
by a ball.  If the end is parametrised by a positive map the orientation extends. -/
theorem exists_capped_orientation {W : Opens P} {κ : E → P}
    (hκ : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ {0}ᶜ) (hκi : InjOn κ {0}ᶜ)
    (hκW : ∀ x, x ≠ 0 → κ x ∈ W)
    (hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ)
    (hcompact : IsCompact ((W : Set P) \ κ '' (ball 0 1 \ {0}))) :
    ∃ (A : Type v) (_ : TopologicalSpace A) (_ : ChartedSpace E A)
      (_ : IsManifold 𝓘(ℝ, E) ∞ A) (i : E → A) (j : A → P),
      T2Space A ∧ CompactSpace A ∧ (IsPreconnected (W : Set P) → ConnectedSpace A) ∧
        IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i ∧ Injective i ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j {i 0}ᶜ ∧ InjOn j {i 0}ᶜ ∧
        j '' {i 0}ᶜ = W ∧ (∀ x, x ≠ 0 → j (i x) = κ x) ∧
        ∀ (oE : Orientation 𝓘(ℝ, E) E) (oP : Orientation 𝓘(ℝ, E) P),
          (∀ x, x ≠ 0 → oE.PreservesAt oP κ x) → ∃ oA : Orientation 𝓘(ℝ, E) A,
            oE.Preserves oA i ∧ ∀ z, z ≠ i 0 → oA.PreservesAt oP j z :=
  let ⟨A, h1, h2, h3, i, j, h4, h5, h6⟩ := exists_filled_orientation hκ hκi hκW hend
  ⟨A, h1, h2, h3, i, j, h4, h5 hcompact, h6⟩

/-- An end of an open part of a compact manifold, parametrised by the punctured model space, can
be capped by a ball. -/
theorem exists_capped [CompactSpace P] {W : Opens P} {κ : E → P}
    (hκ : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ κ {0}ᶜ) (hκi : InjOn κ {0}ᶜ)
    (hκW : ∀ x, x ≠ 0 → κ x ∈ W)
    (hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ)
    (hclosed : IsClosed ((W : Set P) \ κ '' (ball 0 1 \ {0}))) :
    ∃ (A : Type v) (_ : TopologicalSpace A) (_ : ChartedSpace E A)
      (_ : IsManifold 𝓘(ℝ, E) ∞ A) (i : E → A) (j : A → P),
      T2Space A ∧ CompactSpace A ∧ (IsPreconnected (W : Set P) → ConnectedSpace A) ∧
        IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i ∧ Injective i ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j {i 0}ᶜ ∧ InjOn j {i 0}ᶜ ∧
        j '' {i 0}ᶜ = W ∧ ∀ x, x ≠ 0 → j (i x) = κ x :=
  let ⟨A, h1, h2, h3, i, j, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
    exists_capped_orientation hκ hκi hκW hend hclosed.isCompact
  ⟨A, h1, h2, h3, i, j, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end Manifold
