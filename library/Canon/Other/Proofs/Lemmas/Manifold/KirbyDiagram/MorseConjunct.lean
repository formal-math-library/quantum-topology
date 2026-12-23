import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowHeight
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Wedge

/-!
# The Morse function of a handle order orders the handlebody

A handlebody made of a stretched ball and the handles of boxes at the saddles of index two, filling
the complement of the high orbits, is ordered by the Morse function: the part up to the upper level
lies in it, the centres of the handles are the critical points of index two, the cores descend from
them and the collar of the ball rises. A homeomorphism that is the identity near that part, as the
one turning the high orbits into a wedge of circles, keeps all this.

## Main results

* `Canon.IsHandleOrder.hasMorseIndex_iff`, `Canon.IsHandleOrder.sublevel_subset`;
* `Canon.IsHandleOrder.isClosingFunction`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open FlowHandle

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {a b : ℝ}

/-- The Morse indices are the indices of the zeros. -/
theorem IsHandleOrder.hasMorseIndex_iff (h : IsHandleOrder f X φ a b) {p : M} {i : ℕ} :
    HasMorseIndex 4 f p i ↔ IsLinearZero X p i := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨-, χ, hχ⟩ := id hp
    exact (h.isGradientLike.hasMorseIndex_iff
      (hχ.isNondegenerateCriticalPoint
        (h.isMorse.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1).1 hp
  · exact (h.isGradientLike.hasMorseIndex_iff
      (h.isGradientLike.isCriticalPoint_of_field_eq_zero hp.field_eq_zero)).2 hp

/-- The part up to the upper level lies off the high orbits. -/
theorem IsHandleOrder.sublevel_subset (h : IsHandleOrder f X φ a b) :
    {x | f x ≤ b} ⊆ (highOrbits X φ)ᶜ := fun x hx ⟨q, i, hi, hq, hlim⟩ => by
  have h1 : f q ≤ f (φ 0 x) :=
    (h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x).le_of_tendsto
      ((h.isMorse.1.continuous.tendsto q).comp hlim) 0
  rw [h.isFlow.map_zero] at h1
  exact (h.index_high q i hq hi).not_ge (h1.trans hx)

omit [T2Space M] in
/-- At its origin the handle of a box is the centre of the box. -/
theorem FlowHandle.IsFlowBox.handle_zero {c : ℂ × ℂ → M} (hc : IsFlowBox φ c)
    (hφ : IsFlowOf φ X) : handle φ c 0 = c 0 := by
  have h0 : profile (0 : ℂ × ℂ) = 0 := by simp [profile]
  rw [handle, h0]
  exact hc.boxExtend_of_mem hφ (by simp [boxOrbits]) (by simp [boxDomain])

/-- The Morse function of a handle order is a closing function of the handlebody of a stretched
ball and the handles of the boxes at its saddles of index two, also moved by a homeomorphism which
is the identity near the part up to the upper level. -/
theorem IsHandleOrder.isClosingFunction (h : IsHandleOrder f X φ a b) {e : M ≃ₜ M}
    (he : ∀ x, f x ≤ b → ∀ᶠ y in 𝓝 x, e y = y) {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)} {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 4) → M} {σ : {i // i ∉ S} → ℂ × ℂ → M}
    (hfill : ψ '' F.toLink.dottedBall S Δ ∪ (⋃ i, range (σ i)) = (highOrbits X φ)ᶜ)
    {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
    {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M} (hball : IsFlowBall φ Z B Ψ κ)
    (hZ : Z ⊆ F.toLink.sphereImage) {w : SphereThree → ℝ}
    (hw : ∀ q ∉ Z, w q ∈ Icc (0 : ℝ) 1) (hψ : ψ = stretchedBall φ κ Ψ w)
    {J : Type*} {c : J → ℂ × ℂ → M} (hc : ∀ j, IsFlowBox φ (c j))
    (hcentre : ∀ x, IsLinearZero X x 2 ↔ ∃ j, c j 0 = x)
    {g : {i // i ∉ S} → J} (hg : Surjective g) (hσ : ∀ i, σ i = handle φ (c (g i)))
    (hS : S.card = {x | IsLinearZero X x 1}.ncard) :
    F.IsClosingFunction S Δ (e ∘ ψ) (fun i => e ∘ σ i) f b := by
  have hX := h.isGradientLike
  have hφ := h.isFlow
  have hcf : Continuous f := h.isMorse.1.continuous
  have hid : ∀ x, f x ≤ b → e x = x := fun x hx => (he x hx).self_of_nhds
  have hmid : ∀ j, f (c j 0) < b := fun j =>
    (h.index_middle _ ((hcentre _).2 ⟨j, rfl⟩)).2
  refine ⟨h.isMorse, fun x hx => ?_, fun x i hi => ?_, ?_, ?_, ?_, fun x => ?_,
    fun i u hu r hr => ?_, fun q hq r hr hle => ?_⟩
  · have hx' := h.sublevel_subset hx
    rw [← hfill] at hx'
    rw [← hid x hx]
    rcases hx' with ⟨y, hy, rfl⟩ | hx'
    · exact .inl ⟨y, hy, rfl⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx'
      exact .inr (mem_iUnion.2 ⟨i, p, rfl⟩)
  · rcases h.index_cases (h.hasMorseIndex_iff.1 hi) with ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h1.trans h.lt, fun h3 => by omega⟩
    · exact ⟨fun _ => h1.2, fun h3 => by omega⟩
    · exact ⟨fun h3 => by omega, fun _ => h1⟩
  · simpa only [h.hasMorseIndex_iff] using h.existsUnique_source
  · simpa only [h.hasMorseIndex_iff] using h.existsUnique_sink
  · simpa only [h.hasMorseIndex_iff] using hS.symm
  · have hσ0 : ∀ i, e (σ i (0, 0)) = c (g i) 0 := fun i => by
      rw [hσ, show ((0, 0) : ℂ × ℂ) = 0 from rfl, (hc _).handle_zero hφ, hid _ (hmid _).le]
    simp only [h.hasMorseIndex_iff, hcentre, comp_apply, hσ0]
    exact ⟨fun ⟨j, hj⟩ => (hg j).elim fun i hi => ⟨i, hi ▸ hj⟩, fun ⟨i, hi⟩ => ⟨g i, hi⟩⟩
  · -- the core lies below its centre, so near it the homeomorphism is the identity
    have hcont : Continuous fun s : ℝ => handle φ (c (g i)) (s • u, 0) :=
      (continuous_iff_continuousAt.2 fun p =>
        ((hc (g i)).isLocalDiffeomorphAt_handle hφ p).contMDiffAt.continuousAt).comp (by fun_prop)
    have hneg := fun {s : ℝ} (hs : 0 < s) =>
      (hc (g i)).deriv_height_handle_neg hX hφ h.isMorse.1 hu hs
    have hlt : f (handle φ (c (g i)) (r • u, 0)) < b := by
      have hanti := strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
        (hcf.comp hcont).continuousOn fun s hs => hneg (by simpa using hs)
      have h0 : handle φ (c (g i)) ((0 : ℝ) • u, 0) = c (g i) 0 := by
        rw [zero_smul]
        exact (hc (g i)).handle_zero hφ
      exact (hanti self_mem_Ici hr.le hr).trans_le ((congrArg f h0).trans_le (hmid (g i)).le)
    have hev : (fun s : ℝ => f ((e ∘ σ i) (s * u, 0))) =ᶠ[𝓝 r]
        fun s => f (handle φ (c (g i)) (s • u, 0)) :=
      ((hcont.tendsto r).eventually (he _ hlt.le)).mono fun s hs => by
        simp only [hσ, comp_apply, ← Complex.real_smul]
        exact congrArg f hs
    rw [hev.deriv_eq]
    exact hneg hr
  · have hqZ : q ∉ Z := fun hq' => hq (hZ hq')
    have hr0 : 0 < r := inv_sqrt_two_pos.trans hr.1
    have hcont : ContinuousAt
        (fun s : ℝ => ψ (s • (q : EuclideanSpace ℝ (Fin 4)))) r := by
      have hT : ContinuousAt (fun s : ℝ => handleTime (w q) (-Real.log s)) r :=
        ContinuousAt.comp (g := handleTime (w q))
          (hasDerivAt_handleTime (hw q hqZ).1
            (.inr (neg_pos.2 (Real.log_neg hr0 hr.2)))).continuousAt
          (Real.continuousAt_log hr0.ne').neg
      refine ContinuousAt.congr_of_eventuallyEq (ContinuousAt.comp
        (f := fun s : ℝ => (handleTime (w q) (-Real.log s), κ q))
        hφ.continuous.continuousAt (hT.prodMk continuousAt_const)) ?_
      filter_upwards [eventually_gt_nhds hr.1] with s hs
      rw [hψ]
      exact stretchedBall_smul hs q
    have hfix : e (ψ (r • (q : EuclideanSpace ℝ (Fin 4)))) =
        ψ (r • (q : EuclideanSpace ℝ (Fin 4))) := e.injective (hid _ hle)
    have hev : (fun s : ℝ => f (e (ψ (s • (q : EuclideanSpace ℝ (Fin 4)))))) =ᶠ[𝓝 r]
        fun s => f (ψ (s • (q : EuclideanSpace ℝ (Fin 4)))) :=
      (hcont.eventually (he (ψ (r • (q : EuclideanSpace ℝ (Fin 4)))) (by rwa [← hfix]))).mono
        fun s hs => congrArg f hs
    simp only [comp_apply]
    rw [hev.deriv_eq, hψ]
    exact hball.deriv_height_stretchedBall_pos hX hφ h.isMorse.1 hqZ (hw q hqZ) hr

end Canon

end
