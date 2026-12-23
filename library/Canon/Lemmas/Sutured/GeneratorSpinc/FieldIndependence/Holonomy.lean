/-
The holonomy between two side flows on a low level.
-/
import Canon.Lemmas.Port.Manifold.PeripheralRigid.SurfaceTree
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Core
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Differential
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Map
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Paths

/-!
# The holonomy of two side flows

Two side flows with one middle level, the same circles and the same heights at the bottom give a
homeomorphism of a low level: climb along the first, descend along the second.  Off the feet of
the first it is smooth of positive sense, it is the identity outside a compact set where the
orbits agree, and it keeps every path between points outside this set up to homotopy.

## Main results

* `Sutured.Slides.IsSideFlow.exists_holonomy`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g g' : M → ℝ} {Θ Θ' : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {ι : S → M}
  {C : Fin d → Circle → S} {a a' : Fin d → M}

/-- **The holonomy of two side flows.** -/
theorem exists_holonomy (H : IsSideFlow ι C a v g Θ) (H' : IsSideFlow ι C a' v' g' Θ')
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hpos : ∀ z, IsPositiveFrame o (ι z) ![v (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I])
    (hpos' : ∀ z, IsPositiveFrame o (ι z) ![v' (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I])
    {c b : ℝ} (hc : -1 < c) (hc0 : c < 0) (hcb : c < b) (hba : ∀ i, b < g (a i))
    (hba' : ∀ i, b < g' (a' i)) (hsad : ∀ i, ∃ k Φ, IsSaddleChart v (a i) k Φ)
    (hsad' : ∀ i, ∃ k Φ, IsSaddleChart v' (a' i) k Φ)
    (hgg : ∀ q, g q ≤ b ∨ g' q ≤ b → g' q = g q)
    {K₀ : Set S} (hK₀ : IsCompact K₀) (hCK : ∀ i, range (C i) ⊆ K₀)
    (hagree : ∀ z ∉ K₀, ∀ s : ℝ, c ≤ g (Θ s (ι z)) → g (Θ s (ι z)) ≤ 0 →
      ∃ s', Θ' s' (ι z) = Θ s (ι z))
    [ChartedSpace ℂ {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c}]
    (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
      (Subtype.val : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} → M))
    (hjpos : ∀ z : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c}, IsPositiveFrame o (z : M)
      ![v z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z Complex.I])
    (hjr : ∀ z : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c}, ∃ π : M → ℂ,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (z : M) ∧ ∀ᶠ x in 𝓝 z, π x.1 = chartAt ℂ z x) :
    ∃ (ψ : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} ≃ₜ
        {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c})
      (P K : Set {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c}) (hoff : EqOn ψ id Kᶜ),
      P.Finite ∧ IsCompact K ∧ P ⊆ K ∧
      (Subtype.val '' P = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = c ∧ ¬∃ t, g (Θ t q) = 0}) ∧
      (∀ y, y ∈ K ↔ ∀ z ∉ K₀, levelPoint g Θ c (ι z) ≠ y.1) ∧
      (∀ {x y} (hx : x ∉ K) (hy : y ∉ K) (p : Path x y), (∀ t, p t ∉ P) →
        ((p.map ψ.continuous).cast (hoff hx).symm (hoff hy).symm).Homotopic p) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ Pᶜ ∧
      (∀ y ∉ P, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y)) ∧
      ∀ z, (∀ i, z ∉ range (C i)) → ∀ y, y.1 = levelPoint g Θ c (ι z) →
        (ψ y).1 = levelPoint g' Θ' c (ι z) := by
  have h := H.flow
  have h' := H'.flow
  have hgc := h.contMDiff_height.continuous
  have hca : ∀ i, c < g (a i) := fun i => hcb.trans (hba i)
  have hca' : ∀ i, c < g' (a' i) := fun i => hcb.trans (hba' i)
  have hlow : ∀ q, g q = c ↔ g' q = c := fun q =>
    ⟨fun e => (hgg q (Or.inl (e.trans_le hcb.le))).trans e,
      fun e => (hgg q (Or.inr (e.trans_le hcb.le))).symm.trans e⟩
  have hF : ∀ q, q ∈ {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} ↔
      q ∈ (𝓡∂ 3).interior M ∧ g q = c := fun q => Iff.rfl
  have hF' : ∀ q, q ∈ {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} ↔
      q ∈ (𝓡∂ 3).interior M ∧ g' q = c := fun q =>
    and_congr_right fun _ => hlow q
  have hside : ∀ q ∈ (𝓡∂ 3).interior M, c ≤ g q ∧ g q ≤ 0 ↔ c ≤ g' q ∧ g' q ≤ 0 :=
    fun q hq => and_congr
      ⟨fun h1 => not_lt.1 fun h2 => by linarith [hgg q (Or.inr (h2.trans hcb).le)],
        fun h1 => not_lt.1 fun h2 => by linarith [hgg q (Or.inl (h2.trans hcb).le)]⟩
      ⟨H.height_nonpos H' (hc.trans hcb) (fun x hx => hgg x (Or.inl hx)) hq,
        H'.height_nonpos H (hc.trans hcb) (fun x hx => (hgg x (Or.inr hx)).symm) hq⟩
  obtain ⟨ψ, hψ⟩ := H.exists_homeomorph H' hc hc0.le hca hca' hsad hsad' hF hF'
  set P : Set {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} := {y | ¬∃ t, g (Θ t y) = 0}
  set K : Set {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} :=
    {y | ∀ z ∉ K₀, levelPoint g Θ c (ι z) ≠ y}
  have hP : P.Finite := ((H.finite_feet hc hc0.le hca hsad).preimage
    Subtype.val_injective.injOn).subset fun y hy => ⟨y.2.2, hy⟩
  have hPK : P ⊆ K := fun y hy z hz => H.mem_core_of_no_time hc hc0.le hca hCK hy hz
  have hout : ∀ y ∉ K, ∃ z ∉ K₀, levelPoint g Θ c (ι z) = y := fun y hy => by
    simp only [K, mem_ofPred_eq, not_forall, not_not, exists_prop] at hy
    exact hy
  have horb : ∀ y ∉ K, ∀ s, c ≤ g (Θ s y) → g (Θ s y) ≤ 0 → ∃ s', Θ' s' y = Θ s y := by
    intro y hy s h1 h2
    obtain ⟨z, hz, hzy⟩ := hout y hy
    obtain ⟨s₀, hs₀⟩ := hagree z hz (levelTime g Θ c (ι z))
      (show c ≤ g (levelPoint g Θ c (ι z)) by rw [hzy]; exact y.2.2.ge)
      (show g (levelPoint g Θ c (ι z)) ≤ 0 by rw [hzy]; exact y.2.2.trans_le hc0.le)
    change Θ' s₀ (ι z) = levelPoint g Θ c (ι z) at hs₀
    rw [hzy] at hs₀
    rw [← hzy, levelPoint, ← h.map_add] at h1 h2
    obtain ⟨s₁, hs₁⟩ := hagree z hz _ h1 h2
    refine ⟨s₁ - s₀, ?_⟩
    rw [← hs₀, ← h'.map_add, sub_add_cancel, hs₁, hs₀, ← hzy, levelPoint, ← h.map_add]
  have hcross : ∀ z, (∀ i, z ∉ range (C i)) → ∀ y : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c},
      y.1 = levelPoint g Θ c (ι z) →
      (ψ y).1 = levelPoint g' Θ' c (ι z) := fun z hz y hy => by
    obtain ⟨-, -, h2, h3⟩ := H.levelPoint_low hc hc0.le hca hz
    rw [← hy] at h2 h3
    rw [hψ y h2, h3]
  have hoff : EqOn ψ id Kᶜ := fun y hy => Subtype.ext <| by
    obtain ⟨z, hz, hzy⟩ := hout y hy
    have hzC : ∀ i, z ∉ range (C i) := fun i hi => hz (hCK i hi)
    have hv : v' (ι z) ≠ 0 :=
      H'.field_ne_zero_of_eq_zero (H'.range_eq.subset (mem_range_self z)).2
    obtain ⟨s', hs'⟩ := hagree z hz (levelTime g Θ c (ι z))
      (show c ≤ g (levelPoint g Θ c (ι z)) by rw [hzy]; exact y.2.2.ge)
      (show g (levelPoint g Θ c (ι z)) ≤ 0 by rw [hzy]; exact y.2.2.trans_le hc0.le)
    change Θ' s' (ι z) = levelPoint g Θ c (ι z) at hs'
    rw [hzy] at hs'
    rw [hcross z hzC y hzy.symm, id, levelPoint,
      h'.levelTime_eq hv (t := s') (by rw [hs']; exact (hlow _).1 y.2.2), hs']
  have hopen : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hev : ∀ y ∉ P, ∀ᶠ x : {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} in 𝓝 y,
      (ψ x : M) = levelPoint g' Θ' c (levelPoint g Θ 0 x) := fun y hy =>
    (hopen.eventually_mem hy).mono fun x hx => hψ x (not_not.1 hx)
  refine ⟨ψ, P, K, hoff, hP, H.isCompact_core hc hc0.le hca hCK hK₀ hF, hPK, ?_, fun y => Iff.rfl,
    ?_, ?_, ?_, hcross⟩
  · ext q
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2.1, y.2.2, hy⟩, fun hq => ⟨⟨q, hq.1, hq.2.1⟩, hq.2.2, rfl⟩⟩
  · intro x y hx hy p hp
    have : LocallyPathConnectedSpace {q : M | q ∈ (𝓡∂ 3).interior M ∧ g q = c} :=
      ChartedSpace.locallyPathConnectedSpace ℂ _
    exact H.homotopic_exchange H' hc hc0 hca hca' hF hF' hside
      (fun z => Port.exists_nhds_loops_nullhomotopic_of_model 𝓘(ℝ, ℂ) z) hP p
      ((p.map ψ.continuous).cast (hoff hx).symm (hoff hy).symm)
      (fun t => not_not.1 (hp t)) (fun t => hψ (p t) (not_not.1 (hp t)))
      (horb x hx) (horb y hy)
  · exact fun y hy => (H.contMDiffAt_exchange H' hc hc0.le hca hca' hF hj hjr
      ψ.continuous.continuousAt (not_not.1 hy) (hev y hy)).1.contMDiffWithinAt
  · exact fun y hy => H.det_exchange_pos H' hc hc0.le hca hca'
      (fun q hq => ((hgc.tendsto q).eventually (eventually_lt_nhds (hq.trans_lt hcb))).mono
        fun x hx => hgg x (Or.inl hx.le))
      hι hpos hpos' hF hj hjpos hjr ψ.continuous.continuousAt (not_not.1 hy) (hev y hy)

end Sutured.Slides.IsSideFlow

end
