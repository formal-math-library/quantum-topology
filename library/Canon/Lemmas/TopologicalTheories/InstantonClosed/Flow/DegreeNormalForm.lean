/-
Additive homotopy invariants of gauge transformations are multiples of the degree.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.CapPiece
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SpherePiece

/-!
# The normal form of a gauge transformation

A small cap piece at a positive preimage of `-1` is, through a piece identified frame to frame
with a piece of the three-sphere, homotopic to the identity of the sphere.  So a function of gauge
transformations which is additive, invariant under homotopies and vanishes on such pieces
vanishes, and one which takes the value `c` on them is `c` times the degree.

## Main results

* `FarTopology.InstantonClosed.eq_mul_gaugeDegree_of_pieces`: the characterisation of the degree.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

/-- The identity of the three-sphere is injective. -/
theorem injective_unitQuaternion : Function.Injective unitQuaternion := fun _ _ h =>
  Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- An additive, homotopy invariant function which vanishes on the pieces vanishes. -/
theorem eq_zero_of_pieces {A : Type} [AddCommGroup A] {Φ : (M → ℍ[ℝ]) → A}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Φ (g * h) = Φ g + Φ h)
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    (hpiece : ∀ (e' : OrientedFrame o) (As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ a b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × M => As q.1 q.2 a b) →
      (∀ s x, 0 < (As s x).det) → (∀ x, As 0 x = 1) →
      (∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x) →
      ∀ τ : OpenPartialHomeomorph M RoundThree,
      IsFrameIdentification e'.toFun sphereModel.toFun τ →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup RoundThree, ∀ K : Set M, IsCompact K → K ⊆ τ.source →
      (∀ x ∉ K, g x = 1) → (∀ y ∉ τ '' K, h y = 1) → (∀ x ∈ τ.source, h (τ x) = g x) →
      (∃ Hs : ℝ → RoundThree → ℍ[ℝ],
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × RoundThree => Hs q.1 q.2) ∧
        (∀ s, Hs s ∈ gaugeGroup RoundThree) ∧ Hs 0 = h ∧ Hs 1 = unitQuaternion) → Φ g = 0)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : Φ g = 0 := by
  suffices hcap : ∀ γ ∈ gaugeGroup M, ∀ x, γ x = -1 → 0 < (logDerivMatrix e γ x).det →
      ∃ U₀ ∈ 𝓝 x, ∀ U : Set M, IsOpen U → x ∈ U → U ⊆ U₀ →
        ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (capPiece U fun y => -(r⁻¹ • imPart (γ y))) = 0 by
    obtain ⟨k, hk⟩ := exists_zsmul_of_capPieces e hmul hhom hcap hg
    rw [hk, zsmul_zero]
  intro γ hγm x hγx hd
  obtain ⟨e', As, τ, hAs, hAd, hA0, he', hτ, hxτ, hq⟩ := exists_spherePiece e hγm hd
  have hre : Continuous fun y => (γ y).re :=
    contDiff_quaternion_re.continuous.comp hγm.1.continuous
  have hre' : Continuous fun p => (unitQuaternion p).re :=
    contDiff_quaternion_re.continuous.comp unitQuaternion_mem_gaugeGroup.1.continuous
  refine ⟨τ.source ∩ {y | (γ y).re < 0}, (τ.open_source.inter
    (isOpen_lt hre continuous_const)).mem_nhds ⟨hxτ, ?_⟩, fun U hU hxU hUs => ?_⟩
  · show (γ x).re < 0
    simp [hγx]
  have hUτ : U ⊆ τ.source := hUs.trans inter_subset_left
  -- small caps lie in the piece
  have hcapev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ (τ '' U)ᶜ, r ^ 2 < (unitQuaternion p).re + 1 := by
    refine nhdsWithin_le_nhds ?_
    have h0 : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    refine h0.eventually (eventually_lt_of_pos
      (τ.isOpen_image_of_subset_source hU hUτ).isClosed_compl.isCompact
      (hre'.add continuous_const) fun p hp => ?_)
    have := neg_one_lt_re (unitQuaternion_mem_gaugeGroup.2 p) fun h => hp ⟨x, hxU,
      injective_unitQuaternion (by rw [hq x hxτ, hγx, h])⟩
    show 0 < (unitQuaternion p).re + 1
    linarith
  filter_upwards [hcapev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with r hcapU hr0 hr1
  obtain ⟨H, hHs, hHn, hH0, hHcap, hH1, -⟩ := exists_collapse (Set.mem_Ioi.1 hr0) hr1
  set cap := {p : RoundThree | (unitQuaternion p).re ≤ -1 + r ^ 2} with hcap
  have hcapW : cap ⊆ τ '' U := fun p hp => by
    by_contra hp'
    have h1 : (unitQuaternion p).re ≤ -1 + r ^ 2 := hp
    linarith [hcapU p hp']
  set K := τ.symm '' cap with hK
  have hKW : K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hcapW hp
    rwa [τ.left_inv (hUτ hy)]
  have hKc : IsCompact K :=
    (isClosed_le hre' continuous_const).isCompact.image_of_continuousOn
      (τ.continuousOn_symm.mono (hcapW.trans
        (image_subset_iff.2 fun y hy => τ.map_source (hUτ hy))))
  set G' : M → ℍ[ℝ] := capPiece U fun y => -(r⁻¹ • imPart (γ y)) with hG'
  have hGU : ∀ y ∈ U, G' y = H 1 (γ y) := fun y hy => by
    rw [hG', capPiece, if_pos hy, hHcap _ (hγm.2 y) (hUs hy).2]
  have hGK : ∀ y ∉ K, G' y = 1 := fun y hy => by
    by_cases hyU : y ∈ U
    · rw [hGU y hyU]
      refine hH1 _ (hγm.2 y) (le_of_lt (not_le.1 fun h => hy ⟨τ y, ?_, τ.left_inv (hUτ hyU)⟩))
      show (unitQuaternion (τ y)).re ≤ -1 + r ^ 2
      rwa [hq y (hUτ hyU)]
    · rw [hG', capPiece, if_neg hyU]
  obtain ⟨hj, hjm⟩ := comp_mem_gaugeGroup hHs hHn contDiff_id hγm
  have hG'm : G' ∈ gaugeGroup M := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ K
      · exact ((hjm 1).1 y).congr_of_eventuallyEq
          (mem_of_superset (hU.mem_nhds (hKW hy)) hGU)
      · exact (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq
          (mem_of_superset (hKc.isClosed.isOpen_compl.mem_nhds hy) hGK)
    · by_cases hy : y ∈ U
      · rw [hGU y hy]
        exact hHn 1 _ (hγm.2 y)
      · rw [hGK y fun h => hy (hKW h), norm_one]
  have hτ' : IsFrameIdentification e'.toFun sphereModel.toFun (τ.restrOpen U hU) :=
    ⟨hτ.contMDiffOn.mono fun y hy => hy.1, hτ.contMDiffOn_symm.mono fun y hy => hy.1,
      fun y hy a => hτ.mfderiv_eq y hy.1 a⟩
  obtain ⟨hqj, hqm⟩ := comp_mem_gaugeGroup hHs hHn
    (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun s : ℝ => 1 - s)
    unitQuaternion_mem_gaugeGroup
  refine hpiece e' As hAs hAd (fun y => by rw [hA0]) he' (τ.restrOpen U hU) hτ' G' hG'm
    (fun p => H 1 (unitQuaternion p)) (by simpa using hqm 0) K hKc
    (fun y hy => ⟨hUτ (hKW hy), hKW hy⟩) hGK (fun p hp => ?_) (fun y hy => ?_) ⟨_, hqj, hqm, ?_, ?_⟩
  · refine hH1 _ (unitQuaternion_mem_gaugeGroup.2 p) (le_of_lt (not_le.1 fun h => hp ?_))
    obtain ⟨y, hy, rfl⟩ := hcapW h
    exact ⟨y, ⟨_, h, τ.left_inv (hUτ hy)⟩, rfl⟩
  · rw [hGU y hy.2]
    exact congrArg (H 1) (hq y hy.1)
  · simp
  · exact funext fun p => by simpa using hH0 _ (unitQuaternion_mem_gaugeGroup.2 p)

variable [MeasurableSpace M] [BorelSpace M]

/-- The pieces of the sphere have degree one. -/
theorem gaugeDegree_eq_one_of_piece {e' : OrientedFrame o} {τ : OpenPartialHomeomorph M RoundThree}
    (hτ : IsFrameIdentification e'.toFun sphereModel.toFun τ) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {h : RoundThree → ℍ[ℝ]} (hh : h ∈ gaugeGroup RoundThree) {K : Set M}
    (hK : IsCompact K) (hKτ : K ⊆ τ.source) (hgK : ∀ x ∉ K, g x = 1)
    (hhK : ∀ y ∉ τ '' K, h y = 1) (hgh : ∀ x ∈ τ.source, h (τ x) = g x)
    (hHs : ∃ Hs : ℝ → RoundThree → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × RoundThree => Hs q.1 q.2) ∧
      (∀ s, Hs s ∈ gaugeGroup RoundThree) ∧ Hs 0 = h ∧ Hs 1 = unitQuaternion) :
    gaugeDegree e g = 1 := by
  obtain ⟨Hs, hH, hHm, hH0, hH1⟩ := hHs
  rw [gaugeDegree_frame_eq e e' hg, gaugeDegree_eq_of_piece e' sphereModel hτ hh hK hKτ hgK hhK hgh,
    ← hH0, gaugeDegree_eq_of_homotopy sphereModel hH hHm 0 1, hH1, gaugeDegree_unitQuaternion]

/-- **The degree is characterised by its value on pieces of the sphere**: an additive homotopy
invariant function of gauge transformations with the value `c` on the pieces of degree one is `c`
times the degree. -/
theorem eq_mul_gaugeDegree_of_pieces {Φ : (M → ℍ[ℝ]) → ℝ} {c : ℝ}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Φ (g * h) = Φ g + Φ h)
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    (hpiece : ∀ (e' : OrientedFrame o) (As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ a b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × M => As q.1 q.2 a b) →
      (∀ s x, 0 < (As s x).det) → (∀ x, As 0 x = 1) →
      (∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x) →
      ∀ τ : OpenPartialHomeomorph M RoundThree,
      IsFrameIdentification e'.toFun sphereModel.toFun τ →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup RoundThree, ∀ K : Set M, IsCompact K → K ⊆ τ.source →
      (∀ x ∉ K, g x = 1) → (∀ y ∉ τ '' K, h y = 1) → (∀ x ∈ τ.source, h (τ x) = g x) →
      (∃ Hs : ℝ → RoundThree → ℍ[ℝ],
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × RoundThree => Hs q.1 q.2) ∧
        (∀ s, Hs s ∈ gaugeGroup RoundThree) ∧ Hs 0 = h ∧ Hs 1 = unitQuaternion) → Φ g = c)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : Φ g = c * gaugeDegree e g := by
  refine sub_eq_zero.1 (eq_zero_of_pieces e (Φ := fun g => Φ g - c * gaugeDegree e g)
    (fun g hg h hh => by rw [hmul g hg h hh, gaugeDegree_mul e hg hh]; ring)
    (fun Gs hs hm => by rw [hhom Gs hs hm, gaugeDegree_eq_of_homotopy e hs hm 0 1])
    (fun e' As hAs hAd hA0 he' τ hτ g hg h hh K hK hKτ hgK hhK hgh hHs => ?_) hg)
  rw [hpiece e' As hAs hAd hA0 he' τ hτ g hg h hh K hK hKτ hgK hhK hgh hHs,
    gaugeDegree_eq_one_of_piece e hτ hg hh hK hKτ hgK hhK hgh hHs, mul_one, sub_self]

end FarTopology.InstantonClosed
