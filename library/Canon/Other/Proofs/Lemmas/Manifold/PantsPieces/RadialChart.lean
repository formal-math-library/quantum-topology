import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Sides
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.SphereModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PolarModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# A region off a pants decomposition as the plane without two points

The capped region is a sphere, so it has a plane chart with its three centres at `-1`, `1` and
infinity. By the disc theorem the chart can be turned near the centres into given directions and
made equal there to the charts of the capped region, so that the region is the plane without
`-1` and `1`, with the bands about the curves as polar coordinates near the three ends.

## Main results

* `Canon.SimpleDiagram.IsPantsDecomposition.exists_radialChart`: the chart.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace SimpleDiagram.IsPantsDecomposition

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
  (hn : 1 < P.numComponents) {x : F} (hx : x ∉ P.support)
  {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hP o hn hx hb hbd

/-- **The radial chart of a region.** A component off a pants decomposition with at least two
curves is the plane without `-1` and `1`; near `-1`, `1` and infinity the polar coordinates turned
by given angles `θ` are the coordinates of the bands at the three sides in it. -/
theorem exists_radialChart (θ : Fin 3 → ℝ) :
    ∃ (ψ : ℂ → F) (side : Fin 3 → Fin P.numComponents × Bool) (σ : Fin 3 → ℝ) (ρ : ℝ),
      0 < ρ ∧ (∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ z) ∧
      InjOn ψ {-1, 1}ᶜ ∧ ψ '' {-1, 1}ᶜ = connectedComponentIn P.supportᶜ x ∧
      Injective side ∧
      Set.range side = {p | P.sideRegion b p = connectedComponentIn P.supportᶜ x} ∧
      (∀ l, σ l = 1 ∨ σ l = -1) ∧
      ∀ r t : ℝ, 0 < r → r < ρ → ∀ l,
        ψ (![-1 + r * Complex.exp ((2 * Real.pi * (t + θ 0) : ℝ) * Complex.I),
          1 + r * Complex.exp ((2 * Real.pi * (t + θ 1) : ℝ) * Complex.I),
          (r⁻¹ : ℝ) * Complex.exp ((2 * Real.pi * (t + θ 2) : ℝ) * Complex.I)] l) =
          b (side l).1 (σ l * t, (bif (side l).2 then 1 else -1) * ((√(1 + r ^ 2))⁻¹ * r)) := by
  classical
  obtain ⟨C, s, hband⟩ := P.exists_cappedRegion o (by omega) hx hb hbd
  have := C.connectedSpace
  have h3 := C.numEnds_eq_three hP o hn hx
  set e : Fin 3 ≃ Fin C.numEnds := (finCongr h3).symm
  set W := C.surface
  obtain ⟨φ, hφ, hφi, hφr⟩ := C.exists_plane hP o (e 2)
  obtain ⟨ψ₀, d, hψ₀, hψ₀i, hd, hψ₀r, hψd⟩ := exists_planeChart_inversion hφ hφi hφr
    (C.isLocalDiffeomorph_chart (e 2)) (C.injective_chart (e 2)) rfl
  set L := Complex.orthonormalBasisOneI.repr with hL
  -- the germs of the model and of the capped region
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) → W.carrier := fun l =>
    ![fun v => ψ₀ (L (-1) + v), fun v => ψ₀ (L 1 + v), d] l ∘ polarRotation (θ l)
  have hadd : ∀ a v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (fun v : EuclideanSpace ℝ (Fin 2) => ψ₀ (a + v)) v := fun a v => by
    let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
      { toEquiv := Equiv.addLeft a
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    exact (A.isLocalDiffeomorph v).comp (g := ψ₀) (hg := hψ₀ _)
  have hT : ∀ (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → W.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f ∘ T) 0 := fun T f hf =>
    (T.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := f)
      (hg := (map_zero T).symm ▸ hf)
  have hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c l) 0 := fun l => hT _ <| by
    fin_cases l
    exacts [hadd _ 0, hadd _ 0, hd 0]
  have hc0 : ∀ l, c l 0 = ![ψ₀ (L (-1)), ψ₀ (L 1), d 0] l := fun l => by
    fin_cases l <;> simp [c]
  have hne : ∀ a, ψ₀ a ≠ d 0 := fun a => hψ₀r.le (mem_range_self a)
  have hcinj : Injective fun l => c l 0 := fun l l' h => by
    simp only [hc0] at h
    fin_cases l <;> fin_cases l' <;> simp [-map_neg] at h ⊢ <;>
      first
      | exact hne _ h
      | exact hne _ h.symm
      | exact absurd (L.injective (hψ₀i h)) (by norm_num)
  let p := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  let Q : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    bif a then polarReflection else LinearIsometryEquiv.refl ℝ _
  have hor : ∀ (f : EuclideanSpace ℝ (Fin 2) → W.carrier), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      ∃ a, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) W.orientation
        (f ∘ Q a) 0 := fun f hf =>
    (preservesOrientationAt_or_comp W.orientation hf p polarReflection det_polarReflection).elim
      (fun h => ⟨false, by simpa [Q] using h⟩) fun h => ⟨true, by simpa [Q] using h⟩
  choose a ha using fun l => hor _ (hcl l)
  choose a' ha' using fun l => hor _ (C.isLocalDiffeomorph_chart (e l) 0)
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs le_rfl
    (fun l => hT (Q (a l)) (hcl l)) (fun l => hT (Q (a' l)) (C.isLocalDiffeomorph_chart (e l) 0))
    ha ha' (fun l l' h => hcinj (by simpa using h))
    (fun l l' h => e.injective (by_contra fun hne' => disjoint_left.1 (C.disjoint_chart hne')
      ⟨0, rfl⟩ ⟨0, by simpa using h.symm⟩))
  -- the diffeotopy
  obtain ⟨G, hG⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  have hgi : Injective g := hg.isIsotopicToIdIn_univ.bijective.1
  have hcentre : ∀ l, g (c l 0) = C.chart (e l) 0 := fun l => by
    simpa using (hgerm l).self_of_nhds
  have hcentres : Set.range (fun l => C.chart l 0) = g '' Set.range fun l => c l 0 := by
    rw [← range_comp, ← e.surjective.range_comp (fun l => C.chart l 0)]
    exact congrArg Set.range (funext fun l => (hcentre l).symm)
  set U : Set ℂ := {-1, 1}ᶜ
  have hU : ∀ z ∈ U, g (ψ₀ (L z)) ∈ (Set.range fun l => C.chart l 0)ᶜ := by
    intro z hz h
    rw [hcentres, hgi.mem_set_image] at h
    obtain ⟨l, hl⟩ := h
    simp only [hc0] at hl
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    fin_cases l <;> simp [-map_neg] at hl
    exacts [hz.1 (L.injective (hψ₀i hl.symm)), hz.2 (L.injective (hψ₀i hl.symm)), hne _ hl.symm]
  refine ⟨fun z => C.toRegion (g (ψ₀ (L z))), fun l => (C.curve (e l), s (e l)),
    fun l => bif xor (a l) (a' l) then -1 else 1, ?_⟩
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ l, g (c l (Q (a l) v)) = C.chart (e l) (Q (a' l) v) := eventually_all.2 hgerm
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hside : Injective fun l => (C.curve (e l), s (e l)) := fun l l' h => by
    refine e.injective (by_contra fun hne' => ?_)
    obtain ⟨hcur, hs⟩ := Prod.mk.inj h
    have h1 := C.band_neg _ _ hne' hcur 0 1
    rw [hband, hband, ← hcur, ← hs] at h1
    have h2 := ((hb _).1.injective_mod _ _ h1).1
    cases hsl : s (e l) <;> simp [hsl] at h2 <;>
      linarith [show (0 : ℝ) < (√2)⁻¹ from inv_pos.2 (Real.sqrt_pos.2 two_pos)]
  refine ⟨ρ, hρ, fun z h1 h2 => ?_, ?_, ?_, ?_, ?_, fun l => ?_, fun r t hr hrρ l => ?_⟩
  · have hz : z ∈ U := by simp [U, h1, h2]
    have h := C.isLocalDiffeomorphAt_toRegion _ fun k hk => hU z hz ⟨k, hk.symm⟩
    rw [← hG] at h ⊢
    exact ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := ψ₀)
      (hg := hψ₀ _)).comp (g := G) (hg := G.isLocalDiffeomorph _) |>.comp (g := C.toRegion)
      (hg := h)
  · intro z hz z' hz' h
    exact L.injective (hψ₀i (hgi (C.injOn_toRegion (hU z hz) (hU z' hz') h)))
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact C.image_toRegion.le (mem_image_of_mem _ (hU z hz))
    · obtain ⟨w, hw, rfl⟩ := C.image_toRegion.ge hy
      obtain ⟨w', rfl⟩ := hg.isIsotopicToIdIn_univ.bijective.2 w
      rw [hcentres, mem_compl_iff, hgi.mem_set_image] at hw
      obtain ⟨v, rfl⟩ : w' ∈ Set.range ψ₀ := hψ₀r.ge fun h => hw ⟨2, (hc0 2).trans h.symm⟩
      obtain ⟨z, rfl⟩ := L.surjective v
      refine ⟨z, fun hz => hw ?_, rfl⟩
      rcases hz with rfl | rfl
      exacts [⟨0, hc0 0⟩, ⟨1, hc0 1⟩]
  · exact hside
  · have hsub : Set.range (fun l => (C.curve (e l), s (e l))) ⊆
        {p | P.sideRegion b p = connectedComponentIn P.supportᶜ x} := by
      rintro _ ⟨l, rfl⟩
      have hmem : C.band (e l) (0, 1) ∈ P.sideRegion b (C.curve (e l), s (e l)) := by
        rw [hband]
        refine SimpleDiagram.band_mem_sideRegion hb hbd _ _ ?_
        cases s (e l) <;> simp
      exact (connectedComponentIn_eq hmem).trans
        (connectedComponentIn_eq (C.band_mem _ one_pos)).symm
    refine Set.eq_of_subset_of_ncard_le hsub (le_of_eq ?_) (toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective,
      Nat.card_fin]
    · exact card_sideRegion hP o hn hx hb hbd
    · exact hside
  · cases h : xor (a l) (a' l) <;> simp [h]
  · have hQ : ∀ a t, Q a (turnPolar (t, r)) = turnPolar ((bif a then -1 else 1) * t, r) :=
      fun a t => by cases a <;> simp [Q, polarReflection_turnPolar]
    set τ : ℝ := (bif a l then -1 else 1) * t
    set v := turnPolar (τ, r)
    have hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rwa [mem_ball_zero_iff, norm_turnPolar, abs_of_pos hr]
    have hv' : turnPolar ((bif xor (a l) (a' l) then -1 else 1) * t, r) ≠ 0 := fun h => by
      simpa [norm_turnPolar, hr.ne'] using congrArg norm h
    have h1 := hball v hv l
    rw [hQ, hQ, show (bif a l then (-1 : ℝ) else 1) * τ = t by cases hal : a l <;> simp [τ, hal],
      show (bif a' l then (-1 : ℝ) else 1) * τ = (bif xor (a l) (a' l) then -1 else 1) * t by
        cases hal : a l <;> cases a' l <;> simp [τ, hal]] at h1
    have h2 : ψ₀ (L (![-1 + r * Complex.exp ((2 * Real.pi * (t + θ 0) : ℝ) * Complex.I),
        1 + r * Complex.exp ((2 * Real.pi * (t + θ 1) : ℝ) * Complex.I),
        (r⁻¹ : ℝ) * Complex.exp ((2 * Real.pi * (t + θ 2) : ℝ) * Complex.I)] l)) =
        c l (turnPolar (t, r)) := by
      simp only [c, comp_apply, polarRotation_turnPolar]
      fin_cases l
      · exact congrArg ψ₀ (map_add L _ _)
      · exact congrArg ψ₀ (map_add L _ _)
      · show ψ₀ _ = d (turnPolar (t + θ 2, r))
        rw [← hψd _ fun h => by simpa [norm_turnPolar, hr.ne'] using congrArg norm h,
          norm_turnPolar, abs_of_pos hr]
        refine congrArg ψ₀ ?_
        simp only [turnPolar, ← map_smul, Complex.real_smul]
        congr 1
        push_cast
        field_simp
    show C.toRegion (g (ψ₀ (L _))) = _
    rw [h2, h1, C.toRegion_chart _ _ hv', (C.isAnnularBand_band _).bandPolar_turnPolar hr, hband]

end SimpleDiagram.IsPantsDecomposition

end Canon

end
