/-
Bounds for the normal discs of a holomorphic curve in an orthonormal frame.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Nearby.GraphBounds
import Canon.Lemmas.EmbeddedContact.Nearby.NearDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameChart

/-!
# Bounds for graphs over a curve

Near a holomorphic curve the complex surfaces for the structure of an orthonormal frame are the
solutions of a differential equation for functions on the curve. We bound the linearised equation
and compare the lengths of tangent vectors with their coordinates in the normal discs.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_lineChange_tangentVector_le`: frames in charts.
* `SeibergWitten.VortexSurface.exists_norm_graphTerm_le`: the bounds.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter FloerAnalysis Manifold
open Metric MonopoleFloer Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- The linearised equation at a small function is continuous. -/
theorem continuousOn_fderiv_fieldJet {Y : Type u} {C : Parametrisation Y} [T1Space C.Domain]
    [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X f : C.Domain → ℂ}
    (hX : IsSurfaceField C ς q X) {K ε r : ℝ} {R : C.Domain → ℂ × ℂ × ℂ → ℂ}
    (hR : IsTameTerm C X K ε r R) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
    (hfr : ∀ z ∈ C.interior, ‖fieldJet X f z‖ < r) :
    ContinuousOn (fun z => fderiv ℝ (R z) (fieldJet X f z)) C.interior :=
  hR.contMDiffOn_fderiv.continuousOn.comp (continuousOn_id.prodMk
    (contMDiffOn_fieldJet hX hf).continuousOn) fun z hz => ⟨hz, mem_ball_zero_iff.2 (hfr z hz)⟩

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

/-- Over a compact part of a chart the lengths of tangent vectors in the frame and in the chart are
comparable. -/
theorem exists_norm_lineChange_tangentVector_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : Y) {L : Set Space}
    (hL : IsCompact L) (hLT : L ⊆ (extChartAt (𝓡 3) x₀).target) :
    ∃ K, 0 ≤ K ∧ ∀ p : ℝ × Y, p.2 ∈ (extChartAt (𝓡 3) x₀).source → extChartAt (𝓡 3) x₀ p.2 ∈ L →
      ∀ h : ℍ[ℝ], ‖lineChange p.2 x₀ p.2 (tangentVector e p h)‖ ≤ K * ‖h‖ ∧
        ‖h‖ ≤ K * ‖lineChange p.2 x₀ p.2 (tangentVector e p h)‖ := by
  obtain ⟨G, hG, hGi, hGe⟩ := exists_tangentVector_inChart he x₀
  obtain ⟨K₁, hK₁⟩ := hL.exists_bound_of_continuousOn (f := G) (hG.continuousOn.mono hLT)
  have hI : ContinuousOn (fun y => (G y).inverse) L := fun y hy =>
    ((hGi y (hLT hy)).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      (hG.continuousOn.mono hLT y hy)
  obtain ⟨K₂, hK₂⟩ := hL.exists_bound_of_continuousOn (f := fun y => (G y).inverse) hI
  refine ⟨max K₁ (max K₂ 0), by positivity, fun p hp hpL h => ?_⟩
  rw [hGe p hp]
  refine ⟨(G _).le_of_opNorm_le ((hK₁ _ hpL).trans (le_max_left _ _)) h, ?_⟩
  have h1 := (G (extChartAt (𝓡 3) x₀ p.2)).inverse.le_of_opNorm_le ((hK₂ _ hpL).trans
    ((le_max_left K₂ 0).trans (le_max_right K₁ _))) (G (extChartAt (𝓡 3) x₀ p.2) h)
  rwa [(hGi _ (hLT hpL)).inverse_apply_self] at h1

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ}
  {E : TangentBundle (𝓡 3) Y → Y} {r₁ : ℝ} {n : ℕ} {x₀ : Fin n → Y} {κ : Fin n → ℂ → C.Domain}
  {U : Fin n → Set ℂ}

/-- For a smooth structure the equations of complex surfaces near a curve have bounded
coefficients. -/
theorem exists_isTameTerm {S : Y → ℝ × Space →L[ℝ] ℝ × Space}
    (hS : ∀ x₀, ContDiffOn ℝ ∞ (chartStructure S x₀) (extChartAt (𝓡 3) x₀).target)
    (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
    (hcover : C.interior ⊆ ⋃ j, κ j '' U j) :
    ∃ K, IsTameTerm C X K K r₁ (graphTerm α J S E C b X) := by
  choose K hK0 hK using fun j => (hbox j).exists_graphTerm_bounds (X := fun _ : Unit => S)
    (fun _ => hS (x₀ j)) (((hbox j).hasUniformDerivBounds_normalStructure_of_contDiffOn
      (hS (x₀ j))).of_le le_top)
  obtain ⟨K₀, hK₀⟩ := (finite_range K).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₀
  have h1 (z : C.Domain) (hz : z ∈ C.interior) : ∃ j, ∃ ζ ∈ U j, κ j ζ = z :=
    mem_iUnion.1 (hcover hz)
  have h2 (z : C.Domain) (hz : z ∈ C.interior) (q : ℂ × ℂ × ℂ) (hq : ‖q‖ < r₁) :
      ‖fderiv ℝ (graphTerm α J S E C b X z) q‖ ≤ K₀ := by
    obtain ⟨j, ζ, hζ, rfl⟩ := h1 z hz
    exact (hK j () ζ hζ q hq).2.1.trans (hK₀ j)
  refine ⟨K₀, fun x hx => ?_, fun z q hz hq => h2 z hz q hq, fun z q P hz hq => ?_,
    fun z q q' P hz hq hq' => ?_, fun z q hz hq => ?_⟩
  · obtain ⟨j, ζ, hζ, hζx⟩ := h1 x.1 hx.1
    have h3 := (hbox j).contMDiffAt_graphTerm (hS (x₀ j)) hζ (mem_ball_zero_iff.1 hx.2)
    rw [hζx] at h3
    exact h3.contMDiffWithinAt
  · simpa using ContinuousLinearMap.le_of_opNorm_le _ (h2 z hz q hq) (0, P)
  · obtain ⟨j, ζ, hζ, rfl⟩ := h1 z hz
    exact ((hK j () ζ hζ q hq).2.2.1 q' hq' P).trans (by gcongr; exact hK₀ j)
  · obtain ⟨j, ζ, hζ, rfl⟩ := h1 z hz
    exact (hK j () ζ hζ q hq).2.2.2.imp (fun h => h.trans (hK₀ j)) fun h => h.trans (hK₀ j)

private theorem norm_le_of_inverse {L : ℂ × ℂ →L[ℝ] ℝ × Space} (hL : L.IsInvertible)
    {K₁ K₂ K₃ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h2 : ‖L‖ ≤ K₂) (h3 : ‖L.inverse‖ ≤ K₃)
    {x : ℂ × ℂ} {t : ℝ × Space} {h : ℍ[ℝ]} (ht : L x = t) (h4 : ‖t‖ ≤ K₁ * ‖h‖ ∧ ‖h‖ ≤ K₁ * ‖t‖) :
    ‖h‖ ≤ K₁ * (K₂ + K₃) * ‖x‖ ∧ ‖x‖ ≤ K₁ * (K₂ + K₃) * ‖h‖ := by
  have hK₃ : 0 ≤ K₃ := (norm_nonneg _).trans h3
  have h5 : ‖t‖ ≤ K₂ * ‖x‖ := ht ▸ L.le_of_opNorm_le h2 x
  have h6 : ‖x‖ ≤ K₃ * ‖t‖ := by
    have h7 := L.inverse.le_of_opNorm_le h3 (L x)
    rwa [hL.inverse_apply_self, ht] at h7
  constructor
  · refine h4.2.trans ((mul_le_mul_of_nonneg_left h5 hK₁).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hK₁ hK₃) (norm_nonneg x)]
  · refine h6.trans ((mul_le_mul_of_nonneg_left h4.1 hK₃).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hK₁ hK₂) (norm_nonneg h)]

/-- In the normal discs over a box the lengths of tangent vectors are comparable with their
coordinates. -/
theorem exists_norm_normalDeriv_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x₁ : Y} {κ : ℂ → C.Domain}
    {U : Set ℂ} (hbox : IsNormalBox α J E C b X r₁ x₁ κ U) :
    ∃ K, ∀ ζ ∈ U, ∀ w : ℂ, ‖w‖ < r₁ → ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]),
      normalDeriv α J E C b X (κ ζ) w x = tangentVector e ((constantMove α J E C b w).map (κ ζ)) h →
        ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖ := by
  obtain ⟨D, hD, hD', hDm⟩ := hbox.isBoundedMap.exists_isCompact
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_lineChange_tangentVector_le he x₁
    (hD'.image continuous_fst) (image_subset_iff.2 fun y hy => (hD hy).1)
  obtain ⟨K₂, hK₂0, hK₂⟩ := hbox.isBoundedMap.1.exists_norm_le
  obtain ⟨K₃, hK₃0, hK₃⟩ := hbox.isBoundedMap_inverse.1.exists_norm_le
  refine ⟨K₁ * (K₂ + K₃), fun ζ hζ w hw x h hh => ?_⟩
  have hx : (ζ, w) ∈ U ×ˢ ball (0 : ℂ) r₁ := ⟨hζ, mem_ball_zero_iff.2 hw⟩
  exact norm_le_of_inverse (hD (hDm hx)).2 hK₁0 ((norm_nonneg _).trans (hK₂ () _ hx))
    ((norm_snd_le _).trans (hK₂ () _ hx)) (hK₃ () _ hx)
    (congrArg (lineChange ((constantMove α J E C b w).map (κ ζ)).2 x₁
      ((constantMove α J E C b w).map (κ ζ)).2) hh) (hK₁ ((constantMove α J E C b w).map (κ ζ))
        (hbox.mem_source hζ hw) (mem_image_of_mem Prod.fst (hDm hx)) h)

variable [T2Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ}
  {f : C.Domain → ℂ}

/-- **Bounds for graphs over a curve**: the linearised equation is continuous and bounded, and the
lengths of tangent vectors are comparable with their coordinates in the normal discs. -/
theorem exists_norm_graphTerm_le (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hX : IsSurfaceField C ς q X)
    (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
    (hcover : C.interior ⊆ ⋃ j, κ j '' U j)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
    (hfr : ∃ r' < r₁, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r') :
    ContinuousOn (fun z => fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z))
        C.interior ∧
      ∃ K, ∀ z ∈ C.interior,
        ‖fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z)‖ ≤ K ∧
        ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
          tangentVector e ((constantMove α J E C b (f z)).map z) h →
            ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖ := by
  obtain ⟨K, hK⟩ := exists_isTameTerm (Flat.contDiffOn_chartStructure_leftMul he hv) hbox hcover
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖fieldJet X f z‖ < r₁ := (hfr' z hz).trans_lt hr'
  refine ⟨continuousOn_fderiv_fieldJet hX hK hf hfn, ?_⟩
  choose K' hK' using fun j => exists_norm_normalDeriv_le he (hbox j)
  obtain ⟨K₀, hK₀⟩ := (finite_range K').bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₀
  refine ⟨max K K₀, fun z hz => ⟨(hK.norm_fderiv_le z _ hz (hfn z hz)).trans
    (le_max_left _ _), fun x h hh => ?_⟩⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨h2, h3⟩ := hK' j ζ hζ _
    ((norm_fst_le (fieldJet X f _)).trans_lt (hfn _ hz)) x h hh
  exact ⟨h2.trans (by gcongr; exact (hK₀ j).trans (le_max_right _ _)),
    h3.trans (by gcongr; exact (hK₀ j).trans (le_max_right _ _))⟩

end SeibergWitten.VortexSurface
