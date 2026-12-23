/-
The annulus as a ring of the closed disc.
-/
import Canon.Lemmas.SkeinCount.DiscClass
import Canon.Lemmas.SkeinCount.DiscMaps
import Canon.Lemmas.SkeinCount.PieceClass
import Canon.Lemmas.SkeinCount.Ring

/-!
# The annulus as a ring of the closed disc

The ring `exp (-2π) ≤ |v| ≤ 1` of the closed unit disc is the annulus, also as a Riemann surface.

## Main definitions and results

* `SkeinsOnBranes.Disc.ringPiece`: the map.
* `SkeinsOnBranes.Disc.map_ringPiece`: relative to the complement of a compact part of the ring, the
  disc and the annulus have one class.
-/

noncomputable section

open Set Metric Filter Topology AlgebraicTopology CategoryTheory EuclideanHalfSpace
open Canon.Models.CayleyDisc Canon.Models.Annulus
open BorderedRiemannSurface.Ring
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Disc

/-- The annulus as a ring of the closed unit disc. -/
def ringPiece : C(Ann, Surface) :=
  retract.comp ⟨toPlane (2 * Real.pi), continuous_toPlane _⟩

theorem val_ringPiece (p : Ann) : val (ringPiece p) = toPlane (2 * Real.pi) p := by
  show ((max 1 ‖toPlane (2 * Real.pi) p‖)⁻¹ : ℝ) • toPlane (2 * Real.pi) p = _
  rw [max_eq_left (toPlane_mem_ring Real.two_pi_pos p).2, inv_one, one_smul]

theorem injective_ringPiece : Function.Injective ringPiece := fun p q h =>
  toPlane_injective Real.two_pi_pos ((val_ringPiece p).symm.trans
    ((congrArg val h).trans (val_ringPiece q)))

theorem mapsTo_ringPiece :
    MapsTo ringPiece ((𝓡∂ 2).interior Ann) ((𝓡∂ 2).interior Surface) := by
  intro p hp
  rw [← (𝓡∂ 2).compl_boundary] at hp ⊢
  refine fun h => hp ((mem_boundary_iff Real.two_pi_pos p).2 (.inr ?_))
  rw [← val_ringPiece]
  exact (Canon.Models.CayleyDisc.mem_boundary_iff _).1 h

/-- The map is holomorphic. -/
theorem differentiableOn_ringPiece {φ : ℂ → Ann} (hφ : ContinuousAt φ 0) (h : ∃ r > 0,
    DifferentiableOn ℂ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) :
    ∃ r > 0, DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ringPiece (φ 0)) ∘ ringPiece ∘ φ)
        (ball 0 r) := by
  obtain ⟨r, hr, hd⟩ := h
  set w := toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ
  have hl := Real.two_pi_pos
  set v₀ := toPlane (2 * Real.pi) (φ 0) with hv₀
  have h₀ := toPlane_mem_ring hl (φ 0)
  have hne (p : Ann) : toPlane (2 * Real.pi) p ≠ 0 :=
    norm_pos_iff.1 ((Real.exp_pos _).trans_le (toPlane_mem_ring hl p).1)
  obtain ⟨ε, c, hε, he⟩ := exists_chart_ofPlane hl h₀
  have ht : Tendsto (fun z => toPlane (2 * Real.pi) (φ z)) (𝓝 0) (𝓝[ring (2 * Real.pi)] v₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_toPlane _).continuousAt.comp hφ,
      .of_forall fun z => toPlane_mem_ring hl _⟩
  set b := index (ringPiece (φ 0))
  have hb : val (ringPiece (φ 0)) ≠ centre b := val_ne_centre _
  obtain ⟨r', hr', hsub⟩ := Metric.eventually_nhds_iff_ball.1 ((ht.eventually he).and
    ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r from ball_mem_nhds 0 hr).and
      (((continuous_val.comp ringPiece.continuous).continuousAt.comp hφ).eventually_ne hb)))
  have hε2 : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have key (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') : toPlane (2 * Real.pi) (φ z) =
      v₀ * Complex.exp (-(2 * Real.pi * Complex.I * ε) * (w z - c)) := by
    have h1 : w z = c + ε • BorderedRiemannSurface.Ring.stretch (2 * Real.pi)
        (Complex.log (toPlane (2 * Real.pi) (φ z) / v₀)) := by
      have h2 := (hsub z hz).1
      rwa [ofPlane_toPlane hl, ofPlane_toPlane hl] at h2
    set ζ := Complex.log (toPlane (2 * Real.pi) (φ z) / v₀)
    have h3 :
        2 * Real.pi * Complex.I * BorderedRiemannSurface.Ring.stretch (2 * Real.pi) ζ = -ζ := by
      rw [stretch_apply]
      have := Real.pi_ne_zero
      apply Complex.ext <;> simp <;> field_simp
    have h4 : -(2 * Real.pi * Complex.I * ε) * (w z - c) = ζ := by
      rw [h1, Complex.real_smul]
      linear_combination -(ε : ℂ) * ε * h3 + ζ * hε2
    rw [h4, Complex.exp_log (div_ne_zero (hne _) (hne _)), mul_div_cancel₀ _ (hne _)]
  refine ⟨r', hr', fun z hz => ?_⟩
  have h1 (y : ℂ) (hy : y ∈ ball (0 : ℂ) r') :
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ringPiece (φ 0)) ∘ ringPiece ∘ φ) y =
        cayley b (v₀ * Complex.exp (-(2 * Real.pi * Complex.I * ε) * (w y - c))) := by
    rw [← key y hy, ← val_ringPiece, ← toComplex_chart]
    rfl
  refine DifferentiableWithinAt.congr ?_ h1 (h1 z hz)
  have h2 : v₀ * Complex.exp (-(2 * Real.pi * Complex.I * ε) * (w z - c)) ≠ centre b := by
    rw [← key z hz, ← val_ringPiece]
    exact (hsub z hz).2.2
  have h3 := ((hd z (hsub z hz).2.1).mono fun y hy => (hsub y hy).2.1).sub_const c
  exact (hasDerivAt_cayley h2).differentiableAt.comp_differentiableWithinAt z
    ((h3.const_mul _).cexp.const_mul _)

/-- A compact part of the interior of the ring. -/
def core : Set Surface :=
  {p | Complex.normSq (val p) ∈ Icc (1 / 8) (31 / 32)}

theorem mapsTo_boundary_core :
    MapsTo (ContinuousMap.id Surface) ((𝓡∂ 2).boundary Surface) coreᶜ := fun p hp h => by
  have h1 := h.2
  rw [ContinuousMap.id_apply, ← Complex.sq_norm,
    (Canon.Models.CayleyDisc.mem_boundary_iff p).1 hp] at h1
  norm_num at h1

theorem exp_neg_two_pi_lt : Real.exp (-(2 * Real.pi)) < 1 / 3 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.add_one_le_exp (2 * Real.pi)
  have := Real.pi_gt_three
  norm_num
  linarith

theorem mapsTo_ringPiece_core : MapsTo ringPiece ((𝓡∂ 2).boundary Ann) coreᶜ := fun p hp h => by
  have h1 : Complex.normSq (val (ringPiece p)) ∈ Icc (1 / 8 : ℝ) (31 / 32) := h
  rw [val_ringPiece, ← Complex.sq_norm] at h1
  rcases (mem_boundary_iff Real.two_pi_pos p).1 hp with h2 | h2
  · have h3 := h1.1
    rw [h2] at h3
    nlinarith [exp_neg_two_pi_lt, Real.exp_pos (-(2 * Real.pi))]
  · have h3 := h1.2
    rw [h2] at h3
    norm_num at h3

theorem core_subset : core ⊆ ringPiece '' (𝓡∂ 2).interior Ann := fun p hp => by
  have h1 : Complex.normSq (val p) ∈ Icc (1 / 8 : ℝ) (31 / 32) := hp
  rw [← Complex.sq_norm] at h1
  have h2 : val p ∈ ring (2 * Real.pi) :=
    ⟨exp_neg_two_pi_lt.le.trans (by nlinarith [h1.1, norm_nonneg (val p)]), norm_val_le p⟩
  have h3 := toPlane_ofPlane Real.two_pi_pos h2
  have h4 : ringPiece (ofPlane (2 * Real.pi) (val p)) = p :=
    val_injective ((val_ringPiece _).trans h3)
  refine ⟨_, ?_, h4⟩
  rw [← (𝓡∂ 2).compl_boundary]
  exact fun h => mapsTo_ringPiece_core h (h4.symm ▸ hp)

/-- **The disc and the annulus have one class** relative to the complement of a compact part of the
ring. -/
theorem map_ringPiece
    {z : relativeHomology ℤ (univ : Set Ann) ((𝓡∂ 2).boundary Ann) (subset_univ _) 2}
    (hz : IsLocallyDisc z) :
    (relativeHomology.map ℤ ringPiece (subset_univ _) (subset_univ coreᶜ) (mapsTo_univ _ _)
      mapsTo_ringPiece_core 2).hom z =
    (relativeHomology.map ℤ (ContinuousMap.id Surface) (subset_univ _) (subset_univ coreᶜ)
      (mapsTo_univ _ _) mapsTo_boundary_core 2).hom fundamentalClass :=
  map_eq_of_isLocallyDisc injective_ringPiece mapsTo_ringPiece
    (fun _ _ h1 h2 => differentiableOn_ringPiece h1 h2)
    ((isClosed_Icc.preimage (Complex.continuous_normSq.comp continuous_val)).isCompact) core_subset
    mapsTo_ringPiece_core mapsTo_boundary_core hz fundamentalClass_restrict

end SkeinsOnBranes.Disc
