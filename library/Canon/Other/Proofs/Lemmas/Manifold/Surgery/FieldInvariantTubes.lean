import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurned
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeBoundaryChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedRegion

/-!
# Fields at a small radius of the tubes

A continuous field without zeros near the new cores is made adapted at any small radius without a
change of its zeros.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_section_adapted`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

theorem IsOpenTubeFamily.tubeBoundary_mem_thinCollar (hτ : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) (a : Fin L.numComponents → ℤ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    tubeBoundary hτ i a r ∈ chainsWithin (thinCollar τ R) 1 := by
  have h : ∀ t, ‖(r : ℂ) * unitPoint t‖ < R := fun t => by
    rwa [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  refine add_mem (chainsWithin_mono (B := thinCollar τ R) (range_subset_iff.2 fun t => ⟨i, (t, r),
      Complex.ofReal_ne_zero.2 hr.ne', ?_, rfl⟩) (curveEdge_mem _))
    (sum_mem fun j _ => zsmul_mem (chainsWithin_mono (B := thinCollar τ R)
      (range_subset_iff.2 fun t => ⟨j, (0, r * unitPoint t),
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _), h t, rfl⟩)
      (curveEdge_mem _)) _)
  rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- A field without zeros on the new solid tori up to radius `4 * c` is changed there, without a
change of zeros and homotopically off them, to one adapted up to radius `c`. -/
theorem IsSurgeryGluing.exists_section_adapted (g : L.IsSurgeryGluing o τ ψ σ)
    {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {c : ℝ} (hc : 0 < c)
    (hX0 : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 4 * c → X (σ i p) ≠ 0) :
    ∃ Y : ∀ x : M, TangentSpace (𝓡 3) x,
      (Continuous fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, Y x = 0 ↔ X x = 0) ∧ AreHomotopicOn {x | X x ≠ 0} X Y ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → (Y (σ i p) : (EuclideanSpace ℝ (Fin 3))) =
        -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) ∧
      ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 4 * c → σ i p ≠ x) → Y x = X x := by
  have := g.t2Space
  have h2 : 2 * c ≠ 0 := by positivity
  have hn : ∀ p : ℝ × ℂ, ‖(tubeScale (2 * c) p).2‖ = 2 * c * ‖p.2‖ :=
    norm_tubeScale_snd (by positivity)
  obtain ⟨Y, hY, h0, hh, hdir, hout⟩ := (g.isTubeSystem_solid.scale h2).exists_section_direction
    hX (fun i p hp => hX0 i _ (by rw [hn]; nlinarith))
    (fun i => -tubeSign (τ i) • ((1 : ℝ), (0 : ℂ))) fun i =>
      smul_ne_zero (neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i)) (by simp)
  refine ⟨Y, hY, h0, hh, fun i p hp => ?_,
    fun x hx => hout x fun i p hp => hx i _ (by rw [hn]; nlinarith)⟩
  have hq : ‖(tubeScale (2 * c)⁻¹ p).2‖ ≤ 1 := by
    rw [norm_tubeScale_snd (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have h := hdir i _ hq
  rw [differential_comp_tubeScale
    ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)), comp_apply,
    tubeScale_tubeScale_inv h2, map_smul, map_smul,
    show tubeScale (2 * c) (1, 0) = (1, 0) by simp] at h
  exact h

end Link

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

end SpatialFramedLink

end Canon

end
