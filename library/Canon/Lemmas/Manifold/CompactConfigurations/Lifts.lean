/-
The maps from the compactified space of configurations to the blow-ups of diagonals.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Diagonal
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SmoothLift
import Canon.Lemmas.Manifold.CompactConfigurations.CloseUp
import Canon.Lemmas.Manifold.CompactConfigurations.Directions
import Canon.Lemmas.Manifold.CompactConfigurations.StratumChart

/-!
# The directions of a configuration in a blow-up

For each set `A` of at least two numbers the points with numbers in `A` of a configuration are a
point of the real blow-up of `M^A` along the diagonal.  This point depends smoothly on the
configuration, up to the boundary of the compactified space of configurations.

## Main definitions

* `Manifold.CompactConfigurations.toBlowUp`: the map to the blow-up.

## Main results

* `Manifold.CompactConfigurations.StratumChart.approachesAt`: the direction of points that come
  together.
* `Manifold.CompactConfigurations.contMDiff_toBlowUp`: the map to the blow-up is smooth.
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
  ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold.CompactConfigurations

variable {m : ℕ} {A : Finset (Fin m)}

/-- Linear coordinates of the differences of points from one of them. -/
theorem exists_offsetCoordinates (hA : 2 ≤ A.card) (k : ↥A) :
    ∃ d, Nonempty (𝔼 (d + 1) ≃L[ℝ] ({i : ↥A // i ≠ k} → E3)) := by
  obtain ⟨i, hi, hik⟩ := Finset.exists_mem_ne hA k.1
  have : Nonempty {i : ↥A // i ≠ k} := ⟨⟨⟨i, hi⟩, fun e => hik (congrArg Subtype.val e)⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := ℝ) (M := {i : ↥A // i ≠ k} → E3)).ne'
  exact ⟨d, ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hd, finrank_euclideanSpace_fin])⟩⟩

/-- The points of a set of distinct points are not on the diagonal. -/
theorem notMem_range_diagonal {M : Type*} (hA : 2 ≤ A.card) {x : Fin m → M}
    (hx : Function.Injective x) :
    (fun i : ↥A => x i.1) ∉ range fun (p : M) (_ : ↥A) => p := by
  rintro ⟨y, hy⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
  exact hij (hx ((congrFun hy ⟨i, hi⟩).symm.trans (congrFun hy ⟨j, hj⟩)))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

namespace StratumChart

variable {c : CompactConfigurations m M} {x : Fin m → M} {𝒮 : Finset (Finset (Fin m))}
  {u : ↥𝒮 → Fin m → E3} (K : StratumChart c x 𝒮 u) {T : ↥𝒮} {k : ↥A} {d : ℕ}
  (e : 𝔼 (d + 1) ≃L[ℝ] ({i : ↥A // i ≠ k} → E3))

/-- The differences of the points of a set, seen from near. -/
def direction (T : ↥𝒮) (c' : CompactConfigurations m M) : 𝔼 (d + 1) :=
  e.symm fun i => closeUp T.1 (K.parameters c') i.1 - closeUp T.1 (K.parameters c') k

theorem direction_self : K.direction e T c = e.symm fun i => u T i.1 - u T k := by
  rw [direction, K.parameters_self, closeUp_zero]

/-- **Points that come together** at a stratum approach the diagonal in the direction of their
differences seen from near. -/
theorem approachesAt (hA : 2 ≤ A.card) (hT : A ⊆ T.1) (hmin : ∀ R ∈ 𝒮, A ⊆ R → T.1 ⊆ R) :
    RealBlowUp.ApproachesAt (𝓡 3) (configurationModel m) (diagonalCoordinates (𝓡 3) (x k) e)
      (fun c (i : ↥A) => points c i.1) (x k) (K.direction e T) c := by
  have h := K.isStratumPoint
  refine ⟨?_, ?_, fun c' => points c' k, fun c' => scaleProduct (K.parameters c').2.2 T,
    contMDiff_points k.1 c, ?_, congrFun K.points_eq k, ?_, ?_⟩
  · obtain ⟨i, hi, hik⟩ := h.exists_screen_ne hT hmin hA k.2
    rw [direction_self]
    intro h0
    have h1 := congrFun ((map_eq_zero_iff _ e.symm.injective).1 h0)
      ⟨⟨i, hi⟩, fun e => hik (by rw [← e])⟩
    exact hik (sub_eq_zero.1 h1)
  · exact (e.symm.contDiff.comp (contDiff_pi.2 fun i =>
      ((contDiff_apply ℝ E3 i.1.1).comp (contDiff_closeUp T.1)).sub
        ((contDiff_apply ℝ E3 k.1).comp (contDiff_closeUp T.1)))).contMDiff.contMDiffAt.comp c
          K.contMDiffAt_parameters
  · exact (contDiff_scaleProduct T).contMDiff.contMDiffAt.comp c K.contMDiffAt_parameters
  · show scaleProduct (K.parameters c).2.2 T = 0
    rw [K.parameters_self]
    exact scaleProduct_zero T
  · filter_upwards [K.eventually_points] with c' ⟨h0, hp⟩
    have hi : ∀ i ∈ A, placement (K.parameters c') i ∈ (extChartAt (𝓡 3) (x k)).target ∧
        points c' i = (extChartAt (𝓡 3) (x k)).symm (placement (K.parameters c') i) := fun i hi =>
      (h.eq_iff i k).2 (Or.inr ⟨T.1, T.2, hT hi, hT k.2⟩) ▸ hp i
    refine ⟨Finset.prod_nonneg fun S _ => ?_, funext fun i => ?_⟩
    · split_ifs
      exacts [h0 S, zero_le_one]
    · refine (hi i i.2).2.trans (congrArg (extChartAt (𝓡 3) (x k)).symm ?_)
      rw [(hi k k.2).2, (extChartAt (𝓡 3) (x k)).right_inv (hi k k.2).1, ← sub_eq_iff_eq_add',
        offset]
      refine (ScreenFamily.placement_sub_placement_of_mem (K.isCoordinates c') T (hT i.2)
        (hT k.2)).trans ?_
      split_ifs with hik
      · rw [hik, sub_self, smul_zero]
      · rw [map_smul, direction, e.apply_symm_apply]
        rfl

end StratumChart

/-- The configurations whose points in a set are not on the diagonal are dense. -/
theorem dense_notMem_range_diagonal (hA : 2 ≤ A.card) :
    Dense ((fun (c : CompactConfigurations m M) (i : ↥A) => points c i.1) ⁻¹'
      (range fun (p : M) (_ : ↥A) => p)ᶜ) :=
  dense_injective.mono fun _ hc => notMem_range_diagonal hA hc

section Lift

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  (B : RealBlowUp (ModelWithCorners.pi fun _ : ↥A => 𝓡 3) I' (𝓡 3) fun (p : M) (_ : ↥A) => p)
  (hA : 2 ≤ A.card)

include hA in
/-- The points of a set in a configuration lift to a smooth map to the blow-up of the diagonal, up
to the boundary of the compactified space. -/
theorem exists_contMDiff_lift :
    ∃ F : CompactConfigurations m M → B.carrier, ContMDiff (configurationModel m) I' ∞ F ∧
      ∀ c, B.blowDown (F c) = fun i : ↥A => points c i.1 := by
  refine B.exists_contMDiff_of_local (dense_notMem_range_diagonal hA) fun c => ?_
  by_cases hc : (fun i : ↥A => points c i.1) ∈ range fun (p : M) (_ : ↥A) => p
  · obtain ⟨𝒮, u, ⟨K⟩⟩ := exists_stratumChart (c := c) rfl
    obtain ⟨y, hy⟩ := hc
    obtain ⟨T, hT, hmin⟩ := K.isStratumPoint.exists_smallest hA fun i hi j hj =>
      (congrFun hy ⟨i, hi⟩).symm.trans (congrFun hy ⟨j, hj⟩)
    obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨d, ⟨e⟩⟩ := exists_offsetCoordinates hA ⟨k, hk⟩
    obtain ⟨g, hg, -, hgb⟩ := B.exists_contMDiffAt_of_approachesAt
      (isNormalAt_diagonal (mem_extChartAt_source _) e) (K.approachesAt e hA hT hmin)
    exact ⟨g, hg, hgb⟩
  · exact B.exists_contMDiffAt_of_notMem_range (contMDiffAt_pi fun i => contMDiff_points i.1 c) hc

/-- **The points of a set in a configuration with their direction**, as a point of the blow-up of
the diagonal: the continuous map over the points of the configuration. -/
def toBlowUp : CompactConfigurations m M → B.carrier := (exists_contMDiff_lift B hA).choose

theorem contMDiff_toBlowUp : ContMDiff (configurationModel m) I' ∞ (toBlowUp B hA) :=
  (exists_contMDiff_lift B hA).choose_spec.1

theorem blowDown_toBlowUp (c : CompactConfigurations m M) :
    B.blowDown (toBlowUp B hA c) = fun i : ↥A => points c i.1 :=
  (exists_contMDiff_lift B hA).choose_spec.2 c

end Lift

end Manifold.CompactConfigurations

end
