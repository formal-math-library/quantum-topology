/-
Coordinates of points, curves and regions.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.DefectTQFT.SmoothSphere.InnerCoordinates
import Canon.Lemmas.OrientedStratified.LocalDegreeSign
import Canon.Lemmas.OrientedStratified.LocalSign

/-!
# Coordinates of points, curves and regions

Topological coordinates of a point are its sign, those of a curve its direction, and the oriented
charts of the manifold are coordinates of the strata of top dimension.

## Main results

* `OrientedStratified.Stratification.hasTopCoordinates_zero_iff`: points.
* `OrientedStratified.Stratification.HasTopCoordinates.sign_unique`: a point has one sign.
* `OrientedStratified.Stratification.HasTopCoordinates.eventually_pos`: curves.
* `OrientedStratified.Stratification.IsTopOriented.hasTopCoordinates`: strata of top dimension.
-/

open Set Filter Topology SignedModel

universe u

namespace OrientedStratified.Stratification

section

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X : Type u} [TopologicalSpace X]
  {M : Stratification C n X} {σ τ : ℤˣ} {x : X}

/-- In dimension zero only the sign of coordinates matters. -/
theorem hasTopCoordinates_zero_iff {q : X → Fin 0 → ℝ} :
    M.HasTopCoordinates 0 σ q x ↔ ∃ hx : x ∈ M.stratum 0, ∃ c ∈ (M.strataAtlas 0).charts,
      ⟨x, hx⟩ ∈ c.source ∧ (c ⟨x, hx⟩).1 = σ := by
  refine exists_congr fun hx => exists_congr fun c => and_congr_right fun _ => and_congr_right
    fun _ => ⟨fun ⟨g, hg, _⟩ => ?_, fun h => ⟨id, ?_, .of_forall fun _ => Subsingleton.elim _ _⟩⟩
  · have h := hg.eq_one
    rwa [mul_eq_one_iff_inv_eq, Int.units_inv_eq_self, eq_comm] at h
  · rw [h, Int.units_mul_self]
    exact hasLocalDegree_id _

/-- A point has one sign. -/
theorem HasTopCoordinates.sign_unique {q q' : X → Fin 0 → ℝ} (h : M.HasTopCoordinates 0 σ q x)
    (h' : M.HasTopCoordinates 0 τ q' x) : σ = τ := by
  obtain ⟨hx, c, hc, hxc, rfl⟩ := hasTopCoordinates_zero_iff.1 h
  obtain ⟨g, hg, -⟩ := h'.exists_of_mem_charts hc hxc
  have h1 := hg.eq_one
  rwa [mul_eq_one_iff_inv_eq, Int.units_inv_eq_self, eq_comm] at h1

/-- Two coordinates of a curve move in the same direction, up to their signs. -/
theorem HasTopCoordinates.eventually_pos {q q' : X → Fin 1 → ℝ} (h : M.HasTopCoordinates 1 σ q x)
    (h' : M.HasTopCoordinates 1 τ q' x) : ∀ᶠ y : M.stratum 1 in 𝓝 ⟨x, h.1⟩, (y : X) ≠ x →
      0 < sign σ * (q y 0 - q x 0) * (sign τ * (q' y 0 - q' x 0)) := by
  obtain ⟨hx, c, hc, hxc, g, hg, hq⟩ := h
  obtain ⟨g', hg', hq'⟩ := h'.exists_of_mem_charts hc hxc
  have hcc : Tendsto (fun y => ((c y).2 : Fin 1 → ℝ)) (𝓝 ⟨x, hx⟩) (𝓝 (c ⟨x, hx⟩).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp (c.continuousAt hxc)
  filter_upwards [hq, hq', hcc.eventually hg.eventually_pos, hcc.eventually hg'.eventually_pos,
    eventually_fst_eq hxc] with y h1 h2 h3 h4 h5 hy
  have h6 : ((c y).2 : Fin 1 → ℝ) ≠ (c ⟨x, hx⟩).2 := fun h6 => hy (congrArg Subtype.val
    (c.injOn h5.1 hxc (Prod.ext h5.2 (Subtype.ext h6))))
  have h7 := mul_pos (h3 h6) (h4 h6)
  rw [← h1, ← h2, ← hq.self_of_nhds, ← hq'.self_of_nhds, sign_mul, sign_mul] at h7
  refine pos_of_mul_pos_left (h7.trans_eq ?_) (sq_nonneg ((c y).2.1 0 - (c ⟨x, hx⟩).2.1 0))
  linear_combination (sign σ * (q y 0 - q x 0) * (sign τ * (q' y 0 - q' x 0)) *
    ((c y).2.1 0 - (c ⟨x, hx⟩).2.1 0) ^ 2) * SignedModel.sign_mul_self (c ⟨x, hx⟩).1

end

/-- The oriented charts of the manifold are coordinates of the strata of top dimension. -/
theorem IsTopOriented.hasTopCoordinates {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification fullSpace n X} (hS : S.IsTopOriented)
    {d : OpenPartialHomeomorph X (SignedModel (fullSpace n))} (hd : d ∈ S.orientation.charts)
    {x : X} (hx : x ∈ d.source) (hxn : x ∈ S.stratum n) :
    S.HasTopCoordinates n (d x).1 (fun y => (d y).2) x := by
  obtain ⟨e, he, hxe⟩ := (S.strataAtlas n).exists_mem_source ⟨x, hxn⟩
  obtain ⟨c, hc, hxc, hce⟩ := hS e he _ hxe
  have h1 := (MaximalAtlas.isIsoAt_id S.orientation x).hasLocalDegree hc hxc hd hx
  refine ⟨hxn, e, he, hxe, MaximalAtlas.readIn c d (c x).1 id, ?_, ?_⟩
  · rw [← hce.self_of_nhds, mul_comm]
    exact h1
  · filter_upwards [hce, continuous_subtype_val.continuousAt.eventually (eventually_fst_eq hxc)]
      with y h2 h3
    rw [← h2]
    show ((d y).2 : Fin n → ℝ) = (d (c.symm ((c x).1, (c y).2))).2
    rw [show ((c x).1, (c y).2) = c y from Prod.ext h3.2.symm rfl, c.left_inv h3.1]

end OrientedStratified.Stratification
