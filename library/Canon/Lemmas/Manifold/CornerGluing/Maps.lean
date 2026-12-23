/-
Glued manifolds with corners over the cores of their pieces.
-/
import Canon.Lemmas.Manifold.CornerGluing.Separation

/-!
# Glued manifolds over the cores of their pieces

Let the common set of the pieces of a glued manifold be itself a manifold `Y`, and let the cores be
the parts of the pieces over a set `D` of it.  Then the part of the glued manifold over `D` is
dense.  If near a point of a core the map of the piece to `Y` has a smooth inverse, so has the map
of the glued manifold, and points of two cores over the same point are glued.

## Main results

* `Manifold.GluingPieces.dense_desc_preimage`: the part over `D` is dense.
* `Manifold.GluingPieces.exists_desc_inverse`: local inverses.
* `Manifold.GluingPieces.glued_of_param_eq`: points of the cores over the same point are glued.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.GluingPieces

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] {P : GluingPieces.{u} H Y}
  {D : Set Y}

/-- The part of the glued manifold over a set is dense if the cores lie over it. -/
theorem dense_desc_preimage [T2Space Y] (hP : ∀ i, ContinuousOn (P.param i) (P.dom i))
    (hD : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i → P.param i x ∈ D) : Dense (P.desc I hP ⁻¹' D) := by
  refine fun x => mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨i, z, rfl⟩ := exists_incl_eq x
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1 (hO.preimage (continuous_incl i))
  have hzV : (z : H) ∈ V := by
    rw [← mem_preimage, hVO]
    exact hxO
  obtain ⟨y, ⟨hyV, hyi⟩, hyc⟩ := mem_closure_iff.1 (P.subset_closure i z.2) _
    (hV.inter (P.dom i).isOpen) ⟨hzV, z.2⟩
  refine ⟨P.incl I i ⟨y, hyi⟩, ?_, hD i y hyi hyc⟩
  rw [← mem_preimage, ← hVO]
  exact hyV

variable [T2Space H] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' Y]

/-- A smooth local inverse of the map of a piece gives one of the map of the glued manifold. -/
theorem exists_desc_inverse [T2Space Y] (hP : ∀ i, ContinuousOn (P.param i) (P.dom i))
    {i : P.Index} {y : Y} {σ : Y → H}
    (hσ : ∀ᶠ y' in 𝓝 y, ContMDiffAt J I ∞ σ y' ∧ σ y' ∈ P.dom i ∧ P.param i (σ y') = y') :
    ∃ ℓ : Y → P.Space I, ∀ᶠ y' in 𝓝 y, ContMDiffAt J I ∞ ℓ y' ∧ P.desc I hP (ℓ y') = y' := by
  have : Nonempty (P.dom i) := ⟨⟨σ y, hσ.self_of_nhds.2.1⟩⟩
  refine ⟨fun y' => (P.chart I i).symm (σ y'), hσ.mono fun y' h => ⟨?_, ?_⟩⟩
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas i)).contMDiffAt
      ((P.chart I i).open_target.mem_nhds ?_)).comp y' h.1
    rw [chart_target]
    exact h.2.1
  · have e := chart_symm (I := I) i ⟨σ y', h.2.1⟩
    exact (congrArg (P.desc I hP) e).trans h.2.2

omit [T2Space H] in
/-- The local inverse of one piece after the map of another carries the points of the cores. -/
theorem carries_of_inverse {i j : P.Index} {z : H} {σ : Y → H} (hz : z ∈ P.dom i)
    (hi : ContMDiffOn I J ∞ (P.param i) (P.dom i))
    (hD : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i ↔ P.param i x ∈ D)
    (hσ : ∀ᶠ y in 𝓝 (P.param i z),
      ContMDiffAt J I ∞ σ y ∧ σ y ∈ P.dom j ∧ P.param j (σ y) = y) :
    P.Carries I i j (fun v => I (σ (P.param i (I.symm v)))) z := by
  have hi' : ∀ x ∈ P.dom i, ContMDiffAt I J ∞ (P.param i) x := fun x hx =>
    (hi x hx).contMDiffAt ((P.dom i).isOpen.mem_nhds hx)
  filter_upwards [(hi' z hz).continuousAt.eventually hσ, (P.dom i).isOpen.mem_nhds hz] with x hx hxi
  refine ⟨?_, mem_range_self _, fun hc => ?_⟩
  · have := (contMDiffAt_iff.1 (hx.1.comp x (hi' x hxi))).2
    simpa [Function.comp_def, chartAt_self_eq] using this
  · rw [I.left_inv, I.left_inv, hD _ _ hx.2.1, hx.2.2]
    exact ⟨(hD i x hxi).1 hc, rfl⟩

/-- **Points of the cores over the same point are glued** if near them the maps of the pieces have
smooth inverses. -/
theorem glued_of_param_eq (hP : ∀ i, ContMDiffOn I J ∞ (P.param i) (P.dom i))
    (hD : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i ↔ P.param i x ∈ D)
    (hσ : ∀ i, ∀ x ∈ P.dom i, x ∈ P.core i → ∃ σ : Y → H, ∀ᶠ y in 𝓝 (P.param i x),
      ContMDiffAt J I ∞ σ y ∧ σ y ∈ P.dom i ∧ P.param i (σ y) = y)
    {i j : P.Index} {z : P.dom i} {w : P.dom j} (hz : (z : H) ∈ P.core i)
    (hzw : P.param i z = P.param j w) : P.Glued I ⟨i, z⟩ ⟨j, w⟩ := by
  have hzD := (hD i z z.2).1 hz
  have hw : (w : H) ∈ P.core j := (hD j w w.2).2 (hzw ▸ hzD)
  obtain ⟨σ, hσ1⟩ := hσ i z z.2 hz
  obtain ⟨σ', hσ2⟩ := hσ j w w.2 hw
  have e1 : σ (P.param i z) = z := by
    obtain ⟨-, h1, h2⟩ := hσ1.self_of_nhds
    exact P.injOn i ((hD i _ h1).2 (h2.symm ▸ hzD)) hz h2
  have e2 : σ' (P.param j w) = w := by
    obtain ⟨-, h1, h2⟩ := hσ2.self_of_nhds
    exact P.injOn j ((hD j _ h1).2 (by rw [h2, ← hzw]; exact hzD)) hw h2
  refine glued_of_contDiff (carries_of_inverse z.2 (hP i) hD (hzw ▸ hσ2))
    (carries_of_inverse w.2 (hP j) hD (hzw ▸ hσ1)) ?_ ?_
  · rw [I.left_inv, hzw, e2]
  · rw [I.left_inv, ← hzw, e1]

end Manifold.GluingPieces
