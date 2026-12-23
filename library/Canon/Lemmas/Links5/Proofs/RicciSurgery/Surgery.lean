/-
Surgery on a Riemannian three-manifold in the sense of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.RicciSurgery.Necks
import Canon.Lemmas.Links5.Proofs.RicciSurgery.Volume
import Canon.Published5.RicciSurgery.Surgery

/-!
# Two definitions of surgery on a Riemannian three-manifold

`Published5.RicciSurgery.IsSurgery` is surgery as the sources define it. The proofs work with
another notion, `Riemannian.Surgery.IsSurgery`. A surgery of the first kind is one of the second, if
its necks and caps are good enough, the new manifold is not empty, and no new component has scalar
curvature more than `2 r⁻²` everywhere.

The second notion differs from the first as follows.

* Each new component has a point with scalar curvature at most `2 r⁻²`: components without such a
  point are thrown away.
* The scale of the necks is `h⁻²` up to a factor `2`.
* Nothing is said about the part that is thrown away.
* All surgeries use one and the same standard cap.
* It says that the volume does not grow. Here this is a consequence.

## Main results

* `Links5.exists_isSurgery`: surgeries of the first kind are surgeries of the second kind.
-/

open Set Metric Riemannian Riemannian.Coord TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Links5

open Published5.RicciSurgery (IsSurgery neckRadius scalarCurvature)

/-- **A surgery is one in the sense of the proofs**, if it leaves no component of high curvature and
its necks and caps are close enough to the round cylinder and to the standard cap, for the standard
cap that the proofs use. How close depends only on the quality `η` of the necks and caps in the
proofs, and not on the scale of the surgery. -/
theorem exists_isSurgery {η : ℝ} (hη : 0 < η) : ∃ δ₀ > 0,
    ∀ (P : Surgery.SurgeryParams) (A B : Surgery.Stage.{u}) [Nonempty B.space.carrier] {ι : Type*}
      {δ δ' : ℝ} {e : ι → OpenPartialHomeomorph A.space.carrier (Space 3)}
      {K : Opens A.space.carrier} {φ : K → B.space.carrier}
      {c : ι → OpenPartialHomeomorph B.space.carrier (Space 3)},
      P.δ = η → δ ≤ δ₀ → δ' ≤ δ₀ → B.start = A.finish →
      IsSurgery P.r δ δ' P.h P.Θ (StandardCap.capMetric 3) (A.metric A.finish) (B.metric B.start)
        e φ c →
      (∀ q, ∃ p ∈ connectedComponent q,
        scalarCurvature (B.metric B.start) p ≤ 2 * (P.r ^ 2)⁻¹) →
      ∃ old : OpenPartialHomeomorph B.space.carrier A.space.carrier, old.source = range φ ∧
        (∀ p, old (φ p) = p) ∧ Surgery.IsSurgery P A B old := by
  obtain ⟨δ₃, hδ₃, hvol⟩ := exists_volumeMeasure_cap_le
  have hη' : 0 < min η δ₃ := lt_min hη hδ₃
  obtain ⟨δ₁, hδ₁, hneck⟩ := exists_isNeck_symm hη'
  obtain ⟨δ₂, hδ₂, hcap⟩ := exists_isSurgeryCap_symm hη'
  obtain ⟨δ₄, hδ₄, hcap'⟩ := exists_isSurgeryCap_symm hη
  refine ⟨min (min δ₁ (min η δ₃ / √2)) (min δ₂ δ₄), by positivity, ?_⟩
  rintro P A B _ ι δ δ' e K φ c rfl hδ' hε' hAB h hle
  have hρ (i : ι) : Real.exp (min P.δ δ₃)⁻¹ ≤ neckRadius δ :=
    let ⟨_, hx, _⟩ := h.isNeck i
    exp_le_neckRadius hη' hx.isCloseOn.1 ((hδ'.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hρ' (i : ι) : Real.exp P.δ⁻¹ ≤ neckRadius δ :=
    (Real.exp_le_exp.2 (inv_anti₀ hη' (min_le_left _ _))).trans (hρ i)
  -- the necks and the caps in the sense of the proofs
  have hN : ∀ i, Surgery.shell 3 (min P.δ δ₃)⁻¹ ⊆ (e i).target ∧
      Surgery.IsNeck (A.metric A.finish) (min P.δ δ₃) (P.h ^ 2)⁻¹ (e i).symm := fun i => by
    obtain ⟨x, hx, hxh⟩ := h.isNeck i
    exact hxh ▸ hneck δ _ x (e i) ((hδ'.trans (min_le_left _ _)).trans (min_le_left _ _)) hx
  have hball : ∀ i {r : ℝ}, Real.exp r ≤ neckRadius δ → ball 0 (Real.exp r) ⊆ (c i).target :=
    fun i r hr => (ball_subset_ball hr).trans_eq (h.isCapped.cap_target i).symm
  obtain ⟨old, hs, ht, hold, ho, ho', hi⟩ := exists_old_of_isCapped h.isCapped h.inner_eq
  refine ⟨old, hs, hold, ⟨hAB, ?_, fun x => ?_, ho, ho', hi, fun x hx => ?_, fun x => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.isGreatest.1
    exact ⟨x, (scalarCurvature_eq_scal _ x).symm.trans hx⟩
  · exact (scalarCurvature_eq_scal _ x).symm.trans_le (h.scalarCurvature_le x)
  · rw [hs, ← mem_compl_iff, h.isCapped.compl_range] at hx
    obtain ⟨i, hxi, hxi'⟩ := mem_iUnion.1 hx
    have hh : 0 ≤ (P.h ^ 2)⁻¹ := by positivity
    refine ⟨(P.h ^ 2)⁻¹, (c i).symm, (e i).symm, half_le_self hh, by linarith,
      hcap' δ' _ _ (c i) ((hε'.trans (min_le_right _ _)).trans (min_le_right _ _))
        (h.isCapped.cap_mem i) (hball i (hρ' i)) (h.isCloseOn i),
      ⟨c i x, hxi', (c i).left_inv hxi⟩, ?_, (hN i).2.mono (min_le_left _ _), fun z hz hz1 => ?_⟩
    · rw [hs, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      rw [← mem_compl_iff, h.isCapped.compl_range]
      have hz' : z ∈ (c i).target :=
        h.isCapped.cap_target i ▸ ball_subset_ball h.isCapped.one_lt.le hz
      exact mem_iUnion.2 ⟨i, (c i).map_target hz', by
        rw [mem_preimage, (c i).right_inv hz']
        exact ball_subset_closedBall hz⟩
    · have hz' := (hN i).1 (Surgery.shell_mono (inv_anti₀ hη' (min_le_left _ _)) hz)
      have hK : (e i).symm z ∈ K :=
        (h.isCapped.neck_inter i _ ((e i).map_target hz')).2 (by rwa [(e i).right_inv hz'])
      obtain ⟨hq, he⟩ := h.isCapped.cap_eq i ⟨_, hK⟩ ((e i).map_target hz')
      rw [(e i).right_inv hz'] at he
      rw [show (c i).symm z = φ ⟨_, hK⟩ from
        (congrArg (c i).symm he).symm.trans ((c i).left_inv hq), hs]
      exact ⟨mem_range_self _, hold _⟩
  · obtain ⟨y, hy, h⟩ := hle x
    exact ⟨y, hy, (scalarCurvature_eq_scal _ y).symm.trans_le h⟩
  · intro _ _ _ _
    have := isFiniteMeasure_volumeMeasure (A.metric A.finish)
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (volumeMeasure_le_of_isCapped h.isCapped h.inner_eq fun i => ?_)
    refine (hvol (min_le_right _ _) (hN i).2 (hcap δ' _ _ (c i) ((hε'.trans
      (min_le_right _ _)).trans (min_le_left _ _)) (h.isCapped.cap_mem i) (hball i (hρ i))
        (h.isCloseOn i))).trans (MeasureTheory.measure_mono ?_)
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    refine ⟨(e i).map_target ((hN i).1 hz), ?_⟩
    rwa [mem_preimage, (e i).right_inv ((hN i).1 hz), mem_ball_zero_iff]

end Links5
