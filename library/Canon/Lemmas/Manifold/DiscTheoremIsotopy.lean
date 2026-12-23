/-
The disc theorem up to isotopy.
-/
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.SmoothImplant

/-!
# The disc theorem up to isotopy

Any two positively oriented balls in a connected oriented manifold correspond under a
diffeomorphism which is isotopic to the identity.

## Main result

* `Manifold.exists_isSmoothlyIsotopicRefl_eqOn_ball`: the disc theorem.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A ball whose closed unit ball lies in another one is obtained from it by an isotopy. -/
private theorem exists_isSmoothlyIsotopicRefl_of_range {o : Orientation I M}
    {e i : EuclideanSpace ℝ (Fin n) → M} (he : IsLocalDiffeomorph (𝓡 n) I ∞ e) (hei : Injective e)
    (heo : (Orientation.euclidean n).Preserves o e) (hi : IsLocalDiffeomorph (𝓡 n) I ∞ i)
    (hii : Injective i) (hio : (Orientation.euclidean n).Preserves o i)
    (h : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, i v ∈ range e) :
    ∃ g : M ≃ₘ⟮I, I⟯ M, IsSmoothlyIsotopicRefl g ∧ ∀ v ∈ closedBall 0 1, g (e v) = i v := by
  let W := i ⁻¹' range e
  have hW : IsOpen W := he.isOpen_range.preimage hi.contMDiff.continuous
  have hr (w) : IsLocalDiffeomorphAt I (𝓡 n) ∞ (invFun e) (e w) := by
    refine isLocalDiffeomorphAt_of_comp_right (he w) ?_
    rw [(leftInverse_invFun hei).comp_eq_id]
    exact (Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph w
  have he' {v} (hv : v ∈ W) : e (invFun e (i v)) = i v := invFun_eq hv
  have hψ {v} (hv : v ∈ W) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (invFun e ∘ i) v :=
    (hi v).comp _ _ (he' hv ▸ hr _)
  obtain ⟨Θ, hΘ, hΘψ⟩ := exists_supportedFamily_eqOn_ball hW h
    (fun v hv => (contMDiffAt_iff_contDiffAt.1 (hψ hv).contMDiffAt).contDiffWithinAt)
    (fun v hv w hw hvw => hii ((he' hv).symm.trans ((congrArg e hvw).trans (he' hw))))
    (fun v hv => mfderiv_eq_fderiv (𝕜 := ℝ) (f := invFun e ∘ i) (x := v) ▸
      ((hψ hv).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (Orientation.det_pos_of_preservesAt_euclidean (.of_comp_left
      (Orientation.preserves_iff_forall_preservesAt.1 heo _)
      ((Orientation.preserves_iff_forall_preservesAt.1 hio 0).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds (h 0 (by simp))) fun v hv => (he' hv).symm))
      ((he _).contMDiffAt.mdifferentiableAt (by simp))
      ((hψ (h 0 (by simp))).contMDiffAt.mdifferentiableAt (by simp))))
  obtain ⟨g, hg, hge⟩ := exists_isSmoothlyIsotopicRefl_implant isOpen_univ (fun z _ => he z)
    hei.injOn hΘ
  exact ⟨g, hg, fun v hv => by
    rw [hge v (mem_univ v), hΘψ.self_of_nhdsSet v hv]
    exact he' (h v hv)⟩

/-- **The disc theorem up to isotopy.** -/
theorem exists_isSmoothlyIsotopicRefl_eqOn_ball [PreconnectedSpace M] [BoundarylessManifold I M]
    {o : Orientation I M} {i i' : EuclideanSpace ℝ (Fin n) → M}
    (hi : IsLocalDiffeomorph (𝓡 n) I ∞ i) (hii : Injective i)
    (hio : (Orientation.euclidean n).Preserves o i) (hi' : IsLocalDiffeomorph (𝓡 n) I ∞ i')
    (hii' : Injective i') (hio' : (Orientation.euclidean n).Preserves o i') :
    ∃ g : M ≃ₘ⟮I, I⟯ M, IsSmoothlyIsotopicRefl g ∧ ∀ v ∈ closedBall 0 1, g (i v) = i' v := by
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := exists_diffeomorph_apply_eq_of_isPreconnected (I := I)
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ (i 0)) (mem_univ (i' 0))
  obtain ⟨b, hb, hbi⟩ := Metric.isOpen_iff.1 (hi'.isOpen_range.preimage
    (φ.continuous.comp hi.contMDiff.continuous)) 0 ⟨0, hφ.symm⟩
  -- the balls are first shrunk
  obtain ⟨s, hs, hsi, hso, hsb, -⟩ := exists_isLocalDiffeomorph_smul (n := n) (half_pos hb)
    (half_lt_self hb)
  have his : IsLocalDiffeomorph (𝓡 n) I ∞ (i ∘ s) := fun v => (hs v).comp _ _ (hi _)
  have hiso : (Orientation.euclidean n).Preserves o (i ∘ s) := fun v =>
    Orientation.PreservesAt.comp (hio _) (hso v) (hi.mdifferentiable (by simp) _)
      (hs.mdifferentiable (by simp) v)
  obtain ⟨g, hg, hgi⟩ := exists_isSmoothlyIsotopicRefl_of_range hi hii hio his (hii.comp hsi) hiso
    fun v _ => mem_range_self (s v)
  obtain ⟨g', hg', hgi'⟩ := exists_isSmoothlyIsotopicRefl_of_range hi' hii' hio'
    (i := φ ∘ i ∘ s) (fun v => (his v).comp _ _ (φ.isLocalDiffeomorph _))
    (φ.injective.comp (hii.comp hsi)) (fun v => Orientation.PreservesAt.comp (hφo o _) (hiso v)
      (φ.mdifferentiable (by simp) _) (his.mdifferentiable (by simp) v)) fun v _ => hbi (hsb v)
  refine ⟨(g.trans φ).trans g'.symm, (hg.trans hφi).trans hg'.symm, fun v hv => ?_⟩
  show g'.symm (φ (g (i v))) = i' v
  rw [hgi v hv, ← g'.symm_apply_apply (i' v), hgi' v hv]
  rfl

end Manifold
