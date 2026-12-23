import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Inverse

/-!
# Coordinates along an interior ideal arc

Near the open part of an interior ideal arc there are smooth functions `(σ, τ)` that send the arc
onto the axis `τ = 0`, `σ` being the logit of the parameter, with `τ` growing to the left.

## Main results

* `Canon.IdealArc.exists_coordinates_interior`
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace IdealArc

variable {S : MarkedSurface} (a : IdealArc S)

/-- Along an interior arc there are coordinates whose transversal one grows to the left. -/
theorem exists_coordinates_interior (ha : a.IsInterior) :
    ∃ (W : Set S.carrier) (Φ : S.carrier → ℝ × ℝ), IsOpen W ∧ a.inner ⊆ W ∧ W ⊆ S.interior ∧
      Disjoint W S.marked ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, Φ (a u) = (arcLogit u, 0)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w, MarkedSurface.IsPositiveFrame (a u) (a.velocity u) w →
        0 < (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a u) w : ℝ × ℝ).2 := by
  have hio : IsOpen S.interior := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  refine Exists.elim (a.exists_glued_coordinates
    (C := fun _ => univ) (fun _ _ _ _ _ => mem_univ _) (fun _ _ _ _ _ => mem_univ _)
    (D := fun u => {w | MarkedSurface.IsPositiveFrame (a u) (a.velocity u) w})
    (V := S.interior) fun t ht => ?_) fun W ⟨Φ, hW, hsub, hWi, hWm, hΦ, _, hval, hpos⟩ =>
      ⟨W, Φ, hW, hsub, hWi, hWm, hΦ, hval, hpos⟩
  obtain ⟨η, U, c, hU, htU, hUs, -, hc, hηc, hlog, hη, hη01, hηs, harc⟩ :=
    a.exists_local_coordinates ht
  set e := extChartAt (𝓡∂ 2) (a t)
  obtain ⟨f, hf, hfo⟩ : ∃ (f : EuclideanSpace ℝ (Fin 2)
      [⋀^Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      rayOfNeZero ℝ f hf = S.orientation.orient (a t) := by
    induction S.orientation.orient (a t) using Module.Ray.ind with
    | h f hf => exact ⟨f, hf, rfl⟩
  set s := f planeFrameBasis with hsdef
  have hs : s ≠ 0 := (f.map_basis_ne_zero_iff _).2 hf
  let m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    s • (c 0 • EuclideanSpace.proj (1 : Fin 2) - c 1 • EuclideanSpace.proj (0 : Fin 2))
  let p : S.carrier → ℝ := fun x => η (Inner.inner ℝ c (e x))
  let Φ₀ : S.carrier → ℝ × ℝ := fun x => (arcLogit (p x), m (e x) - m (e (a (p x))))
  have hm : ∀ v, m v = s * (c 0 * v 1 - c 1 * v 0) := fun v => by simp [m]
  let j : EuclideanSpace ℝ (Fin 2) :=
    (-c 1) • EuclideanSpace.single 0 1 + c 0 • EuclideanSpace.single 1 1
  have hj : j 0 = -c 1 ∧ j 1 = c 0 := by simp [j]
  -- smoothness
  have hU' : ∀ x ∈ U, x ∈ (chartAt (EuclideanHalfSpace 2) (a t)).source := fun x hx => by
    simpa [e] using hUs hx
  have hΦ₀ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ₀ U := by
    intro x hx
    refine (hlog x hx).prodMk_space (ContMDiffWithinAt.sub ?_ ?_)
    · exact (m.contDiff.contMDiff.contMDiffAt.comp x
        (contMDiffAt_extChartAt' (hU' x hx))).contMDiffWithinAt
    · have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u => m (e (a u))) (p x) :=
        m.contDiff.contMDiff.contMDiffAt.comp (p x) ((contMDiffAt_extChartAt'
          (by simpa [e, p] using hηs x hx)).comp (p x)
          (a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hη01 x hx))))
      exact h1.comp_contMDiffWithinAt x (hη x hx)
  have hval : ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ U → Φ₀ (a u) = (arcLogit u, 0) := fun u hu hux => by
    simp only [Φ₀, p, (harc u hu hux).1, sub_self]
  -- positivity holds near the point
  have hdat : ∀ x ∈ U, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ₀ x := fun x hx =>
    (hΦ₀.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgood : ∀ᶠ x in 𝓝 (a t), x ∈ U ∧ x ∈ S.interior ∧
      0 < (fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) (e x) j).2 * s ∧
      PreservesOrientation (tangentCoordChange (𝓡∂ 2) x (a t) x).toLinearMap
        (S.orientation.orient x) (S.orientation.orient (a t)) := by
    have hmem := hU.mem_nhds htU
    have hc1 : ContinuousWithinAt (fun z => (fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) z j).2 * s)
        (range (𝓡∂ 2)) (e (a t)) := by
      have h2 := ((contMDiffAt_iff.1 (hΦ₀.contMDiffAt hmem)).2)
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h2
      exact (((h2.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp)
        (mem_range_self _)).continuousWithinAt.clm_apply continuousWithinAt_const).snd).mul
        continuousWithinAt_const
    have hpos0 : 0 < (fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) (e (a t)) j).2 * s := by
      have hvel := a.mfderiv_velocity ht (hdat _ htU) (by
        filter_upwards [isOpen_Ioo.mem_nhds ht, (a.contMDiffOn.contMDiffAt
          (isOpen_Ioo.mem_nhds ht)).continuousAt.eventually_mem hmem] with u hu hux
        exact hval u hu hux)
      rw [MarkedSurface.mfderiv_eq_fderivWithin_chart (mem_extChartAt_source (a t)) (hdat _ htU)]
        at hvel
      set D := fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) (e (a t))
      change D (tangentCoordChange (𝓡∂ 2) (a t) (a t) (a t) (a.velocity t)) = _ at hvel
      rw [show tangentCoordChange (𝓡∂ 2) (a t) (a t) (a t) (a.velocity t) = a.velocity t from
          tangentCoordChange_self (mem_extChartAt_source (a t)), ← hc] at hvel
      set z₀ := e (a t)
      have hηt : η (Inner.inner ℝ c z₀) = t := (harc t ht htU).1
      have hG : DifferentiableAt ℝ (fun b => m (e (a (η b)))) (Inner.inner ℝ c z₀) := by
        have h1 : ContDiffAt ℝ ∞ (fun u => m (e (a u))) t :=
          ContMDiffAt.contDiffAt (m.contDiff.contMDiff.contMDiffAt.comp t
            ((contMDiffAt_extChartAt' (mem_chart_source _ _)).comp t
              (a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht))))
        exact (hηt.symm ▸ h1.differentiableAt (by simp)).comp _ (hηc.differentiableAt (by simp))
      have hDj : (D j).2 = m j := by
        have hin : Inner.inner ℝ c j = 0 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, hj.1, hj.2]; ring
        have h1 : HasFDerivWithinAt (fun z => (Φ₀ (e.symm z)).2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) (range (𝓡∂ 2)) z₀ := by
          refine hasFDerivAt_snd.comp_hasFDerivWithinAt z₀ ?_
          refine DifferentiableWithinAt.hasFDerivWithinAt ?_
          exact mdifferentiableWithinAt_iff_differentiableWithinAt.1
            (MDifferentiableWithinAt.comp z₀ (u := univ) (g := Φ₀) (f := e.symm)
              (by rw [e.left_inv (mem_extChartAt_source (a t))]
                  exact (hdat _ htU).mdifferentiableWithinAt)
              (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target (a t)))
              (subset_univ _))
        have h2 : HasFDerivWithinAt (fun z => m z - m (e (a (η (Inner.inner ℝ c z)))))
            (m - deriv (fun b => m (e (a (η b)))) (Inner.inner ℝ c z₀) • innerSL ℝ c)
            (range (𝓡∂ 2)) z₀ :=
          (m.hasFDerivAt.sub (hG.hasDerivAt.comp_hasFDerivAt z₀
            (innerSL ℝ c).hasFDerivAt)).hasFDerivWithinAt
        have heq : (fun z => (Φ₀ (e.symm z)).2) =ᶠ[𝓝[range (𝓡∂ 2)] z₀]
            fun z => m z - m (e (a (η (Inner.inner ℝ c z)))) := by
          filter_upwards [extChartAt_target_mem_nhdsWithin (a t)] with z hz
          simp only [Φ₀, p, e.right_inv hz]
        have h3 := ((𝓡∂ 2).uniqueDiffOn z₀ (mem_range_self _)).eq h1
          (h2.congr_of_eventuallyEq heq
            (by simp only [Φ₀, p, z₀, e.left_inv (mem_extChartAt_source (a t))]))
        have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L j) h3
        simpa [hin] using h4
      have hne : c ≠ 0 := hc ▸ a.immersion t ht
      have hcn : 0 < c 0 * c 0 + c 1 * c 1 := by
        have h := real_inner_self_pos.2 hne
        rw [PiLp.inner_apply, Fin.sum_univ_two] at h
        simpa [← pow_two] using h
      rw [hDj, hm, hj.1, hj.2]
      nlinarith [mul_pos hcn (mul_self_pos.2 hs)]
    have hce : ContinuousAt (fun x => (fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) (e x) j).2 * s)
        (a t) :=
      (hc1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt (a t),
        Eventually.of_forall fun x => mem_range_self _⟩))
    exact (hU.eventually_mem htU).and ((hio.eventually_mem (ha ⟨t, ht, rfl⟩)).and
      ((hce.eventually_const_lt hpos0).and (S.orientation.eventually_preserves (a t))))
  obtain ⟨U₁, hU₁, hU₁o, htU₁⟩ := eventually_nhds_iff.1 hgood
  refine ⟨U₁, Φ₀, hU₁o, htU₁, fun x hx => (hU₁ x hx).2.1, hΦ₀.mono fun x hx => (hU₁ x hx).1,
    fun x _ => mem_univ _, fun u hu hux => hval u hu (hU₁ _ hux).1, fun u hu hux w hw => ?_⟩
  obtain ⟨hxU, -, hk, hA⟩ := hU₁ _ hux
  rw [MarkedSurface.mfderiv_eq_fderivWithin_chart (hUs hxU) (hdat _ hxU)]
  set A := tangentCoordChange (𝓡∂ 2) (a u) (a t) (a u)
  set D := fderivWithin ℝ (Φ₀ ∘ e.symm) (range (𝓡∂ 2)) (e (a u))
  have hDv : (D (A (a.velocity u))).2 = 0 := by
    have hvel := a.mfderiv_velocity hu (hdat _ hxU) (by
      filter_upwards [isOpen_Ioo.mem_nhds hu, (a.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds hu)).continuousAt.eventually_mem (hU.mem_nhds hxU)] with v hv hvx
      exact hval v hv hvx)
    rw [MarkedSurface.mfderiv_eq_fderivWithin_chart (hUs hxU) (hdat _ hxU)] at hvel
    exact congrArg Prod.snd hvel
  set v := A (a.velocity u)
  have hdet : 0 < s * (v 0 * A w 1 - A w 0 * v 1) :=
    (MarkedSurface.isPositiveFrame_iff_det hf hfo hA (a.velocity u) w).1 hw
  have hv : 0 < c 0 * v 0 + c 1 * v 1 := by
    have := (harc u hu hxU).2
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm, v, A] using this
  -- split `A w` along the velocity and the fixed direction
  set q := v 0 * j 1 - j 0 * v 1
  have hq : q = c 0 * v 0 + c 1 * v 1 := by simp only [q, hj.1, hj.2]; ring
  have hsplit : A w = ((A w 0 * j 1 - j 0 * A w 1) / q) • v +
      ((v 0 * A w 1 - A w 0 * v 1) / q) • j := by
    have hq0 : q ≠ 0 := hq ▸ hv.ne'
    ext k
    fin_cases k <;> simp <;> field_simp <;> simp only [q] <;> ring
  change 0 < (D (A w)).2
  rw [hsplit, map_add, map_smul, map_smul]
  simp only [Prod.snd_add, Prod.smul_snd, hDv, smul_eq_mul, mul_zero, zero_add]
  have h1 : 0 < s * ((v 0 * A w 1 - A w 0 * v 1) / q) := by
    rw [← mul_div_assoc]; exact div_pos hdet (hq ▸ hv)
  have h2 : 0 < (D j).2 * s := hk
  nlinarith [mul_pos h1 h2, mul_self_pos.2 hs]

end IdealArc

end Canon

end
