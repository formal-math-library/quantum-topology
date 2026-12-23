/-
The local sign is constant along families of injective maps.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.NonvanishingHomotopy

/-!
# The local sign along families of injective maps

Let `g s`, `s` in the unit interval, be a continuous family of maps of an open set of `ℝⁿ`,
`n ≥ 2`, into an oriented boundaryless C¹ manifold, each of them injective. At a fixed point all
of them have the same local sign: near one parameter they are read in one chart, where the
differences from the values at the point form a deformation without zeros.

## Main results

* `SpineCalculus.hasLocalSign_of_chart`: the sign read in a chart at a nearby point.
* `SpineCalculus.hasLocalSign_of_family`: the sign is constant along a family.
-/

open scoped Manifold Topology unitInterval
open Set Filter Metric Module

namespace SpineCalculus

/-- If `y ↦ g y - g x` is joined to `y ↦ g' y - g' x` without zeros on a punctured ball and `g'`
preserves orientation at `x`, then so does `g`. -/
theorem isOrientationPreservingAt_of_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g g' : E → E} {x : E} (hg : ContinuousAt g x)
    (h : IsOrientationPreservingAt g' x) {r : ℝ} (hr : 0 < r) (H : ℝ → E → E)
    (hH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ ball x r))
    (h0 : ∀ y ∈ ball x r, H 0 y = g y - g x) (h1 : ∀ y ∈ ball x r, H 1 y = g' y - g' x)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x r \ {x}, H t y ≠ 0) :
    IsOrientationPreservingAt g x := by
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hom⟩ := h
  obtain ⟨φ', ψ', hφ', hψ', hom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hom (min_le_left ε r)
  have hsub : ball x (min ε r) ⊆ ball x r := ball_subset_ball (min_le_right _ _)
  obtain ⟨a, b, ha, hb, hab⟩ := NonvanishingHomotopy.exists_homotopic
    (S := ball x (min ε r) \ {x}) H
    (hH.mono (prod_mono_right (sdiff_subset.trans hsub)))
    (fun y hy => h0 y (hsub hy.1)) (fun y hy => h1 y (hsub hy.1))
    (fun t ht y hy => hne t ht y ⟨hsub hy.1, hy.2⟩)
  refine ⟨hg, min ε r, lt_min hε hr, a, ψ', ha, hψ', hab.trans ?_⟩
  have : b = φ' := ContinuousMap.ext fun y => Subtype.ext ((hb y).trans (hφ' y).symm)
  rw [this]
  exact hom'

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {o : Manifold.Orientation (𝓡 n) M}

/-- The sign may be read in the preferred chart at a point near the value: there `o` agrees with
its value at that point through the derivative of the change of charts. -/
theorem hasLocalSign_of_chart {f : EuclideanSpace ℝ (Fin n) → M} {p : EuclideanSpace ℝ (Fin n)}
    {x₀ x : M} {d : ℤ} (hf : ContinuousAt f p) (hfx : f p = x)
    (hx : x ∈ (extChartAt (𝓡 n) x₀).source)
    (hB : ∃ B : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) x₀,
      (∀ v, B v = tangentCoordChange (𝓡 n) x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) B (o.toFun x) =
          o.toFun x₀)
    {A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : d = 1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Manifold.Orientation.euclidean n).toFun p) = o.toFun x₀ ∨
      d = -1 ∧ _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          ((Manifold.Orientation.euclidean n).toFun p) = -o.toFun x₀)
    (hop : IsOrientationPreservingAt (fun z => A.symm (extChartAt (𝓡 n) x₀ (f z))) p) :
    o.HasLocalSign f p d := by
  subst hfx
  obtain ⟨B, hBv, hBo⟩ := hB
  let x' := f p
  let Bl : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B
  let ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := (Manifold.Orientation.euclidean n).toFun p
  let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := o.toFun x'
  let u₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := o.toFun x₀
  refine ⟨A.trans Bl.symm, ?_, ?_⟩
  · have hB' : _root_.Orientation.map _ Bl u = u₀ := hBo
    have hB'' : _root_.Orientation.map _ Bl.symm u₀ = u := by
      rw [← _root_.Orientation.map_symm, ← hB', Equiv.symm_apply_apply]
    change (d = 1 ∧ _root_.Orientation.map _ (A.trans Bl.symm) ω = u) ∨
      (d = -1 ∧ _root_.Orientation.map _ (A.trans Bl.symm) ω = -u)
    change (d = 1 ∧ _root_.Orientation.map _ A ω = u₀) ∨
      (d = -1 ∧ _root_.Orientation.map _ A ω = -u₀) at hA
    rcases hA with ⟨hd, e⟩ | ⟨hd, e⟩
    · exact Or.inl ⟨hd, by rw [Manifold.Orientation.map_trans_apply, e, hB'']⟩
    · refine Or.inr ⟨hd, ?_⟩
      rw [Manifold.Orientation.map_trans_apply, e, _root_.Orientation.map_neg, hB'']
  · let B' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := Bl.toContinuousLinearEquiv
    let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.symm.toContinuousLinearEquiv
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun w => extChartAt (𝓡 n) x' ((extChartAt (𝓡 n) x₀).symm w)
    have hx' : x' ∈ (extChartAt (𝓡 n) x').source := mem_extChartAt_source x'
    have hD : IsOpen ((extChartAt (𝓡 n) x₀).target ∩
        (extChartAt (𝓡 n) x₀).symm ⁻¹' (extChartAt (𝓡 n) x').source) :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
        (isOpen_extChartAt_source x')
    have hDm : extChartAt (𝓡 n) x₀ x' ∈ (extChartAt (𝓡 n) x₀).target ∩
        (extChartAt (𝓡 n) x₀).symm ⁻¹' (extChartAt (𝓡 n) x').source :=
      ⟨(extChartAt (𝓡 n) x₀).map_source hx, by
        rw [mem_preimage, (extChartAt (𝓡 n) x₀).left_inv hx]
        exact hx'⟩
    have hT : HasFDerivAt T (tangentCoordChange (𝓡 n) x₀ x' x') (extChartAt (𝓡 n) x₀ x') :=
      (hasFDerivWithinAt_tangentCoordChange ⟨hx, hx'⟩).hasFDerivAt
        (by simp [Filter.univ_mem])
    have hd : HasFDerivAt (B' ∘ T) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (extChartAt (𝓡 n) x₀ x') := by
      have h5 := (B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp
        (extChartAt (𝓡 n) x₀ x') hT
      refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact (hBv _).trans ((tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans
        (tangentCoordChange_self hx))
    have hTc : ∀ᶠ w in 𝓝 (extChartAt (𝓡 n) x₀ x'), ContinuousAt (B' ∘ T) w := by
      filter_upwards [hD.mem_nhds hDm] with w hw
      exact ((B'.continuous.comp_continuousOn ((continuousOn_extChartAt x').comp
        ((continuousOn_extChartAt_symm x₀).mono inter_subset_left) fun z hz => hz.2))).continuousAt
          (hD.mem_nhds hw)
    have h6 := (isOrientationPreservingAt_of_hasFDerivAt_id hd hTc).conj Λ
    refine (IsOrientationPreservingAt.comp (g := fun z => Λ (extChartAt (𝓡 n) x₀ (f z)))
      h6 hop).congr ?_
    filter_upwards [hf.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hx)] with w hw
    simp only [Function.comp_apply, Λ, B', T, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.apply_symm_apply,
      (extChartAt (𝓡 n) x₀).left_inv hw, x']

/-- **The sign is constant along a family.** In a continuous family of injective maps of an open
set all stages have the same local sign at a point. -/
theorem hasLocalSign_of_family (hn : 2 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : I → EuclideanSpace ℝ (Fin n) → M}
    (hg : ContinuousOn (fun q : I × EuclideanSpace ℝ (Fin n) => g q.1 q.2) (univ ×ˢ U))
    (hinj : ∀ s, InjOn (g s) U) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) {s₀ : I} {d : ℤ}
    (h : o.HasLocalSign (g s₀) p d) (s : I) : o.HasLocalSign (g s) p d := by
  have hgs : ∀ u, ContinuousOn (g u) U := fun u =>
    hg.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨trivial, hw⟩
  have hnear : ∀ (s₀ : I) (d : ℤ), o.HasLocalSign (g s₀) p d →
      ∀ᶠ s in 𝓝 s₀, o.HasLocalSign (g s) p d := by
    rintro s₀ d ⟨A, hA, hop⟩
    set x₀ := g s₀ p
    have hN : univ ×ˢ U ∩ (fun q : I × EuclideanSpace ℝ (Fin n) => g q.1 q.2) ⁻¹'
        (extChartAt (𝓡 n) x₀).source ∈ 𝓝 (s₀, p) :=
      (hg.isOpen_inter_preimage (isOpen_univ.prod hU) (isOpen_extChartAt_source x₀)).mem_nhds
        ⟨⟨trivial, hp⟩, mem_extChartAt_source x₀⟩
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 hN
    have hat : ContinuousAt (fun u => g u p) s₀ :=
      ((hg.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hp⟩)).comp
        (f := fun u : I => (u, p)) (continuousAt_id.prodMk continuousAt_const))
    filter_upwards [hat.eventually (o.locally_const x₀), ball_mem_nhds s₀ hr] with s hB hs
    let γ : ℝ → I := fun t => projIcc 0 1 zero_le_one ((1 - t) * s + t * s₀)
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball s₀ r := fun t ht => by
      have hmem : (1 - t) * (s : ℝ) + t * s₀ ∈ Icc (0 : ℝ) 1 :=
        convex_Icc (0 : ℝ) 1 s.2 s₀.2 (sub_nonneg.2 ht.2) ht.1 (by ring)
      rw [mem_ball, Subtype.dist_eq]
      simp only [γ, projIcc_of_mem _ hmem, Real.dist_eq]
      calc |(1 - t) * (s : ℝ) + t * s₀ - s₀| = (1 - t) * |(s : ℝ) - s₀| := by
            rw [← abs_of_nonneg (sub_nonneg.2 ht.2), ← abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
            congr 1
            ring
        _ ≤ |(s : ℝ) - s₀| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
        _ < r := by simpa [mem_ball, Subtype.dist_eq, Real.dist_eq] using hs
    have hdom : ∀ u ∈ ball s₀ r, ∀ w ∈ ball p r,
        w ∈ U ∧ g u w ∈ (extChartAt (𝓡 n) x₀).source := fun u hu w hw => by
      have h1 : (u, w) ∈ ball (s₀, p) r := by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hu hw
      exact ⟨(hr' h1).1.2, (hr' h1).2⟩
    have hγc : Continuous γ := continuous_projIcc.comp (by fun_prop)
    let Λ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.symm.toContinuousLinearEquiv
    let G : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q =>
      Λ (extChartAt (𝓡 n) x₀ (g (γ q.1) q.2))
    have hG : ContinuousOn G (Icc 0 1 ×ˢ ball p r) :=
      Λ.continuous.comp_continuousOn ((continuousOn_extChartAt x₀).comp
        (hg.comp ((hγc.comp continuous_fst).continuousOn.prodMk continuousOn_snd)
          fun q hq => ⟨trivial, (hdom _ (hγ q.1 hq.1) q.2 hq.2).1⟩)
        fun q hq => (hdom _ (hγ q.1 hq.1) q.2 hq.2).2)
    have hγ0 : γ 0 = s := by simp [γ]
    have hγ1 : γ 1 = s₀ := by simp [γ]
    have hpr : p ∈ ball p r := mem_ball_self hr
    have hcont : ContinuousAt (g s) p := (hgs s).continuousAt (hU.mem_nhds hp)
    refine hasLocalSign_of_chart hcont rfl (hdom s hs p hpr).2 hB hA ?_
    refine isOrientationPreservingAt_of_family ?_ hop hr
      (fun t w => G (t, w) - G (t, p)) ?_ (fun w _ => ?_) (fun w _ => ?_) ?_
    · exact (Λ.continuous.continuousAt.comp
        (((continuousOn_extChartAt x₀).continuousAt
          ((isOpen_extChartAt_source x₀).mem_nhds (hdom s hs p hpr).2)).comp hcont))
    · exact hG.sub (hG.comp (continuousOn_fst.prodMk continuousOn_const)
        fun q hq => ⟨hq.1, hpr⟩)
    · simp only [G, hγ0]
      rfl
    · simp only [G, hγ1]
      rfl
    · intro t ht w hw h0
      exact hw.2 (hinj (γ t) (hdom _ (hγ t ht) w hw.1).1 hp
        ((extChartAt (𝓡 n) x₀).injOn (hdom _ (hγ t ht) w hw.1).2 (hdom _ (hγ t ht) p hpr).2
          (Λ.injective (sub_eq_zero.1 h0))))
  have hclopen : IsClopen {u | o.HasLocalSign (g u) p d} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun u hu => ?_),
      isOpen_iff_mem_nhds.2 fun u hu => hnear u d hu⟩
    obtain ⟨d', hd'⟩ := o.exists_hasLocalSign hn hU (hgs u) (hinj u) hp
    filter_upwards [hnear u d' hd'] with v hv hv'
    exact hu (hv.unique hU (hgs v) (hinj v) hp hv' ▸ hd')
  exact Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨s₀, h⟩) s

variable {F : I → M ≃ₜ M}

end SpineCalculus
