/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallOpen
import Canon.Lemmas.Skein.Wall.WallSlide

/-!
# Transversality to a wall over one more disc: the box step

Let `(e, ψ)` be a wall chart of a closed wall `W` of a surface `S` (`Skein.KRel.IsWallChart`) and
`Q` a closed subset of `S`.  Finitely many germs of tangles are slid across the wall inside the
chart (`Skein.KRel.wallSlide`) by a small amount `w`, damped off the open unit disc of the chart
minus `Q`.  For almost every `w` the cores of the slid germs cross the wall transversally over
that disc (parametric Sard, read in the chart `e` and transferred to every wall chart by
`Skein.KRel.IsWallChart.deriv_ne_zero_of_deriv_ne_zero`); over the rest of the surface neither the
points nor the velocities of the cores change; and for `w` small the slide keeps given compact
sets inside given open sets, and keeps transverse (in good position) at all times the germs which
are transverse (in good position), because these are open conditions in a one-parameter family
(`Skein.KRel.exists_pos_forall_isCoreTransverse`, `Skein.KRel.exists_pos_forall_isCoreGood`).

## Main statement

* `Skein.KRel.IsWallChart.exists_diffeomorph_family_isCoreTransverseOver_union`: the box step, the
  induction step of `Skein.KRel.exists_diffeomorph_family_isCoreTransverse`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A real number multiplied by a value of the smooth step is not larger in absolute value. -/
theorem abs_smoothTransition_mul_le (v w : ℝ) : |Real.smoothTransition v * w| ≤ |w| := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg v)]
  exact mul_le_of_le_one_left (abs_nonneg w) (Real.smoothTransition.le_one v)

/-- **Transversality to the wall over one more disc, by a family of diffeomorphisms** (the box
step).  Let `(e, ψ)` be a wall chart of a closed wall and `Q` a closed subset of the surface.
For finitely many germs of tangles there is a smooth family of diffeomorphisms `φ v` of the
thickened surface, starting at the identity, which moves only points of a closed set `B` lying
over the closed unit disc of the base chart; the moved points lie over the open unit disc minus
`Q` and stay over it; the diffeomorphisms `φ v` with `0 ≤ v ≤ 1` map given compact sets `K k`
into given open sets `U k` containing them; whenever the cores of a germ cross the wall
transversally over a set `R` of the surface, the cores of its image under `φ 1` cross the wall
transversally over `R` together with the open unit disc minus `Q`; the cores of a germ which
cross the wall transversally do so at all times; and a germ in good position is in good position
at all times. -/
theorem IsWallChart.exists_diffeomorph_family_isCoreTransverseOver_union [T2Space S]
    {o : Manifold.Orientation I S} {W X : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) {Q : Set S} (hQ : IsClosed Q) {κ : Type*} [Finite κ]
    {K U : κ → Set (S × ℝ)} (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k))
    (hKU : ∀ k, K k ⊆ U k) :
    ∃ (φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (B : Set (S × ℝ)),
      IsClosed B ∧ (∀ x ∈ B, x.1 ∈ e.symm '' Metric.closedBall 0 1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ v x, φ v x ≠ x → x ∈ B ∧ x.1 ∈ e.symm '' Metric.ball 0 1 \ Q ∧
        (φ v x).1 ∈ e.symm '' Metric.ball 0 1 \ Q) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, φ v '' K k ⊆ U k) ∧
      (∀ j (R : Set S), IsCoreTransverseOver o W (c j) (a j) R →
        IsCoreTransverseOver o W (fun i q => φ 1 (c j i q)) (fun i q => φ 1 (a j i q))
          (R ∪ (e.symm '' Metric.ball 0 1 \ Q))) ∧
      (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreTransverse o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q))) ∧
      ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q)) := by
  classical
  -- the slide: damped off the open unit disc minus `Q`, at the heights of all the cores
  obtain ⟨f, hf, hf0, hfc, hf1, hOeq⟩ := hψ.exists_damping hQ
  obtain ⟨μ, hμ, hμc, hμ1⟩ := exists_heightBump hg
  obtain ⟨ε₀, hε₀, hfam⟩ := hψ.exists_pos_forall_diffeomorph_wallSlide hf hfc hμ hμc
  -- the points over the boundary do not move
  have hfixb : ∀ (w : ℝ) (x : S × ℝ), x.1 ∈ I.boundary S → wallSlide ψ f μ w x = x := by
    intro w x hx
    refine hψ.wallSlide_of_fst_notMem w ?_
    rintro ⟨y, -, hy⟩
    have hsrc : x.1 ∈ e.source := by
      rw [← hy]
      exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hψ.isInteriorPoint hsrc, hx⟩
  -- the slid germs are germs of tangles
  have hgerm : ∀ w : ℝ, |w| < ε₀ → ∀ j, IsTangleGerm I X
      (fun i q => wallSlide ψ f μ w (c j i q)) (fun i q => wallSlide ψ f μ w (a j i q)) := by
    intro w hw j
    obtain ⟨φ, -, hφ⟩ := hfam w hw
    have hφ1 : ∀ x, φ 1 x = wallSlide ψ f μ w x := fun x => by
      rw [hφ, Real.smoothTransition.one, one_mul]
    have h := (hg j).comp_diffeomorph (φ 1) fun x hx => by rw [hφ1]; exact hfixb w x hx
    have e1 : (fun i q => φ 1 (c j i q)) = fun i q => wallSlide ψ f μ w (c j i q) := by
      funext i q
      exact hφ1 _
    have e2 : (fun i q => φ 1 (a j i q)) = fun i q => wallSlide ψ f μ w (a j i q) := by
      funext i q
      exact hφ1 _
    rwa [e1, e2] at h
  have hzero : ∀ j, (fun i q => wallSlide ψ f μ 0 (c j i q)) = c j ∧
      (fun i q => wallSlide ψ f μ 0 (a j i q)) = a j := fun j =>
    ⟨by funext i q; exact hψ.wallSlide_zero f μ _, by funext i q; exact hψ.wallSlide_zero f μ _⟩
  -- the choice of the coefficient: small ...
  have hev0 : ∀ᶠ w in 𝓝 (0 : ℝ), |w| < ε₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with w hw
    simpa [Real.dist_eq] using hw
  have hball : ∀ {P : ℝ → Prop}, (∃ ε > 0, ∀ w : ℝ, |w| < ε → P w) →
      ∀ᶠ w in 𝓝 (0 : ℝ), ∀ w' : ℝ, |w'| ≤ |w| → P w' := by
    rintro P ⟨ε, hε, h⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with w hw w' hw'
    exact h w' (lt_of_le_of_lt hw' (by simpa [Real.dist_eq] using hw))
  have hev1 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ k, ∀ w' : ℝ, |w'| ≤ |w| →
      wallSlide ψ f μ w' '' K k ⊆ U k :=
    Filter.eventually_all.2 fun k =>
      hball (hψ.exists_pos_forall_image_wallSlide_subset hf hfc hμ hμc (hK k) (hU k) (hKU k))
  have hev2 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ j, IsCoreTransverse o W (c j) (a j) →
      ∀ w' : ℝ, |w'| ≤ |w| → IsCoreTransverse o W
        (fun i q => wallSlide ψ f μ w' (c j i q)) (fun i q => wallSlide ψ f μ w' (a j i q)) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : IsCoreTransverse o W (c j) (a j)
    · have h := exists_pos_forall_isCoreTransverse o hW hchart
        (C := fun w i q => wallSlide ψ f μ w (c j i q))
        (A := fun w i q => wallSlide ψ f μ w (a j i q))
        (fun i => hψ.contMDiff_wallSlide_closed hf hfc hμ hμc (hg j) i)
        (fun i => hψ.contMDiffOn_wallSlide_arc hf hfc hμ hμc (hg j) i) hε₀
        (fun w hw => hgerm w hw j) (by
          show IsCoreTransverse o W (fun i q => wallSlide ψ f μ 0 (c j i q))
            (fun i q => wallSlide ψ f μ 0 (a j i q))
          rw [(hzero j).1, (hzero j).2]
          exact hj)
      filter_upwards [hball h] with w hw _
      exact hw
    · exact Filter.Eventually.of_forall fun w h => (hj h).elim
  have hev3 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ j, IsCoreGood o W (c j) (a j) →
      ∀ w' : ℝ, |w'| ≤ |w| → IsCoreGood o W
        (fun i q => wallSlide ψ f μ w' (c j i q)) (fun i q => wallSlide ψ f μ w' (a j i q)) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : IsCoreGood o W (c j) (a j)
    · have h := exists_pos_forall_isCoreGood o hW hchart
        (C := fun w i q => wallSlide ψ f μ w (c j i q))
        (A := fun w i q => wallSlide ψ f μ w (a j i q))
        (fun i => hψ.contMDiff_wallSlide_closed hf hfc hμ hμc (hg j) i)
        (fun i => hψ.contMDiffOn_wallSlide_arc hf hfc hμ hμc (hg j) i) hε₀
        (fun w hw => hgerm w hw j) (by
          show IsCoreGood o W (fun i q => wallSlide ψ f μ 0 (c j i q))
            (fun i q => wallSlide ψ f μ 0 (a j i q))
          rw [(hzero j).1, (hzero j).2]
          exact hj)
      filter_upwards [hball h] with w hw _
      exact hw
    · exact Filter.Eventually.of_forall fun w h => (hj h).elim
  -- ... and outside the null sets of the degenerate coefficients
  have hae : ∀ᵐ w ∂(volume : Measure ℝ), ∀ j, ∀ k, ∀ s ∈ coreDom (n := n j) (m := m j) k,
      (core (c j) (a j) k s).1 ∈ e.symm '' {y | f y ≠ 0} →
      e (wallSlide ψ f μ w (core (c j) (a j) k s)).1 0 = 0 →
      deriv (fun t => e (wallSlide ψ f μ w (core (c j) (a j) k t)).1 0) s ≠ 0 :=
    ae_all_iff.2 fun j => hψ.ae_forall_deriv_chart_wallSlide_core_ne_zero hf (hg j) (hμ1 j)
  obtain ⟨w, ⟨hw0, hsmall, htr, hgood⟩, hsard⟩ :=
    Reidemeister.Smooth.exists_and_of_eventually_of_ae volume (0 : ℝ)
      (hev0.and (hev1.and (hev2.and hev3))) hae
  obtain ⟨φ, hφsm, hφ⟩ := hfam w hw0
  have hφ1 : ∀ x, φ 1 x = wallSlide ψ f μ w x := fun x => by
    rw [hφ, Real.smoothTransition.one, one_mul]
  have hφ0 : ∀ x, φ 0 x = x := fun x => by
    rw [hφ, Real.smoothTransition.zero, zero_mul]
    exact hψ.wallSlide_zero f μ x
  have hcomp : ∀ v j, (fun i q => φ v (c j i q)) =
        (fun i q => wallSlide ψ f μ (Real.smoothTransition v * w) (c j i q)) ∧
      (fun i q => φ v (a j i q)) =
        fun i q => wallSlide ψ f μ (Real.smoothTransition v * w) (a j i q) := fun v j =>
    ⟨by funext i q; exact hφ _ _, by funext i q; exact hφ _ _⟩
  -- the moved points lie over the set where `f` does not vanish, and stay there
  have hmove : ∀ v x, φ v x ≠ x → x.1 ∈ e.symm '' {y | f y ≠ 0} := by
    intro v x h
    by_contra hcon
    exact h (by rw [hφ]; exact hψ.wallSlide_of_fst_notMem _ hcon)
  have hstay : ∀ v x, x.1 ∈ e.symm '' {y | f y ≠ 0} → (φ v x).1 ∈ e.symm '' {y | f y ≠ 0} := by
    intro v x hx
    by_contra hcon
    have h1 : φ v (φ v x) = φ v x := by
      by_contra h2
      exact hcon (hmove v _ h2)
    have h3 : φ v x = x := (φ v).injective h1
    rw [h3] at hcon
    exact hcon hx
  refine ⟨φ, ψ '' Fibred.slideCyl f μ, (hψ.isCompact_image_slideCyl hfc hμc).isClosed,
    fun x hx => hψ.fst_mem_of_mem_image_slideCyl hf1 hx, hφsm, hφ0, ?_, ?_, ?_, ?_, ?_⟩
  · intro v x hvx
    have hmem := hmove v x hvx
    refine ⟨?_, hOeq ▸ hmem, hOeq ▸ hstay v x hmem⟩
    by_contra hx
    exact hvx (by rw [hφ]; exact hψ.wallSlide_of_notMem_image _ hx)
  · intro v _ k
    rintro _ ⟨x, hx, rfl⟩
    rw [hφ]
    exact hsmall k _ (abs_smoothTransition_mul_le v w) ⟨x, hx, rfl⟩
  · intro j R hR e' ψ' hψ' k s hs hsrc' hmem h0'
    have hgw := hgerm w hw0 j
    have hcore : ∀ t, core (fun i q => φ 1 (c j i q)) (fun i q => φ 1 (a j i q)) k t =
        wallSlide ψ f μ w (core (c j) (a j) k t) := fun t => by
      rw [core_comp, hφ1]
    have hfun : (fun s' => e' (core (fun i q => φ 1 (c j i q))
        (fun i q => φ 1 (a j i q)) k s').1 0) =
        fun t => e' (wallSlide ψ f μ w (core (c j) (a j) k t)).1 0 := by
      funext t
      rw [hcore]
    rw [hfun]
    rw [hcore] at hsrc' hmem h0'
    by_cases hx : (core (c j) (a j) k s).1 ∈ e.symm '' {y | f y ≠ 0}
    · -- over the disc: the coefficient is not degenerate in the chart `e`
      have hxsrc : (core (c j) (a j) k s).1 ∈ e.source := by
        obtain ⟨y, -, hy⟩ := hx
        rw [← hy]
        exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
      have hysrc : (wallSlide ψ f μ w (core (c j) (a j) k s)).1 ∈ e.source :=
        (hψ.fst_wallSlide_mem_source_iff w).2 hxsrc
      have h0 : e (wallSlide ψ f μ w (core (c j) (a j) k s)).1 0 = 0 :=
        (hψ.mem_wall_iff _ hysrc).1 ((hψ'.mem_wall_iff _ hsrc').2 h0')
      have hd := hsard j k s hs hx h0
      have hcore' : ∀ t, core (fun i q => wallSlide ψ f μ w (c j i q))
          (fun i q => wallSlide ψ f μ w (a j i q)) k t =
          wallSlide ψ f μ w (core (c j) (a j) k t) := fun t => core_comp _ _ _ _ _
      have hCI := hψ.deriv_ne_zero_of_deriv_ne_zero hψ' hgw (k := k) (s := s) hs
        (by rw [hcore']; exact hysrc) (by rw [hcore']; exact hsrc') (by rw [hcore']; exact h0)
        (by
          have : (fun s' => e (core (fun i q => wallSlide ψ f μ w (c j i q))
              (fun i q => wallSlide ψ f μ w (a j i q)) k s').1 0) =
              fun t => e (wallSlide ψ f μ w (core (c j) (a j) k t)).1 0 := by
            funext t
            rw [hcore']
          rw [this]
          exact hd)
      have hfun' : (fun s' => e' (core (fun i q => wallSlide ψ f μ w (c j i q))
          (fun i q => wallSlide ψ f μ w (a j i q)) k s').1 0) =
          fun t => e' (wallSlide ψ f μ w (core (c j) (a j) k t)).1 0 := by
        funext t
        rw [hcore']
      rwa [hfun'] at hCI
    · -- off the disc: the point and the velocity of the core have not changed
      have hfix : wallSlide ψ f μ w (core (c j) (a j) k s) = core (c j) (a j) k s :=
        hψ.wallSlide_of_fst_notMem w hx
      rw [hfix] at hsrc' hmem h0'
      have hR' : (core (c j) (a j) k s).1 ∈ R := by
        rcases hmem with h | h
        · exact h
        · exact (hx (hOeq ▸ h)).elim
      rw [hψ.deriv_chart_wallSlide_core_of_notMem hf hf0 hfc hμ hμc hψ' (hg j) w hs hsrc' hx]
      exact hR e' ψ' hψ' k s hs hsrc' hR' h0'
  · intro j hj v _
    rw [(hcomp v j).1, (hcomp v j).2]
    exact htr j hj _ (abs_smoothTransition_mul_le v w)
  · intro j hj v _
    rw [(hcomp v j).1, (hcomp v j).2]
    exact hgood j hj _ (abs_smoothTransition_mul_le v w)

end Skein.KRel
