/-
Cut-off polar monomials along a smooth family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CutOff
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Coefficient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv

/-!
# Cut-off polar monomials of a family

Along a smooth family of pointed curves, discs of one radius in the coordinates at the points lie
apart for the nearby parameters.  A negative power of a coordinate, cut off in its disc, is then
smooth in parameter and point off the points, and its defect `∂̄ - μ ∂` on the curve of one
parameter is a smooth family of forms of type `(0, 1)` which vanish near the points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_coordinate_discs`: the discs.
* `FarTopology.ConformalBlocks.PointedCurve.exists_polarFamilies`: the functions and the forms.
-/

noncomputable section

open Set Filter Metric BordismB StableMappingClass.Moduli RiemannSurface
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- **Discs in the coordinates of the nearby curves**, of one radius and apart from each other. -/
theorem exists_coordinate_discs (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ (U : Set P) (δ : ℝ), IsOpen U ∧ p₀ ∈ U ∧ 0 < δ ∧
      (∀ i, ∀ p ∈ U, ∀ s ∈ closedBall (0 : ℂ) δ,
        s ∈ ((c p).insertion.coord i).target ∧
        ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) (p, s) ∧
        (∀ᶠ q in 𝓝 (p, (c p).coordInv i s), q.2 ∈ (c q.1).coordDomain i ∧
          ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
            (fun q : P × S.surface.carrier => (c q.1).coord i q.2) q) ∧
        ∀ j, j ≠ i → ∀ s' ∈ closedBall (0 : ℂ) δ,
          (c p).coordInv i s ≠ (c p).coordInv j s') ∧
      ∀ i, ∀ p ∈ U, ∀ y ∉ (c p).coordInv i '' closedBall (0 : ℂ) δ,
        ∀ᶠ q : P × S.surface.carrier in 𝓝 (p, y), q.2 ∉ (c q.1).coordInv i '' closedBall 0 δ := by
  classical
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range (c p₀).point).t2_separation
  have hgood : ∀ᶠ a : P × ℂ in 𝓝 (p₀, 0), ∀ i, a.2 ∈ ((c a.1).insertion.coord i).target ∧
      ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) a ∧
      (∀ᶠ q in 𝓝 (a.1, (c a.1).coordInv i a.2), q.2 ∈ (c q.1).coordDomain i ∧
        ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun q : P × S.surface.carrier => (c q.1).coord i q.2) q) ∧
      (c a.1).coordInv i a.2 ∈ O ((c p₀).point i) := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨W, hW, hWd, hWs⟩ := hc.2 p₀ i
    obtain ⟨W', hW'W, hW', hW'c⟩ := mem_nhds_iff.1 hW
    have h := hc.eventually_coordInv p₀ i
    have hct : ContinuousAt (fun b : P × ℂ => (b.1, (c b.1).coordInv i b.2)) (p₀, 0) :=
      continuousAt_fst.prodMk h.self_of_nhds.2.continuousAt
    have h1 := hct.preimage_mem_nhds (hW'.mem_nhds
      (show (p₀, (c p₀).coordInv i 0) ∈ W' by rwa [coordInv_zero]))
    have h2 := h.self_of_nhds.2.continuousAt.preimage_mem_nhds ((hO _).2.mem_nhds
      (show (c p₀).coordInv i 0 ∈ O ((c p₀).point i) by rw [coordInv_zero]; exact (hO _).1))
    filter_upwards [h, h1, h2] with a ha ha1 ha2
    exact ⟨ha.1, ha.2, eventually_of_mem (hW'.mem_nhds ha1) fun q hq =>
      ⟨hWd q (hW'W hq), (hWs.mono hW'W).contMDiffAt (hW'.mem_nhds hq)⟩, ha2⟩
  obtain ⟨ε, hε, hbox⟩ := nhds_basis_closedBall.mem_iff.1 hgood
  rw [← closedBall_prod_same] at hbox
  have hbox' : ∀ p ∈ closedBall p₀ ε, ∀ s ∈ closedBall (0 : ℂ) ε, ∀ i, _ :=
    fun p hp s hs i => hbox (mk_mem_prod hp hs) i
  refine ⟨ball p₀ ε, ε, isOpen_ball, mem_ball_self hε, hε, fun i p hp s hs => ?_,
    fun i p hp y hy => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hbox' p (ball_subset_closedBall hp) s hs i
    refine ⟨h1, h2, h3, fun j hj s' hs' h => ?_⟩
    have h4' := (hbox' p (ball_subset_closedBall hp) s' hs' j).2.2.2
    exact disjoint_left.1 (hOd (mem_range_self i) (mem_range_self j) fun he =>
      hj ((c p₀).insertion.point_injective he).symm) h4 (h ▸ h4')
  · set Z : Set (P × S.surface.carrier) :=
      (fun a : P × ℂ => (a.1, (c a.1).coordInv i a.2)) '' (closedBall p₀ ε ×ˢ closedBall 0 ε)
    have hZ : IsClosed Z := ((isCompact_closedBall p₀ ε).prod
      (isCompact_closedBall (0 : ℂ) ε)).image_of_continuousOn (fun a ha =>
        (continuousAt_fst.prodMk
          (hbox' a.1 ha.1 a.2 ha.2 i).2.1.continuousAt).continuousWithinAt) |>.isClosed
    have hyZ : (p, y) ∉ Z := by
      rintro ⟨⟨p', s⟩, ⟨-, hs⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact hy ⟨s, hs, rfl⟩
    filter_upwards [hZ.isOpen_compl.mem_nhds hyZ,
      continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hp)] with q hq hqp
    rintro ⟨s, hs, h⟩
    exact hq ⟨(q.1, s), ⟨ball_subset_closedBall hqp, hs⟩, Prod.ext rfl h⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A polar monomial cut off in a coordinate, at a point of the disc and off it. -/
theorem indicator_coord_eq (c : PointedCurve S m) (i : PointIndex S m) (φ : ℂ → ℂ) {δ : ℝ}
    (hφ : ∀ s ∉ closedBall (0 : ℂ) δ, φ s = 0) :
    (∀ s ∈ (c.insertion.coord i).target,
      (c.coordDomain i).indicator (fun y => φ (c.coord i y)) (c.coordInv i s) = φ s) ∧
      ∀ y ∉ c.coordInv i '' closedBall (0 : ℂ) δ,
        (c.coordDomain i).indicator (fun y => φ (c.coord i y)) y = 0 := by
  refine ⟨fun s hs => ?_, fun y hy => ?_⟩
  · rw [indicator_of_mem (show c.coordInv i s ∈ c.coordDomain i from
      (c.insertion.coord i).map_target hs)]
    exact congrArg φ ((c.insertion.coord i).right_inv hs)
  · by_cases h : y ∈ c.coordDomain i
    · rw [indicator_of_mem h]
      exact hφ _ fun hs => hy ⟨c.coord i y, hs, (c.insertion.coord i).left_inv h⟩
    · exact indicator_of_notMem h _

/-- **Cut-off polar monomials along a family**: functions `Q (i, k)`, equal to the power `-(k + 1)`
of the coordinate near the point `i` and to zero near the others, with their defects `σ`. -/
theorem exists_polarFamilies (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ (U : Set P) (r : ℝ) (Q : PointIndex S m × ℕ → P → S.surface.carrier → ℂ)
      (σ : PointIndex S m × ℕ → P → atlas ℂ (c p₀).complexStructure.Curve → ℂ → ℂ),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < r ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2)
        (U ×ˢ ball 0 r)) ∧
      (∀ i, ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) r, s ∈ ((c p).insertion.coord i).target ∧ (s ≠ 0 →
        (c p).coordInv i s ∉ range (c p).point ∧
        ∀ l, (l.1 = i → Q l p ((c p).coordInv i s) = (s ^ (l.2 + 1))⁻¹) ∧
          (l.1 ≠ i → Q l p ((c p).coordInv i s) = 0))) ∧
      ∀ l, (∀ p, σ l p ∈ zeroOneForms (c p₀).complexStructure.Curve) ∧
        Beltrami.IsSmoothFamilyOn (σ l) U ∧
        ∀ (e : atlas ℂ (c p₀).complexStructure.Curve) (p : P) (z : ℂ), p ∈ U → z ∈ e.1.target →
          ((e.1.symm z : S.surface.carrier) ∈ range (c p).point → σ l p e z = 0) ∧
          ((e.1.symm z : S.surface.carrier) ∉ range (c p).point →
            ContDiffAt ℝ ∞ (fun q : P × ℂ => Q l q.1 (e.1.symm q.2)) (p, z) ∧
            σ l p e z = wirtingerBar (fun v => Q l p (e.1.symm v)) z -
              coefficientFamily (fun p => (c p).complexStructure) p₀ p e z *
                wirtinger (fun v => Q l p (e.1.symm v)) z) := by
  classical
  obtain ⟨U, δ, hU, hp₀, hδ, hdisc, hoff⟩ := exists_coordinate_discs hc p₀
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_cutOff (0 : ℂ) hδ
  set C := fun p => (c p).complexStructure
  set μ := coefficientFamily C p₀
  let φ : ℕ → ℂ → ℂ := fun k s => χ s * (s ^ (k + 1))⁻¹
  have hφ : ∀ k, ∀ s ∉ closedBall (0 : ℂ) δ, φ k s = 0 := fun k s hs => by
    simp only [φ, image_eq_zero_of_notMem_tsupport fun h => hs
      (closedBall_subset_closedBall (by linarith) (hχs h)), zero_mul]
  let Q : PointIndex S m × ℕ → P → S.surface.carrier → ℂ := fun l p =>
    ((c p).coordDomain l.1).indicator fun y => φ l.2 ((c p).coord l.1 y)
  let σ : PointIndex S m × ℕ → P → atlas ℂ (C p₀).Curve → ℂ → ℂ := fun l p e =>
    e.1.target.indicator fun z =>
      if p ∉ U ∨ (e.1.symm z : S.surface.carrier) ∈ range (c p).point then 0 else
        wirtingerBar (fun v => Q l p (e.1.symm v)) z -
          μ p e z * wirtinger (fun v => Q l p (e.1.symm v)) z
  have hzero : ∀ i, ∀ p, (c p).coord i ((c p).point i) = 0 := fun i p => ((c p).insertion.2 i).2.2
  -- the values in the discs
  have hval : ∀ l i, ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) (δ / 2),
      Q l p ((c p).coordInv i s) = if l.1 = i then (s ^ (l.2 + 1))⁻¹ else 0 := by
    intro l i p hp s hs
    have hs' : s ∈ closedBall (0 : ℂ) δ :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hs)
    split_ifs with h
    · subst h
      refine ((indicator_coord_eq (c p) l.1 (φ l.2) (hφ l.2)).1 s
        (hdisc l.1 p hp s hs').1).trans ?_
      simp only [φ, hχ1 s hs, one_mul]
    · refine (indicator_coord_eq (c p) l.1 (φ l.2) (hφ l.2)).2 _ ?_
      rintro ⟨s', hs'', he⟩
      exact (hdisc i p hp s hs').2.2.2 l.1 h s' hs'' he.symm
  have hnot : ∀ i, ∀ p ∈ U, ∀ s ∈ closedBall (0 : ℂ) δ, s ≠ 0 →
      (c p).coordInv i s ∉ range (c p).point := by
    rintro i p hp s hs hs0 ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | hji
    · refine hs0 ?_
      rw [← ((c p).insertion.coord j).right_inv (hdisc j p hp s hs).1]
      exact (congrArg ((c p).coord j) hj.symm).trans (hzero j p)
    · exact (hdisc i p hp s hs).2.2.2 j hji 0 (mem_closedBall_self hδ.le)
        (hj.symm.trans (coordInv_zero _ _).symm)
  -- smoothness off the points
  have hpts : IsOpen {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point} := by
    have : {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point} =
        ⋂ i, {q : P × S.surface.carrier | (c q.1).point i ≠ q.2} := by
      ext q
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun ((hc.contMDiff_point i).continuous.comp continuous_fst) continuous_snd
  have hQ : ∀ l p y, p ∈ U → y ∉ range (c p).point → ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : P × S.surface.carrier => Q l q.1 q.2) (p, y) := by
    intro l p y hp hy
    by_cases hD : y ∈ (c p).coordInv l.1 '' closedBall (0 : ℂ) δ
    · obtain ⟨s, hs, rfl⟩ := hD
      obtain ⟨hst, -, hev, -⟩ := hdisc l.1 p hp s hs
      have hs0 : s ≠ 0 := fun h => hy ⟨l.1, by rw [h, coordInv_zero]⟩
      have hcs : (c p).coord l.1 ((c p).coordInv l.1 s) = s :=
        ((c p).insertion.coord l.1).right_inv hst
      have hφd : ContDiffAt ℝ ∞ (φ l.2) ((c p).coord l.1 ((c p).coordInv l.1 s)) := by
        rw [hcs]
        exact hχ.contDiffAt.mul ((contDiffAt_id.pow _).inv (pow_ne_zero _ hs0))
      refine ((contMDiffAt_iff_contDiffAt.2 hφd).comp (p, (c p).coordInv l.1 s)
        hev.self_of_nhds.2).congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq
      exact indicator_of_mem hq.1 _
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hoff l.1 p hp y hD] with q hq
      exact (indicator_coord_eq (c q.1) l.1 (φ l.2) (hφ l.2)).2 _ hq
  have hQe : ∀ l (e : atlas ℂ (C p₀).Curve) p z, p ∈ U → z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
      ContDiffAt ℝ ∞ (fun q : P × ℂ => Q l q.1 (e.1.symm q.2)) (p, z) := fun l e p z hp hz hy => by
    have h := ((C p₀).contMDiffAt_prod_iff (G := Q l) e (e.1.map_target hz)).1 (hQ l p _ hp hy)
    rwa [show e.1 (e.1.symm z) = z from e.1.right_inv hz] at h
  -- the forms vanish near the points
  have hnear : ∀ l (e : atlas ℂ (C p₀).Curve) p z, p ∈ U → z ∈ e.1.target → ∀ i,
      (e.1.symm z : S.surface.carrier) = (c p).point i →
      ∀ᶠ q in 𝓝 (p, z), σ l q.1 e q.2 = 0 := by
    intro l e p z hp hz i hi
    have hev := (hdisc i p hp 0 (mem_closedBall_self hδ.le)).2.2.1
    rw [coordInv_zero, ← hi] at hev
    have hj : ContinuousAt (fun q : P × ℂ => (q.1, (e.1.symm q.2 : S.surface.carrier))) (p, z) :=
      continuousAt_fst.prodMk ((e.1.continuousAt_symm hz).comp continuousAt_snd)
    have hsmall : ∀ᶠ q : P × S.surface.carrier in 𝓝 (p, (e.1.symm z : S.surface.carrier)),
        (c q.1).coord i q.2 ∈ ball (0 : ℂ) (δ / 2) := by
      refine hev.self_of_nhds.2.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      show (c p).coord i (e.1.symm z : S.surface.carrier) ∈ _
      rw [hi, hzero]
      exact mem_ball_self (half_pos hδ)
    filter_upwards [hj.tendsto.eventually (hev.and hsmall),
      (hU.prod e.1.open_target).mem_nhds ⟨hp, hz⟩] with q hqq hq
    obtain ⟨⟨hqd, -⟩, hqs⟩ := hqq
    simp only [σ, indicator_of_mem hq.2]
    split_ifs with hcase
    · rfl
    push Not at hcase
    set y : S.surface.carrier := (e.1.symm q.2 : S.surface.carrier)
    set ξ := (c q.1).insertion.coord i
    have hy0 : ξ y ≠ 0 := fun h0 => hcase.2 ⟨i, by
      rw [← coordInv_zero, ← h0]
      exact coordInv_coord _ hqd⟩
    have hQy : (fun y' => Q l q.1 y') =ᶠ[𝓝 y]
        fun y' => if l.1 = i then (ξ y' ^ (l.2 + 1))⁻¹ else 0 := by
      filter_upwards [ξ.open_source.mem_nhds hqd,
        (ξ.continuousAt hqd).preimage_mem_nhds (isOpen_ball.mem_nhds hqs)] with y' h1 h2
      refine (congrArg (Q l q.1) (coordInv_coord (c q.1) h1).symm).trans ?_
      exact hval l i q.1 hq.1 _ h2
    have hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C q.1).Curve) (Q l q.1) y := by
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hQy
      split_ifs
      · exact (((analyticAt_id.pow _).inv (pow_ne_zero _ hy0)).differentiableAt.mdifferentiableAt
          ).comp (I' := 𝓘(ℂ)) (M := (C q.1).Curve) y (((contMDiffOn_of_mem_maximalAtlas
            ((c q.1).insertion.2 i).1).contMDiffAt
              (ξ.open_source.mem_nhds hqd)).mdifferentiableAt (by simp))
      · exact mdifferentiableAt_const
    rw [(C p₀).wirtingerBar_eq_of_mdifferentiableAt (C q.1) e hq.2 hhol]
    exact sub_self _
  refine ⟨U, δ / 2, Q, σ, hU, hp₀, half_pos hδ, fun i b hb =>
    (hdisc i b.1 hb.1 b.2 (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hb.2))).2.1.contMDiffWithinAt, fun i p hp s hs => ?_, fun l => ?_⟩
  · have hs' : s ∈ closedBall (0 : ℂ) δ :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hs)
    exact ⟨(hdisc i p hp s hs').1, fun hs0 => ⟨hnot i p hp s hs' hs0, fun l =>
      ⟨fun h => (hval l i p hp s hs).trans (if_pos h),
        fun h => (hval l i p hp s hs).trans (if_neg h)⟩⟩⟩
  have hσs : Beltrami.IsSmoothFamilyOn (σ l) U := fun e => by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hy : (e.1.symm z : S.surface.carrier) ∈ range (c p).point
    · obtain ⟨i, hi⟩ := hy
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hnear l e p z hp hz i hi.symm)
    set W : Set (P × ℂ) := (U ×ˢ e.1.target) ∩
      (fun q => (q.1, (e.1.symm q.2 : S.surface.carrier))) ⁻¹' {q | q.2 ∉ range (c q.1).point}
    have hW : IsOpen W := (continuous_fst.continuousOn.prodMk
      (e.1.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq.2)
      ).isOpen_inter_preimage (hU.prod e.1.open_target) hpts
    have hQW : ContDiffOn ℝ ∞ (fun q : P × ℂ => Q l q.1 (e.1.symm q.2)) W := fun q hq =>
      (hQe l e q.1 q.2 hq.1.1 hq.1.2 hq.2).contDiffWithinAt
    obtain ⟨h1, h2⟩ := Beltrami.contDiffOn_wirtinger_param
      (T := fun p v => Q l p (e.1.symm v)) hW hQW
    have hμs := (isSmoothFamilyOn_coefficientFamily (C := C) hc.1 p₀ e).mono
      (show W ⊆ univ ×ˢ e.1.target from fun q hq => ⟨trivial, hq.1.2⟩)
    refine ((h2.sub (hμs.mul h1)).contDiffAt (hW.mem_nhds ⟨⟨hp, hz⟩, hy⟩)).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds (⟨⟨hp, hz⟩, hy⟩ : (p, z) ∈ W)] with q hq
    simp only [σ, indicator_of_mem hq.1.2]
    rw [if_neg (not_or.2 ⟨not_not.2 hq.1.1, hq.2⟩)]
  refine ⟨fun p => ?_, hσs, fun e p z hp hz => ⟨fun hy => ?_, fun hy => ⟨hQe l e p z hp hz hy, ?_⟩⟩⟩
  · by_cases hp : p ∈ U
    · intro e e'
      refine ⟨(hσs e).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hp, hz⟩,
        fun z hz => indicator_of_notMem hz _, fun z hz => ?_⟩
      set v := e'.1.symm.trans e.1
      have hz₁ : z ∈ e'.1.target := hz.1
      have hz₂ : v z ∈ e.1.target := e.1.map_source hz.2
      have hpt : (e.1.symm (v z) : S.surface.carrier) = e'.1.symm z := e.1.left_inv hz.2
      simp only [σ, indicator_of_mem hz₁, indicator_of_mem hz₂, hpt]
      by_cases hy : (e'.1.symm z : S.surface.carrier) ∈ range (c p).point
      · rw [if_pos (Or.inr hy), if_pos (Or.inr hy), zero_mul]
      rw [if_neg (by simp [hp, hy]), if_neg (by simp [hp, hy])]
      have hd : DifferentiableAt ℝ (fun w => Q l p (e.1.symm w)) (v z) :=
        ((hQe l e p (v z) hp hz₂ (by rwa [hpt])).comp (v z)
          (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
      have hev : (fun w => Q l p (e'.1.symm w)) =ᶠ[𝓝 z] (fun w => Q l p (e.1.symm w)) ∘ v := by
        filter_upwards [v.open_source.mem_nhds hz] with w hw
        exact congrArg (Q l p) (e.1.left_inv hw.2).symm
      obtain ⟨h1, h2⟩ := wirtinger_comp_holomorphic hd (differentiableAt_transition e e' hz)
      rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, h1, h2]
      have hμ : μ p e' z * deriv v z = μ p e (v z) * conj (deriv v z) :=
        (Beltrami.isCoefficient_coefficientOf ((C p₀).isPositiveChange_change (C p)) e e').2 z hz
      linear_combination (-(wirtinger (fun w => Q l p (e.1.symm w)) (v z))) * hμ
    · have : σ l p = 0 := funext fun e => funext fun z => by simp [σ, hp, indicator]
      rw [this]
      exact zero_mem _
  · simp only [σ, indicator_of_mem hz]
    exact if_pos (Or.inr hy)
  · simp only [σ, indicator_of_mem hz]
    exact if_neg (by simp [hp, hy])

end FarTopology.ConformalBlocks.PointedCurve

end
