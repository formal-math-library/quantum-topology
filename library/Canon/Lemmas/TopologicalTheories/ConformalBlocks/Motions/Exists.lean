/-
Motions of smooth paths of pointed curves exist.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Defect
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.PolarField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.PolarPrimitive
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Motions exist

Fields freezing local families of coordinates, added by a partition of unity, carry the curves of
a smooth path to first order up to a form of type `(0, 1)` with values in the vector fields which
vanishes near any given finitely many points.  Divided by a vector field with poles only at the
points it is `∂̄` of a function meromorphic at them, and the corrected field is a motion.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_regularFamily`: the families.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isMotion`: motions exist.
-/

open BordismB Set Filter CFT StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- The derivative of a holomorphic function in a chart does not vanish where its differential is
bijective. -/
theorem deriv_ne_zero_of_bijective {C : ComplexStructure S.surface}
    {f : S.surface.carrier → ℂ} {e : OpenPartialHomeomorph S.surface.carrier ℂ}
    (he : e ∈ C.chartedSpace.atlas) {y : S.surface.carrier} (hy : y ∈ e.source)
    (hf : DifferentiableAt ℂ (f ∘ e.symm) (e y))
    (hb : Function.Bijective (coordinateDifferential f y)) : deriv (f ∘ e.symm) (e y) ≠ 0 := by
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  intro h0
  obtain ⟨v, hv⟩ := hb.2 1
  rw [mfderiv_eq_wirtinger C.hasRegularCharts (IsManifold.subset_maximalAtlas he) hy
    (hf.restrictScalars ℝ), (wirtinger_of_differentiableAt hf).1,
    (wirtinger_of_differentiableAt hf).2, h0, zero_mul, zero_mul, add_zero] at hv
  exact zero_ne_one hv

/-- **Regular families of coordinates along a smooth path** at every point, the coordinate of the
path at one of its points. -/
theorem IsSmoothPath.exists_regularFamily (hc : IsSmoothPath c) (t : ℝ) (y : S.surface.carrier) :
    ∃ (z : ℝ → S.surface.carrier → ℂ) (O : Set (ℝ × S.surface.carrier))
      (W : Set S.surface.carrier),
      IsOpen O ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => z q.1 q.2) O ∧
      (∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ O}) ∧
      IsOpen W ∧ y ∈ W ∧
      (∀ y' ∈ W, (t, y') ∈ O ∧ ∀ e ∈ (c t).complexStructure.chartedSpace.atlas, y' ∈ e.source →
        deriv (fun u => z t (e.symm u)) (e y') ≠ 0) ∧
      (∀ i, y = (c t).point i → z = fun τ => (c τ).coord i) ∧
      (y ∉ range (c t).point → IsCoordinateFamilyAt c z t y) := by
  let := (c t).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c t).complexStructure.isRiemannSurface
  -- families with a bijective differential at `y`
  obtain ⟨z, U, hU, hz, hhol, hbij, hpt, hfam⟩ : ∃ (z : ℝ → S.surface.carrier → ℂ)
      (U : Set (ℝ × S.surface.carrier)), U ∈ 𝓝 (t, y) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => z q.1 q.2) U ∧
      (∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ U}) ∧
      Function.Bijective (coordinateDifferential (z t) y) ∧
      (∀ i, y = (c t).point i → z = fun τ => (c τ).coord i) ∧
      (y ∉ range (c t).point → IsCoordinateFamilyAt c z t y) := by
    by_cases hy : y ∈ range (c t).point
    · obtain ⟨i, rfl⟩ := hy
      obtain ⟨U, hU, hdom, hsm⟩ := hc.2 t i
      refine ⟨fun τ => (c τ).coord i, U, hU, hsm, fun τ y' hy' => ?_,
        bijective_coordinateDifferential_of_preservesAt
          ((c t).preservesAt_coord (hdom _ (mem_of_mem_nhds hU))),
        fun j hj => by rw [(c t).insertion.point_injective hj], fun h => absurd ⟨i, rfl⟩ h⟩
      exact ((contMDiffOn_of_mem_maximalAtlas ((c τ).insertion.2 i).1).mdifferentiableOn
        (by simp) y' (hdom _ hy')).mdifferentiableAt
          (((c τ).insertion.coord i).open_source.mem_nhds (hdom _ hy'))
    · obtain ⟨z, hz⟩ := hc.1 t y
      obtain ⟨U, hU, hsm, hhol, hb⟩ := id hz
      exact ⟨z, U, hU, hsm, hhol, hb, fun i hi => absurd ⟨i, hi.symm⟩ hy, fun _ => hz⟩
  obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.1 hU
  set e := chartAt ℂ y
  have hys : y ∈ e.source := mem_chart_source ℂ y
  have hZ : ∀ (e : OpenPartialHomeomorph S.surface.carrier ℂ), e ∈ atlas ℂ S.surface.carrier →
      ∀ y' ∈ e.source, (t, y') ∈ O → DifferentiableAt ℂ (z t ∘ e.symm) (e y') := fun e he y' h h' =>
    differentiableAt_coordinates (z := z) he (e.map_source h) fun u hu => hhol t u (by
      rw [mem_singleton_iff, e.left_inv h] at hu
      exact hOU (hu ▸ h'))
  set Y : Set S.surface.carrier := e.source ∩ {y' | (t, y') ∈ O}
  have hYo : IsOpen Y := e.open_source.inter (hO.preimage (continuous_const.prodMk continuous_id))
  have hY : IsOpen (e '' Y) := e.isOpen_image_of_subset_source hYo inter_subset_left
  have hd : ContinuousOn (fun y' => deriv (z t ∘ e.symm) (e y')) Y := by
    refine ((DifferentiableOn.deriv ?_ hY).continuousOn).comp
      (e.continuousOn.mono inter_subset_left) (mapsTo_image e Y)
    rintro _ ⟨y', hy', rfl⟩
    exact (hZ e (chart_mem_atlas ℂ y) y' hy'.1 hy'.2).differentiableWithinAt
  refine ⟨z, O, Y ∩ (fun y' => deriv (z t ∘ e.symm) (e y')) ⁻¹' {0}ᶜ, hO, hz.mono hOU,
    fun τ y' h => hhol τ y' (hOU h), hd.isOpen_inter_preimage hYo isOpen_compl_singleton,
    ⟨⟨hys, hyO⟩, deriv_ne_zero_of_bijective (chart_mem_atlas ℂ y) hys
      (hZ e (chart_mem_atlas ℂ y) y hys hyO) hbij⟩, fun y' hy' => ⟨hy'.1.2, fun e' he' hy'' h0 => ?_⟩,
    hpt, hfam⟩
  have hm := hhol t y' (hOU hy'.1.2)
  exact hy'.2 ((deriv_eq_zero_iff_chartDeriv (IsManifold.chart_mem_maximalAtlas y) hy'.1.1 hm).2
    ((deriv_eq_zero_iff_chartDeriv (IsManifold.subset_maximalAtlas he') hy'' hm).1 h0))

/-- **Motions exist.** -/
theorem exists_isMotion (hc : IsSmoothPath c) (t : ℝ) : ∃ V ℓ, IsMotion c t V ℓ := by
  classical
  let := (c t).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c t).complexStructure.isRiemannSurface
  have hC := (c t).complexStructure.hasRegularCharts
  let P : InsertionData S.surface.carrier (PointIndex S m) := (c t).insertion
  have hx : ∀ y : S.surface.carrier, ∃ i, P.point i ∈ connectedComponent y :=
    (c t).exists_point_mem
  obtain ⟨θ, hθa, hθt, hθm, hθz⟩ := exists_polarField P hx
  choose z O W hO hz hhol hWo hyW hWreg hzpt hzfam using fun y => hc.exists_regularFamily t y
  set B := range P.point ∪
    {y | y ∉ range P.point ∧ θ (chartMem y) (chartAt ℂ y y) = 0}
  have hB : B.Finite := (finite_range _).union hθz
  -- the velocities which freeze the families
  let F : S.surface.carrier → atlas ℂ S.surface.carrier → ℂ → ℂ := fun k e =>
    freezingField (z k) t e.1
  have hreg : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → (t, e.1.symm w) ∈ O k ∧ deriv (fun u => z k t (e.1.symm u)) w ≠ 0 :=
    fun e k w hw hk => by
      refine ⟨(hWreg k _ hk).1, ?_⟩
      have := (hWreg k _ hk).2 e.1 e.2 (e.1.map_target hw)
      rwa [e.1.right_inv hw] at this
  have hFs : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → ContDiffAt ℝ ∞ (F k e) w := fun e k w hw hk =>
    contDiffAt_freezingField e.2 (hO k) (hz k) (hhol k) hw (hreg e k w hw hk).1 (hreg e k w hw hk).2
  have hFeq : ∀ (e : atlas ℂ S.surface.carrier) (k l : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → e.1.symm w ∈ W l → wirtingerBar (F k e) w = wirtingerBar (F l e) w :=
    fun e k l w hw hk hl => wirtingerBar_freezingField_eq e.2 (hO k) (hO l) (hz k) (hz l)
      (hhol k) (hhol l) hw (hreg e k w hw hk).1 (hreg e l w hw hl).1 (hreg e k w hw hk).2
      (hreg e l w hw hl).2
  have hZd : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → DifferentiableAt ℂ (fun u => z k t (e.1.symm u)) w :=
    fun e k w hw hk => differentiableAt_coordinates e.2 hw fun u hu => hhol k t u (by
      rw [mem_singleton_iff] at hu
      exact hu ▸ (hreg e k w hw hk).1)
  have hFt : ∀ (e e' : atlas ℂ S.surface.carrier) (k : S.surface.carrier),
      ∀ x ∈ (e'.1.symm.trans e.1).source, e'.1.symm x ∈ W k →
        F k e ((e'.1.symm.trans e.1) x) = deriv (e'.1.symm.trans e.1) x * F k e' x := by
    intro e e' k x hx hk
    set v := e'.1.symm.trans e.1
    have hsymm : e.1.symm (v x) = e'.1.symm x := symm_transition e e' hx
    have hvt : v x ∈ e.1.target := e.1.map_source hx.2
    have hev : (fun u => z k t (e'.1.symm u)) =ᶠ[𝓝 x] (fun u => z k t (e.1.symm u)) ∘ v := by
      filter_upwards [v.open_source.mem_nhds hx] with u hu
      exact congrArg (z k t) (symm_transition e e' hu).symm
    have hd : deriv (fun u => z k t (e'.1.symm u)) x =
        deriv (fun u => z k t (e.1.symm u)) (v x) * deriv v x := by
      rw [hev.deriv_eq, deriv_comp x (hZd e k _ hvt (by rwa [hsymm]))
        (differentiableAt_transition e e' hx)]
    have h1 : deriv v x ≠ 0 := deriv_transition_ne_zero e e' hx
    have h2 := (hreg e k _ hvt (by rwa [hsymm])).2
    simp only [F, freezingField, hsymm, hd]
    field_simp
  -- a partition of unity which near each point of `B` is one family alone
  set Ω : S.surface.carrier → Set S.surface.carrier := fun k => W k \ (B \ {k})
  have hΩo : ∀ k, IsOpen (Ω k) := fun k => (hWo k).sdiff (hB.sdiff).isClosed
  obtain ⟨T, hT⟩ := (isCompact_univ : IsCompact (univ : Set S.surface.carrier)).elim_finite_subcover
    Ω hΩo fun y _ => mem_iUnion.2 ⟨y, hyW y, fun h => h.2 rfl⟩
  set I : Finset S.surface.carrier := T ∪ hB.toFinset
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 2) (s := univ)
    isClosed_univ (fun k : I => Ω k) (fun k => hΩo k) fun y _ => by
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hT (mem_univ y))
      exact mem_iUnion.2 ⟨⟨k, Finset.mem_union_left _ hk⟩, hyk⟩
  have hρ0 : ∀ (k : I) y, ρ k y ≠ 0 → y ∈ W k := fun k y h => (hρ k (subset_tsupport _ h)).1
  have hone : ∀ y, ∑ k : I, ρ k y = 1 := fun y => by
    rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ y)]
  have hnear : ∀ b ∈ B, ∃ N, IsOpen N ∧ b ∈ N ∧ N ⊆ W b ∧
      ∀ y ∈ N, ∀ k : I, (k : S.surface.carrier) ≠ b → ρ k y = 0 := fun b hb => by
    refine ⟨W b ∩ ⋂ k : {k : I // (k : S.surface.carrier) ≠ b}, (tsupport (ρ k.1))ᶜ,
      (hWo b).inter (isOpen_iInter_of_finite fun k => (isClosed_tsupport _).isOpen_compl),
      ⟨hyW b, mem_iInter.2 fun k h => (hρ k.1 h).2 ⟨hb, fun h' => k.2 h'.symm⟩⟩,
      inter_subset_left, fun y hy k hk => image_eq_zero_of_notMem_tsupport
        (mem_iInter.1 hy.2 ⟨k, hk⟩)⟩
  choose N hNo hbN hNW hNρ using hnear
  let v₀ : atlas ℂ S.surface.carrier → ℂ → ℂ := fun e w =>
    ∑ k : I, (ρ k (e.1.symm w) : ℂ) * F k e w
  have hv₀s : ∀ (e : atlas ℂ S.surface.carrier), ∀ w ∈ e.1.target, ContDiffAt ℝ ∞ (v₀ e) w := by
    intro e w hw
    have hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.1.symm e.1.target :=
      contMDiffOn_symm_of_bijective ((c t).complexStructure.contMDiffOn_chart e.1 e.2) fun y hy =>
        bijective_coordinateDifferential_of_preservesAt
          ((c t).complexStructure.preservesAt_chart e.1 e.2 y hy)
    refine ContDiffAt.sum fun k _ => ?_
    by_cases hk : e.1.symm w ∈ tsupport (ρ k)
    · have h1 : ContDiffAt ℝ ∞ (fun u => ρ k (e.1.symm u)) w :=
        contMDiffAt_iff_contDiffAt.1 ((ρ k).contMDiff.contMDiffAt.comp w
          (hs.contMDiffAt (e.1.open_target.mem_nhds hw)))
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w h1).mul (hFs e k w hw (hρ k hk).1)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(e.1.continuousAt_symm hw).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hk)] with u hu
      rw [image_eq_zero_of_notMem_tsupport hu, Complex.ofReal_zero, zero_mul]
  have hv₀t : ∀ (e e' : atlas ℂ S.surface.carrier), ∀ x ∈ (e'.1.symm.trans e.1).source,
      v₀ e ((e'.1.symm.trans e.1) x) = deriv (e'.1.symm.trans e.1) x * v₀ e' x := by
    intro e e' x hx
    simp only [v₀, Finset.mul_sum, symm_transition e e' hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : ρ k (e'.1.symm x) = 0
    · simp [hk]
    · rw [hFt e e' k x hx (hρ0 k _ hk)]
      ring
  have hv₀B : ∀ (b) (hb : b ∈ B) (e : atlas ℂ S.surface.carrier) (w : ℂ),
      e.1.symm w ∈ N b hb → v₀ e w = F b e w := by
    intro b hb e w hw
    have hbI : b ∈ I := Finset.mem_union_right _ (hB.mem_toFinset.2 hb)
    have h1 : ∀ k : I, k ≠ ⟨b, hbI⟩ → ρ k (e.1.symm w) = 0 := fun k hk =>
      hNρ b hb _ hw k fun h => hk (Subtype.ext h)
    have h := hone (e.1.symm w)
    rw [Finset.sum_eq_single ⟨b, hbI⟩ (fun k _ hk => h1 k hk) (by simp)] at h
    simp only [v₀]
    rw [Finset.sum_eq_single ⟨b, hbI⟩ (fun k _ hk => by simp [h1 k hk]) (by simp), h,
      Complex.ofReal_one, one_mul]
  -- its defect
  let D : S.surface.carrier → atlas ℂ S.surface.carrier → ℂ → ℂ := fun k e u => v₀ e u - F k e u
  have hDs : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → ContDiffAt ℝ ∞ (D k e) w := fun e k w hw hk =>
    (hv₀s e w hw).sub (hFs e k w hw hk)
  have hDeq : ∀ (e : atlas ℂ S.surface.carrier) (k l : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → e.1.symm w ∈ W l → wirtingerBar (D k e) w = wirtingerBar (D l e) w := by
    intro e k l w hw hk hl
    have hsub : ∀ j, e.1.symm w ∈ W j →
        wirtingerBar (D j e) w = wirtingerBar (v₀ e) w + -1 * wirtingerBar (F j e) w := fun j hj => by
      have h1 := (hFs e j w hw hj).differentiableAt (by simp)
      rw [← (wirtinger_const_mul (-1) h1).2, ← (wirtinger_add ((hv₀s e w hw).differentiableAt
        (by simp)) (h1.const_mul (-1))).2]
      congr 1
      funext u
      simp only [D]
      ring
    rw [hsub k hk, hsub l hl, hFeq e k l w hw hk hl]
  have hDB : ∀ (b) (hb : b ∈ B) (e : atlas ℂ S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ N b hb → wirtingerBar (D b e) w = 0 := by
    intro b hb e w hw hwN
    have : D b e =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(e.1.continuousAt_symm hw).preimage_mem_nhds
        ((hNo b hb).mem_nhds hwN)] with u hu
      simp [D, hv₀B b hb e u hu]
    rw [(wirtinger_congr this).2, (wirtinger_of_differentiableAt (differentiableAt_const _)).2]
  let σ : atlas ℂ S.surface.carrier → ℂ → ℂ := fun e w =>
    if w ∈ e.1.target ∧ e.1.symm w ∉ B then wirtingerBar (D (e.1.symm w) e) w / θ e w else 0
  have hθ0 : ∀ (e : atlas ℂ S.surface.carrier), ∀ w ∈ e.1.target, e.1.symm w ∉ B →
      θ e w ≠ 0 := by
    intro e w hw hwB h0
    set y := e.1.symm w
    refine hwB (Or.inr ⟨fun h => hwB (Or.inl h), ?_⟩)
    have hy : w ∈ (e.1.symm.trans (chartMem y).1).source := ⟨hw, mem_chart_source ℂ y⟩
    have h := hθt (chartMem y) e w hy fun h => hwB (Or.inl h)
    rw [h0, mul_zero] at h
    exact h
  have hσK : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → e.1.symm w ∉ B → σ e w = wirtingerBar (D k e) w / θ e w :=
    fun e k w hw hk hwB => by
      simp only [σ, if_pos (And.intro hw hwB)]
      rw [hDeq e k _ w hw hk (hyW _)]
  have hσB : ∀ (b) (hb : b ∈ B) (e : atlas ℂ S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ N b hb → σ e w = 0 := fun b hb e w hw hwN => by
    by_cases h : e.1.symm w ∈ B
    · exact if_neg fun h' => h'.2 h
    · rw [hσK e b w hw (hNW b hb hwN) h, hDB b hb e w hw hwN, zero_div]
  have hσ : σ ∈ zeroOneForms S.surface.carrier := by
    intro e e'
    refine ⟨fun w hw => ContDiffAt.contDiffWithinAt ?_, fun w hw => if_neg fun h => hw h.1,
      fun x hx => ?_⟩
    · by_cases hwB : e.1.symm w ∈ B
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(e.1.continuousAt_symm hw).preimage_mem_nhds
          ((hNo _ hwB).mem_nhds (hbN _ hwB)), e.1.open_target.mem_nhds hw] with u hu hut
        exact hσB _ hwB e u hut hu
      · set y := e.1.symm w
        set U := e.1.target ∩ e.1.symm ⁻¹' (W y \ B)
        have hU : IsOpen U := e.1.continuousOn_symm.isOpen_inter_preimage e.1.open_target
          ((hWo y).sdiff hB.isClosed)
        have hwU : w ∈ U := ⟨hw, hyW y, hwB⟩
        have hd : ContDiffOn ℝ ∞ (D y e) U := fun u hu =>
          (hDs e y u hu.1 hu.2.1).contDiffWithinAt
        refine ((((contDiffOn_wirtinger hU hd).2).contDiffAt (hU.mem_nhds hwU)).mul
          ((((hθa e w hw fun h => hwB (Or.inl h)).inv (hθ0 e w hw hwB)).contDiffAt
            (n := ∞)).restrict_scalars ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hwU] with u hu
        rw [hσK e y u hu.1 hu.2.1 hu.2.2]
        exact div_eq_mul_inv _ _
    · set v := e'.1.symm.trans e.1
      have hsymm : e.1.symm (v x) = e'.1.symm x := symm_transition e e' hx
      have hvt : v x ∈ e.1.target := e.1.map_source hx.2
      by_cases hxB : e'.1.symm x ∈ B
      · simp only [σ, hsymm, hxB, not_true_eq_false, and_false, if_false, zero_mul]
      · set y := e'.1.symm x
        rw [hσK e' y x hx.1 (hyW y) hxB, hσK e y (v x) hvt (by rw [hsymm]; exact hyW y)
          (by rwa [hsymm]),
          show θ e (v x) = deriv v x * θ e' x from hθt e e' x hx fun h => hxB (Or.inl h)]
        have hd₁ : DifferentiableAt ℝ (D y e) (v x) :=
          (hDs e y _ hvt (by rw [hsymm]; exact hyW y)).differentiableAt (by simp)
        have hd₂ : DifferentiableAt ℝ (D y e') x :=
          (hDs e' y _ hx.1 (hyW y)).differentiableAt (by simp)
        have hd₃ : DifferentiableAt ℂ (deriv v) x :=
          ((differentiableOn_transition e e').deriv v.open_source).differentiableAt
            (v.open_source.mem_nhds hx)
        have hev : D y e ∘ v =ᶠ[𝓝 x] fun u => deriv v u * D y e' u := by
          filter_upwards [v.open_source.mem_nhds hx, (e'.1.continuousAt_symm hx.1).preimage_mem_nhds
            ((hWo y).mem_nhds (hyW y))] with u hu hu'
          simp only [Function.comp_apply, D, hv₀t e e' u hu, hFt e e' y u hu hu', v]
          ring
        have hd₄ : DifferentiableAt ℂ v x := differentiableAt_transition e e' hx
        have h := (wirtinger_comp_holomorphic hd₁ hd₄).2
        rw [(wirtinger_congr hev).2, (wirtinger_mul (hd₃.restrictScalars ℝ) hd₂).2,
          (wirtinger_of_differentiableAt hd₃).2, zero_mul, zero_add] at h
        have h1 : deriv v x ≠ 0 := deriv_transition_ne_zero e e' hx
        have h2 := hθ0 e' x hx.1 hxB
        field_simp
        linear_combination h
  obtain ⟨h, hh, hhm⟩ := exists_dbar_eq_off_points P.point_injective hx hσ
    fun i => by
      have hi : P.point i ∈ B := Or.inl ⟨i, rfl⟩
      have hct : chartAt ℂ (P.point i) (P.point i) ∈ (chartMem (P.point i)).1.target :=
        mem_chart_target ℂ (P.point i)
      filter_upwards [((chartMem (P.point i)).1.continuousAt_symm hct).preimage_mem_nhds
        ((hNo _ hi).mem_nhds (show _ ∈ N _ hi by
          rw [show (chartMem (P.point i)).1.symm (chartAt ℂ (P.point i) (P.point i)) = P.point i from
            (chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]
          exact hbN _ hi)),
        (chartMem (P.point i)).1.open_target.mem_nhds hct] with u hu hut
      exact hσB _ hi _ u hut hu
  -- the field
  let v : atlas ℂ S.surface.carrier → ℂ → ℂ := fun e w => v₀ e w - θ e w * h (e.1.symm w)
  choose V hV using fun y : S.surface.carrier =>
    (hC _ (chart_mem_atlas ℂ y) y (mem_chart_source ℂ y)).2 (v (chartMem y) (chartAt ℂ y y))
  have hVv : ∀ (e : atlas ℂ S.surface.carrier) (y : S.surface.carrier), y ∈ e.1.source →
      y ∉ range P.point → coordinateDifferential e.1 y (V y) = v e (e.1 y) := by
    intro e y hy hyP
    set e' := chartMem y
    have hy' : y ∈ e'.1.source := mem_chart_source ℂ y
    set x := e'.1 y
    have hex : e'.1.symm x = y := e'.1.left_inv hy'
    have hx : x ∈ (e'.1.symm.trans e.1).source :=
      ⟨e'.1.map_source hy', show e'.1.symm x ∈ e.1.source by rw [hex]; exact hy⟩
    have hvx : (e'.1.symm.trans e.1) x = e.1 y := congrArg e.1 hex
    rw [coordinateDifferential_change hC (IsManifold.subset_maximalAtlas e'.2)
      (IsManifold.subset_maximalAtlas e.2) hy' hy, show coordinateDifferential e'.1 y (V y) =
        v e' x from hV y, ← hvx]
    simp only [v, hv₀t e e' x hx, hθt e e' x hx (by rwa [hex]), symm_transition e e' hx]
    ring
  -- the speeds
  have hspeed : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → e.1.symm w ∉ range P.point →
      flowSpeed (z k) t V (e.1.symm w) =
        deriv (fun u => z k t (e.1.symm u)) w * (D k e w - θ e w * h (e.1.symm w)) := by
    intro e k w hw hk hwP
    have hZ := hZd e k w hw hk
    have hy : e.1.symm w ∈ e.1.source := e.1.map_target hw
    have h1 : coordinateDifferential (z k t) (e.1.symm w) (V (e.1.symm w)) =
        deriv (fun u => z k t (e.1.symm u)) w * v e w := by
      rw [mfderiv_eq_wirtinger hC (IsManifold.subset_maximalAtlas e.2) hy
        (by rw [e.1.right_inv hw]; exact hZ.restrictScalars ℝ), hVv e _ hy hwP, e.1.right_inv hw,
        show z k t ∘ e.1.symm = fun u => z k t (e.1.symm u) from rfl,
        (wirtinger_of_differentiableAt hZ).1, (wirtinger_of_differentiableAt hZ).2, zero_mul,
        add_zero]
    show deriv (fun τ => z k τ (e.1.symm w)) t +
      coordinateDifferential (z k t) (e.1.symm w) (V (e.1.symm w)) = _
    rw [h1]
    have h2 := (hreg e k w hw hk).2
    simp only [v, D, F, freezingField]
    field_simp
    ring
  have hhol' : ∀ (e : atlas ℂ S.surface.carrier) (k : S.surface.carrier), ∀ w ∈ e.1.target,
      e.1.symm w ∈ W k → e.1.symm w ∉ range P.point →
      DifferentiableAt ℂ (fun u => D k e u - θ e u * h (e.1.symm u)) w := by
    intro e k w hw hk hwP
    obtain ⟨hd, hdb⟩ := hh e w hw hwP
    replace hd : DifferentiableAt ℝ (fun u => h (e.1.symm u)) w := hd
    have hθd := (hθa e w hw hwP).differentiableAt
    have hD := (hDs e k w hw hk).differentiableAt (by simp)
    have hm : DifferentiableAt ℝ (fun u => θ e u * h (e.1.symm u)) w :=
      (hθd.restrictScalars ℝ).mul hd
    refine differentiableAt_of_wirtingerBar_eq_zero (hD.sub hm) ?_
    rw [show (fun u => D k e u - θ e u * h (e.1.symm u)) =
      fun u => D k e u + -1 * (θ e u * h (e.1.symm u)) from funext fun u => by ring,
      (wirtinger_add hD (hm.const_mul (-1))).2, (wirtinger_const_mul (-1) hm).2,
      (wirtinger_mul (hθd.restrictScalars ℝ) hd).2, (wirtinger_of_differentiableAt hθd).2,
      show wirtingerBar (fun u => h (e.1.symm u)) w = σ e w from hdb, zero_mul, zero_add]
    by_cases hwB : e.1.symm w ∈ B
    · rw [hσB _ hwB e w hw (hbN _ hwB), mul_zero, mul_zero, add_zero,
        hDeq e k _ w hw hk (hyW _), hDB _ hwB e w hw (hbN _ hwB)]
    · rw [hσK e k w hw hk hwB]
      have := hθ0 e w hw hwB
      field_simp
      ring
  have hmero : ∀ i, ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero
      fun s => flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s) := by
    intro i
    have hi : P.point i ∈ B := Or.inl ⟨i, rfl⟩
    set e := chartMem (P.point i)
    set a := chartAt ℂ (P.point i) (P.point i)
    have hat : a ∈ e.1.target := mem_chart_target ℂ (P.point i)
    have hea : e.1.symm a = P.point i :=
      (chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)
    have hN : ∀ᶠ w in 𝓝 a, w ∈ e.1.target ∧ e.1.symm w ∈ N _ hi :=
      (e.1.open_target.eventually_mem hat).and ((e.1.continuousAt_symm hat).preimage_mem_nhds
        ((hNo _ hi).mem_nhds (by rw [hea]; exact hbN _ hi)))
    have hZa : AnalyticAt ℂ (fun u => z (P.point i) t (e.1.symm u)) a := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [hN] with w hw using hZd e _ w hw.1 (hNW _ hi hw.2)
    have hoff : ∀ᶠ w in 𝓝[≠] a, e.1.symm w ∉ range P.point := by
      have hfin : ((range P.point) \ {P.point i}).Finite := (finite_range _).sdiff
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((e.1.continuousAt_symm hat).preimage_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds
          (by simp [hea]))), mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hat)]
        with w hne hw hwt hwP
      exact hw ⟨hwP, fun h' => hne (e.1.symm.injOn hwt hat (h'.trans hea.symm))⟩
    have hm : MeromorphicAt (fun w => flowSpeed (z (P.point i)) t V (e.1.symm w)) a := by
      refine ((hZa.deriv.meromorphicAt.mul ((hθm i).mul (hhm i)).neg)).congr ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN, hoff] with w hw hwP
      rw [hspeed e _ w hw.1 (hNW _ hi hw.2) hwP]
      simp only [D, hv₀B _ hi e w hw.2, sub_self, zero_sub, Pi.mul_apply, Pi.neg_apply,
        Function.comp_apply]
      ring
    have hψ := P.analyticAt_chart_coord_symm i
    obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
    have hsymm0 : (P.coord i).symm 0 = P.point i :=
      hzero ▸ (P.coord i).left_inv hsrc
    have h0 : (chartAt ℂ (P.point i) ∘ (P.coord i).symm) 0 = a := by
      simp only [Function.comp_apply, a, hsymm0]
    refine LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt ?_
    refine ((show MeromorphicAt (fun w => flowSpeed (z (P.point i)) t V (e.1.symm w))
      ((chartAt ℂ (P.point i) ∘ (P.coord i).symm) 0) by rw [h0]; exact hm).comp_analyticAt
        hψ).congr (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
    have h0t : (0 : ℂ) ∈ (P.coord i).target := hzero ▸ (P.coord i).map_source hsrc
    filter_upwards [((P.coord i).continuousAt_symm h0t).preimage_mem_nhds
      ((chartAt ℂ (P.point i)).open_source.mem_nhds (by
        rw [hsymm0]; exact mem_chart_source ℂ _))] with s hs
    simp only [Function.comp_apply]
    rw [hzpt (P.point i) i rfl, show e.1.symm (chartAt ℂ (P.point i) ((P.coord i).symm s)) =
      (P.coord i).symm s from (chartAt ℂ (P.point i)).left_inv hs]
    rfl
  choose ℓ hℓ using hmero
  refine ⟨V, ℓ, fun x hx => ⟨z x, hzfam x hx, W x ∩ (range P.point)ᶜ,
    inter_mem ((hWo x).mem_nhds (hyW x)) ((finite_range _).isClosed.isOpen_compl.mem_nhds hx),
    fun y hy => ?_⟩, hℓ⟩
  -- holomorphy off the points
  set e := chartMem y
  have hys : y ∈ e.1.source := mem_chart_source ℂ y
  set w := e.1 y
  have hw : w ∈ e.1.target := e.1.map_source hys
  have hev : ∀ᶠ u in 𝓝 w, u ∈ e.1.target ∧ e.1.symm u ∈ W x ∩ (range P.point)ᶜ :=
    (e.1.open_target.eventually_mem hw).and ((e.1.continuousAt_symm hw).preimage_mem_nhds
      (((hWo x).inter (finite_range _).isClosed.isOpen_compl).mem_nhds (by
        rw [e.1.left_inv hys]; exact hy)))
  have hyw : e.1.symm w ∈ W x ∩ (range P.point)ᶜ := hev.self_of_nhds.2
  have hZa : AnalyticAt ℂ (fun u => z x t (e.1.symm u)) w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hev] with u hu using hZd e x u hu.1 hu.2.1
  show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (flowSpeed (z x) t V) y
  refine mdifferentiableAt_of_comp_symm ((hZa.deriv.differentiableAt.mul
    (hhol' e x w hw hyw.1 hyw.2)).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with u hu
  exact hspeed e x u hu.1 hu.2.1 hu.2.2

end FarTopology.ConformalBlocks.PointedCurve

end
