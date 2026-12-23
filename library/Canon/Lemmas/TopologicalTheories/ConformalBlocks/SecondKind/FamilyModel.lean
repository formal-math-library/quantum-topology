/-
A model of the normalised differentials of the second kind along a smooth family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.PolarParts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Variation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyForms

/-!
# Differentials of the second kind near a parameter

Near a parameter of a smooth family of pointed curves the normalised differentials of the second
kind at one point are `dG + Ω`: `G` is a cut-off power of the coordinate, `Ω` a smooth family of
forms which are holomorphic near the point.  `Ω` is a smooth solution of the Beltrami equation
cancelling the defect of `G`, plus the holomorphic forms which take away its periods along `L`.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_secondKind_model`: the model.
-/

open Set Filter Metric BordismB StableMappingClass.Moduli RiemannSurface FarTopology.Beltrami
open UniformSpace (Completion)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A holomorphic form restricts to smaller sets. -/
private theorem IsHolomorphicFormOn.restrict {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [ChartedSpace ℂ X] {η : CovectorField X}
    {U V : Set X} (h : IsHolomorphicFormOn η V) (hUV : U ⊆ V) : IsHolomorphicFormOn η U :=
  fun e he => (h e he).imp fun _ hf =>
    ⟨hf.1.mono (image_mono (inter_subset_inter_right _ hUV)), fun x hx => hf.2 x ⟨hx.1, hUV hx.2⟩⟩

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- The parameters and points off a point of the curves form an open set. -/
theorem IsSmoothFamily.isOpen_ne_point (hc : IsSmoothFamily c) (i : PointIndex S m) :
    IsOpen {q : P × S.surface.carrier | q.2 ≠ (c q.1).point i} :=
  isOpen_ne_fun continuous_snd ((hc.contMDiff_point i).continuous.comp continuous_fst)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The differential of a polar monomial in a coordinate. -/
private theorem coordinateDifferential_polar (c : PointedCurve S m) (i : PointIndex S m) {n : ℕ}
    {s : ℂ} (hs : s ∈ (c.insertion.coord i).target) (hs0 : s ≠ 0) {G : S.surface.carrier → ℂ}
    (hG : ∀ᶠ s' in 𝓝 s, G (c.coordInv i s') = -((n : ℂ) + 1)⁻¹ * (s' ^ (n + 1))⁻¹)
    (v : TangentSpace (𝓡 2) (c.coordInv i s)) :
    coordinateDifferential G (c.coordInv i s) v =
      s ^ (-((n : ℤ) + 2)) * coordinateDifferential (c.coord i) (c.coordInv i s) v := by
  let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := c.insertion.coord i
  have hy : ξ.symm s ∈ ξ.source := ξ.map_target hs
  have hξs : ξ (ξ.symm s) = s := ξ.right_inv hs
  have hd : HasDerivAt (fun s' : ℂ => -((n : ℂ) + 1)⁻¹ * (s' ^ (n + 1))⁻¹)
      (-((n : ℂ) + 1)⁻¹ * (-(((n + 1 : ℕ) : ℂ) * s ^ n) / (s ^ (n + 1)) ^ 2)) s :=
    (((hasDerivAt_pow (n + 1) s).congr_deriv (by simp)).inv (pow_ne_zero _ hs0)).const_mul _
  have hgG : ∀ᶠ y in 𝓝 (ξ.symm s), G y = -((n : ℂ) + 1)⁻¹ * (ξ y ^ (n + 1))⁻¹ := by
    have ht : Tendsto ξ (𝓝 (ξ.symm s)) (𝓝 s) := by
      simpa only [hξs] using (ξ.continuousAt hy).tendsto
    filter_upwards [ξ.open_source.mem_nhds hy, ht.eventually hG] with y hys hyG
    exact (congrArg G (ξ.left_inv hys).symm).trans hyG
  refine (coordinateDifferential_eq_fderiv (e := ξ) (c.contMDiffOn_coord i) hy
    (G := fun s' => -((n : ℂ) + 1)⁻¹ * (s' ^ (n + 1))⁻¹)
    (by rw [hξs]; exact hd.differentiableAt.restrictScalars ℝ) hgG v).trans ?_
  rw [hξs, hd.complexToReal_fderiv.fderiv]
  show _ * coordinateDifferential ξ (ξ.symm s) v = _ * coordinateDifferential ξ (ξ.symm s) v
  congr 1
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [zpow_neg, show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by push_cast; exact rfl, zpow_natCast]
  push_cast
  field_simp
  ring

/-- **The model of the normalised differentials of the second kind near a parameter.** -/
theorem exists_secondKind_model (hc : IsSmoothFamily c) (i : PointIndex S m) (n : ℕ) (p₀ : P) :
    ∃ (V : Set P) (r : ℝ) (G : P → S.surface.carrier → ℂ) (Ω : P → CovectorField S.surface.carrier),
      IsOpen V ∧ p₀ ∈ V ∧ 0 < r ∧
      ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) (V ×ˢ ball 0 r) ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.surface.carrier => G q.1 q.2)
        {q | q.1 ∈ V ∧ q.2 ≠ (c q.1).point i} ∧
      IsSmoothFormFamilyOn Ω (V ×ˢ univ) ∧
      ∀ p ∈ V,
        (letI := (c p).complexStructure.chartedSpace
         IsHolomorphicFormOn (Ω p) ((c p).coordInv i '' ball 0 r)) ∧
        (∀ s ∈ ball (0 : ℂ) r, s ∈ ((c p).insertion.coord i).target ∧ (s ≠ 0 → ∀ v,
          coordinateDifferential (G p) ((c p).coordInv i s) v = s ^ (-((n : ℤ) + 2)) *
            coordinateDifferential ((c p).coord i) ((c p).coordInv i s) v)) ∧
        ∀ η d, (letI := (c p).complexStructure.chartedSpace;
            IsNormalisedSecondKind S.surface S.lagrangian ((c p).point i)
              ((c p).insertion.coord i) n η d) →
          ∀ y ≠ (c p).point i, η y = coordinateDifferential (G p) y + Ω p y := by
  classical
  by_contra hG
  obtain ⟨U, r, Q, σ, hU, hp₀, hr, hcinv, hdisc, hσ⟩ := exists_polarFamilies hc p₀
  set l : PointIndex S m × ℕ := (i, n)
  obtain ⟨hσz, hσs, hσf⟩ := hσ l
  set a : ℂ := -((n : ℂ) + 1)⁻¹
  let C₀ : ComplexStructure S.surface := (c p₀).complexStructure
  let Cs : P → ComplexStructure S.surface := fun p => (c p).complexStructure
  have hCs : HasCoordinateFamilies Cs := hc.hasCoordinateFamilies
  set G : P → S.surface.carrier → ℂ := fun p =>
    ((range (c p).point)ᶜ).indicator fun y => a * Q l p y
  obtain ⟨d₀, hdh, hd₀, hdp, hdj⟩ := ComplexStructure.exists_beltramiFamily hCs p₀
    (σ := fun p => (-a) • σ l p) (fun p => Submodule.smul_mem _ _ (hσz p)) hU
    (fun e => (contDiffOn_const (c := -a)).mul (hσs e)) 0
  -- the cut-off monomial vanishes near the other points
  have hoff : ∀ p ∈ U, ∀ j ≠ i,
      ∀ᶠ q : P × S.surface.carrier in 𝓝 (p, (c p).point j), G q.1 q.2 = 0 := by
    intro p hp j hj
    obtain ⟨W, hW, hWd, hWs⟩ := hc.2 p j
    obtain ⟨W', hW'W, hW', hW'c⟩ := mem_nhds_iff.1 hW
    have h0 : (c p).coord j ((c p).point j) = 0 := ((c p).insertion.2 j).2.2
    have hsm := ((hWs.mono hW'W).contMDiffAt (hW'.mem_nhds hW'c)).continuousAt
    filter_upwards [hW'.mem_nhds hW'c, continuousAt_fst.preimage_mem_nhds (hU.mem_nhds hp),
      hsm.preimage_mem_nhds (isOpen_ball.mem_nhds
        (show (c p).coord j ((c p).point j) ∈ ball (0 : ℂ) r by rw [h0]; exact mem_ball_self hr))]
      with q hqW hqU hqr
    by_cases hy : q.2 ∈ range (c q.1).point
    · exact indicator_of_notMem (show q.2 ∉ (range (c q.1).point)ᶜ from fun h => h hy) _
    have hdom := hWd q (hW'W hqW)
    have hne : (c q.1).coord j q.2 ≠ 0 := fun h => hy ⟨j, by
      rw [← coordInv_zero, ← h, coordInv_coord _ hdom]⟩
    have h := (((hdisc j q.1 hqU _ hqr).2 hne).2 l).2 (fun h => hj h.symm)
    rw [coordInv_coord _ hdom] at h
    show ((range (c q.1).point)ᶜ).indicator _ q.2 = 0
    rw [indicator_of_mem (show q.2 ∈ (range (c q.1).point)ᶜ from hy), h, mul_zero]
  have hptsOpen : IsOpen {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point} := by
    rw [show {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point} =
      ⋂ j, {q : P × S.surface.carrier | q.2 ≠ (c q.1).point j} from Set.ext fun q => by
        simp [eq_comm]]
    exact isOpen_iInter_of_finite fun j => hc.isOpen_ne_point j
  -- smoothness off the point
  have hGs : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.surface.carrier => G q.1 q.2)
      {q | q.1 ∈ U ∧ q.2 ≠ (c q.1).point i} := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hyr : y ∈ range (c p).point
    · obtain ⟨j, rfl⟩ := hyr
      exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hoff p hp j fun h => hy (by rw [h]))
    set e : atlas ℂ C₀.Curve := chartMem (X := C₀.Curve) y
    have hye : y ∈ e.1.source := mem_chart_source ℂ (M := C₀.Curve) y
    have hey : (e.1.symm (e.1 y) : S.surface.carrier) = y := e.1.left_inv hye
    have h := (C₀.contMDiffAt_prod_iff (G := Q l) e hye).2
      (((hσf e p (e.1 y) hp (e.1.map_source hye)).2 (by rwa [hey])).1)
    refine (((contDiff_const (c := a)).mul contDiff_id).contMDiff.contMDiffAt.comp (p, y)
      h).congr_of_eventuallyEq ?_
    filter_upwards [hptsOpen.mem_nhds (show (p, y) ∈ _ from hyr)] with q hq
    exact indicator_of_mem (show q.2 ∈ (range (c q.1).point)ᶜ from hq) _
  -- near the point
  have hval : ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → ∀ᶠ s' in 𝓝 s,
      G p ((c p).coordInv i s') = a * (s' ^ (n + 1))⁻¹ := by
    intro p hp s hs hs0
    filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0] with s' hs' hs'0
    obtain ⟨hne, hQ⟩ := (hdisc i p hp s' hs').2 hs'0
    show ((range (c p).point)ᶜ).indicator _ _ = _
    rw [indicator_of_mem (show (c p).coordInv i s' ∈ (range (c p).point)ᶜ from hne), (hQ l).1 rfl]
  have hdG : ∀ p ∈ U, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → ∀ v,
      coordinateDifferential (G p) ((c p).coordInv i s) v = s ^ (-((n : ℤ) + 2)) *
        coordinateDifferential ((c p).coord i) ((c p).coordInv i s) v := fun p hp s hs hs0 =>
    coordinateDifferential_polar (c p) i (hdisc i p hp s hs).1 hs0 (hval p hp s hs hs0)
  -- the correction is holomorphic near the point and cancels the defect off it
  have hnear : ∀ p ∈ U,
      IsOpen ((c p).coordInv i '' ball (0 : ℂ) r) ∧
      (letI := (Cs p).chartedSpace;
        IsHolomorphicFormOn (C₀.closedForm (d₀ p)) ((c p).coordInv i '' ball 0 r)) := by
    intro p hp
    let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := (c p).insertion.coord i
    have hW : IsOpen (ξ.symm '' ball (0 : ℂ) r) :=
      ξ.isOpen_image_symm_of_subset_target isOpen_ball fun s hs => (hdisc i p hp s hs).1
    refine ⟨hW, C₀.isHolomorphicFormOn_closedForm (Cs p) (hd₀ p) hW fun e z hz hzW => ?_⟩
    obtain ⟨s, hs, hsy⟩ := hzW
    show -a * σ l p e z = 0
    suffices h : σ l p e z = 0 by rw [h, mul_zero]
    obtain ⟨hf0, hf1⟩ := hσf e p z hp hz
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hf0 (hsy ▸ ⟨i, (coordInv_zero _ _).symm⟩)
    rw [(hf1 (hsy ▸ ((hdisc i p hp s hs).2 hs0).1)).2]
    have hst : s ∈ ξ.target := (hdisc i p hp s hs).1
    have hys : ξ.symm s ∈ ξ.source := ξ.map_target hst
    have hQy : Q l p =ᶠ[𝓝 (ξ.symm s)] fun y => (ξ y ^ (n + 1))⁻¹ := by
      have ht : ξ ⁻¹' (ball 0 r ∩ {0}ᶜ) ∈ 𝓝 (ξ.symm s) :=
        (ξ.continuousAt hys).preimage_mem_nhds ((isOpen_ball.inter isOpen_compl_singleton).mem_nhds
          (by rw [ξ.right_inv hst]; exact ⟨hs, hs0⟩))
      filter_upwards [ξ.open_source.mem_nhds hys, ht] with y hy hy'
      refine (congrArg (Q l p) (ξ.left_inv hy).symm).trans ?_
      exact (((hdisc i p hp _ hy'.1).2 hy'.2).2 l).1 rfl
    have hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (Cs p).Curve) (Q l p) (ξ.symm s) :=
      MDifferentiableAt.congr_of_eventuallyEq
        (((analyticAt_id.pow _).inv (pow_ne_zero _ (show ξ (ξ.symm s) ≠ 0 by
          rwa [ξ.right_inv hst]))).differentiableAt.mdifferentiableAt.comp (I' := 𝓘(ℂ))
            (M := (Cs p).Curve) (ξ.symm s) (((contMDiffOn_of_mem_maximalAtlas
              ((c p).insertion.2 i).1).contMDiffAt
                (ξ.open_source.mem_nhds hys)).mdifferentiableAt (by simp))) hQy
    have h := C₀.wirtingerBar_eq_of_mdifferentiableAt (Cs p) e hz
      (f := Q l p) (by rw [← hsy]; exact hhol)
    exact sub_eq_zero.2 h
  have hcorr : ∀ p ∈ U, letI := (Cs p).chartedSpace;
      IsHolomorphicFormOn (fun y => coordinateDifferential (G p) y + C₀.closedForm (d₀ p) y)
        {(c p).point i}ᶜ := by
    intro p hp
    refine C₀.isHolomorphicFormOn_add_closedForm (Cs p) (hd₀ p) isOpen_compl_singleton
      fun e z hz hzx => ?_
    obtain ⟨hf0, hf1⟩ := hσf e p z hp hz
    show _ ∧ -a * σ l p e z + _ = 0
    have hj : ContinuousAt (fun w => (e.1.symm w : S.surface.carrier)) z := e.1.continuousAt_symm hz
    by_cases hyr : (e.1.symm z : S.surface.carrier) ∈ range (c p).point
    · obtain ⟨j, hj'⟩ := hyr
      have hji : j ≠ i := fun h => hzx (by rw [← hj', h]; rfl)
      have hev : (fun w => G p (e.1.symm w)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        have h := hoff p hp j hji
        rw [hj'] at h
        exact ((continuousAt_const.prodMk hj).tendsto.eventually h)
      obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ) (x := z))
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, h1, h2, hf0 ⟨j, hj'⟩]
      simp
    · obtain ⟨hQd, hσe⟩ := hf1 hyr
      have hd : DifferentiableAt ℝ (fun w => Q l p (e.1.symm w)) z :=
        (contDiffAt_slice (T := fun p w => Q l p (e.1.symm w)) hQd).differentiableAt (by simp)
      have hev : (fun w => G p (e.1.symm w)) =ᶠ[𝓝 z] fun w => a * Q l p (e.1.symm w) := by
        filter_upwards [hj.preimage_mem_nhds
          ((finite_range (c p).point).isClosed.isOpen_compl.mem_nhds hyr)] with w hw
        exact indicator_of_mem
          (show (e.1.symm w : S.surface.carrier) ∈ (range (c p).point)ᶜ from hw) _
      refine ⟨(hd.const_mul a).congr_of_eventuallyEq hev, ?_⟩
      rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, (wirtinger_const_mul a hd).1,
        (wirtinger_const_mul a hd).2, hσe]
      simp only [coefficientFamily]
      ring
  -- loops and the holomorphic forms
  obtain ⟨k, q, dd, γ, hdd, -, hddp, hddj, hγ, hsolve⟩ :=
    ComplexStructure.exists_holomorphicFamilies hCs S.isIntegralLagrangian p₀
      (finite_range (c p₀).point)
  set U' : Set P := U ∩ ⋂ b, ⋂ j, {p | (c p).point j ∉ range (γ b)}
  have hU' : IsOpen U' := by
    refine hU.inter (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun j => ?_)
    have hcl : IsClosed (range (γ b)) := by
      rw [← (hγ b).2.1.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hγ b).1.continuous).isClosed
    exact hcl.isOpen_compl.preimage (hc.contMDiff_point j).continuous
  have hp₀' : p₀ ∈ U' := ⟨hp₀, mem_iInter.2 fun b => mem_iInter.2 fun j h =>
    (hγ b).2.2.1 h ⟨j, rfl⟩⟩
  have hv : ContDiffOn ℝ ∞ (fun p b => -C₀.period (hγ b).1 (d₀ p)) U' := by
    refine contDiffOn_pi.2 fun b => ContDiffOn.neg ?_
    let := C₀.chartedSpace
    have := C₀.isRiemannSurface
    exact (contDiffOn_periodAlong (X := S.surface.carrier) C₀.hasRegularCharts
      C₀.contMDiffOn_chart (hγ b).1 (hγ b).2.1 hdp fun p _ => hdh p).mono inter_subset_left
  obtain ⟨V, cc, hV, hp₀V, hVU', hccs, hcc⟩ := hsolve U' _ hU' hp₀' hv
  have hVU : V ⊆ U := fun p hp => (hVU' hp).1
  set Ω : P → CovectorField S.surface.carrier := fun p =>
    C₀.closedForm (d₀ p) + ∑ j, cc p j • C₀.closedForm (dd j p)
  refine hG ⟨V, r, G, Ω, hV, hp₀V, hr, (hcinv i).mono (prod_mono hVU subset_rfl),
    hGs.mono fun x hx => ⟨hVU hx.1, hx.2⟩, ?_, fun p hp => ⟨?_,
      fun s hs => ⟨(hdisc i p (hVU hp) s hs).1, hdG p (hVU hp) s hs⟩, fun η d hη y hy => ?_⟩⟩
  · refine IsSmoothFormFamilyOn.add (fun x => ((C₀.contDiffOn_closedForm hU hdj) x).mono
      fun b hb => ⟨hb.1, hVU hb.2.1, hb.2.2⟩) (IsSmoothFormFamilyOn.sum_smul (fun j x =>
        ((C₀.contDiffOn_closedForm isOpen_univ (hddj j)) x).mono
          fun b hb => ⟨hb.1, mem_univ _, hb.2.2⟩)
        (r := fun j p => cc p j) (fun j => contDiffOn_pi.1 hccs j) fun b hb => hb.1)
  · let := (Cs p).chartedSpace
    refine (hnear p (hVU hp)).2.add (IsHolomorphicFormOn.restrict ?_ (subset_univ _))
    show _ ∈ holomorphicForms S.surface.carrier
    refine sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ ?_
    exact C₀.isHolomorphicFormOn_closedForm (Cs p) (hdd j p) isOpen_univ fun _ _ _ _ => rfl
  -- the normalised forms
  let := (Cs p).chartedSpace
  have := (Cs p).isRiemannSurface
  have hpU : p ∈ U := hVU hp
  obtain ⟨hηhol, hηper, hηpol, f, hf, hfη⟩ := hη
  set x := (c p).point i
  let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := (c p).insertion.coord i
  have hx0 : ξ.symm 0 = x := coordInv_zero (c p) i
  let D₁ : CFT.InsertionData S.surface.carrier Unit :=
    ⟨(⟨fun _ => x, fun _ _ _ => rfl⟩, fun _ => ξ), fun _ => (c p).insertion.2 i⟩
  set K : CovectorField S.surface.carrier := fun y =>
    coordinateDifferential (G p) y + C₀.closedForm (d₀ p) y
  set D : CovectorField S.surface.carrier := η + (-1 : ℂ) • K
  have hD : IsHolomorphicFormOn D (range D₁.point)ᶜ := by
    rw [show range D₁.point = {x} from range_const]
    exact hηhol.add ((hcorr p hpU).const_smul (-1))
  obtain ⟨hWo, hWhol⟩ := hnear p hpU
  obtain ⟨d₁, hd₁neg, hd₁⟩ := exists_isFormExpansion_of_isHolomorphicFormOn D₁ hWhol hWo
    (i := ()) ⟨0, mem_ball_self hr, hx0⟩
  have hball : ∀ᶠ y in 𝓝[≠] x, y ∈ ξ.source ∧ ξ y ∈ ball (0 : ℂ) r ∧ ξ y ≠ 0 ∧ y ≠ x := by
    have hxs : x ∈ ξ.source := ((c p).insertion.2 i).2.1
    have hξx : ξ x = 0 := ((c p).insertion.2 i).2.2
    filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hxs), nhdsWithin_le_nhds
      ((ξ.continuousAt hxs).preimage_mem_nhds (isOpen_ball.mem_nhds
        (show ξ x ∈ ball (0 : ℂ) r by rw [hξx]; exact mem_ball_self hr))), self_mem_nhdsWithin]
      with y h1 h2 (h3 : y ≠ x)
    exact ⟨h1, h2, fun h => h3 (ξ.injOn h1 hxs (h.trans hξx.symm)), h3⟩
  have hexpη : IsFormExpansion η ξ d := ⟨f, hf, by
    rw [hx0]
    filter_upwards [hball] with y hy v using hfη y ⟨hy.1, hy.2.2.2⟩ v⟩
  have hexpG : IsFormExpansion (fun y => coordinateDifferential (G p) y) ξ
      (HahnSeries.single (-((n : ℤ) + 2)) 1) :=
    ⟨_, LaurentSeries.isExpansionAtZero_monomial _ 1, by
      rw [hx0]
      filter_upwards [hball] with y ⟨hy1, hy2, hy3, _⟩ v
      have e := hdG p hpU (ξ y) hy2 hy3
      rw [show (c p).coordInv i (ξ y) = y from ξ.left_inv hy1] at e
      rw [one_mul]
      exact e v⟩
  have hexpD : IsFormExpansion D (D₁.coord ())
      (d + (-1 : ℂ) • (HahnSeries.single (-((n : ℤ) + 2)) 1 + d₁)) :=
    hexpη.add ((hexpG.add hd₁).smul (-1))
  obtain ⟨θ, hθ, hθD⟩ := exists_mem_holomorphicForms_eq D₁ (Cs p).hasRegularCharts hD
    (d := fun _ => d + (-1 : ℂ) • (HahnSeries.single (-((n : ℤ) + 2)) 1 + d₁))
    (fun _ => hexpD) fun _ b hb => by
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, hηpol b hb, hd₁neg b hb, add_zero,
        HahnSeries.coeff_single, smul_eq_mul]
      split_ifs <;> ring
  have hper : ∀ b, pathIntegral θ (γ b) = -C₀.period (hγ b).1 (d₀ p) := by
    intro b
    obtain ⟨hγs, hγp, -, α, hα, hdual⟩ := hγ b
    have havoid : range (γ b) ⊆ {x}ᶜ := fun y hy hyx =>
      (mem_iInter.1 (mem_iInter.1 (hVU' hp).2 b) i) (by rwa [mem_singleton_iff.1 hyx] at hy)
    have h1 : pathIntegral θ (γ b) = pathIntegral D (γ b) :=
      intervalIntegral.integral_congr fun t _ => by
        rw [hθD _ (by rw [show range D₁.point = {x} from range_const]; exact havoid ⟨t, rfl⟩)]
    have hcK := (hcorr p hpU).continuous_velocity (Cs p).hasRegularCharts
      (Cs p).contMDiffOn_chart isOpen_compl_singleton hγs havoid
    have hcη := hηhol.continuous_velocity (Cs p).hasRegularCharts
      (Cs p).contMDiffOn_chart isOpen_compl_singleton hγs havoid
    have hcC : Continuous fun t => C₀.closedForm (d₀ p) (γ b t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ b) t (1 : ℝ)) := by
      let := C₀.chartedSpace
      have := C₀.isRiemannSurface
      exact continuous_closedField_velocity (X := S.surface.carrier) C₀.hasRegularCharts
        C₀.contMDiffOn_chart (d₀ p) hγs
    have hcG : Continuous fun t => coordinateDifferential (G p) (γ b t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ b) t (1 : ℝ)) :=
      (hcK.sub hcC).congr fun t => add_sub_cancel_right _ _
    have hloop : pathIntegral (fun y => coordinateDifferential (G p) y) (γ b) = 0 :=
      pathIntegral_differential_loop hγs hγp (fun t => (((hGs.contMDiffAt (x := (p, γ b t))
        (((hU.preimage continuous_fst).inter (hc.isOpen_ne_point i)).mem_nhds
          ⟨hpU, havoid ⟨t, rfl⟩⟩)).comp (γ b t)
            (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp) :)) hcG
    have hneg : pathIntegral ((-1 : ℂ) • K) (γ b) = -pathIntegral K (γ b) :=
      (intervalIntegral.integral_const_mul (-1 : ℂ) _).trans (neg_one_mul _)
    rw [h1, pathIntegral_add hcη (continuous_const.mul hcK), hηper α hα _ hdual havoid, hneg,
      show K = (fun y => coordinateDifferential (G p) y) + C₀.closedForm (d₀ p) from rfl,
      pathIntegral_add hcG hcC, hloop, zero_add, zero_add]
    rfl
  have hθeq := hcc p hp θ hθ hper
  have h2 : θ y = D y := hθD y (by rw [show range D₁.point = {x} from range_const]; exact hy)
  rw [hθeq] at h2
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 := congrFun (congrArg DFunLike.coe h2) v
  rw [map_sum] at h3
  simp only [map_smul] at h3
  show η y v = coordinateDifferential (G p) y v + (C₀.closedForm (d₀ p) y v +
    (∑ j, cc p j • C₀.closedForm (dd j p)) y v)
  change _ = η y v + (-1 : ℂ) * (coordinateDifferential (G p) y v +
    C₀.closedForm (d₀ p) y v) at h3
  linear_combination -h3

end PointedCurve

end FarTopology.ConformalBlocks

end
