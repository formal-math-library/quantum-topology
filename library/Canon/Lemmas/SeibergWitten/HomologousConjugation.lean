/-
The directions of homologous vector fields on a closed three-manifold are conjugate by a smooth
map to the unit quaternions.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.Topology.PuncturedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Homologous fields give conjugate directions

Let `M` be a compact three-manifold without boundary with a smooth frame and let `u`, `v` be
smooth vector fields without zeros which are homologous: on the complement of a point `x` in
every component they are homotopic through fields without zeros.  Their directions `n`, `m` are
then conjugate by a smooth map `g : M → ℍ` of unit length, `m = star g * n * g`.

Off a small ball about `x` the map comes from a chain of nowhere antipodal unit maps along the
homotopy.  Over the ball both directions are homotopic to constants, which gives a second
conjugating map.  On a shell the two differ by a function with values in the unit circle of the
complex numbers of `n`; the shell being simply connected, this function has an argument, and
cutting the argument off extends the first map over the ball.

## Main results

* `SeibergWitten.exists_argument_on_shell`: a circle valued function on a shell of `ℝ³` has a
  continuous argument.
* `SeibergWitten.contMDiffAt_argument`: a continuous argument of a smooth circle valued function
  is smooth.
* `SeibergWitten.exists_conjugating_of_homologous`: homologous fields have directions conjugate by
  a smooth map to the unit quaternions.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Quaternion Filter

noncomputable section

namespace SeibergWitten

/-- A continuous function on a closed shell of `ℝ³` with values in the unit circle is
`(cos θ, sin θ)` for a function `θ` which is continuous off the origin. -/
theorem exists_argument_on_shell {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ ≤ r₂)
    {A B : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : ContinuousOn A {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂})
    (hB : ContinuousOn B {w | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂})
    (hAB : ∀ w, r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → A w ^ 2 + B w ^ 2 = 1) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn θ {w | w ≠ 0} ∧
      ∀ w, r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → Real.cos (θ w) = A w ∧ Real.sin (θ w) = B w := by
  have := simplyConnectedSpace_pi_ne_zero (n := 2) le_rfl
  have : LocallyPathConnectedSpace {v : Fin 3 → ℝ // v ≠ 0} :=
    (isOpen_ne : IsOpen {v : Fin 3 → ℝ | v ≠ 0}).locallyPathConnectedSpace
  -- the radial projection to the shell
  set ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun w => (max r₁ (min ‖w‖ r₂) / ‖w‖) • w with hρ
  have hρnorm : ∀ w, w ≠ 0 → ‖ρ w‖ = max r₁ (min ‖w‖ r₂) := fun w hw => by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
      abs_of_pos (lt_of_lt_of_le h₁ (le_max_left _ _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  have hρmem : ∀ w, w ≠ 0 → r₁ ≤ ‖ρ w‖ ∧ ‖ρ w‖ ≤ r₂ := fun w hw => by
    rw [hρnorm w hw]
    exact ⟨le_max_left _ _, max_le h₂ (min_le_right _ _)⟩
  have hρc : ContinuousOn ρ {w | w ≠ 0} :=
    (((continuous_const.max (continuous_norm.min continuous_const)).continuousOn).div
      continuous_norm.continuousOn fun w hw => norm_ne_zero_iff.2 hw).smul continuousOn_id
  let j : {v : Fin 3 → ℝ // v ≠ 0} → EuclideanSpace ℝ (Fin 3) := fun v => WithLp.toLp 2 v.1
  have hj : Continuous j := (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  have hj0 : ∀ v, j v ≠ 0 := fun v h => v.2 ((WithLp.toLp_eq_zero 2).1 h)
  have hρj : Continuous fun v => ρ (j v) := hρc.comp_continuous hj hj0
  have hf1 : ∀ v, (⟨A (ρ (j v)), B (ρ (j v))⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun v => by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two,
      hAB _ (hρmem _ (hj0 v)).1 (hρmem _ (hj0 v)).2, Real.sqrt_one]
  have hfc : Continuous fun v => (⟨A (ρ (j v)), B (ρ (j v))⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((hA.comp_continuous hρj fun v => hρmem _ (hj0 v)).prodMk
        (hB.comp_continuous hρj fun v => hρmem _ (hj0 v)))
  let f : C({v : Fin 3 → ℝ // v ≠ 0}, Circle) :=
    ⟨fun v => ⟨⟨A (ρ (j v)), B (ρ (j v))⟩, hf1 v⟩, Continuous.subtype_mk hfc hf1⟩
  have v₀ : {v : Fin 3 → ℝ // v ≠ 0} := ⟨Function.const _ 1, fun h => one_ne_zero (congrFun h 0)⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f v₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f v₀ t₀ ht₀
  have hof : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ≠ 0 → WithLp.ofLp w ≠ 0 := fun hw h =>
    hw ((WithLp.ofLp_eq_zero 2).1 h)
  classical
  refine ⟨fun w => if h : w = 0 then 0 else F ⟨WithLp.ofLp w, hof h⟩, ?_, fun w hw₁ hw₂ => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc : Continuous fun w : {w : EuclideanSpace ℝ (Fin 3) | w ≠ 0} =>
        F ⟨WithLp.ofLp w.1, hof w.2⟩ := F.continuous.comp (Continuous.subtype_mk
          ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _)
    refine hc.congr fun w => ?_
    simp only [domRestrict_apply, dif_neg w.2]
  · have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw₁
      linarith
    simp only [dif_neg hw0]
    have hρw : ρ w = w := by
      show (max r₁ (min ‖w‖ r₂) / ‖w‖) • w = w
      rw [min_eq_left hw₂, max_eq_right hw₁, div_self (norm_ne_zero_iff.2 hw0), one_smul]
    have h := congrArg (fun z : Circle => (z : ℂ)) (congrFun hF ⟨WithLp.ofLp w, hof hw0⟩)
    simp only [Function.comp_apply, Circle.coe_exp] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_re] at hre
    rw [Complex.exp_ofReal_mul_I_im] at him
    refine ⟨hre.trans ?_, him.trans ?_⟩
    · show A (ρ (WithLp.toLp 2 (WithLp.ofLp w))) = A w
      rw [WithLp.toLp_ofLp, hρw]
    · show B (ρ (WithLp.toLp 2 (WithLp.ofLp w))) = B w
      rw [WithLp.toLp_ofLp, hρw]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous argument of a smooth circle valued function is smooth. -/
theorem contMDiffAt_argument {a b t : M → ℝ} {y₀ : M} (ha : ContMDiffAt I 𝓘(ℝ) ∞ a y₀)
    (hb : ContMDiffAt I 𝓘(ℝ) ∞ b y₀) (ht : ContinuousAt t y₀)
    (h : ∀ᶠ y in 𝓝 y₀, Real.cos (t y) = a y ∧ Real.sin (t y) = b y) :
    ContMDiffAt I 𝓘(ℝ) ∞ t y₀ := by
  have h0 := h.self_of_nhds
  have hd : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => t y₀ + Real.arcsin (p.2 * a y₀ - p.1 * b y₀)) (a y₀, b y₀) := by
    refine contDiffAt_const.add (ContDiffAt.comp (g := Real.arcsin) _ ?_ (by fun_prop))
    have h1 : b y₀ * a y₀ - a y₀ * b y₀ = 0 := by ring
    simp only [h1]
    exact Real.contDiffAt_arcsin (by norm_num) (by norm_num)
  refine (hd.comp_contMDiffAt (f := fun y => (a y, b y)) (ha.prodMk_space hb)).congr_of_eventuallyEq
    ?_
  have hsmall : ∀ᶠ y in 𝓝 y₀, |t y - t y₀| < Real.pi / 2 := by
    have h2 : Tendsto t (𝓝 y₀) (𝓝 (t y₀)) := ht
    filter_upwards [Metric.tendsto_nhds.1 h2 (Real.pi / 2) (by positivity)] with y hy
    rwa [Real.dist_eq] at hy
  filter_upwards [h, hsmall] with y hy hy'
  rw [abs_lt] at hy'
  show t y = t y₀ + Real.arcsin (b y * a y₀ - a y * b y₀)
  rw [← hy.1, ← hy.2, ← h0.1, ← h0.2, ← Real.sin_sub,
    Real.arcsin_sin hy'.1.le hy'.2.le]
  ring

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M]

/-- The map of a smooth unit map in a component, conjugate into a second one off a point `x`
by homotopy, is conjugate into it on the whole component. -/
theorem exists_conjugating_on_component (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    {n m : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (x : M) {N : ℝ → M → Fin 3 → ℝ}
    (hN : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ (connectedComponent x \ {x})))
    (hN1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x}, N t y ⬝ᵥ N t y = 1)
    (hNe : ∀ y ∈ connectedComponent x \ {x}, N 0 y = n y ∧ N 1 y = m y) :
    ∃ G : M → ℍ[ℝ], ∀ y ∈ connectedComponent x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ G y ∧
      normSq (G y) = 1 ∧ imQ (m y) = star (G y) * imQ (n y) * G y := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  -- the coordinates about `x`
  set p := extChartAt I x x with hp
  set ψ : M → EuclideanSpace ℝ (Fin 3) := fun y => L (extChartAt I x y - p) with hψ
  set ψi : EuclideanSpace ℝ (Fin 3) → M := fun w => (extChartAt I x).symm (p + L.symm w) with hψi
  set src := (extChartAt I x).source with hsrc
  have hsrco : IsOpen src := isOpen_extChartAt_source x
  have hxsrc : x ∈ src := mem_extChartAt_source x
  have hψx : ψ x = 0 := by simp [hψ, hp]
  have hψs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ψ src := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) src := by
      rw [hsrc, extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (L : E →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.comp_contMDiffOn
      (h1.sub contMDiffOn_const)
  -- a radius
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ r →
      p + L.symm w ∈ (extChartAt I x).target ∧ ψi w ∈ C := by
    have ht : (extChartAt I x).target ∈ 𝓝 p :=
      mem_interior_iff_mem_nhds.1
        (ModelWithCorners.isInteriorPoint_iff.1
          (BoundarylessManifold.isInteriorPoint (I := I) (x := x)))
    have hc : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => p + L.symm w) 0 := by fun_prop
    have h0 : p + L.symm (0 : EuclideanSpace ℝ (Fin 3)) = p := by simp
    have hs : ContinuousAt ψi 0 :=
      ContinuousAt.comp (g := (extChartAt I x).symm)
        (by rw [h0]; exact continuousAt_extChartAt_symm x) hc
    have e1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), p + L.symm w ∈ (extChartAt I x).target :=
      hc.preimage_mem_nhds (by rwa [h0])
    have e2 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ψi w ∈ C := by
      refine hs.preimage_mem_nhds ?_
      rw [show ψi 0 = x by simp only [hψi, h0]; exact extChartAt_to_inv x]
      exact hCo.mem_nhds mem_connectedComponent
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    refine ⟨r / 2, by positivity, fun w hw => hr' ?_⟩
    rw [dist_zero_right]
    linarith
  have hψi_src : ∀ w, ‖w‖ ≤ r → ψi w ∈ src := fun w hw =>
    (extChartAt I x).map_target (hball w hw).1
  have hψψi : ∀ w, ‖w‖ ≤ r → ψ (ψi w) = w := fun w hw => by
    show L ((extChartAt I x) ((extChartAt I x).symm (p + L.symm w)) - p) = w
    rw [(extChartAt I x).right_inv (hball w hw).1, add_sub_cancel_left, L.apply_symm_apply]
  have hψiψ : ∀ y ∈ src, ψi (ψ y) = y := fun y hy => by
    show (extChartAt I x).symm (p + L.symm (L (extChartAt I x y - p))) = y
    rw [L.symm_apply_apply, add_sub_cancel, (extChartAt I x).left_inv hy]
  have hψic : ContinuousOn ψi (Metric.closedBall 0 r) :=
    (continuousOn_extChartAt_symm x).comp
      (continuous_const.add L.symm.continuous).continuousOn fun w hw =>
        (hball w (mem_closedBall_zero_iff.1 hw)).1
  have hball_compact : ∀ s ≤ r, IsCompact (ψi '' Metric.closedBall 0 s) := fun s hs =>
    (isCompact_closedBall _ _).image_of_continuousOn
      (hψic.mono (Metric.closedBall_subset_closedBall hs))
  -- the open balls about `x`
  set ball : ℝ → Set M := fun s => src ∩ ψ ⁻¹' Metric.ball 0 s with hballdef
  have hmem : ∀ {s y}, y ∈ ball s ↔ y ∈ src ∧ ‖ψ y‖ < s := fun {s y} => by
    simp [hballdef]
  have hballo : ∀ s, IsOpen (ball s) := fun s =>
    hψs.continuousOn.isOpen_inter_preimage hsrco Metric.isOpen_ball
  have hballC : ∀ y ∈ ball r, y ∈ C := fun y hy => by
    rw [← hψiψ y (hmem.1 hy).1]
    exact (hball _ (hmem.1 hy).2.le).2
  -- the conjugation off the ball of radius `r / 4`
  set K := C \ ball (r / 4) with hK
  have hKc : IsCompact K := (isClosed_connectedComponent.sdiff (hballo _)).isCompact
  have hKsub : K ⊆ C \ {x} := fun y hy => ⟨hy.1, fun h => hy.2 (hmem.2 (by
    rw [mem_singleton_iff.1 h]
    exact ⟨hxsrc, by rw [hψx, norm_zero]; positivity⟩))⟩
  obtain ⟨W, gW, hWo, hKW, hgWs, hgW⟩ := exists_conjugating_of_continuousOn (I := I) hKc
    (hN.mono (prod_mono subset_rfl hKsub)) (fun t ht y hy => hN1 t ht y (hKsub hy)) hn hm hn1 hm1
    (fun y hy => (hNe y (hKsub hy)).1) (fun y hy => (hNe y (hKsub hy)).2)
  -- the conjugation over the ball
  set B := ψi '' Metric.closedBall 0 r with hB
  have hBc : IsCompact B := hball_compact r le_rfl
  have hψB : ∀ y ∈ B, y ∈ src ∧ ‖ψ y‖ ≤ r := by
    rintro y ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    exact ⟨hψi_src w hw, by rwa [hψψi w hw]⟩
  have hcontract : ∀ f : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ f →
      (∀ y, f y ⬝ᵥ f y = 1) → ∃ (W' : Set M) (g : M → ℍ[ℝ]), IsOpen W' ∧ B ⊆ W' ∧
        ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g W' ∧
        ∀ y ∈ W', normSq (g y) = 1 ∧ imQ (f y) = star (g y) * imQ (f x) * g y := by
    intro f hf hf1
    refine exists_conjugating_of_continuousOn (I := I) hBc (N := fun t y => f (ψi (t • ψ y))) ?_
      (fun t _ y _ => hf1 _) (n₀ := fun _ => f x) contMDiff_const hf (fun _ => hf1 x) hf1 ?_ ?_
    · refine hf.continuous.comp_continuousOn (hψic.comp (continuousOn_fst.smul
        (hψs.continuousOn.comp continuousOn_snd fun q hq => (hψB _ hq.2).1)) fun q hq => ?_)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq.1.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.1.2).trans (hψB _ hq.2).2
    · intro y _
      show f (ψi ((0 : ℝ) • ψ y)) = f x
      rw [zero_smul, ← hψx, hψiψ x hxsrc]
    · intro y hy
      show f (ψi ((1 : ℝ) • ψ y)) = f y
      rw [one_smul, hψiψ y (hψB y hy).1]
  obtain ⟨W₁, gn, hW₁, hBW₁, hgns, hgn⟩ := hcontract n hn hn1
  obtain ⟨W₂, gm, hW₂, hBW₂, hgms, hgm⟩ := hcontract m hm hm1
  obtain ⟨q₀, hq₀, hq₀'⟩ := exists_normSq_eq_one_conjugating (hn1 x) (hm1 x)
  have hballB : ball r ⊆ B := fun y hy =>
    ⟨ψ y, mem_closedBall_zero_iff.2 (hmem.1 hy).2.le, hψiψ y (hmem.1 hy).1⟩
  set g₀ : M → ℍ[ℝ] := fun y => star (gn y) * q₀ * gm y with hg₀
  have hone : ∀ {q : ℍ[ℝ]}, normSq q = 1 → q * star q = 1 ∧ star q * q = 1 := fun {q} hq =>
    ⟨by rw [Quaternion.self_mul_star, hq, Quaternion.coe_one],
      by rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]⟩
  have hg₀1 : ∀ y ∈ ball r,
      normSq (g₀ y) = 1 ∧ imQ (m y) = star (g₀ y) * imQ (n y) * g₀ y := by
    intro y hy
    obtain ⟨h1, h1'⟩ := hgn y (hBW₁ (hballB hy))
    obtain ⟨h2, h2'⟩ := hgm y (hBW₂ (hballB hy))
    refine ⟨by simp only [hg₀, map_mul, Quaternion.normSq_star, h1, h2, hq₀, one_mul], ?_⟩
    rw [h2', hq₀', h1']
    simp only [hg₀, star_mul, star_star]
    calc star (gm y) * (star q₀ * imQ (n x) * q₀) * gm y
        = star (gm y) * star q₀ * (gn y * star (gn y)) * imQ (n x) * (gn y * star (gn y)) *
            q₀ * gm y := by rw [(hone h1).1]; simp only [mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hmul : ∀ {f g : M → ℍ[ℝ]} {y : M}, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f y →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g y → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => f z * g z) y :=
    fun hf hg => ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.contMDiffAt.comp _ hf).clm_apply hg
  have hg₀s : ∀ y ∈ ball r, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ y := fun y hy =>
    hmul (hmul (starQuaternionCLM.contMDiff.contMDiffAt.comp _
      (hgns.contMDiffAt (hW₁.mem_nhds (hBW₁ (hballB hy))))) contMDiffAt_const)
      (hgms.contMDiffAt (hW₂.mem_nhds (hBW₂ (hballB hy))))
  -- the comparison on the shell
  set h : M → ℍ[ℝ] := fun y => gW y * star (g₀ y) with hh
  set a : M → ℝ := fun y => (h y).re with haDef
  set b : M → ℝ := fun y => imVec (h y) ⬝ᵥ n y with hbDef
  have hshellW : ∀ y ∈ ball r, r / 4 ≤ ‖ψ y‖ → y ∈ W := fun y hy hy' =>
    hKW ⟨hballC y hy, fun hb => absurd (hmem.1 hb).2 (not_lt.2 hy')⟩
  have hshell : ∀ y ∈ ball r, r / 4 ≤ ‖ψ y‖ →
      a y ^ 2 + b y ^ 2 = 1 ∧ h y = (a y : ℍ[ℝ]) + b y • imQ (n y) := by
    intro y hy hy'
    obtain ⟨h1, h1'⟩ := hgW y (hshellW y hy hy')
    obtain ⟨h2, h2'⟩ := hg₀1 y hy
    have hcomm : imQ (n y) * h y = h y * imQ (n y) := by
      calc imQ (n y) * h y
          = gW y * (star (gW y) * imQ (n y) * gW y) * star (g₀ y) := by
            simp only [hh, ← mul_assoc, (hone h1).1, one_mul]
        _ = gW y * (star (g₀ y) * imQ (n y) * g₀ y) * star (g₀ y) := by rw [← h1', ← h2']
        _ = h y * imQ (n y) * (g₀ y * star (g₀ y)) := by simp only [hh, mul_assoc]
        _ = h y * imQ (n y) := by rw [(hone h2).1, mul_one]
    obtain ⟨e1, e2⟩ := eq_re_add_smul_imQ_of_commute (hn1 y) hcomm
    refine ⟨?_, e1⟩
    rw [haDef, hbDef]
    rw [← e2]
    simp only [hh, map_mul, Quaternion.normSq_star, h1, h2, one_mul]
  have hhs : ∀ y ∈ ball r, r / 4 ≤ ‖ψ y‖ →
      ContMDiffAt I 𝓘(ℝ) ∞ a y ∧ ContMDiffAt I 𝓘(ℝ) ∞ b y := by
    intro y hy hy'
    have hhy : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ h y :=
      hmul (hgWs.contMDiffAt (hWo.mem_nhds (hshellW y hy hy')))
        (starQuaternionCLM.contMDiff.contMDiffAt.comp _ (hg₀s y hy))
    let reCLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ({ toFun := QuaternionAlgebra.re, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : ℍ[ℝ] →ₗ[ℝ] ℝ)
    refine ⟨reCLM.contMDiff.contMDiffAt.comp _ hhy, ?_⟩
    have hdot : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⬝ᵥ q.2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    exact hdot.contDiffAt.comp_contMDiffAt (f := fun z => (imVec (h z), n z))
      ((imVecCLM.contMDiff.contMDiffAt.comp _ hhy).prodMk_space hn.contMDiffAt)
  -- an argument on the shell
  have hψi_ball : ∀ w, ‖w‖ < r → ψi w ∈ ball r := fun w hw =>
    hmem.2 ⟨hψi_src w hw.le, by rwa [hψψi w hw.le]⟩
  have habc : ∀ f : M → ℝ, (∀ y ∈ ball r, r / 4 ≤ ‖ψ y‖ → ContMDiffAt I 𝓘(ℝ) ∞ f y) →
      ContinuousOn (fun w => f (ψi w)) {w | r / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * r / 4} := by
    intro f hf w hw
    have hwr : ‖w‖ < r := lt_of_le_of_lt hw.2 (by linarith)
    refine ContinuousAt.comp_continuousWithinAt (g := f) (x := w) (f := ψi)
      (hf _ (hψi_ball w hwr) (by rw [hψψi w hwr.le]; exact hw.1)).continuousAt ?_
    exact (hψic w (mem_closedBall_zero_iff.2 hwr.le)).mono fun w' hw' =>
      mem_closedBall_zero_iff.2 (hw'.2.trans (by linarith))
  obtain ⟨θ, hθc, hθ⟩ := exists_argument_on_shell (r₁ := r / 4) (r₂ := 3 * r / 4)
    (A := fun w => a (ψi w)) (B := fun w => b (ψi w)) (by positivity) (by linarith)
    (habc a fun y hy hy' => (hhs y hy hy').1) (habc b fun y hy hy' => (hhs y hy hy').2)
    (fun w hw hw' => (hshell _ (hψi_ball w (by linarith))
      (by rw [hψψi w (by linarith)]; exact hw)).1)
  have hθy : ∀ y ∈ ball r, r / 4 ≤ ‖ψ y‖ → ‖ψ y‖ ≤ 3 * r / 4 →
      Real.cos (θ (ψ y)) = a y ∧ Real.sin (θ (ψ y)) = b y := by
    intro y hy h1 h2
    have h3 := hθ (ψ y) h1 h2
    simp only [hψiψ y (hmem.1 hy).1] at h3
    exact h3
  -- the cut off
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => Real.smoothTransition
    ((‖w‖ ^ 2 - (2 * r / 5) ^ 2) / ((r / 2) ^ 2 - (2 * r / 5) ^ 2)) with hχ
  have hden : 0 < (r / 2) ^ 2 - (2 * r / 5) ^ 2 := by nlinarith
  have hχ0 : ∀ w, ‖w‖ ≤ 2 * r / 5 → χ w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [norm_nonneg w]) hden.le)
  have hχ1 : ∀ w, r / 2 ≤ ‖w‖ → χ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hden]
      nlinarith [norm_nonneg w])
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  set φ : M → ℝ := fun y => χ (ψ y) * θ (ψ y) with hφ
  have hφs : ∀ y ∈ ball (3 * r / 4), ContMDiffAt I 𝓘(ℝ) ∞ φ y := by
    intro y hy
    obtain ⟨hys, hyr⟩ := hmem.1 hy
    have hψy := hψs.contMDiffAt (hsrco.mem_nhds hys)
    rcases lt_or_ge ‖ψ y‖ (2 * r / 5) with h1 | h1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hψy.continuousAt.norm).eventually_lt_const h1] with z hz
      show χ (ψ z) * θ (ψ z) = 0
      rw [hχ0 _ hz.le, zero_mul]
    · have hyr' : y ∈ ball r := hmem.2 ⟨hys, by linarith⟩
      have hy0 : ψ y ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at h1
        linarith
      refine ContMDiffAt.mul (hχs.contDiffAt.comp_contMDiffAt hψy) ?_
      refine contMDiffAt_argument (hhs y hyr' (by linarith)).1 (hhs y hyr' (by linarith)).2
        (ContinuousAt.comp (g := θ) (hθc.continuousAt (isOpen_ne.mem_nhds hy0))
          hψy.continuousAt) ?_
      filter_upwards [(hballo (3 * r / 4)).mem_nhds hy,
        (hψy.continuousAt.norm).eventually_const_lt (lt_of_lt_of_le (by linarith : r / 4 < _) h1)]
        with z hz hz'
      exact hθy z (hmem.2 ⟨(hmem.1 hz).1, by linarith [(hmem.1 hz).2]⟩) hz'.le (hmem.1 hz).2.le
  set F : M → ℍ[ℝ] := fun y =>
    ((Real.cos (φ y) : ℍ[ℝ]) + Real.sin (φ y) • imQ (n y)) * g₀ y with hF
  have hFs : ∀ y ∈ ball (3 * r / 4), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ F y := by
    intro y hy
    have hyr' : y ∈ ball r := hmem.2 ⟨(hmem.1 hy).1, by linarith [(hmem.1 hy).2]⟩
    refine hmul (f := fun z => (Real.cos (φ z) : ℍ[ℝ]) + Real.sin (φ z) • imQ (n z)) ?_
      (hg₀s y hyr')
    refine ContMDiffAt.add ?_ ?_
    · have hcos := (Real.contDiff_cos.contDiffAt).comp_contMDiffAt (hφs y hy)
      have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun _ : M => (1 : ℍ[ℝ])) y := contMDiffAt_const
      have h2 := hcos.smul h1
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      show (Real.cos (φ z) : ℍ[ℝ]) = Real.cos (φ z) • (1 : ℍ[ℝ])
      ext <;> simp
    · exact ((Real.contDiff_sin.contDiffAt).comp_contMDiffAt (hφs y hy)).smul
        (imQCLM.contMDiff.contMDiffAt.comp _ hn.contMDiffAt)
  have hF1 : ∀ y ∈ ball r, normSq (F y) = 1 ∧ imQ (m y) = star (F y) * imQ (n y) * F y := by
    intro y hy
    obtain ⟨h2, h2'⟩ := hg₀1 y hy
    set c : ℍ[ℝ] := (Real.cos (φ y) : ℍ[ℝ]) + Real.sin (φ y) • imQ (n y) with hc
    have hn' := hn1 y
    simp only [dotProduct, Fin.sum_univ_three] at hn'
    have hc1 : normSq c = 1 := by
      simp [hc, Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      linear_combination Real.sin (φ y) ^ 2 * hn' + Real.sin_sq_add_cos_sq (φ y)
    have hcn : imQ (n y) * c = c * imQ (n y) := by
      simp only [hc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        (Quaternion.coe_commutes _ _).symm]
    refine ⟨by show normSq (c * g₀ y) = 1; rw [map_mul, hc1, h2, one_mul], ?_⟩
    show _ = star (c * g₀ y) * imQ (n y) * (c * g₀ y)
    rw [h2']
    calc star (g₀ y) * imQ (n y) * g₀ y
        = star (g₀ y) * ((star c * c) * imQ (n y)) * g₀ y := by rw [(hone hc1).2, one_mul]
      _ = star (g₀ y) * star c * (c * imQ (n y)) * g₀ y := by simp only [mul_assoc]
      _ = _ := by rw [← hcn, star_mul c (g₀ y)]; simp only [mul_assoc]
  have hFeq : ∀ y ∈ ball (3 * r / 4), r / 2 ≤ ‖ψ y‖ → F y = gW y := by
    intro y hy hy'
    have hyr' : y ∈ ball r := hmem.2 ⟨(hmem.1 hy).1, by linarith [(hmem.1 hy).2]⟩
    obtain ⟨hc, hs⟩ := hθy y hyr' (by linarith) (hmem.1 hy).2.le
    obtain ⟨-, e⟩ := hshell y hyr' (by linarith)
    show ((Real.cos (φ y) : ℍ[ℝ]) + Real.sin (φ y) • imQ (n y)) * g₀ y = gW y
    rw [show φ y = θ (ψ y) by simp only [hφ, hχ1 _ hy', one_mul], hc, hs, ← e]
    show gW y * star (g₀ y) * g₀ y = gW y
    rw [mul_assoc, (hone (hg₀1 y hyr').1).2, mul_one]
  -- the glued map
  refine ⟨(ball (3 * r / 5)).piecewise F gW, fun y hy => ?_⟩
  have hnotW : y ∉ ball (3 * r / 5) → y ∈ W := fun h1 => hKW ⟨hy, fun h2 => h1 (hmem.2
    ⟨(hmem.1 h2).1, by linarith [(hmem.1 h2).2]⟩)⟩
  refine ⟨?_, ?_⟩
  · by_cases hy' : y ∈ ball (3 * r / 4)
    · refine (hFs y hy').congr_of_eventuallyEq ?_
      filter_upwards [(hballo _).mem_nhds hy'] with z hz
      by_cases hz' : z ∈ ball (3 * r / 5)
      · exact piecewise_eq_of_mem _ _ _ hz'
      · rw [piecewise_eq_of_notMem _ _ _ hz', hFeq z hz]
        exact le_trans (by linarith) (not_lt.1 fun h1 => hz' (hmem.2 ⟨(hmem.1 hz).1, h1⟩))
    · have hout : y ∉ ψi '' Metric.closedBall 0 (3 * r / 5) := by
        rintro ⟨w, hw, rfl⟩
        rw [mem_closedBall_zero_iff] at hw
        exact hy' (hmem.2 ⟨hψi_src w (by linarith), by rw [hψψi w (by linarith)]; linarith⟩)
      have hyW : y ∈ W := hnotW fun h1 => hy' (hmem.2
        ⟨(hmem.1 h1).1, by linarith [(hmem.1 h1).2]⟩)
      refine (hgWs.contMDiffAt (hWo.mem_nhds hyW)).congr_of_eventuallyEq ?_
      filter_upwards [(hball_compact _ (by linarith)).isClosed.isOpen_compl.mem_nhds hout]
        with z hz
      exact piecewise_eq_of_notMem _ _ _ fun hz' => hz
        ⟨ψ z, mem_closedBall_zero_iff.2 (hmem.1 hz').2.le, hψiψ z (hmem.1 hz').1⟩
  · by_cases hy' : y ∈ ball (3 * r / 5)
    · rw [piecewise_eq_of_mem _ _ _ hy']
      exact hF1 y (hmem.2 ⟨(hmem.1 hy').1, by linarith [(hmem.1 hy').2]⟩)
    · rw [piecewise_eq_of_notMem _ _ _ hy']
      exact hgW y (hnotW hy')

/-- The directions in a frame of two smooth homologous vector fields without zeros on a compact
Hausdorff three-manifold without boundary are conjugate by a smooth map to the unit
quaternions. -/
theorem exists_conjugating_of_homologous {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hv0 : ∀ x, v x ≠ 0) (h : SmoothEulerStructure.Homologous I u v) :
    ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have D : ∀ x : M, ∃ G : M → ℍ[ℝ], ∀ y ∈ connectedComponent x,
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ G y ∧ normSq (G y) = 1 ∧
        imQ (direction he v y) = star (G y) * imQ (direction he u y) * G y := by
    intro x
    let l : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ((he.toBasisAt (mem_univ x)).equivFun : E ≃ₗ[ℝ] (Fin 3 → ℝ)).trans
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := l.toContinuousLinearEquiv
    obtain ⟨N, hN, hN1, hNe⟩ := exists_direction_homotopy_of_homologous he h x
    refine exists_conjugating_on_component L (contMDiff_direction he u hu hu0)
      (contMDiff_direction he v hv hv0) (fun y => dotProduct_direction_self he u (hu0 y))
      (fun y => dotProduct_direction_self he v (hv0 y)) x hN (fun t ht y hy => ?_) hNe
    rw [dotProduct_self_eq_sum_sq]
    exact hN1 t ht y hy
  choose G hG using D
  let rep : M → M := fun y => Function.surjInv ConnectedComponents.surjective_coe
    (y : ConnectedComponents M)
  have hrep : ∀ y, y ∈ connectedComponent (rep y) := fun y => by
    rw [ConnectedComponents.coe_eq_coe.1 (Function.surjInv_eq ConnectedComponents.surjective_coe
      (y : ConnectedComponents M))]
    exact mem_connectedComponent
  refine ⟨fun y => G (rep y) y, fun y => ?_, fun y => (hG _ y (hrep y)).2.1,
    fun y => (hG _ y (hrep y)).2.2⟩
  refine (hG _ y (hrep y)).1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with z hz
  have : (z : ConnectedComponents M) = y := ConnectedComponents.coe_eq_coe'.2 hz
  show G (rep z) z = G (rep y) z
  simp only [rep, this]

end SeibergWitten
