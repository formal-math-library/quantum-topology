/-
Functions on the nearby curves as combinations of the corrected polar monomials.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Functions

/-!
# Functions on the nearby curves

On every curve of the family near the centre a function regular off the points is a combination
of the corrected polar monomials, with its polar coefficients as coefficients, up to a locally
constant function: the combination of their forms vanishes, as a smooth function and a holomorphic
form which solve the homogeneous Beltrami equation are trivial.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.eq_zero_of_beltrami_eq_zero`: the homogeneous
  equation.
* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.sum_form_eq_zero_and_eq`: the functions.
-/

noncomputable section

open Set Filter Metric BordismB StableMappingClass.Moduli RiemannSurface
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A function holomorphic for one complex structure is smooth in the charts of any other. -/
theorem contDiffAt_symm_of_isHolomorphicOn (C C' : ComplexStructure S) {f : S.carrier → ℂ}
    {U : Set S.carrier} (hU : IsOpen U) (hf : C'.IsHolomorphicOn f U) (e : atlas ℂ C.Curve)
    {z : ℂ} (hz : z ∈ e.1.target) (hy : (e.1.symm z : S.carrier) ∈ U) :
    ContDiffAt ℝ ∞ (fun w => f (e.1.symm w)) z := by
  let y' : C'.Curve := (e.1.symm z : S.carrier)
  let χ : atlas ℂ C'.Curve := chartMem y'
  have hχ : y' ∈ χ.1.source := mem_chart_source ℂ y'
  set T : Set ℂ := χ.1.target ∩ (fun w => (χ.1.symm w : S.carrier)) ⁻¹' U
  have hT : IsOpen T := χ.1.continuousOn_symm.isOpen_inter_preimage χ.1.open_target hU
  have hyT : χ.1 y' ∈ T := ⟨χ.1.map_source hχ, by
    show (χ.1.symm (χ.1 y') : S.carrier) ∈ U
    rw [show (χ.1.symm (χ.1 y') : S.carrier) = (e.1.symm z : S.carrier) from χ.1.left_inv hχ]
    exact hy⟩
  have hd : DifferentiableOn ℂ (fun w => f (χ.1.symm w)) T := fun w hw =>
    ((mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ))
      (M' := C'.Curve) w (hf _ hw.2) (((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (n := ω) χ.2)).contMDiffAt
          (χ.1.open_target.mem_nhds hw.1)).mdifferentiableAt (by simp))))
      ).differentiableWithinAt
  have hχe : ContDiffAt ℝ ∞ (fun w => χ.1 (e.1.symm w : S.carrier)) z :=
    contMDiffAt_iff_contDiffAt.1 ((C'.contMDiffAt_chart χ hχ).comp z
      ((C.contMDiffOn_symm e).contMDiffAt (e.1.open_target.mem_nhds hz)))
  refine ((((hd.analyticAt (hT.mem_nhds hyT)).contDiffAt (n := ∞)).restrict_scalars ℝ).comp z
    hχe).congr_of_eventuallyEq ?_
  filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds (χ.1.open_source.mem_nhds hχ)]
    with w hw
  exact congrArg f (χ.1.left_inv hw).symm

/-- **The homogeneous Beltrami equation** has only trivial solutions. -/
theorem eq_zero_of_beltrami_eq_zero (C C' : ComplexStructure S)
    {v : C.Curve → ℂ} (hv : IsSmoothFunction v) {k : holomorphicOneForms C.Curve}
    (h : ∀ (e : atlas ℂ C.Curve) (z : ℂ), z ∈ e.1.target → dbar v e z + conj (k.1 e z) -
      Beltrami.coefficientOf (C.change C') e z * (del v e z + k.1 e z) = 0) :
    k = 0 ∧ IsLocallyConstant v := by
  set μ := Beltrami.coefficientOf (C.change C')
  have hφ := C.isPositiveChange_change C'
  obtain ⟨a, ha1, ha, hb⟩ := Beltrami.exists_norm_coefficientOf_le hφ
  set w : Beltrami.smoothFunctions C.Curve × holomorphicOneForms C.Curve := (⟨v, hv⟩, k)
  have hmem := Beltrami.parts_sub_mem (Beltrami.isCoefficient_coefficientOf hφ) w
  have hzero : (fun e z => dbar w.1.1 e z + conj (w.2.1 e z) -
      μ e z * (del w.1.1 e z + w.2.1 e z)) = 0 := funext fun e => funext fun z => by
    by_cases hz : z ∈ e.1.target
    · exact h e z hz
    · exact (hmem e e).2.1 hz
  have hs := Beltrami.parts_eq_solution (N := LinearMap.id) (fun _ => rfl)
    (Beltrami.isCoefficient_coefficientOf hφ) ha ha1 hb w 0 hzero.symm
  rw [UniformSpace.Completion.coe_zero, map_zero] at hs
  have hn : ‖Beltrami.parts w‖ = 0 := by rw [← UniformSpace.Completion.norm_coe, hs, norm_zero]
  have hp : (Beltrami.parts w).coeff = 0 := by
    refine Beltrami.eq_zero_of_formEnergy_eq_zero (Beltrami.parts w).coeff_mem ?_
    rw [Beltrami.EnergyForm.norm_eq] at hn
    refine le_antisymm (Real.sqrt_eq_zero'.1 hn) ?_
    have h1 : 0 ≤ RCLike.re (inner ℝ (Beltrami.parts w) (Beltrami.parts w)) := inner_self_nonneg
    rw [RCLike.re_to_real] at h1
    refine h1.trans_eq ?_
    show (integralForm fun e z =>
      (Beltrami.parts w).coeff e z * conj ((Beltrami.parts w).coeff e z)).re = _
    simp only [formEnergy, Complex.mul_conj]
  refine eq_zero_of_dbar_add_conj C hv (k := k) fun e z _ => ?_
  have := congrFun (congrFun hp e) z
  simpa [w] using this

end ComplexStructure

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m} {p₀ : P}

/-- The real coefficient of a real index of a table of polar coefficients. -/
def realCoefficient {N : PointIndex S m → ℕ} (a : ∀ i, Fin (N i) → ℂ)
    (q : (Σ i, Fin (N i)) × Bool) : ℝ :=
  cond q.2 (a q.1.1 q.1.2).im (a q.1.1 q.1.2).re

/-- A sum over real indices with units is the sum with complex coefficients. -/
theorem sum_realCoefficient_mul {N : PointIndex S m → ℕ} (a : ∀ i, Fin (N i) → ℂ)
    (F : (Σ i, Fin (N i)) → ℂ) :
    ∑ q, (realCoefficient a q : ℂ) * (polarUnit q.2 * F q.1) = ∑ l, a l.1 l.2 * F l := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  simp only [realCoefficient, polarUnit, cond_true, cond_false]
  conv_rhs => rw [← Complex.re_add_im (a l.1 l.2)]
  ring

/-- **Every function on a nearby curve is a combination**: for a function regular off the points,
with polar coefficients `a`, the forms cancel and the rest is locally constant. -/
theorem PolarSystem.sum_form_eq_zero_and_eq (T : PolarSystem c p₀) {p : P} (hp : p ∈ T.base)
    {f : S.surface.carrier → ℂ}
    (hf : (c p).complexStructure.IsHolomorphicOn f (range (c p).point)ᶜ)
    {N : PointIndex S m → ℕ} (a : ∀ i, Fin (N i) → ℂ) {A : PointIndex S m → ℂ → ℂ}
    (hA : ∀ i, AnalyticAt ℂ (A i) 0)
    (hfA : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      f ((c p).coordInv i s) = (∑ k : Fin (N i), a i k * (s ^ (k.1 + 1))⁻¹) + A i s) :
    (∑ q, realCoefficient a q • T.form (polarIndex q) p) = 0 ∧
      ∃ v : S.surface.carrier → ℂ, IsLocallyConstant v ∧ ∀ y ∉ range (c p).point,
        f y = (∑ q, (realCoefficient a q : ℂ) * T.fn (polarIndex q) p y) + v y := by
  classical
  set C := (c p₀).complexStructure
  set b := realCoefficient a
  set K := ∑ q, b q • T.form (polarIndex q) p
  choose R hR hRe using fun (q : (Σ i, Fin (N i)) × Bool) i => T.expansion (polarIndex q) i
  let g : S.surface.carrier → ℂ := fun y => f y - ∑ q, (b q : ℂ) * T.fn (polarIndex q) p y
  let rest : PointIndex S m → ℂ → ℂ := fun i s => A i s - ∑ q, (b q : ℂ) * R q i (p, s)
  have hrest : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), g ((c p).coordInv i s) = rest i s := by
    intro i
    filter_upwards [hfA i, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s h1 (hs0 : s ≠ 0) hs
    have hterm : ∀ q : (Σ i, Fin (N i)) × Bool, T.fn (polarIndex q) p ((c p).coordInv i s) =
        polarUnit q.2 * (if q.1.1 = i then (s ^ (q.1.2.1 + 1))⁻¹ else 0) + R q i (p, s) :=
      fun q => by
        obtain ⟨ha, hb⟩ := hRe q i p hp s hs hs0
        split_ifs with hi
        · exact ha hi
        · rw [hb hi, mul_zero, zero_add]
    simp only [g, rest, h1, hterm, mul_add, Finset.sum_add_distrib, b,
      sum_realCoefficient_mul a fun l => if l.1 = i then (s ^ (l.2.1 + 1))⁻¹ else 0]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i
      (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj]) (by simp)]
    simp only [if_true]
    ring
  have hrestd : ∀ i, ContDiffAt ℝ ∞ (rest i) 0 := fun i =>
    (((hA i).contDiffAt (n := ∞)).restrict_scalars ℝ).sub <| ContDiffAt.sum fun q _ =>
      contDiffAt_const.mul (Beltrami.contDiffAt_slice (T := fun p s => R q i (p, s))
        ((hR q i).contDiffAt ((T.isOpen_base.prod isOpen_ball).mem_nhds
          ⟨hp, mem_ball_self T.radius_pos⟩)))
  let v : C.Curve → ℂ := fun y =>
    if hy : (y : S.surface.carrier) ∈ range (c p).point then rest hy.choose 0 else g y
  have hvoff : ∀ y : S.surface.carrier, y ∉ range (c p).point → v y = g y := fun y hy => dif_neg hy
  have hopen : IsOpen (range (c p).point)ᶜ := (finite_range _).isClosed.isOpen_compl
  -- smoothness and the defect
  have hgood : ∀ (e : atlas ℂ C.Curve) z, z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
      ContDiffAt ℝ ∞ (fun w => g (e.1.symm w)) z ∧
        wirtingerBar (fun w => g (e.1.symm w)) z + conj (K.1 e z) -
          coefficientFamily (fun p => (c p).complexStructure) p₀ p e z *
            (wirtinger (fun w => g (e.1.symm w)) z + K.1 e z) = 0 := by
    intro e z hz hy
    have hfs := C.contDiffAt_symm_of_isHolomorphicOn _ hopen hf e hz hy
    have hF := fun q : (Σ i, Fin (N i)) × Bool => T.fn_off (polarIndex q) e p z hp hz hy
    have hFs : ∀ q, ContDiffAt ℝ ∞ (fun w => T.fn (polarIndex q) p (e.1.symm w)) z := fun q =>
      Beltrami.contDiffAt_slice (T := fun p w => T.fn (polarIndex q) p (e.1.symm w)) (hF q).1
    refine ⟨hfs.sub (ContDiffAt.sum fun q _ => contDiffAt_const.mul (hFs q)), ?_⟩
    have hFd : ∀ q, DifferentiableAt ℝ (fun w => T.fn (polarIndex q) p (e.1.symm w)) z :=
      fun q => (hFs q).differentiableAt (by simp)
    obtain ⟨hs1, hs2⟩ := wirtinger_sum_mul Finset.univ (a := fun q => (b q : ℂ))
      (F := fun q w => T.fn (polarIndex q) p (e.1.symm w)) fun q _ => hFd q
    have hsd : DifferentiableAt ℝ
        (fun w => ∑ q, (b q : ℂ) * T.fn (polarIndex q) p (e.1.symm w)) z :=
      DifferentiableAt.fun_sum fun q _ => (hFd q).const_mul _
    have hfd : DifferentiableAt ℝ (fun w => f (e.1.symm w)) z := hfs.differentiableAt (by simp)
    obtain ⟨h1, h2⟩ := wirtinger_add hfd (hsd.const_mul (-1))
    rw [(wirtinger_const_mul _ hsd).1, hs1] at h1
    rw [(wirtinger_const_mul _ hsd).2, hs2] at h2
    have hfe := C.wirtingerBar_eq_of_mdifferentiableAt (c p).complexStructure e hz (hf _ hy)
    rw [show (fun w => g (e.1.symm w)) = fun w =>
      f (e.1.symm w) + -1 * ∑ q, (b q : ℂ) * T.fn (polarIndex q) p (e.1.symm w) from
        funext fun w => by simp [g, sub_eq_add_neg], h1, h2, hfe]
    simp only [K, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, Complex.real_smul, map_sum, map_mul, Complex.conj_ofReal, coefficientFamily]
    have hval : ∑ q, (b q : ℂ) * wirtingerBar (fun w => T.fn (polarIndex q) p (e.1.symm w)) z =
        ∑ q, (b q : ℂ) * conj ((T.form (polarIndex q) p).1 e z) +
          Beltrami.coefficientOf (C.change (c p).complexStructure) e z *
            (∑ q, (b q : ℂ) * wirtinger (fun w => T.fn (polarIndex q) p (e.1.symm w)) z -
              ∑ q, (b q : ℂ) * (T.form (polarIndex q) p).1 e z) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := (hF q).2
      simp only [coefficientFamily] at this
      linear_combination (b q : ℂ) * this
    linear_combination -hval
  have hnear : ∀ (e : atlas ℂ C.Curve) z, z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
      (v ∘ e.1.symm) =ᶠ[𝓝 z] fun w => g (e.1.symm w) := fun e z hz hy => by
    filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds (hopen.mem_nhds hy)] with w hw
    exact hvoff _ hw
  have hv : IsSmoothFunction v := fun e z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hy : (e.1.symm z : S.surface.carrier) ∈ range (c p).point
    · obtain ⟨i, hi⟩ := hy
      set ξ := (c p).insertion.coord i
      have hys : (e.1.symm z : S.surface.carrier) ∈ ξ.source := hi ▸ ((c p).insertion.2 i).2.1
      have hy0 : ξ (e.1.symm z : S.surface.carrier) = 0 := hi ▸ ((c p).insertion.2 i).2.2
      have hξ : ContDiffAt ℝ ∞ (fun w => ξ (e.1.symm w : S.surface.carrier)) z :=
        contMDiffAt_iff_contDiffAt.1 ((((c p).contMDiffOn_coord i).contMDiffAt
          (ξ.open_source.mem_nhds hys)).comp z
            ((C.contMDiffOn_symm e).contMDiffAt (e.1.open_target.mem_nhds hz)))
      have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 →
          g ((c p).coordInv i s) = rest i s ∧ (c p).coordInv i s ∉ range (c p).point := by
        refine eventually_nhdsWithin_iff.1 ?_
        filter_upwards [hrest i, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s hs (hs0 : s ≠ 0) hsb
        exact ⟨hs, (T.coordInv_mem i p hp s hsb).2 hs0⟩
      have h2 : ContDiffAt ℝ ∞ (rest i) ((fun w => ξ (e.1.symm w : S.surface.carrier)) z) := by
        simp only [hy0]
        exact hrestd i
      have h3 : ∀ᶠ w in 𝓝 z, ξ (e.1.symm w : S.surface.carrier) ≠ 0 →
          g ((c p).coordInv i (ξ (e.1.symm w : S.surface.carrier))) =
              rest i (ξ (e.1.symm w : S.surface.carrier)) ∧
            (c p).coordInv i (ξ (e.1.symm w : S.surface.carrier)) ∉ range (c p).point :=
        (hξ.continuousAt.tendsto.eventually (p := fun s => s ≠ 0 →
          g ((c p).coordInv i s) = rest i s ∧ (c p).coordInv i s ∉ range (c p).point)
          (by simpa only [hy0] using h1))
      refine (h2.comp z hξ).congr_of_eventuallyEq ?_
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds (ξ.open_source.mem_nhds hys),
        h3] with w hw hw'
      set x : S.surface.carrier := e.1.symm w
      show v x = rest i (ξ x)
      by_cases hx0 : ξ x = 0
      · have hxy : x = (c p).point i := by
          rw [show (c p).point i = (e.1.symm z : S.surface.carrier) from hi]
          exact ξ.injOn hw hys (hx0.trans hy0.symm)
        have hx : x ∈ range (c p).point := ⟨i, hxy.symm⟩
        rw [show v x = rest hx.choose 0 from dif_pos hx, hx0, show hx.choose = i from
          (c p).insertion.point_injective (hx.choose_spec.trans hxy)]
      · obtain ⟨hg, hn⟩ := hw' hx0
        have hxx : (c p).coordInv i (ξ x) = x := ξ.left_inv hw
        rw [hxx] at hg hn
        exact (hvoff x hn).trans hg
    · exact (hgood e z hz hy).1.congr_of_eventuallyEq (hnear e z hz hy)
  -- the equation
  set w₀ : Beltrami.smoothFunctions C.Curve × holomorphicOneForms C.Curve := (⟨v, hv⟩, K)
  have hmem := Beltrami.parts_sub_mem (Beltrami.isCoefficient_coefficientOf
    (C.isPositiveChange_change (c p).complexStructure)) w₀
  have heq : ∀ (e : atlas ℂ C.Curve) z, z ∈ e.1.target →
      (e.1.symm z : S.surface.carrier) ∉ range (c p).point →
      dbar v e z + conj (K.1 e z) - Beltrami.coefficientOf
        (C.change (c p).complexStructure) e z * (del v e z + K.1 e z) = 0 := fun e z hz hy => by
    simp only [dbar, del, indicator_of_mem hz]
    rw [(wirtinger_congr (hnear e z hz hy)).1, (wirtinger_congr (hnear e z hz hy)).2]
    exact (hgood e z hz hy).2
  obtain ⟨hK, hvc⟩ := C.eq_zero_of_beltrami_eq_zero (c p).complexStructure hv (k := K)
    fun e z hz => by
      by_cases hy : (e.1.symm z : S.surface.carrier) ∈ range (c p).point
      · have hcont : ContinuousAt (fun u => dbar v e u + conj (K.1 e u) - Beltrami.coefficientOf
            (C.change (c p).complexStructure) e u * (del v e u + K.1 e u)) z :=
          ((hmem e e).1.continuousOn.continuousAt (e.1.open_target.mem_nhds hz))
        refine tendsto_nhds_unique (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
        refine tendsto_const_nhds.congr' ?_
        have hfin : (e.1.target ∩ (fun u => (e.1.symm u : S.surface.carrier)) ⁻¹'
            range (c p).point).Finite := by
          refine Finite.of_finite_image ((finite_range (c p).point).subset ?_)
            (e.1.symm.injOn.mono inter_subset_left)
          rintro _ ⟨u, hu, rfl⟩
          exact hu.2
        filter_upwards [nhdsWithin_le_nhds (e.1.open_target.mem_nhds hz), self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((hfin.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
            fun h => h.2 rfl)] with u hut (huz : u ≠ z) hu
        exact (heq e u hut fun h => hu ⟨⟨hut, h⟩, huz⟩).symm
      · exact heq e z hz hy
  refine ⟨hK, v, hvc, fun y hy => ?_⟩
  rw [hvoff y hy]
  exact (add_sub_cancel _ _).symm

end PointedCurve

end FarTopology.ConformalBlocks

end
