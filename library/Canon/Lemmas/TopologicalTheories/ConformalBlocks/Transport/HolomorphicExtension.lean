/-
Holomorphic extension of functions on a holomorphic family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyPolar
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicFamily
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic extension of functions

On a holomorphic family of pointed curves, near each parameter, finitely many polar parts span a
complex complement of the polar parts of low order of the functions regular off the points, at
every parameter.  A family of functions whose polar parts differ from fixed ones by members of the
complement, with fixed values at one point of each component, has `∂/∂p̄` a function with polar
part in the complement and zero at those points, hence zero: the family is holomorphic in the
parameter.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.analyticAt_rest`.
* `FarTopology.ConformalBlocks.PointedCurve.PolarSystem.exists_complement`.
* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily.exists_normalisedFamilies`.
* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily.exists_holomorphicExtension`.
-/

noncomputable section

open Set Filter Metric BordismB StableMappingClass.Moduli RiemannSurface
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The sum of the powers `-(k + 1)` with given coefficients. -/
def polarValue {n : ℕ} : (Fin n → ℂ) →ₗ[ℂ] ℂ → ℂ where
  toFun a s := ∑ k, a k * (s ^ (k.1 + 1))⁻¹
  map_add' a b := funext fun s => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := funext fun s => by simp [Finset.mul_sum, mul_assoc]

/-- Evaluation of a sum of negative powers. -/
theorem polarValue_apply {n : ℕ} (a : Fin n → ℂ) (s : ℂ) :
    polarValue a s = ∑ k, a k * (s ^ (k.1 + 1))⁻¹ :=
  rfl

/-- Off zero a sum of negative powers is holomorphic. -/
theorem differentiableAt_polarValue {n : ℕ} (a : Fin n → ℂ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (polarValue a) s :=
  show DifferentiableAt ℂ (fun s => ∑ k, a k * (s ^ (k.1 + 1))⁻¹) s from
    DifferentiableAt.fun_sum fun k _ =>
    ((differentiableAt_fun_id.fun_pow (k.1 + 1)).fun_inv (pow_ne_zero _ hs)).const_mul (a k)

/-- The composite of a function holomorphic off the points with an inverse coordinate is
holomorphic near, and off, zero. -/
theorem eventually_differentiableAt_comp_coordInv (c : PointedCurve S m) {f : S.surface.carrier → ℂ}
    (hf : c.complexStructure.IsHolomorphicOn f (range c.point)ᶜ) (i : PointIndex S m) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun s => f (c.coordInv i s)) s := by
  set ξ := c.insertion.coord i
  obtain ⟨hξ, hsrc, hzero⟩ := c.insertion.2 i
  have h0 : (0 : ℂ) ∈ ξ.target := hzero ▸ ξ.map_source hsrc
  have hoff : ∀ᶠ s in 𝓝[≠] (0 : ℂ), c.coordInv i s ∉ range c.point := by
    have hne : ∀ j, ∀ᶠ s in 𝓝[≠] (0 : ℂ), c.coordInv i s ≠ c.point j := fun j => by
      by_cases hji : j = i
      · subst hji
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ξ.open_target.mem_nhds h0)]
          with s (hs0 : s ≠ 0) hs he
        refine hs0 ?_
        rw [← ξ.right_inv hs, show ξ.symm s = c.point j from he]
        exact hzero
      · refine nhdsWithin_le_nhds ((ξ.continuousAt_symm h0).eventually_ne ?_)
        rw [show ξ.symm 0 = c.point i from c.coordInv_zero i]
        exact fun he => hji (c.insertion.point_injective he).symm
    filter_upwards [eventually_all.2 hne] with s hs
    rintro ⟨j, hj⟩
    exact hs j hj.symm
  filter_upwards [hoff, nhdsWithin_le_nhds (ξ.open_target.mem_nhds h0)] with s hs hst
  exact mdifferentiableAt_iff_differentiableAt.1 <| MDifferentiableAt.comp (I' := 𝓘(ℂ))
    (M' := c.complexStructure.Curve) s (hf _ hs)
    (((contMDiffOn_symm_of_mem_maximalAtlas hξ).contMDiffAt
      (ξ.open_target.mem_nhds hst)).mdifferentiableAt (by simp))

/-- **The rest of a polar part is analytic**: continuity at the point is enough. -/
theorem analyticAt_rest (c : PointedCurve S m) {f : S.surface.carrier → ℂ}
    (hf : c.complexStructure.IsHolomorphicOn f (range c.point)ᶜ) {i : PointIndex S m}
    {Q : ℂ → ℂ} (hQ : ∀ s ≠ 0, DifferentiableAt ℂ Q s)
    {R : ℂ → ℂ} (hR : ContinuousAt R 0)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f (c.coordInv i s) = Q s + R s) :
    AnalyticAt ℂ R 0 := by
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hR
  filter_upwards [eventually_differentiableAt_comp_coordInv c hf i, self_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.2 h] with s hs (hs0 : s ≠ 0) hev
  refine (hs.fun_sub (hQ s hs0)).congr_of_eventuallyEq ?_
  rw [isOpen_compl_singleton.nhdsWithin_eq hs0] at hev
  filter_upwards [hev] with u hu
  rw [hu, add_sub_cancel_left]

section System

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → PointedCurve S m} {p₀ : P}

/-- The form of the combination of corrected monomials with a table of coefficients. -/
def PolarSystem.tableForm (T : PolarSystem c p₀) {N : PointIndex S m → ℕ} (p : P) :
    (∀ i, Fin (N i) → ℂ) →ₗ[ℝ] holomorphicOneForms (c p₀).complexStructure.Curve where
  toFun a := ∑ q, realCoefficient a q • T.form (polarIndex q) p
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_smul]
    congr 1
    rcases q with ⟨l, _ | _⟩ <;> simp [realCoefficient]
  map_smul' t a := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul]
    congr 1
    rcases q with ⟨l, _ | _⟩ <;> simp [realCoefficient]

/-- The combination of corrected monomials with a table of coefficients. -/
def PolarSystem.tableFn (T : PolarSystem c p₀) {N : PointIndex S m → ℕ} (p : P)
    (a : ∀ i, Fin (N i) → ℂ) (y : S.surface.carrier) : ℂ :=
  ∑ q, (realCoefficient a q : ℂ) * T.fn (polarIndex q) p y

/-- **The expansion of a combination**: the table and a smooth rest. -/
theorem PolarSystem.exists_tableFn_rest (T : PolarSystem c p₀) (N : PointIndex S m → ℕ)
    (i : PointIndex S m) :
    ∃ R : (Σ j, Fin (N j)) × Bool → P × ℂ → ℂ,
      (∀ q, ContDiffOn ℝ ∞ (R q) (T.base ×ˢ ball 0 T.radius)) ∧
      ∀ p ∈ T.base, ∀ s ∈ ball (0 : ℂ) T.radius, s ≠ 0 → ∀ a : ∀ j, Fin (N j) → ℂ,
        T.tableFn p a ((c p).coordInv i s) =
          polarValue (a i) s + ∑ q, (realCoefficient a q : ℂ) * R q (p, s) := by
  classical
  choose R hR hRe using fun q : (Σ j, Fin (N j)) × Bool => T.expansion (polarIndex q) i
  refine ⟨R, hR, fun p hp s hs hs0 a => ?_⟩
  have hterm : ∀ q : (Σ j, Fin (N j)) × Bool, T.fn (polarIndex q) p ((c p).coordInv i s) =
      polarUnit q.2 * (if q.1.1 = i then (s ^ (q.1.2.1 + 1))⁻¹ else 0) + R q (p, s) := fun q => by
    obtain ⟨ha, hb⟩ := hRe q p hp s hs hs0
    split_ifs with hi
    · exact ha hi
    · rw [hb hi, mul_zero, zero_add]
  simp only [tableFn, hterm, mul_add, Finset.sum_add_distrib,
    sum_realCoefficient_mul a fun l => if l.1 = i then (s ^ (l.2.1 + 1))⁻¹ else 0]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single i
    (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj]) (by simp)]
  exact Finset.sum_congr rfl fun k _ => by rw [if_pos rfl]

/-- **A combination with vanishing form is holomorphic** off the points. -/
theorem PolarSystem.isHolomorphicOn_tableFn (T : PolarSystem c p₀) {p : P} (hp : p ∈ T.base)
    {N : PointIndex S m → ℕ} {a : ∀ i, Fin (N i) → ℂ} (ha : T.tableForm p a = 0) :
    (c p).complexStructure.IsHolomorphicOn (T.tableFn p a) (range (c p).point)ᶜ := by
  classical
  intro y hy
  set C := (c p₀).complexStructure
  set e : atlas ℂ C.Curve := ⟨_, chart_mem_atlas ℂ (M := C.Curve) y⟩
  have hye : y ∈ e.1.source := mem_chart_source ℂ (M := C.Curve) y
  have hy' : (e.1.symm (e.1 y) : S.surface.carrier) = y := e.1.left_inv hye
  set z := e.1 y
  have hF := fun q : (Σ i, Fin (N i)) × Bool => T.fn_off (polarIndex q) e p z hp
    (e.1.map_source hye) (by rw [hy']; exact hy)
  have hFd : ∀ q, DifferentiableAt ℝ (fun w => T.fn (polarIndex q) p (e.1.symm w)) z := fun q =>
    (Beltrami.contDiffAt_slice (T := fun p w => T.fn (polarIndex q) p (e.1.symm w))
      (hF q).1).differentiableAt (by simp)
  obtain ⟨hs1, hs2⟩ := wirtinger_sum_mul Finset.univ (a := fun q => (realCoefficient a q : ℂ))
    (F := fun q w => T.fn (polarIndex q) p (e.1.symm w)) fun q _ => hFd q
  have h := C.mdifferentiableAt_of_wirtingerBar_eq (c p).complexStructure (f := T.tableFn p a) e
    (e.1.map_source hye) (DifferentiableAt.fun_sum fun q _ => (hFd q).const_mul _) (by
      show wirtingerBar (fun w => ∑ q, _ * T.fn (polarIndex q) p (e.1.symm w)) z =
        _ * wirtinger (fun w => ∑ q, _ * T.fn (polarIndex q) p (e.1.symm w)) z
      rw [hs1, hs2, ← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hform := congrArg (fun k : holomorphicOneForms C.Curve => k.1 e z)
        (show ∑ q, realCoefficient a q • T.form (polarIndex q) p = 0 from ha)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        Complex.real_smul, ZeroMemClass.coe_zero, Pi.zero_apply] at hform
      calc _ = ∑ q, (conj ((realCoefficient a q : ℂ) * (T.form (polarIndex q) p).1 e z) -
            coefficientFamily (fun p => (c p).complexStructure) p₀ p e z *
              ((realCoefficient a q : ℂ) * (T.form (polarIndex q) p).1 e z)) :=
            Finset.sum_congr rfl fun q _ => by
              rw [map_mul, Complex.conj_ofReal]
              simp only [coefficientFamily]
              have := (hF q).2
              simp only [coefficientFamily] at this
              linear_combination (realCoefficient a q : ℂ) * this
        _ = 0 := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.mul_sum, hform, map_zero, mul_zero,
              sub_zero])
  rwa [hy'] at h

/-- **A complex complement** to the low polar parts of the functions of the central curve. -/
theorem PolarSystem.exists_complement (T : PolarSystem c p₀) :
    ∃ (d r : ℕ) (e : (Fin r → ℂ) →ₗ[ℂ] PointIndex S m → Fin d → ℂ),
      Function.Bijective fun x => T.tableForm (N := fun _ => d) p₀ (e x) := by
  classical
  obtain ⟨d, hd⟩ := T.exists_form_eq
  let K := T.tableForm (N := fun _ => d) p₀
  have hI : ∀ x, K x = 0 → K (Complex.I • x) = 0 := fun x hx => by
    have hhol := T.isHolomorphicOn_tableFn T.mem_base hx
    choose R hR hRe using fun i => T.exists_tableFn_rest (fun _ => d) i
    set rest : PointIndex S m → ℂ → ℂ := fun i s =>
      ∑ q, (realCoefficient x q : ℂ) * R i q (p₀, s)
    have hrest : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        T.tableFn p₀ x ((c p₀).coordInv i s) = polarValue (x i) s + rest i s := fun i => by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) T.radius_pos), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      exact hRe i p₀ T.mem_base s hs hs0 x
    have han : ∀ i, AnalyticAt ℂ (fun s => Complex.I * rest i s) 0 := fun i =>
      analyticAt_const.mul (analyticAt_rest _ hhol (fun s => differentiableAt_polarValue _) (tendsto_finsetSum _ fun q _ =>
        continuousAt_const.mul (((hR i q).continuousOn.continuousAt
          ((T.isOpen_base.prod isOpen_ball).mem_nhds
            ⟨T.mem_base, mem_ball_self T.radius_pos⟩)).comp
          (continuousAt_const.prodMk continuousAt_id))) (hrest i))
    exact (T.sum_form_eq_zero_and_eq T.mem_base (f := fun y => Complex.I * T.tableFn p₀ x y)
      (fun y hy => (hhol y hy).const_smul Complex.I) (N := fun _ => d) (Complex.I • x) han
      fun i => by
        filter_upwards [hrest i] with s hs
        rw [hs]
        simp only [polarValue, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum, mul_add]).1
  let W : Submodule ℂ (PointIndex S m → Fin d → ℂ) :=
    { carrier := {x | K x = 0}
      zero_mem' := map_zero K
      add_mem' := fun {x y} hx hy => show K (x + y) = 0 by
        rw [map_add, show K x = 0 from hx, show K y = 0 from hy, add_zero]
      smul_mem' := fun a x hx => show K (a • x) = 0 by
        have e : a • x = a.re • x + a.im • (Complex.I • x) := by
          conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul]
          rfl
        rw [e, map_add, map_smul, map_smul, show K x = 0 from hx, hI x hx, smul_zero, smul_zero,
          add_zero] }
  obtain ⟨E, hE⟩ := W.exists_isCompl
  let B := Module.finBasis ℂ E
  refine ⟨d, Module.finrank ℂ E, E.subtype ∘ₗ B.equivFun.symm.toLinearMap, fun x y hxy => ?_,
    fun k => ?_⟩
  · apply B.equivFun.symm.injective
    apply Subtype.ext
    refine sub_eq_zero.1 ((Submodule.disjoint_def.1 hE.disjoint) _ ?_
      (E.sub_mem (B.equivFun.symm x).2 (B.equivFun.symm y).2))
    show K (_ - _) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  · obtain ⟨b, hb⟩ := hd k
    let a : PointIndex S m → Fin d → ℂ := fun i l => ⟨b (⟨i, l⟩, false), b (⟨i, l⟩, true)⟩
    have hab : realCoefficient (N := fun _ => d) a = b := funext fun q => by
      rcases q with ⟨⟨i, l⟩, _ | _⟩ <;> simp [realCoefficient, a]
    obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.1
      (hE.codisjoint.eq_top ▸ Submodule.mem_top : a ∈ W ⊔ E)
    refine ⟨B.equivFun ⟨v, hv⟩, ?_⟩
    show K (E.subtype (B.equivFun.symm (B.equivFun ⟨v, hv⟩))) = k
    rw [LinearEquiv.symm_apply_apply, Submodule.subtype_apply]
    have : K a = k := by
      show ∑ q, realCoefficient a q • _ = _
      rw [hab]
      exact hb
    rw [← this, ← hwv, map_add, show K w = 0 from hw, zero_add]

end System

variable {C₀ : ComplexStructure S.surface} {c : ℂ → PointedCurve S m} {U : Set ℂ}

/-- A base map: one point off the points in each component. -/
theorem IsHolomorphicFamily.exists_baseMap (hc : IsHolomorphicFamily c C₀ U) {p : ℂ} (hp : p ∈ U) :
    ∃ b : S.surface.carrier → S.surface.carrier, IsLocallyConstant b ∧
      (∀ y, b y ∈ connectedComponent y) ∧ (∀ y, b (b y) = b y) ∧
      ∀ y, ∀ q ∈ U, b y ∉ range (c q).point := by
  have : LocallyConnectedSpace (c p).complexStructure.Curve :=
    ChartedSpace.locallyConnectedSpace ℂ _
  have hopen : ∀ y : S.surface.carrier, IsOpen (connectedComponent y) := fun y =>
    isOpen_connectedComponent (α := (c p).complexStructure.Curve)
  have hne : ∀ y : S.surface.carrier, ∃ x ∈ connectedComponent y, x ∉ range (c p).point := by
    intro y
    obtain ⟨i, hi⟩ := (c p).exists_point_mem y
    obtain ⟨V, -, hpV, r, hr, hdisc⟩ := hc.isSmoothFamily.exists_punctured_discs p
    have h0 := (hdisc p hpV i 0 (mem_ball_self hr)).2.1.continuousAt
    have hci : ContinuousAt ((c p).coordInv i) 0 :=
      h0.comp (f := fun s : ℂ => (p, s)) (Continuous.prodMk_right p).continuousAt
    have hev : ∀ᶠ s in 𝓝 (0 : ℂ), (c p).coordInv i s ∈ connectedComponent y :=
      hci.preimage_mem_nhds ((hopen y).mem_nhds (by rw [coordInv_zero]; exact hi))
    obtain ⟨s, ⟨hs, hsr⟩, hs0⟩ :=
      (((hev.and (ball_mem_nhds (0 : ℂ) hr)).filter_mono (nhdsWithin_le_nhds
        (s := {(0 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
    exact ⟨_, hs, (hdisc p hpV i s hsr).2.2 hs0⟩
  choose x hx hxp using fun K : ConnectedComponents S.surface.carrier => hne K.out
  let b : S.surface.carrier → S.surface.carrier := fun y => x (y : ConnectedComponents _)
  have hmem : ∀ y, b y ∈ connectedComponent y := fun y => by
    have h := hx (y : ConnectedComponents _)
    rwa [← connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1
      (Quotient.out_eq (y : ConnectedComponents S.surface.carrier)))] at h
  refine ⟨b, (IsLocallyConstant.iff_exists_open _).2 fun y =>
    ⟨connectedComponent y, hopen y, mem_connectedComponent, fun y' hy' => ?_⟩, hmem,
    fun y => ?_, fun y q hq => by rw [hc.range_point_eq hq hp]; exact hxp _⟩
  · simp only [b, ConnectedComponents.coe_eq_coe'.2 hy']
  · simp only [b]
    rw [ConnectedComponents.coe_eq_coe'.2 (hmem y)]

/-- Near each point a base map takes one value, at every parameter. -/
theorem PolarSystem.base_coordInv_eq {p₀ : ℂ} (T : PolarSystem c p₀)
    (hc : IsHolomorphicFamily c C₀ U) (hp₀ : p₀ ∈ U)
    {b : S.surface.carrier → S.surface.carrier} (hb : IsLocallyConstant b) {q : ℂ}
    (hqT : q ∈ T.base) (hqU : q ∈ U) (i : PointIndex S m) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) T.radius) : b ((c q).coordInv i s) = b ((c p₀).point i) := by
  have hcont : ContinuousOn ((c q).coordInv i) (ball 0 T.radius) :=
    (T.contMDiffOn_coordInv i).continuousOn.comp (f := fun s : ℂ => (q, s))
      (Continuous.prodMk_right q).continuousOn fun u hu => ⟨hqT, hu⟩
  rw [← hc.point_eq q hqU p₀ hp₀, ← coordInv_zero]
  exact hb.apply_eq_of_isPreconnected ((convex_ball _ _).isPreconnected.image _ hcont)
    (mem_image_of_mem _ hs) (mem_image_of_mem _ (mem_ball_self T.radius_pos))

/-- **Normalisation**: subtracting the values at the base points keeps a family of functions. -/
theorem IsFunctionFamily.normalise {p₀ : ℂ} (T : PolarSystem c p₀) {V : Set ℂ} (hV : IsOpen V)
    (hVT : V ⊆ T.base) (hVU : V ⊆ U) (hp₀ : p₀ ∈ U) (hc : IsHolomorphicFamily c C₀ U)
    {N : PointIndex S m → ℕ} {f : ℂ → S.surface.carrier → ℂ}
    (hf : IsFunctionFamily c V N f) {b : S.surface.carrier → S.surface.carrier}
    (hb : IsLocallyConstant b) (hbp : ∀ y, ∀ q ∈ U, b y ∉ range (c q).point)
    (w : S.surface.carrier → ℂ) :
    IsFunctionFamily c V N fun q y => f q y - f q (b y) + w (b y) := by
  have hcv : ∀ y₀, ContDiffOn ℝ ∞ (fun q => f q (b y₀) - w (b y₀)) V := fun y₀ =>
    (contMDiffOn_iff_contDiffOn.1 (hf.contMDiffOn.comp
      (f := fun q : ℂ => (q, b y₀)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        fun q hq => ⟨hq, hbp y₀ q (hVU hq)⟩)).sub contDiffOn_const
  refine ⟨fun a ha => ?_, fun p hp y hy => ?_, fun i => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 := hf.contMDiffOn.contMDiffAt
      ((hc.isSmoothFamily.isOpen_compl_points hV).mem_nhds ha)
    have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun a : ℂ × S.surface.carrier => f a.1 (b a.2) - w (b a.2)) a := by
      refine ((contMDiffAt_iff_contDiffAt.2 ((hcv a.2).contDiffAt (hV.mem_nhds ha.1))).comp a
        contMDiffAt_fst).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((hb.isOpen_fiber (b a.2)).mem_nhds rfl)] with x (hx : b x.2 = b a.2)
      simp only [Function.comp_apply, hx]
    exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp only; exact sub_add _ _ _)
  · refine (((hf.isHolomorphicOn p hp y hy).sub
      (mdifferentiableAt_const (c := f p (b y)))).add
        (mdifferentiableAt_const (c := w (b y)))).congr_of_eventuallyEq ?_
    filter_upwards [(hb.isOpen_fiber (b y)).mem_nhds rfl] with x (hx : b x = b y)
    show f p x - f p (b x) + w (b x) = f p x - f p (b y) + w (b y)
    rw [hx]
  · obtain ⟨r, hr, H, hH, hHd, hfH⟩ := hf.expansion i
    have hball : ball (0 : ℂ) (min r T.radius) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
    set C : ℂ → ℂ := fun q => f q (b ((c p₀).point i)) - w (b ((c p₀).point i))
    refine ⟨min r T.radius, lt_min hr T.radius_pos, fun a => H a - a.2 ^ N i * C a.1,
      (hH.mono (prod_mono_right hball)).sub ((contDiffOn_snd.pow _).mul
        ((hcv _).comp contDiffOn_fst fun a ha => ha.1)),
      fun p hp => ((hHd p hp).mono hball).sub
        ((differentiableOn_id.fun_pow (N i)).mul_const (C p)), fun p hp s hs hs0 => ?_⟩
    show f p ((c p).coordInv i s) - f p (b ((c p).coordInv i s)) + w (b ((c p).coordInv i s)) = _
    rw [T.base_coordInv_eq hc hp₀ hb (hVT hp) (hVU hp) i
      (ball_subset_ball (min_le_right _ _) hs), hfH p hp s (hball hs) hs0]
    field_simp [pow_ne_zero (N i) hs0]
    ring

/-- **Normalised families are holomorphic in the parameter.**  Near every parameter, for every
table of coefficients `a` of orders at most `N ≥ d` and all values `w`, a family of functions has
the polar parts `a` corrected by members `e (β q)` of a fixed finite dimensional space, `β`
holomorphic, and is holomorphic in the parameter; where `w` is a function with polar parts `a` it
is the member of the family. -/
theorem IsHolomorphicFamily.exists_normalisedFamilies (hc : IsHolomorphicFamily c C₀ U) {p₀ : ℂ}
    (hp₀ : p₀ ∈ U) :
    ∃ (d r : ℕ) (e : (Fin r → ℂ) →ₗ[ℂ] PointIndex S m → Fin d → ℂ) (V : Set ℂ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∀ N : PointIndex S m → ℕ, (∀ i, d ≤ N i) →
        ∀ (a : ∀ i, Fin (N i) → ℂ) (w : S.surface.carrier → ℂ),
        ∃ (F : ℂ → S.surface.carrier → ℂ) (β : ℂ → Fin r → ℂ),
          IsFunctionFamily c V N F ∧ IsHolomorphicInParameter c V F ∧ DifferentiableOn ℂ β V ∧
          (∀ q ∈ V, ∀ i, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
            F q ((c q).coordInv i s) = polarValue (a i) s + polarValue (e (β q) i) s + A s) ∧
          ∀ p ∈ V, (c p).complexStructure.IsHolomorphicOn w (range (c p).point)ᶜ →
            (∀ i, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
              w ((c p).coordInv i s) = polarValue (a i) s + A s) →
            EqOn (F p) w (range (c p).point)ᶜ := by
  classical
  obtain ⟨T⟩ := nonempty_polarSystem hc.isSmoothFamily p₀
  obtain ⟨b, hb, hbc, hbb, hbp⟩ := hc.exists_baseMap hp₀
  obtain ⟨d, r, e, he⟩ := T.exists_complement
  let K : ℂ → (Fin r → ℂ) →ₗ[ℝ] holomorphicOneForms (c p₀).complexStructure.Curve := fun q =>
    T.tableForm q ∘ₗ e.restrictScalars ℝ
  let ψ := (LinearEquiv.ofBijective (K p₀) he).symm
  let M : ℂ → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) := fun q =>
    LinearMap.toContinuousLinearMap (ψ.toLinearMap ∘ₗ K q)
  let B := Module.finBasis ℝ (Fin r → ℂ)
  have hψ : ∀ j, ContDiffOn ℝ ∞ (fun q => ψ (T.form j q)) T.base := fun j =>
    (ContDiffOn.sum fun l (_ : l ∈ Finset.univ) =>
      (T.contDiffOn_form j (B.coord l ∘ₗ ψ.toLinearMap)).smul_const (B l)).congr
      fun q _ => (B.sum_repr (ψ (T.form j q))).symm
  let L : (PointIndex S m → Fin d → ℂ) → (Σ _ : PointIndex S m, Fin d) × Bool → ℝ :=
    fun x => realCoefficient (N := fun _ => d) x
  have hL : ∀ l, ContDiff ℝ ∞ fun x : Fin r → ℂ => L (e x) l := fun l => by
    have hd := (contDiff_apply_apply ℝ ℂ l.1.1 l.1.2 (n := ∞)).comp
      (LinearMap.toContinuousLinearMap (e.restrictScalars ℝ)).contDiff
    rcases l with ⟨l, _ | _⟩
    · exact Complex.reCLM.contDiff.comp hd
    · exact Complex.imCLM.contDiff.comp hd
  have hM : ContDiffOn ℝ ∞ M T.base := contDiffOn_clm_apply.2 fun x =>
    (ContDiffOn.sum (s := Finset.univ) fun l _ =>
      (hψ (polarIndex l)).const_smul (L (e x) l)).congr fun q _ => by
        simp [M, K, L, PolarSystem.tableForm, map_sum, map_smul]
  have hM₀ : M p₀ = 1 := ContinuousLinearMap.ext fun x =>
    (LinearEquiv.ofBijective (K p₀) he).symm_apply_apply x
  set V : Set ℂ := (T.base ∩ U) ∩ M ⁻¹' {A | IsUnit A}
  have hV : IsOpen V := (hM.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (T.isOpen_base.inter hc.isOpen) Units.isOpen
  have hVT : V ⊆ T.base := fun q hq => hq.1.1
  have hVU : V ⊆ U := fun q hq => hq.1.2
  have hcV := hc.mono hV hVU
  refine ⟨d, r, e, V, hV,
    ⟨⟨T.mem_base, hp₀⟩, show IsUnit (M p₀) by rw [hM₀]; exact isUnit_one⟩, hVU,
    fun N hN a w => ?_⟩
  let β : ℂ → Fin r → ℂ := fun q => -Ring.inverse (M q) (ψ (T.tableForm q a))
  have hβ : ContDiffOn ℝ ∞ β V := by
    refine ((ContDiffOn.clm_apply (fun q hq => ((Beltrami.contDiffAt_inverse_of_isUnit hq.2).comp q
      (hM.contDiffAt (T.isOpen_base.mem_nhds (hVT hq)))).contDiffWithinAt) ?_)).neg
    refine (ContDiffOn.sum (s := Finset.univ) fun l _ =>
      ((hψ (polarIndex l)).mono hVT).const_smul (realCoefficient a l)).congr fun q _ => ?_
    simp [PolarSystem.tableForm, map_sum, map_smul]
  have hform : ∀ q ∈ V, T.tableForm q a + T.tableForm q (e (β q)) = 0 := fun q hq => by
    refine ψ.injective ?_
    have h1 : M q (Ring.inverse (M q) (ψ (T.tableForm q a))) = ψ (T.tableForm q a) := by
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hq.2, one_apply_eq_self]
    show ψ (_ + K q (β q)) = ψ 0
    rw [map_zero, map_add, show ψ (K q (β q)) = M q (β q) from rfl]
    simp only [β, map_neg, h1, add_neg_cancel]
  let f : ℂ → S.surface.carrier → ℂ := fun q y => T.tableFn q a y + T.tableFn q (e (β q)) y
  have hf : IsFunctionFamily c V N f := by
    have h := T.isFunctionFamily hV hVT (N := N)
      (A := (Σ i, Fin (N i)) × Bool ⊕ (Σ _ : PointIndex S m, Fin d) × Bool)
      (Sum.elim polarIndex polarIndex)
      (Sum.rec (fun l => l.1.2.2) fun l => l.1.2.2.trans_le (hN l.1.1))
      (b := fun q => Sum.elim (realCoefficient a) (L (e (β q))))
      (Sum.rec (fun l => contDiffOn_const) fun l => (hL l).comp_contDiffOn hβ)
      (fun q hq => by rw [Fintype.sum_sum_type]; exact hform q hq) (v := fun _ => 0)
      (IsLocallyConstant.const _)
    convert h using 3
    simp only [add_zero, Fintype.sum_sum_type]
    rfl
  set F : ℂ → S.surface.carrier → ℂ := fun q y => f q y - f q (b y) + w (b y)
  have hF : IsFunctionFamily c V N F := hf.normalise T hV hVT hVU hp₀ hc hb hbp w
  choose R₁ hR₁ hR₁e using T.exists_tableFn_rest N
  choose R₂ hR₂ hR₂e using T.exists_tableFn_rest fun _ => d
  let R : PointIndex S m → ℂ × ℂ → ℂ := fun i u =>
    (∑ l, (realCoefficient a l : ℂ) * R₁ i l u) + (∑ l, (L (e (β u.1)) l : ℂ) * R₂ i l u) -
      (f u.1 (b ((c p₀).point i)) - w (b ((c p₀).point i)))
  have hR : ∀ i, ContDiffOn ℝ ∞ (R i) (V ×ˢ ball 0 T.radius) := fun i => by
    refine ((ContDiffOn.sum fun l _ => contDiffOn_const.mul
      ((hR₁ i l).mono (prod_mono hVT Subset.rfl))).add (ContDiffOn.sum fun l _ =>
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (((hL l).comp_contDiffOn hβ).comp
          contDiffOn_fst fun u hu => hu.1)).mul ((hR₂ i l).mono (prod_mono hVT Subset.rfl)))).sub ?_
    refine ContDiffOn.sub ?_ contDiffOn_const
    exact (contMDiffOn_iff_contDiffOn.1 (hf.contMDiffOn.comp
      (f := fun q : ℂ => (q, b ((c p₀).point i))) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        fun q hq => ⟨hq, hbp _ q (hVU hq)⟩)).comp contDiffOn_fst fun u hu => hu.1
  have hFR : ∀ q ∈ V, ∀ i, ∀ s ∈ ball (0 : ℂ) T.radius, s ≠ 0 → F q ((c q).coordInv i s) =
      polarValue (a i) s + polarValue (e (β q) i) s + R i (q, s) := fun q hq i s hs hs0 => by
    show f q _ - f q (b _) + w (b _) = _
    rw [T.base_coordInv_eq hc hp₀ hb (hVT hq) (hVU hq) i hs]
    simp only [f, R, L, hR₁e i q (hVT hq) s hs hs0, hR₂e i q (hVT hq) s hs hs0]
    ring
  -- the derivative in the parameter
  have key : ∀ p ∈ V, DifferentiableAt ℂ β p ∧
      ∀ y ∉ range (c p).point, wirtingerBar (fun q => F q y) p = 0 := by
    intro p hp
    set D : S.surface.carrier → ℂ := fun y => wirtingerBar (fun q => F q y) p
    set x : Fin r → ℂ :=
      (2 : ℂ)⁻¹ • (fderiv ℝ β p 1 + Complex.I • fderiv ℝ β p Complex.I)
    have hD := hF.isHolomorphicOn_paramDbar hcV hp
    let A : PointIndex S m → ℂ → ℂ := fun i s => wirtingerBar (fun q => R i (q, s)) p
    have hAc : ∀ i, ContinuousAt (A i) 0 := fun i => by
      have hW : IsOpen (V ×ˢ ball (0 : ℂ) T.radius) := hV.prod isOpen_ball
      have h := Beltrami.contDiffOn_wirtinger_param (T := fun s q => R i (q, s))
        (W := Prod.swap ⁻¹' (V ×ˢ ball (0 : ℂ) T.radius)) (hW.preimage continuous_swap)
        ((hR i).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun u hu => hu)
      exact ((h.2.contDiffAt ((hW.preimage continuous_swap).mem_nhds
        (show Prod.swap ((0 : ℂ), p) ∈ V ×ˢ ball (0 : ℂ) T.radius from
          ⟨hp, mem_ball_self T.radius_pos⟩))).comp 0
        (f := fun s : ℂ => (s, p)) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
    have hDe : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        D ((c p).coordInv i s) = polarValue (e x i) s + A i s := fun i => by
      filter_upwards [hF.eventually_paramDbar_coordInv hcV hp i, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) T.radius_pos)] with s h1 (hs0 : s ≠ 0) hs
      let Λ : (Fin r → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
        (LinearMap.proj s ∘ₗ polarValue ∘ₗ LinearMap.proj i ∘ₗ e)
      have hev : (fun q => F q ((c q).coordInv i s)) =ᶠ[𝓝 p]
          fun q => (polarValue (a i) s + Λ (β q)) + R i (q, s) :=
        eventually_of_mem (hV.mem_nhds hp) fun q hq => hFR q hq i s hs hs0
      have hβd : HasFDerivAt (fun q => polarValue (a i) s + Λ (β q))
          ((Λ.restrictScalars ℝ).comp (fderiv ℝ β p)) p :=
        (((Λ.restrictScalars ℝ).hasFDerivAt.comp p
          ((hβ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)).const_add _
      have hRd : DifferentiableAt ℝ (fun q => R i (q, s)) p :=
        (((hR i).contDiffAt ((hV.prod isOpen_ball).mem_nhds (show (p, s) ∈ V ×ˢ ball (0 : ℂ) T.radius
          from ⟨hp, hs⟩))).comp p (f := fun q : ℂ => (q, s))
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      show wirtingerBar (fun q => F q ((c p).coordInv i s)) p = _
      rw [h1, (wirtinger_congr hev).2, (wirtinger_add hβd.differentiableAt hRd).2]
      congr 1
      show _ = Λ x
      simp only [wirtingerBar, hβd.fderiv, x, map_smul, map_add, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
      ring
    obtain ⟨hK0, v, hv, hDv⟩ := T.sum_form_eq_zero_and_eq (hVT hp) hD (N := fun _ => d) (e x)
      (A := A) (fun i => analyticAt_rest _ hD (fun s => differentiableAt_polarValue _) (hAc i)
        (hDe i)) hDe
    have hx : x = 0 := by
      have h1 : M p x = 0 := by
        show ψ (K p x) = 0
        rw [show K p x = 0 from hK0, map_zero]
      have h2 : Ring.inverse (M p) (M p x) = x := by
        rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hp.2, one_apply_eq_self]
      rw [← h2, h1, map_zero]
    have hβd : DifferentiableAt ℝ β p := (hβ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
    refine ⟨differentiableAt_pi.2 fun l => differentiableAt_of_wirtingerBar_eq_zero
      (differentiableAt_pi.1 hβd l) ?_, fun y hy => ?_⟩
    · rw [wirtingerBar, fderiv_apply hβd l]
      simpa [x, ← mul_add] using congrFun hx l
    · have hDv' : ∀ y ∉ range (c p).point, D y = v y := fun y hy => by
        rw [show D y = _ from hDv y hy]
        simp [hx, realCoefficient]
      have hyb : v y = v (b y) := hv.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        mem_connectedComponent (hbc y)
      show D y = 0
      rw [hDv' y hy, hyb, ← hDv' _ (hbp y p (hVU hp))]
      show wirtingerBar (fun q => F q (b y)) p = 0
      simp only [F, hbb, sub_self, zero_add]
      exact (wirtinger_of_differentiableAt (differentiableAt_const _)).2
  refine ⟨F, β, hF, fun p hp y hy => ?_, fun p hp => (key p hp).1.differentiableWithinAt,
    fun q hq i => ?_, fun p hp hw hwa => ?_⟩
  · refine differentiableAt_of_wirtingerBar_eq_zero ?_ ((key p hp).2 y hy)
    exact (contMDiffAt_iff_contDiffAt.1 ((hF.contMDiffAt_off hcV hp hy).comp p
      (f := fun q : ℂ => (q, y)) (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt
        (by simp)
  · have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F q ((c q).coordInv i s) =
        polarValue (a i) s + polarValue (e (β q) i) s + R i (q, s) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) T.radius_pos)] with s (hs0 : s ≠ 0) hs
        using hFR q hq i s hs hs0
    refine ⟨fun s => R i (q, s), analyticAt_rest _ (hF.isHolomorphicOn q hq)
      (fun s hs => (differentiableAt_polarValue _ hs).fun_add (differentiableAt_polarValue _ hs))
      ?_ hev, hev⟩
    exact ((hR i).continuousOn.comp (f := fun s : ℂ => (q, s))
      (Continuous.prodMk_right q).continuousOn fun s hs => ⟨hq, hs⟩).continuousAt
        (ball_mem_nhds 0 T.radius_pos)
  · choose A hA hAe using hwa
    obtain ⟨hK0, v, hv, hwv⟩ := T.sum_form_eq_zero_and_eq (hVT hp) hw a hA hAe
    have hβ0 : β p = 0 := by
      simp only [β, show T.tableForm p a = 0 from hK0, map_zero, neg_zero]
    have hfp : ∀ y ∉ range (c p).point, f p y = w y - v y := fun y hy => by
      simp [f, hβ0, PolarSystem.tableFn, realCoefficient, hwv y hy]
    intro y hy
    show f p y - f p (b y) + w (b y) = w y
    rw [hfp y hy, hfp _ (hbp y p (hVU hp)), hv.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent (hbc y)]
    exact eq_sub_iff_add_eq.1 (sub_sub_sub_cancel_right _ _ _)

/-- **Holomorphic extension**: near every parameter every function of the curve of a parameter
regular off the points, with poles of orders at most `N ≥ d`, is a member of a family of functions
holomorphic in the parameter. -/
theorem IsHolomorphicFamily.exists_holomorphicExtension (hc : IsHolomorphicFamily c C₀ U) {s₀ : ℂ}
    (hs : s₀ ∈ U) :
    ∃ (d : ℕ) (V : Set ℂ), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      ∀ (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) → ∀ p ∈ V, ∀ g : S.surface.carrier → ℂ,
        (c p).complexStructure.IsHolomorphicOn g (range (c p).point)ᶜ →
        (∀ i, ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
          ∀ᶠ s in 𝓝[≠] (0 : ℂ), g ((c p).coordInv i s) = G s / s ^ N i) →
        ∃ F : ℂ → S.surface.carrier → ℂ, IsFunctionFamily c V N F ∧
          IsHolomorphicInParameter c V F ∧ EqOn (F p) g (range (c p).point)ᶜ := by
  obtain ⟨d, r, e, V, hV, hsV, hVU, h⟩ := hc.exists_normalisedFamilies hs
  refine ⟨d, V, hV, hsV, hVU, fun N hN p hp g hg hpole => ?_⟩
  choose G hG hGe using hpole
  choose a A hA hAe using fun i => exists_eq_sum_add (hG i) (N i)
  obtain ⟨F, β, hF, hFh, -, -, hFp⟩ := h N hN a g
  refine ⟨F, hF, hFh, hFp p hp hg fun i => ⟨A i, hA i, ?_⟩⟩
  filter_upwards [hGe i, hAe i] with s h1 h2
  rw [h1, h2, polarValue_apply]

end FarTopology.ConformalBlocks.PointedCurve

end
