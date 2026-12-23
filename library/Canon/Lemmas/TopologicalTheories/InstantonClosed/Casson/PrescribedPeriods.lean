/-
Closed twisted forms with prescribed periods.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TransportFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Closed forms with prescribed periods

Where a family of connections is flat, continuous periods on paths are those of a continuous
family of closed forms, on every open set with closure inside the flat one.  Near each point the
periods along paths give a potential, unique up to parallel functions.  Less their mean in one
partition of unity the potentials are smooth, and their covariant derivatives agree on overlaps:
they are the forms.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsPathPotential`: potentials of periods on paths.

## Main results

* `FarTopology.InstantonClosed.Casson.starCovCurl_covDeriv_eq_zero`: exact forms are closed.
* `FarTopology.InstantonClosed.Casson.exists_periodForms`: the forms.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : Form M}

/-- The covariant derivative sees germs only. -/
theorem covDeriv_congr_germ {f f' : M → ℍ[ℝ]} {x : M} (h : f =ᶠ[𝓝 x] f') (a : Fin 3) :
    covDeriv e A f a x = covDeriv e A f' a x := by
  simp only [covDeriv, deriv_congr_germ e a h, h.eq_of_nhds]

/-- The covariant curl sees germs only. -/
theorem starCovCurl_congr_germ {b b' : Form M} {x : M} (h : ∀ k, b k =ᶠ[𝓝 x] b' k) (a : Fin 3) :
    starCovCurl e A b a x = starCovCurl e A b' a x := by
  simp only [starCovCurl, deriv_congr_germ e _ (h _), (h _).eq_of_nhds]

/-- An imaginary function smooth on an open set is near each point one smooth on everything. -/
theorem exists_imaginary_eventuallyEq [T2Space M] {O : Set M} (hO : IsOpen O) {f : M → ℍ[ℝ]}
    (hf : ∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f y) (hre : ∀ y ∈ O, (f y).re = 0) {x : M}
    (hx : x ∈ O) :
    ∃ G : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ y, (G y).re = 0) ∧ G =ᶠ[𝓝 x] f := by
  obtain ⟨G, hG, hGf⟩ := Gauge.exists_contMDiff_eventuallyEq hO hf hx
  refine ⟨fun y => imPart (G y), contDiff_imPart.contMDiff.comp hG, fun y => re_imPart _, ?_⟩
  filter_upwards [hGf, hO.mem_nhds hx] with y hy hyO
  rw [hy]
  ext <;> simp [imPart, hre y hyO] <;> ring

/-- Covariant derivatives of imaginary functions are imaginary. -/
theorem re_covDeriv_eq_zero (hA : IsConnection A) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ y, (f y).re = 0) (a : Fin 3) (x : M) :
    (covDeriv e A f a x).re = 0 := by
  simp [covDeriv, re_deriv_eq_zero e hf hre, Ring.lie_def, (hA a).2 x, hre x]
  ring

/-- **Exact forms are closed** where the connection is flat. -/
theorem starCovCurl_covDeriv_eq_zero [T2Space M] (hA : IsConnection A) {O : Set M}
    (hO : IsOpen O) {f : M → ℍ[ℝ]} (hf : ∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f y)
    (hre : ∀ y ∈ O, (f y).re = 0) {x : M} (hx : x ∈ O)
    (hflat : ∀ a, starCurvature e A a x = 0) (a : Fin 3) :
    starCovCurl e A (covDeriv e A f) a x = 0 := by
  obtain ⟨G, hG, hGre, hGf⟩ := exists_imaginary_eventuallyEq hO hf hre hx
  rw [starCovCurl_congr_germ (b' := covDeriv e A G) fun k =>
    hGf.eventuallyEq_nhds.mono fun y hy => covDeriv_congr_germ hy.symm k]
  obtain ⟨g, hgG, hgs, hgA, hv, hg0, hgd⟩ := exists_gauge_path (e := e) hA hG hGre
  have h1 := hasDerivAt_starCurvature (e := e) hgs 0 a x
  simp only [hv, hgA] at h1
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
    (.of_forall fun s => ?_))
  show starCurvature e (gaugeTransform e (g s) A) a x = 0
  rw [starCurvature_gaugeTransform e (hgG s) hA, hflat a, mul_zero, zero_mul]

variable [T2Space M] in
/-- **Parallel functions**: a vector at a point carried by a pure gauge. -/
theorem isPrimitiveOn_transportVector {V : Set M} (hV : IsOpen V)
    {h : M → unitary ℍ[ℝ]} (hh : IsUnitGauge e A V h) {C : ℍ[ℝ]} (hC : C.re = 0) :
    IsPrimitiveOn e A 0 V fun y => transportVector (h y) C := fun x hx => by
  obtain ⟨k, hk, hkh⟩ := exists_gaugeGroup_eventuallyEq hV hh.1
    (fun y _ => CStarRing.norm_coe_unitary (h y)) hx
  have hev : (fun y => transportVector (h y) C) =ᶠ[𝓝 x] fun y => star (k y) * C * k y :=
    hkh.mono fun y hy => by simp only [transportVector, hy]
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  refine ⟨?_, re_transportVector _ hC, fun a => ?_⟩
  · have hks : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => star (k y)) x := by
      simpa only [← hL, Function.comp_def] using L.contDiff.contDiffAt.comp_contMDiffAt (hk.1 x)
    exact (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
      (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
        (hks.prodMk_space contMDiffAt_const)).prodMk_space (hk.1 x))).congr_of_eventuallyEq hev)
  · have hd : ∀ a, e.deriv a k x = k x * A a x := fun a => by
      rw [deriv_congr_germ e a hkh, hkh.eq_of_nhds, hh.2 x hx a, ← mul_assoc,
        (Unitary.mem_iff.1 (h x).2).2, one_mul]
    rw [covDeriv_congr_germ hev, covDeriv_star_mul_mul hk mdifferentiableAt_const hd a,
      show e.deriv a (fun _ => C) x = 0 from Manifold.frameDeriv_fun_const e.toFun a C x]
    simp

/-- The derivative along the frame of a product with a real function. -/
theorem deriv_fun_smul_apply (a : Fin 3) {r : M → ℝ} {f : M → ℍ[ℝ]} {x : M}
    (hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ) r x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x) :
    e.deriv a (fun y => r y • f y) x =
      r x • e.deriv a f x + Manifold.frameDeriv e.toFun a r x • f x :=
  Manifold.frameDeriv_fun_smul e.toFun a hr hf

/-- The covariant derivative of a sum of products of real functions with parallel ones. -/
theorem covDeriv_sum_smul {ι : Type} (s : Finset ι) {r : ι → M → ℝ} {D : ι → M → ℍ[ℝ]} {x : M}
    (hr : ∀ j ∈ s, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (r j) x)
    (hD : ∀ j ∈ s, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (D j) x)
    (a : Fin 3) (hp : ∀ j ∈ s, covDeriv e A (D j) a x = 0) :
    covDeriv e A (fun y => ∑ j ∈ s, r j y • D j y) a x =
      ∑ j ∈ s, Manifold.frameDeriv e.toFun a (r j) x • D j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, covDeriv, Ring.lie_def, mul_zero, zero_mul, sub_self, add_zero]
    exact Manifold.frameDeriv_fun_const e.toFun a (0 : ℍ[ℝ]) x
  | insert j t hj ih =>
    have hjs := Finset.mem_insert_self j t
    have hts : ∀ i ∈ t, i ∈ insert j t := fun i hi => Finset.mem_insert_of_mem hi
    simp only [Finset.sum_insert hj]
    have hsum : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => ∑ i ∈ t, r i y • D i y) x := by
      have hm : ∀ i ∈ t, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => r i y • D i y) x :=
        fun i hi => (hr i (hts i hi)).smul (hD i (hts i hi))
      have hs := MDifferentiableAt.sum (f := fun i y => r i y • D i y) (t := t) hm
      simpa [Finset.sum_fn] using hs
    have hrD : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => r j y • D j y) x :=
      (hr j hjs).smul (hD j hjs)
    have hterm : covDeriv e A (fun y => r j y • D j y) a x =
        Manifold.frameDeriv e.toFun a (r j) x • D j x := by
      have h0 := hp j hjs
      simp only [covDeriv] at h0 ⊢
      rw [deriv_fun_smul_apply a (hr j hjs) (hD j hjs), eq_neg_of_add_eq_zero_left h0]
      simp only [Ring.lie_def, smul_neg, smul_sub, mul_smul_comm, smul_mul_assoc]
      abel
    rw [show (fun y => r j y • D j y + ∑ i ∈ t, r i y • D i y) =
        (fun y => r j y • D j y) + fun y => ∑ i ∈ t, r i y • D i y from rfl,
      covDeriv_add_apply a hrD hsum, hterm,
      ih (fun i hi => hr i (hts i hi)) (fun i hi => hD i (hts i hi)) fun i hi => hp i (hts i hi)]

variable {Q : Type*} [TopologicalSpace Q] {U : Set M}

/-- A potential on `N` of the periods `P` of a family along paths: imaginary, continuous in the
parameter, and moved along each path in `N` by the transport and the period. -/
structure IsPathPotential (τ : Q → PathTransport U (unitary ℍ[ℝ]))
    (P : Q → ∀ {a b : U}, Path a b → ℍ[ℝ]) (N : Set M) (ψ : Q → M → ℍ[ℝ]) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen N
  /-- It lies in the flat set. -/
  subset : N ⊆ U
  /-- The values are in the Lie algebra. -/
  re_eq_zero : ∀ q z, (ψ q z).re = 0
  /-- They move continuously. -/
  continuous_value : ∀ z ∈ N, Continuous fun q => ψ q z
  /-- The law along paths. -/
  map_path : ∀ q {y y' : U} (r : Path y y'), (∀ t, (r t : M) ∈ N) →
    ψ q y' = transportVector ((τ q).toFun r) (ψ q y) + P q r

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A potential restricts to smaller open sets. -/
theorem IsPathPotential.mono {τ : Q → PathTransport U (unitary ℍ[ℝ])}
    {P : Q → ∀ {a b : U}, Path a b → ℍ[ℝ]} {N N' : Set M} {ψ : Q → M → ℍ[ℝ]}
    (h : IsPathPotential τ P N ψ) (hN' : IsOpen N') (hsub : N' ⊆ N) :
    IsPathPotential τ P N' ψ :=
  ⟨hN', hsub.trans h.subset, h.re_eq_zero, fun z hz => h.continuous_value z (hsub hz),
    fun q _ _ r hr => h.map_path q r fun t => hsub (hr t)⟩

variable {A : Q → Form M} {τ : Q → PathTransport U (unitary ℍ[ℝ])}
  {P : Q → ∀ {a b : U}, Path a b → ℍ[ℝ]}

variable [T2Space M]

/-- **Two potentials differ by parallel functions**, continuous in parameter and point. -/
theorem IsPathPotential.sub (hA : ∀ q, IsConnection (A q)) (hU : IsOpen U)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hflat : ∀ q, ∀ z ∈ U, ∀ a, starCurvature e (A q) a z = 0)
    (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q)) {N N' : Set M} {ψ ψ' : Q → M → ℍ[ℝ]}
    (hψ : IsPathPotential τ P N ψ) (hψ' : IsPathPotential τ P N' ψ') {z : M} (hz : z ∈ N)
    (hz' : z ∈ N') (q : Q) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => ψ q w - ψ' q w) z ∧
      (∀ a, covDeriv e (A q) (fun w => ψ q w - ψ' q w) a z = 0) ∧
      ContinuousAt (fun p : Q × M => ψ p.1 p.2 - ψ' p.1 p.2) (q, z) := by
  obtain ⟨V, h, hV, hVs, hzV, -, hh, hhc⟩ := exists_gaugeFamily_nhds hA
    ((hψ.isOpen.inter hψ'.isOpen).inter hU) (fun a => (hAc a).mono fun p hp => ⟨trivial, hp.2.2⟩)
    (fun q w hw => hflat q w hw.2) (x := z) ⟨⟨hz, hz'⟩, hψ.subset hz⟩
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N₀, hN₀, hzN₀, hN₀sub, hN₀c⟩ := PathTransport.exists_isOpen_isPathConnected
    (((hV.inter hψ.isOpen).inter (hψ'.isOpen.inter hU)).mem_nhds (x := z)
      ⟨⟨hzV, hz⟩, hz', hψ.subset hz⟩)
  let C : Q → ℍ[ℝ] := fun q => transportVector (h q z)⁻¹ (ψ q z - ψ' q z)
  have hev : ∀ q, ∀ y ∈ N₀, ψ q y - ψ' q y = transportVector (h q y) (C q) := by
    intro q y hy
    obtain ⟨r, hr⟩ := hN₀c.joinedIn z hzN₀ y hy
    let r' : Path (⟨z, hψ.subset hz⟩ : U) ⟨y, (hN₀sub hy).2.2⟩ :=
      ⟨⟨fun t => ⟨r t, (hN₀sub (hr t)).2.2⟩, r.continuous.subtype_mk _⟩,
        Subtype.ext r.source, Subtype.ext r.target⟩
    have h1 := hψ.map_path q r' fun t => (hN₀sub (hr t)).1.2
    have h2 := hψ'.map_path q r' fun t => (hN₀sub (hr t)).2.1
    simp only at h1 h2
    rw [h1, h2, hτ q hV (hh q) r' fun t => (hN₀sub (hr t)).1.1, add_sub_add_right_eq_sub,
      ← transportVector_sub]
    exact transportVector_mul _ _ _
  have hC : (C q).re = 0 := re_transportVector _ (by simp [hψ.re_eq_zero, hψ'.re_eq_zero])
  have hpar := isPrimitiveOn_transportVector hV (hh q) hC z hzV
  have he : (fun w => ψ q w - ψ' q w) =ᶠ[𝓝 z] fun w => transportVector (h q w) (C q) :=
    eventually_of_mem (hN₀.mem_nhds hzN₀) (hev q)
  refine ⟨hpar.1.congr_of_eventuallyEq he, fun a => ?_, ?_⟩
  · rw [covDeriv_congr_germ he, hpar.2.2 a]
    rfl
  · have hCc : Continuous C := by
      refine continuous_transportVector ?_
        ((hψ.continuous_value z hz).sub (hψ'.continuous_value z hz'))
      show Continuous fun q => star (h q z : ℍ[ℝ])
      exact (hhc.comp_continuous (continuous_id.prodMk continuous_const)
        fun q => ⟨trivial, hzV⟩).star
    have hc : ContinuousAt (fun p : Q × M => (h p.1 p.2 : ℍ[ℝ])) (q, z) :=
      hhc.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hzV⟩)
    refine ((hc.star.mul (hCc.continuousAt.comp continuousAt_fst)).mul hc).congr ?_
    filter_upwards [(continuous_snd.tendsto (q, z)).eventually (hN₀.mem_nhds hzN₀)] with p hp
    exact (hev p.1 p.2 hp).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- **Potentials on simply connected open sets**, with prescribed value at a point. -/
theorem exists_pathPotential
    (hτc : ∀ {a b : U} (r : Path a b), Continuous fun q => ((τ q).toFun r : ℍ[ℝ]))
    (hre : ∀ q {a b : U} (r : Path a b), (P q r).re = 0)
    (hPc : ∀ {a b : U} (r : Path a b), Continuous fun q => P q r)
    (hlaw : ∀ q {a b d : U} (r : Path a b) (r' : Path b d),
      P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r')
    (hhom : ∀ q {a b : U} {r r' : Path a b}, r.Homotopic r' → P q r = P q r') {N : Set M}
    (hN : IsOpen N) (hNs : IsSimplyConnected N) (hNU : N ⊆ U) (x : U) (hx : (x : M) ∈ N)
    {v : Q → ℍ[ℝ]} (hv : ∀ q, (v q).re = 0) (hvc : Continuous v) :
    ∃ ψ : Q → M → ℍ[ℝ], IsPathPotential τ P N ψ ∧ ∀ q, ψ q x = v q := by
  classical
  have hjoin : ∀ y : U, (y : M) ∈ N → ∃ r : Path x y, ∀ t, (r t : M) ∈ N := fun y hy => by
    obtain ⟨r, hr⟩ := hNs.isPathConnected.joinedIn x hx y hy
    exact ⟨⟨⟨fun t => ⟨r t, hNU (hr t)⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩, hr⟩
  have hhomN : ∀ {y y' : U} (r r' : Path y y'), (∀ t, (r t : M) ∈ N) →
      (∀ t, (r' t : M) ∈ N) → r.Homotopic r' := fun {y y'} r r' hr hr' => by
    have := hNs.simplyConnectedSpace
    have hy : (y : M) ∈ N := by simpa using hr 0
    have hy' : (y' : M) ∈ N := by simpa using hr 1
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (X := N) (x := ⟨y, hy⟩) (y := ⟨y', hy'⟩)
      ⟨⟨fun t => ⟨r t, hr t⟩, (continuous_subtype_val.comp r.continuous).subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
      ⟨⟨fun t => ⟨r' t, hr' t⟩, (continuous_subtype_val.comp r'.continuous).subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    exact ⟨F.map ⟨Set.inclusion hNU, continuous_inclusion hNU⟩⟩
  choose γ hγ using hjoin
  let val : Q → ∀ {y : U}, Path x y → ℍ[ℝ] := fun q {y} r =>
    transportVector ((τ q).toFun r) (v q) + P q r
  let ψ : Q → M → ℍ[ℝ] := fun q z =>
    if hz : ∃ y : U, (y : M) ∈ N ∧ (y : M) = z then val q (γ hz.choose hz.choose_spec.1) else 0
  have hψP : ∀ q (y : U) (r : Path x y), (∀ t, (r t : M) ∈ N) → ψ q y = val q r :=
      fun q y r hr => by
    have hz : ∃ y' : U, (y' : M) ∈ N ∧ (y' : M) = y := ⟨y, by simpa using hr 1, rfl⟩
    simp only [ψ, dif_pos hz]
    have key : ∀ (y' : U) (he : y' = y) (r' : Path x y'), (∀ t, (r' t : M) ∈ N) →
        val q r' = val q r := by
      rintro y' rfl r' hr'
      simp only [val, hhom q (hhomN r' r hr' hr), (τ q).map_homotopic (hhomN r' r hr' hr)]
    exact key _ (Subtype.ext hz.choose_spec.2) _ (hγ _ hz.choose_spec.1)
  refine ⟨ψ, ⟨hN, hNU, fun q z => ?_, fun z hz => ?_, fun q y y' r hr => ?_⟩, fun q => ?_⟩
  · simp only [ψ]
    split_ifs
    · simp [val, re_transportVector _ (hv q), hre]
    · simp
  · simp only [fun q => hψP q ⟨z, hNU hz⟩ (γ ⟨z, hNU hz⟩ hz) (hγ _ hz)]
    exact (continuous_transportVector (hτc _) hvc).add (hPc _)
  · have hy : (y : M) ∈ N := by simpa using hr 0
    rw [hψP q y _ (hγ y hy), hψP q y' ((γ y hy).trans r) fun t => ?_]
    · simp only [val, hlaw, (τ q).map_trans, transportVector_mul, transportVector_add]
      abel
    rw [Path.trans_apply]
    split_ifs
    · exact hγ y hy _
    · exact hr _
  · have h := hlaw q (Path.refl x) (Path.refl x)
    rw [(τ q).map_refl, transportVector_one, Path.refl_trans_refl] at h
    rw [hψP q x (Path.refl x) fun _ => hx]
    simp only [val, (τ q).map_refl, transportVector_one, left_eq_add.1 h, add_zero]

variable [CompactSpace M]

/-- **Forms with given periods on all paths**: a jointly continuous family of connections and
their derivatives, closed on `S`, of which every potential less one mean is a primitive on `S`. -/
theorem exists_periodForms (hA : ∀ q, IsConnection (A q)) (hU : IsOpen U)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hflat : ∀ q, ∀ z ∈ U, ∀ a, starCurvature e (A q) a z = 0)
    (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q))
    (hre : ∀ q {a b : U} (r : Path a b), (P q r).re = 0)
    (hPc : ∀ {a b : U} (r : Path a b), Continuous fun q => P q r)
    (hlaw : ∀ q {a b d : U} (r : Path a b) (r' : Path b d),
      P q (r.trans r') = transportVector ((τ q).toFun r') (P q r) + P q r')
    (hhom : ∀ q {a b : U} {r r' : Path a b}, r.Homotopic r' → P q r = P q r')
    (x₀ : U) {S : Set M} (hS : IsOpen S) (hSU : closure S ⊆ U) :
    ∃ (H : Q → M → ℍ[ℝ]) (b : Q → Form M),
      (∀ q, IsConnection (b q)) ∧ (∀ a, Continuous fun p : Q × M => b p.1 a p.2) ∧
      (∀ a k, Continuous fun p : Q × M => e.deriv k (b p.1 a) p.2) ∧
      (∀ q, ∀ z ∈ S, ∀ a, starCovCurl e (A q) (b q) a z = 0) ∧
      (∀ q (p : Path x₀ x₀), (∀ t, (p t : M) ∈ S) →
        period e (A q) (b q) (p.map continuous_subtype_val) = P q p) ∧
      ∀ N (ψ : Q → M → ℍ[ℝ]), IsPathPotential τ P N ψ →
        (∀ q, IsPrimitiveOn e (A q) (b q) (N ∩ S) fun z => ψ q z - H q z) ∧
        ContinuousOn (fun p : Q × M => ψ p.1 p.2 - H p.1 p.2) (univ ×ˢ (N ∩ S)) := by
  classical
  have hrefl : ∀ q (a : U), P q (Path.refl a) = 0 := fun q a => by
    have h := hlaw q (Path.refl a) (Path.refl a)
    rw [(τ q).map_refl, transportVector_one, Path.refl_trans_refl] at h
    exact left_eq_add.1 h
  -- potentials near the points
  choose N h hNo hNs hxN hNU hh hhc using fun x : U =>
    exists_gaugeFamily_nhds hA hU hAc hflat x.2
  have hτc : ∀ {a b : U} (r : Path a b), Continuous fun q => ((τ q).toFun r : ℍ[ℝ]) := fun r =>
    continuous_toFun hA hU hAc hflat hτ r
  choose ψ hψ hψ0 using fun x : U => exists_pathPotential hτc hre hPc hlaw hhom (hNo x) (hNs x)
    (hNU x) x (hxN x) (v := fun _ => 0) (fun _ => by simp) continuous_const
  -- a finite cover with one member at the base point
  obtain ⟨O, hOo, hSO, hOU⟩ := normal_exists_closure_subset isClosed_closure hU hSU
  obtain ⟨O₁, hO₁o, hSO₁, hO₁O⟩ := normal_exists_closure_subset isClosed_closure hOo hSO
  obtain ⟨s, hs⟩ := isClosed_closure.isCompact.elim_finite_subcover N hNo
    fun z hz => mem_iUnion.2 ⟨⟨z, hOU hz⟩, hxN _⟩
  let c : Option s → U := fun i => i.elim x₀ fun j => j
  let R : Option s → Set M := fun i => i.elim (N x₀) fun j => N j \ {(x₀ : M)}
  have hRN : ∀ i, R i ⊆ N (c i) := fun i => by
    cases i with
    | none => exact subset_rfl
    | some j => exact sdiff_subset
  have hRo : ∀ i, IsOpen (R i) := fun i => by
    cases i with
    | none => exact hNo x₀
    | some j => exact (hNo j).sdiff isClosed_singleton
  have hpot : ∀ i, IsPathPotential τ P (R i) (ψ (c i)) := fun i =>
    (hψ (c i)).mono (hRo i) (hRN i)
  have hcov : closure O ⊆ ⋃ i, R i := fun z hz => by
    obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.1 (hs hz)
    by_cases hz0 : z = (x₀ : M)
    · exact mem_iUnion.2 ⟨none, hz0 ▸ hxN x₀⟩
    · exact mem_iUnion.2 ⟨some ⟨x, hxs⟩, hx, hz0⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_closure R hRo hcov
  have hsum : ∀ z ∈ O, ∑ i, ρ i z = 1 := fun z hz => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (subset_closure hz)
  have hρd : ∀ i (z : M), MDifferentiableAt (𝓡 3) 𝓘(ℝ) (ρ i) z := fun i z =>
    (ρ i).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  let H : Q → M → ℍ[ℝ] := fun q z => ∑ i, ρ i z • ψ (c i) q z
  have hHre : ∀ q z, (H q z).re = 0 := fun q z => Finset.sum_induction _ (fun v : ℍ[ℝ] => v.re = 0)
    (fun v v' hv hv' => by simp [hv, hv']) rfl fun j _ => by simp [(hpot j).re_eq_zero]
  have hzero : ∀ i (z : M), z ∉ R i → ρ i =ᶠ[𝓝 z] fun _ => 0 := fun i z hz =>
    eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds fun hm => hz (hρ i hm))
      fun w hw => image_eq_zero_of_notMem_tsupport hw
  have hdρ : ∀ i (z : M), z ∉ R i → ∀ a, Manifold.frameDeriv e.toFun a (ρ i) z = 0 :=
      fun i z hz a => by
    rw [Manifold.frameDeriv, (hzero i z hz).mfderiv_eq, mfderiv_const]
    rfl
  -- the covariant derivative of a potential less the mean
  let Φ : Q → Form M := fun q a z => if hz : ∃ i, z ∈ R i then
    ∑ j, Manifold.frameDeriv e.toFun a (ρ j) z • (ψ (c hz.choose) q z - ψ (c j) q z) else 0
  have hmain : ∀ N' (φ : Q → M → ℍ[ℝ]), IsPathPotential τ P N' φ → ∀ q, ∀ z ∈ O ∩ N',
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => φ q w - H q w) z ∧
        ContinuousAt (fun p : Q × M => φ p.1 p.2 - H p.1 p.2) (q, z) ∧
        (∀ a, covDeriv e (A q) (fun w => φ q w - H q w) a z =
          ∑ j, Manifold.frameDeriv e.toFun a (ρ j) z • (φ q z - ψ (c j) q z)) := by
    intro N' φ hφ q z hz
    have hD := fun j (hj : z ∈ R j) => hφ.sub hA hU hAc hflat hτ (hpot j) hz.2 hj q
    let D : Option s → M → ℍ[ℝ] := fun j =>
      if z ∈ R j then fun w => φ q w - ψ (c j) q w else fun _ => 0
    have hDd : ∀ j, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (D j) z ∧
        ∀ a, covDeriv e (A q) (D j) a z = 0 := fun j => by
      by_cases hj : z ∈ R j
      · simp only [D, if_pos hj]
        exact ⟨(hD j hj).1, (hD j hj).2.1⟩
      · simp only [D, if_neg hj]
        refine ⟨contMDiffAt_const, fun a => ?_⟩
        simp only [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def,
          mul_zero, zero_mul, sub_self, add_zero]
    have hterm : ∀ j, ∀ᶠ p : Q × M in 𝓝 (q, z), z ∉ R j →
        ρ j p.2 • (φ p.1 p.2 - ψ (c j) p.1 p.2) = 0 := fun j => by
      by_cases hj : z ∈ R j
      · exact Eventually.of_forall fun p hp => absurd hj hp
      · filter_upwards [(continuous_snd.tendsto (q, z)).eventually (hzero j z hj)] with p hp _
        rw [hp, zero_smul]
    have he : ∀ q' w, w ∈ O → φ q' w - H q' w = ∑ j, ρ j w • (φ q' w - ψ (c j) q' w) :=
      fun q' w hw => by
        simp only [H, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum w hw, one_smul]
    have he' : (fun w => φ q w - H q w) =ᶠ[𝓝 z] fun w => ∑ j, ρ j w • D j w := by
      filter_upwards [hOo.mem_nhds hz.1, eventually_all.2 fun j =>
        ((continuous_const.prodMk continuous_id).tendsto' z (q, z) rfl).eventually (hterm j)]
        with w hw hw'
      rw [he q w hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z ∈ R j
      · simp only [D, if_pos hj]
      · simp only [D, if_neg hj, smul_zero]
        exact hw' j hj
    refine ⟨(ContMDiffAt.sum fun j _ => (ρ j).contMDiff.contMDiffAt.smul (hDd j).1)
      |>.congr_of_eventuallyEq he', ?_, fun a => ?_⟩
    · have hc : ContinuousAt (fun p : Q × M => ∑ j, ρ j p.2 • (φ p.1 p.2 - ψ (c j) p.1 p.2))
          (q, z) := tendsto_finsetSum _ fun j _ => by
        by_cases hj : z ∈ R j
        · exact ((ρ j).contMDiff.continuous.continuousAt.comp continuousAt_snd).smul (hD j hj).2.2
        · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_ |>.tendsto
          filter_upwards [hterm j] with p hp
          exact (hp hj).symm
      refine hc.congr ?_
      filter_upwards [(continuous_snd.tendsto (q, z)).eventually (hOo.mem_nhds hz.1)] with p hp
      exact (he p.1 p.2 hp).symm
    · rw [covDeriv_congr_germ he', covDeriv_sum_smul (A := A q) Finset.univ (fun j _ => hρd j z)
        (fun j _ => (hDd j).1.mdifferentiableAt (by simp)) a fun j _ => (hDd j).2 a]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z ∈ R j
      · simp only [D, if_pos hj]
      · simp only [hdρ j z hj, zero_smul]
  have hsum0 : ∀ z ∈ O, ∀ a, ∑ j, Manifold.frameDeriv e.toFun a (ρ j) z = 0 := fun z hz a => by
    have h1 : (fun w => ∑ j, ρ j w) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      eventually_of_mem (hOo.mem_nhds hz) hsum
    have h2 : Manifold.frameDeriv e.toFun a (fun w => ∑ j, ρ j w) z =
        ∑ j, Manifold.frameDeriv e.toFun a (ρ j) z := by
      simp only [Manifold.frameDeriv]
      rw [show (fun w => ∑ j, ρ j w) = ∑ j, ⇑(ρ j) from (Finset.sum_fn _ _).symm,
        (HasMFDerivAt.sum (t := Finset.univ) fun j _ => (hρd j z).hasMFDerivAt).mfderiv]
      exact sum_apply (F := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) _ _ _
    rw [← h2, Manifold.frameDeriv, h1.mfderiv_eq, mfderiv_const]
    rfl
  have hΦ : ∀ N' (φ : Q → M → ℍ[ℝ]), IsPathPotential τ P N' φ → ∀ q a, ∀ z ∈ O ∩ N',
      Φ q a z = ∑ j, Manifold.frameDeriv e.toFun a (ρ j) z • (φ q z - ψ (c j) q z) := by
    intro N' φ hφ q a z hz
    have hi : ∃ i, z ∈ R i := mem_iUnion.1 (hcov (subset_closure hz.1))
    simp only [Φ, dif_pos hi, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0 z hz.1 a,
      zero_smul]
  -- the form
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hO₁o.isClosed_compl isClosed_closure (disjoint_compl_left.mono_right hSO₁)
  let b : Q → Form M := fun q a z => χ z • Φ q a z
  have hout : ∀ z ∉ O, ∀ᶠ w in 𝓝 z, χ w = 0 := fun z hz =>
    eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds fun hm => hz (hO₁O hm))
      fun w hw => hχ0 fun hw' => hw (subset_closure hw')
  have hcovO : ∀ z ∈ O, ∃ i, z ∈ R i := fun z hz => mem_iUnion.1 (hcov (subset_closure hz))
  -- near a point of the cover the form is a sum of parallel functions times fixed functions
  have hform : ∀ z ∈ O, ∃ (i : Option s), z ∈ R i ∧ ∀ q a, ∀ w ∈ O ∩ R i,
      Φ q a w = covDeriv e (A q) (fun y => ψ (c i) q y - H q y) a w := fun z hz => by
    obtain ⟨i, hi⟩ := hcovO z hz
    exact ⟨i, hi, fun q a w hw => by
      rw [hΦ _ _ (hpot i) q a w hw, ((hmain _ _ (hpot i)) q w hw).2.2 a]⟩
  have hG : ∀ q, ∀ z ∈ O, ∃ G : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧
      (∀ y, (G y).re = 0) ∧ ∀ a, Φ q a =ᶠ[𝓝 z] covDeriv e (A q) G a := fun q z hz => by
    obtain ⟨i, hi, hf⟩ := hform z hz
    obtain ⟨G, hGs, hGre, hGf⟩ := exists_imaginary_eventuallyEq (hOo.inter (hRo i))
      (fun w hw => (hmain _ _ (hpot i) q w hw).1)
      (fun y _ => by simp [(hpot i).re_eq_zero, hHre]) ⟨hz, hi⟩
    refine ⟨G, hGs, hGre, fun a => ?_⟩
    filter_upwards [(hOo.inter (hRo i)).mem_nhds ⟨hz, hi⟩, hGf.eventuallyEq_nhds] with w hw hw'
    rw [hf q a w hw]
    exact covDeriv_congr_germ hw'.symm a
  have hb : ∀ q, IsConnection (b q) := fun q a => by
    refine ⟨fun z => ?_, fun z => ?_⟩
    · by_cases hz : z ∈ O
      · obtain ⟨G, hGs, -, hGΦ⟩ := hG q z hz
        exact (χ.contMDiff.contMDiffAt.smul
          ((contMDiff_covDeriv e (hA q) hGs a).contMDiffAt (x := z))).congr_of_eventuallyEq
            ((hGΦ a).mono fun w hw => by simp only [b, hw, Pi.smul_apply'])
      · exact (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
          ((hout z hz).mono fun w hw => by simp only [b, hw, zero_smul])
    · by_cases hz : z ∈ O
      · obtain ⟨G, hGs, hGre, hGΦ⟩ := hG q z hz
        simp only [b, (hGΦ a).eq_of_nhds, Quaternion.re_smul,
          re_covDeriv_eq_zero (hA q) hGs hGre a z, smul_eq_mul, mul_zero]
      · simp only [b, (hout z hz).self_of_nhds, zero_smul, Quaternion.re_zero]
  have hloc : ∀ q₀, ∀ z₀ ∈ O, ∃ D : Option s → Q → M → ℍ[ℝ], ∀ a : Fin 3,
      (∀ᶠ p : Q × M in 𝓝 (q₀, z₀), b p.1 a p.2 =
        ∑ j, (χ p.2 * Manifold.frameDeriv e.toFun a (ρ j) p.2) • D j p.1 p.2) ∧
      ∀ j, ContinuousAt (fun p : Q × M => D j p.1 p.2) (q₀, z₀) ∧
        ∀ᶠ p : Q × M in 𝓝 (q₀, z₀), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (D j p.1) p.2 ∧
          covDeriv e (A p.1) (D j p.1) a p.2 = 0 := by
    intro q₀ z₀ hz₀
    obtain ⟨i, hi⟩ := hcovO z₀ hz₀
    let D : Option s → Q → M → ℍ[ℝ] := fun j q w =>
      if z₀ ∈ R j then ψ (c i) q w - ψ (c j) q w else 0
    refine ⟨D, fun a => ⟨?_, fun j => ?_⟩⟩
    · have hev : ∀ᶠ w in 𝓝 z₀, w ∈ O ∩ R i ∧
          ∀ j, z₀ ∉ R j → Manifold.frameDeriv e.toFun a (ρ j) w = 0 := by
        refine (eventually_mem_set.2 ((hOo.inter (hRo i)).mem_nhds ⟨hz₀, hi⟩)).and
          (eventually_all.2 fun j => ?_)
        by_cases hj : z₀ ∈ R j
        · exact Eventually.of_forall fun w hw => absurd hj hw
        · filter_upwards [(hzero j z₀ hj).eventuallyEq_nhds] with w hw _
          rw [Manifold.frameDeriv, hw.mfderiv_eq, mfderiv_const]
          rfl
      filter_upwards [(continuous_snd.tendsto (q₀, z₀)).eventually hev] with p hp
      simp only [b, hΦ _ _ (hpot i) p.1 a p.2 hp.1, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z₀ ∈ R j
      · simp only [D, if_pos hj]
      · simp only [D, if_neg hj, hp.2 j hj, mul_zero, zero_smul]
    · by_cases hj : z₀ ∈ R j
      · simp only [D, if_pos hj]
        refine ⟨((hpot i).sub hA hU hAc hflat hτ (hpot j) hi hj q₀).2.2, ?_⟩
        filter_upwards [(continuous_snd.tendsto (q₀, z₀)).eventually
          (((hRo i).inter (hRo j)).mem_nhds ⟨hi, hj⟩)] with p hp
        obtain ⟨h1, h2, -⟩ := (hpot i).sub hA hU hAc hflat hτ (hpot j) hp.1 hp.2 p.1
        exact ⟨h1.mdifferentiableAt (by simp), h2 a⟩
      · simp only [D, if_neg hj]
        refine ⟨continuousAt_const, Eventually.of_forall fun p => ⟨mdifferentiableAt_const, ?_⟩⟩
        simp only [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def,
          mul_zero, zero_mul, sub_self, add_zero]
  refine ⟨H, b, hb, fun a => ?_, fun a k => ?_, fun q z hz a => ?_, fun q p hp => ?_,
    fun N' φ hφ => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨q₀, z₀⟩ => ?_
    by_cases hz₀ : z₀ ∈ O
    · obtain ⟨D, hD⟩ := hloc q₀ z₀ hz₀
      refine ContinuousAt.congr ?_ ((hD a).1.mono fun p hp => hp.symm)
      exact tendsto_finsetSum _ fun j _ =>
        (((χ.contMDiff.continuous.comp continuous_snd).continuousAt.mul
        ((contMDiff_frameDeriv_real (e := e) (ρ j).contMDiff a).continuous.comp
          continuous_snd).continuousAt).smul ((hD a).2 j).1)
    · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_
      filter_upwards [(continuous_snd.tendsto (q₀, z₀)).eventually (hout z₀ hz₀)] with p hp
      simp only [b, hp, zero_smul]
  · refine continuous_iff_continuousAt.2 fun ⟨q₀, z₀⟩ => ?_
    by_cases hz₀ : z₀ ∈ O
    · obtain ⟨D, hD⟩ := hloc q₀ z₀ hz₀
      let c₁ : Option s → M → ℝ := fun j w => χ w * Manifold.frameDeriv e.toFun a (ρ j) w
      have hc₁ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c₁ j) := fun j =>
        χ.contMDiff.mul (contMDiff_frameDeriv_real (e := e) (ρ j).contMDiff a)
      have hA' : ContinuousAt (fun p : Q × M => A p.1 k p.2) (q₀, z₀) :=
        (hAc k).continuousAt ((isOpen_univ.prod hU).mem_nhds
          ⟨trivial, hOU (subset_closure hz₀)⟩)
      refine ContinuousAt.congr (f := fun p : Q × M =>
        ∑ j, (c₁ j p.2 • -⁅A p.1 k p.2, D j p.1 p.2⁆ +
        Manifold.frameDeriv e.toFun k (c₁ j) p.2 • D j p.1 p.2)) ?_ ?_
      · refine tendsto_finsetSum _ fun j _ => ?_
        simp only [Ring.lie_def]
        exact (((hc₁ j).continuous.comp continuous_snd).continuousAt.smul
          ((hA'.mul ((hD k).2 j).1).sub (((hD k).2 j).1.mul hA')).neg).add
          (((contMDiff_frameDeriv_real (e := e) (hc₁ j) k).continuous.comp
            continuous_snd).continuousAt.smul ((hD k).2 j).1)
      · filter_upwards [eventually_all.2 fun j => ((hD k).2 j).2,
          ((hD a).1).eventually_nhds] with p hp hpb
        have he : b p.1 a =ᶠ[𝓝 p.2] fun w => ∑ j, c₁ j w • D j p.1 w :=
          ((continuous_const.prodMk continuous_id).tendsto' p.2 (p.1, p.2) rfl).eventually hpb
        rw [deriv_congr_germ e k he]
        have hsum' : e.deriv k (fun w => ∑ j, c₁ j w • D j p.1 w) p.2 =
            covDeriv e (A p.1) (fun w => ∑ j, c₁ j w • D j p.1 w) k p.2 -
              ⁅A p.1 k p.2, ∑ j, c₁ j p.2 • D j p.1 p.2⁆ := by
          simp only [covDeriv, add_sub_cancel_right]
        rw [hsum', covDeriv_sum_smul (A := A p.1) Finset.univ
          (fun j _ => (hc₁ j).contMDiffAt.mdifferentiableAt (by simp)) (fun j _ => (hp j).1) k
          fun j _ => (hp j).2]
        simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          mul_smul_comm, smul_mul_assoc, smul_neg, smul_sub]
        exact Finset.sum_congr rfl fun j _ => by abel
    · refine (continuousAt_const (y := (0 : ℍ[ℝ]))).congr ?_
      filter_upwards [(continuous_snd.tendsto (q₀, z₀)).eventually
        (eventually_eventually_nhds.2 (hout z₀ hz₀))] with p hp
      rw [deriv_congr_germ e k (f' := fun _ => (0 : ℍ[ℝ]))
        (hp.mono fun w hw => by simp only [b, hw, zero_smul])]
      exact (Manifold.frameDeriv_fun_const e.toFun k (0 : ℍ[ℝ]) p.2).symm
  · obtain ⟨G, hGs, hGre, hGΦ⟩ := hG q z (hSO (subset_closure hz))
    rw [starCovCurl_congr_germ (b' := covDeriv e (A q) G) fun k =>
      ((hGΦ k).and (hS.mem_nhds hz)).mono fun w hw => by
        simp only [b, show χ w = 1 from hχ1 (subset_closure hw.2), one_smul, hw.1]]
    exact starCovCurl_covDeriv_eq_zero (hA q) isOpen_univ (fun y _ => hGs y) (fun y _ => hGre y)
      trivial (fun a => hflat q z (hSU (subset_closure hz)) a) a
  · -- the primitive along the loop
    have hcongr : ∀ {a a' d d' : U} (r : Path a d) (r' : Path a' d'), a = a' → d = d' →
        (∀ t, r t = r' t) → P q r = P q r' := by
      rintro a a' d d' r r' rfl rfl hrr
      rw [Path.ext (funext hrr)]
    have hH0 : H q x₀ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      cases i with
      | none =>
        show ρ none _ • ψ x₀ q x₀ = 0
        rw [hψ0 x₀ q, smul_zero]
      | some j =>
        have hm : (x₀ : M) ∉ tsupport (ρ (some j)) := fun hm => (hρ _ hm).2 rfl
        rw [image_eq_zero_of_notMem_tsupport hm, zero_smul]
    let v : I → ℍ[ℝ] := fun t => P q (p.subpath 0 t) - H q (p t)
    have hv : IsPrimitiveAlong e (A q) (b q) (p.map continuous_subtype_val) v := fun t₀ => by
      let y := p t₀
      have hyO : (y : M) ∈ O := hSO (subset_closure (hp t₀))
      obtain ⟨i, hi, hf⟩ := hform _ hyO
      set x := c i
      have hyx : (y : M) ∈ N x := hRN i hi
      set C := transportVector (h x q y)⁻¹ (P q (p.subpath 0 t₀) - ψ x q y)
      have hpar := isPrimitiveOn_transportVector (hNo x) (hh x q) (C := C)
        (re_transportVector _ (by simp [hre, (hψ x).re_eq_zero]))
      refine ⟨S ∩ R i, fun w => (ψ x q w - H q w) + transportVector (h x q w) C,
        hS.inter (hRo i), ⟨hp t₀, hi⟩, fun w hw => ?_, ?_⟩
      · have hwi : w ∈ O ∩ R i := ⟨hSO (subset_closure hw.1), hw.2⟩
        have hs := (hmain _ _ (hpot i) q w hwi).1
        refine ⟨hs.add (hpar w (hRN i hw.2)).1, ?_, fun a => ?_⟩
        · simp [hHre, (hψ x).re_eq_zero, (hpar w (hRN i hw.2)).2.1]
        · rw [show (fun w => (ψ x q w - H q w) + transportVector (h x q w) C) =
            (fun w => ψ x q w - H q w) + fun w => transportVector (h x q w) C from rfl,
            covDeriv_add_apply a (hs.mdifferentiableAt (by simp))
              ((hpar w (hRN i hw.2)).1.mdifferentiableAt (by simp)),
            (hpar w (hRN i hw.2)).2.2 a]
          simp only [b, show χ w = 1 from hχ1 (subset_closure hw.1), one_smul, hf q a w hwi,
            Pi.zero_apply, add_zero]
          rfl
      · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
          ((continuous_subtype_val.comp p.continuous).continuousAt.preimage_mem_nhds
            ((hNo x).mem_nhds (x := (p t₀ : M)) hyx))
        filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
        have hseg : ∀ r, (p.subpath t₀ t r : M) ∈ N x := fun r => by
          have hm : p.subpath t₀ t r ∈ range (p.subpath t₀ t) := ⟨r, rfl⟩
          rw [Path.range_subpath] at hm
          obtain ⟨u, hu, hur⟩ := hm
          rw [← hur]
          refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht)))
          rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
          exact abs_sub_left_of_mem_uIcc ⟨hu.1, hu.2⟩
        have h1 : P q (p.subpath 0 t) =
            transportVector ((τ q).toFun (p.subpath t₀ t)) (P q (p.subpath 0 t₀)) +
              P q (p.subpath t₀ t) := by
          rw [← hlaw]
          exact hhom q ⟨(Path.Homotopy.subpathTransSubpath p 0 t₀ t).symm⟩
        have h2 := (hψ x).map_path q (p.subpath t₀ t) hseg
        show P q (p.subpath 0 t) - H q (p t) =
          ψ x q (p t) - H q (p t) + transportVector (h x q (p t)) C
        rw [h1, h2, hτ q (hNo x) (hh x q) _ hseg, transportVector_mul, transportVector_mul]
        simp only [C, y, Function.comp_apply, transportVector_sub]
        abel
    rw [period_eq (hA q) hv]
    · show P q (p.subpath 0 1) - H q (p 1) = P q p
      rw [hcongr (p.subpath 0 1) p p.source p.target fun t => by simp [Path.subpath_zero_one],
        p.target, hH0, sub_zero]
    · show P q (p.subpath 0 0) - H q (p 0) = 0
      rw [hcongr (p.subpath 0 0) (Path.refl x₀) p.source p.source fun t => by simp [Path.subpath],
        hrefl, p.source, hH0, sub_zero]
  · refine ⟨fun q z hz => ?_, ?_⟩
    · have hzO : z ∈ O ∩ N' := ⟨hSO (subset_closure hz.2), hz.1⟩
      obtain ⟨h1, -, h3⟩ := hmain _ _ hφ q z hzO
      refine ⟨h1, by simp [hφ.re_eq_zero, hHre], fun a => ?_⟩
      rw [h3 a, ← hΦ _ _ hφ q a z hzO]
      simp only [b, show χ z = 1 from hχ1 (subset_closure hz.2), one_smul]
    · rintro ⟨q, z⟩ ⟨-, hz⟩
      exact (hmain _ _ hφ q z ⟨hSO (subset_closure hz.2), hz.1⟩).2.1.continuousWithinAt

end FarTopology.InstantonClosed.Casson

end
