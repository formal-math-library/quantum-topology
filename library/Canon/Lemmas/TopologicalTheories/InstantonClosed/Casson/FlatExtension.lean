/-
Transports of flat connections over any space, and gauge equivalence from holonomies.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatTransport
import Mathlib.Analysis.Convex.Contractible

/-!
# Gauge equivalence from the holonomy

The transport of a connection exists over every space mapped to a set where it is flat, since on a
compact space it is unique.  On a connected open set two flat connections are carried the one to
the other by a gauge transformation exactly when their holonomies are conjugate, and the
transformation is fixed by its value at one point.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_isFlatTransport_of_flat`: transports over any space.
* `FarTopology.InstantonClosed.Casson.IsFlatTransport.eq_gauge`: covariance on an open set.
* `FarTopology.InstantonClosed.Casson.exists_gaugeTransform_of_holonomyHom`: existence.
* `FarTopology.InstantonClosed.Casson.eqOn_of_gaugeTransform_eq`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A A' : Form M} {X : Type} [TopologicalSpace X] {j : X → M}

/-- Along a constant map the transport is trivial. -/
theorem IsFlatTransport.toFun_eq_one_of_const (hA : IsConnection A) {Y : Type} [TopologicalSpace Y]
    {f : Y → M}
    (hflat : ∀ y, ∀ᶠ z in 𝓝 (f y), ∀ a, starCurvature e A a z = 0)
    {τ : PathTransport Y (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A f τ)
    (hconst : ∀ y y', f y = f y') {a b : Y} (p : Path a b) : τ.toFun p = 1 := by
  obtain ⟨V, h, hV, hxV, hh⟩ := exists_isUnitGauge hA (hflat a)
  rw [hτ hV hh p fun t => show f (p t) ∈ V by rw [hconst (p t) a]; exact hxV]
  simp [hconst b a]

/-- **Transports over any space** mapped into a set where the connection is flat. -/
theorem exists_isFlatTransport_of_flat (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0) :
    ∃ τ : PathTransport X (unitary ℍ[ℝ]), IsFlatTransport e A j τ := by
  choose T hT using fun {a b : X} (γ : Path a b) =>
    exists_isFlatTransport (e := e) (X := I) hA (hj.comp γ.continuous) fun t => hflat (γ t)
  let q : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let τ : PathTransport X (unitary ℍ[ℝ]) :=
    { toFun := fun γ => (T γ).toFun q
      map_trans := fun {x y z} γ γ' => by
        let φ₁ : C(I, I) := ⟨fun t => ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
          by fun_prop⟩
        let φ₂ : C(I, I) := ⟨fun t => ⟨(t + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
          by fun_prop⟩
        have h₁ : (γ.trans γ' : I → X) ∘ φ₁ = γ := by
          funext t
          have ht : ((φ₁ t : I) : ℝ) ≤ 1 / 2 := by
            show (t : ℝ) / 2 ≤ 1 / 2
            linarith [t.2.2]
          rw [Function.comp_apply, Path.trans_apply, dif_pos ht]
          exact congrArg γ (Subtype.ext (by show 2 * ((t : ℝ) / 2) = t; ring))
        have h₂ : (γ.trans γ' : I → X) ∘ φ₂ = γ' := by
          funext t
          rw [Function.comp_apply, Path.trans_apply]
          split_ifs with ht
          · have ht0 : (t : ℝ) = 0 := by
              have : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := ht
              linarith [t.2.1]
            obtain rfl : t = 0 := Subtype.ext ht0
            rw [show (⟨2 * (φ₂ 0 : ℝ), _⟩ : I) = 1 from Subtype.ext (by simp [φ₂]), γ.target,
              γ'.source]
          · exact congrArg γ' (Subtype.ext (by show 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring))
        have e₁ : (T (γ.trans γ')).comap φ₁ = T γ := by
          refine IsFlatTransport.unique hA (hj.comp γ.continuous) (fun t => hflat _) ?_ (hT γ)
          have := (hT (γ.trans γ')).comap φ₁
          rwa [Function.comp_assoc, h₁] at this
        have e₂ : (T (γ.trans γ')).comap φ₂ = T γ' := by
          refine IsFlatTransport.unique hA (hj.comp γ'.continuous) (fun t => hflat _) ?_ (hT γ')
          have := (hT (γ.trans γ')).comap φ₂
          rwa [Function.comp_assoc, h₂] at this
        rw [← e₁, ← e₂]
        show _ = (T (γ.trans γ')).toFun (q.map φ₁.continuous) *
          (T (γ.trans γ')).toFun (q.map φ₂.continuous)
        have h0 : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
        have h1 : φ₁ 1 = φ₂ 0 := Subtype.ext (by simp [φ₁, φ₂])
        have h2 : (1 : I) = φ₂ 1 := Subtype.ext (by simp [φ₂])
        rw [← (T _).toFun_congr ((q.map φ₁.continuous).cast h0.symm rfl) (q.map φ₁.continuous)
            fun _ => rfl, ← (T _).toFun_congr ((q.map φ₂.continuous).cast h1 h2)
            (q.map φ₂.continuous) fun _ => rfl, ← (T _).map_trans]
        exact (T _).map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
      map_homotopic := fun {x y γ γ'} hγ => by
        obtain ⟨F⟩ := hγ
        obtain ⟨ρ₂, hρ₂⟩ := exists_isFlatTransport (e := e) (X := I × I) hA
          (hj.comp F.continuous) fun st => hflat (F st)
        let ι (s : I) : C(I, I × I) := ⟨fun t => (s, t), by fun_prop⟩
        let κ (t : I) : C(I, I × I) := ⟨fun s => (s, t), by fun_prop⟩
        have hedge : ∀ {δ : Path x y} (s : I), (∀ t, F (s, t) = δ t) → ρ₂.comap (ι s) = T δ :=
          fun {δ} s hs => by
          refine IsFlatTransport.unique hA (hj.comp δ.continuous) (fun t => hflat _) ?_ (hT δ)
          have := hρ₂.comap (ι s)
          rwa [show (j ∘ (F : I × I → X)) ∘ ι s = j ∘ δ from
            funext fun t => congrArg j (hs t)] at this
        have hside : ∀ t : I, (t = 0 ∨ t = 1) → ρ₂.toFun (q.map (κ t).continuous) = 1 :=
          fun t ht => by
          refine IsFlatTransport.toFun_eq_one_of_const hA
            (fun s => hflat _) (hρ₂.comap (κ t))
            (fun s s' => congrArg j ?_) q
          rcases ht with rfl | rfl <;> simp [κ]
        show (T γ).toFun q = (T γ').toFun q
        rw [← hedge 0 F.apply_zero, ← hedge 1 F.apply_one]
        show ρ₂.toFun (q.map (ι 0).continuous) = ρ₂.toFun (q.map (ι 1).continuous)
        let s₁ : Path (((0 : I), (1 : I))) (1, 1) := q.map (κ 1).continuous
        let s₀ : Path (((0 : I), (0 : I))) (1, 0) := q.map (κ 0).continuous
        let b₀ : Path (((0 : I), (0 : I))) (0, 1) := q.map (ι 0).continuous
        let b₁ : Path (((1 : I), (0 : I))) (1, 1) := q.map (ι 1).continuous
        have key : (b₀.trans s₁).Homotopic (s₀.trans b₁) := SimplyConnectedSpace.paths_homotopic _ _
        have := ρ₂.map_homotopic key
        rw [ρ₂.map_trans, ρ₂.map_trans, show ρ₂.toFun s₁ = 1 from hside 1 (Or.inr rfl),
          show ρ₂.toFun s₀ = 1 from hside 0 (Or.inl rfl), mul_one, one_mul] at this
        exact this }
  refine ⟨τ, fun V hV h hh a b γ hγ => ?_⟩
  refine (hT γ hV hh q fun t => hγ t).trans ?_
  simp

/-- **Covariance**: a map to the unit quaternions which carries `A` to `A'` near the image
gauges the transport of `A` to that of `A'`. -/
theorem IsFlatTransport.eq_gauge (hA : IsConnection A) (hA' : IsConnection A')
    (hj : Continuous j) {U : Set M} (hU : IsOpen U) (hjU : ∀ x, j x ∈ U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hflat' : ∀ x ∈ U, ∀ a, starCurvature e A' a x = 0) {k : M → unitary ℍ[ℝ]}
    (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (k y : ℍ[ℝ])) U)
    (he : ∀ y ∈ U, ∀ a, A' a y = gaugeTransform e (fun z => (k z : ℍ[ℝ])) A a y)
    {τ τ' : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A j τ)
    (hτ' : IsFlatTransport e A' j τ') : τ' = τ.gauge (k ∘ j) := by
  have hev : ∀ {B : Form M}, (∀ x ∈ U, ∀ a, starCurvature e B a x = 0) →
      ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e B a y = 0 := fun hB x =>
    eventually_of_mem (hU.mem_nhds (hjU x)) hB
  refine hτ'.unique hA' hj (hev hflat') (.of_forall_exists hA' hj fun x => ?_)
  obtain ⟨V, h, hV, hxV, hh⟩ := exists_isUnitGauge hA (hev hflat x)
  have hVU : IsUnitGauge e A (V ∩ U) h :=
    ⟨hh.1.mono inter_subset_left, fun y hy => hh.2 y hy.1⟩
  refine ⟨V ∩ U, fun y => h y * k y, hV.inter hU, ⟨hxV, hjU x⟩, ⟨?_, fun y hy a => ?_⟩,
    fun a b γ hγ => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      (hVU.1.prodMk_space (hk.mono inter_subset_right))
  · have hd := e.deriv_fun_mul a
      ((hh.1.contMDiffAt (hV.mem_nhds hy.1)).mdifferentiableAt (by simp))
      ((hk.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp))
    have hi : (k y : ℍ[ℝ])⁻¹ = star (k y : ℍ[ℝ]) :=
      inv_eq_of_mul_eq_one_right (Unitary.mem_iff.1 (k y).2).2
    simp only [Submonoid.coe_mul, hd, he y hy.2 a, gaugeTransform, hi, hVU.2 y hy a, star_mul,
      mul_add, mul_assoc]
    rw [← mul_assoc (star (h y : ℍ[ℝ])) (h y : ℍ[ℝ]), (Unitary.mem_iff.1 (h y).2).1, one_mul]
    abel
  · rw [PathTransport.gauge_toFun, hτ (hV.inter hU) hVU γ hγ]
    simp only [Function.comp_apply]
    group

/-- The product of two pure gauges around a constant carries the one connection to the other. -/
theorem gaugeTransform_inv_mul_mul (hA : IsConnection A) {V : Set M} (hV : IsOpen V)
    {h h' : M → unitary ℍ[ℝ]} (hh : IsUnitGauge e A V h) (hh' : IsUnitGauge e A' V h')
    (k : unitary ℍ[ℝ]) {x : M} (hx : x ∈ V) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (((h y)⁻¹ * k * h' y : unitary ℍ[ℝ]) : ℍ[ℝ])) x ∧
      ∀ a, A' a x =
        gaugeTransform e (fun y => (((h y)⁻¹ * k * h' y : unitary ℍ[ℝ]) : ℍ[ℝ])) A a x := by
  set g : M → ℍ[ℝ] := fun y => (h y : ℍ[ℝ])
  set g' : M → ℍ[ℝ] := fun y => (h' y : ℍ[ℝ])
  have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g x := hh.1.contMDiffAt (hV.mem_nhds hx)
  have hg' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g' x := hh'.1.contMDiffAt (hV.mem_nhds hx)
  have hfun : (fun y => (((h y)⁻¹ * k * h' y : unitary ℍ[ℝ]) : ℍ[ℝ])) =
      fun y => star (g y) * (k : ℍ[ℝ]) * g' y := rfl
  rw [hfun]
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hgs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => star (g y)) x := by
    simpa only [← hL, Function.comp_def] using L.contDiff.contDiffAt.comp_contMDiffAt hg
  have hgk : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => star (g y) * (k : ℍ[ℝ])) x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt (hgs.prodMk_space contMDiffAt_const)
  refine ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt (hgk.prodMk_space hg'),
    fun a => ?_⟩
  have hd : e.deriv a g x = g x * A a x := by
    rw [hh.2 x hx a, ← mul_assoc, (Unitary.mem_iff.1 (h x).2).2, one_mul]
  have hd' : e.deriv a g' x = g' x * A' a x := by
    rw [hh'.2 x hx a, ← mul_assoc, (Unitary.mem_iff.1 (h' x).2).2, one_mul]
  have hdp : e.deriv a (fun y => star (g y) * (k : ℍ[ℝ]) * g' y) x =
      -(A a x * (star (g x) * k * g' x)) + star (g x) * k * g' x * A' a x := by
    rw [e.deriv_fun_mul a (hgk.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp)),
      e.deriv_fun_mul a (hgs.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      e.deriv_star a (hg.mdifferentiableAt (by simp)), hd, hd', star_mul,
      show star (A a x) = -A a x from Quaternion.star_eq_neg.2 ((hA a).2 x),
      show e.deriv a (fun _ => (k : ℍ[ℝ])) x = 0 from
        Manifold.frameDeriv_fun_const e.toFun a (k : ℍ[ℝ]) x]
    noncomm_ring
  have hmem := Unitary.mem_iff.1 ((h x)⁻¹ * k * h' x).2
  rw [gaugeTransform, inv_eq_of_mul_eq_one_right
    (show star (g x) * k * g' x * star (star (g x) * k * g' x) = 1 from hmem.2), hdp]
  calc A' a x = star (star (g x) * k * g' x) * (star (g x) * k * g' x) * A' a x := by
        rw [show star (star (g x) * k * g' x) * (star (g x) * k * g' x) = 1 from hmem.1, one_mul]
    _ = _ := by noncomm_ring

/-- **Existence.**  Flat connections on a connected open set whose holonomies are conjugate by
`c` differ by a gauge transformation of the set with value `c` at the base point. -/
theorem exists_gaugeTransform_of_holonomyHom (hA : IsConnection A) (hA' : IsConnection A')
    {U : Set M} (hU : IsOpen U) (hc : IsConnected U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hflat' : ∀ x ∈ U, ∀ a, starCurvature e A' a x = 0) {x₀ : U}
    {τ τ' : PathTransport U (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A Subtype.val τ)
    (hτ' : IsFlatTransport e A' Subtype.val τ') (c : unitary ℍ[ℝ])
    (hloop : ∀ γ, τ'.holonomyHom x₀ γ = c⁻¹ * τ.holonomyHom x₀ γ * c) :
    ∃ g : M → unitary ℍ[ℝ], g x₀ = c ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (g y : ℍ[ℝ])) U ∧
      ∀ x ∈ U, ∀ a, A' a x = gaugeTransform e (fun y => (g y : ℍ[ℝ])) A a x := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 (hU.isConnected_iff_isPathConnected.1 hc)
  let γ (x : U) : Path x₀ x := PathConnectedSpace.somePath x₀ x
  have hind : ∀ (x : U) (δ : Path x₀ x),
      (τ.toFun δ)⁻¹ * c * τ'.toFun δ = (τ.toFun (γ x))⁻¹ * c * τ'.toFun (γ x) := fun x δ => by
    have hsymm : ∀ (ρ : PathTransport U (unitary ℍ[ℝ])) {a b : U} (p : Path a b),
        ρ.toFun p.symm = (ρ.toFun p)⁻¹ := fun ρ a b p => eq_inv_of_mul_eq_one_left <| by
      rw [← ρ.map_trans, ρ.map_homotopic (γ' := Path.refl b) ⟨(Path.Homotopy.reflSymmTrans p).symm⟩,
        ρ.map_refl]
    have h := hloop (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (δ.trans (γ x).symm)))
    rw [τ'.holonomyHom_mk, τ.holonomyHom_mk, τ'.map_trans, τ.map_trans, hsymm, hsymm, mul_inv_rev,
      mul_inv_rev, inv_inv, inv_inv] at h
    have h2 : τ'.toFun (γ x) = c⁻¹ * (τ.toFun (γ x) * (τ.toFun δ)⁻¹) * c * τ'.toFun δ := by
      rw [← h, inv_mul_cancel_right]
    rw [h2]
    group
  let g : M → unitary ℍ[ℝ] := fun y => if hy : y ∈ U then
    (τ.toFun (γ ⟨y, hy⟩))⁻¹ * c * τ'.toFun (γ ⟨y, hy⟩) else 1
  have hg : ∀ (x : U) (δ : Path x₀ x), g x = (τ.toFun δ)⁻¹ * c * τ'.toFun δ := fun x δ => by
    simp only [g, dif_pos x.2]
    exact (hind x δ).symm
  refine ⟨g, ?_, ?_⟩
  · rw [hg x₀ (Path.refl x₀), τ.map_refl, τ'.map_refl, inv_one, one_mul, mul_one]
  -- near a point the map is a product of pure gauges
  suffices hloc : ∀ x ∈ U, ∃ s : M → unitary ℍ[ℝ],
      (fun y => (g y : ℍ[ℝ])) =ᶠ[𝓝 x] (fun y => (s y : ℍ[ℝ])) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (s y : ℍ[ℝ])) x ∧
      ∀ a, A' a x = gaugeTransform e (fun y => (s y : ℍ[ℝ])) A a x by
    refine ⟨fun x hx => ?_, fun x hx a => ?_⟩
    · obtain ⟨s, hgs, hs, -⟩ := hloc x hx
      exact (hs.congr_of_eventuallyEq hgs).contMDiffWithinAt
    · obtain ⟨s, hgs, -, hs⟩ := hloc x hx
      rw [hs a, gaugeTransform_congr_germ e hgs (rfl : A a x = A a x)]
  intro x hx
  have hev : ∀ {B : Form M}, (∀ x ∈ U, ∀ a, starCurvature e B a x = 0) →
      ∀ᶠ y in 𝓝 x, ∀ a, starCurvature e B a y = 0 := fun hB =>
    eventually_of_mem (hU.mem_nhds hx) hB
  obtain ⟨V, h, hV, hxV, hh⟩ := exists_isUnitGauge hA (hev hflat)
  obtain ⟨V', h', hV', hxV', hh'⟩ := exists_isUnitGauge hA' (hev hflat')
  obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
    (((hV.inter hV').inter hU).mem_nhds (x := x) ⟨⟨hxV, hxV'⟩, hx⟩)
  have hhN : IsUnitGauge e A N h :=
    ⟨hh.1.mono fun y hy => (hNsub hy).1.1, fun y hy => hh.2 y (hNsub hy).1.1⟩
  have hhN' : IsUnitGauge e A' N h' :=
    ⟨hh'.1.mono fun y hy => (hNsub hy).1.2, fun y hy => hh'.2 y (hNsub hy).1.2⟩
  set k := h x * g x * (h' x)⁻¹ with hk
  refine ⟨fun y => (h y)⁻¹ * k * h' y, ?_, gaugeTransform_inv_mul_mul hA hNo hhN hhN' k hxN⟩
  filter_upwards [hNo.mem_nhds hxN] with y hy
  obtain ⟨δ₀, hδ₀⟩ := hNc.joinedIn x hxN y hy
  let δ : Path (⟨x, hx⟩ : U) ⟨y, (hNsub hy).2⟩ :=
    ⟨⟨fun t => ⟨δ₀ t, (hNsub (hδ₀ t)).2⟩, δ₀.continuous.subtype_mk _⟩,
      Subtype.ext δ₀.source, Subtype.ext δ₀.target⟩
  refine congrArg Subtype.val ?_
  rw [hg ⟨y, (hNsub hy).2⟩ ((γ ⟨x, hx⟩).trans δ), τ.map_trans, τ'.map_trans,
    hτ hNo hhN δ fun t => hδ₀ t, hτ' hNo hhN' δ fun t => hδ₀ t, hk, hg ⟨x, hx⟩ (γ ⟨x, hx⟩)]
  simp only [Function.comp_apply]
  group

/-- **Uniqueness.**  Gauge transformations of a connected open set which carry a flat connection
to one and the same connection and agree at a point agree on the set. -/
theorem eqOn_of_gaugeTransform_eq (hA : IsConnection A) (hA' : IsConnection A')
    {U : Set M} (hU : IsOpen U) (hc : IsConnected U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hflat' : ∀ x ∈ U, ∀ a, starCurvature e A' a x = 0) {g g' : M → unitary ℍ[ℝ]}
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (g y : ℍ[ℝ])) U)
    (hg' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (g' y : ℍ[ℝ])) U)
    (he : ∀ x ∈ U, ∀ a, A' a x = gaugeTransform e (fun y => (g y : ℍ[ℝ])) A a x)
    (he' : ∀ x ∈ U, ∀ a, A' a x = gaugeTransform e (fun y => (g' y : ℍ[ℝ])) A a x) {x₀ : M}
    (hx₀ : x₀ ∈ U) (heq : g x₀ = g' x₀) : EqOn g g' U := fun x hx => by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1 (hU.isConnected_iff_isPathConnected.1 hc)
  have hev : ∀ {B : Form M}, (∀ x ∈ U, ∀ a, starCurvature e B a x = 0) →
      ∀ y : U, ∀ᶠ z in 𝓝 (y : M), ∀ a, starCurvature e B a z = 0 := fun hB y =>
    eventually_of_mem (hU.mem_nhds y.2) hB
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat (X := U) hA continuous_subtype_val (hev hflat)
  obtain ⟨τ', hτ'⟩ :=
    exists_isFlatTransport_of_flat (X := U) hA' continuous_subtype_val (hev hflat')
  let p := PathConnectedSpace.somePath (⟨x₀, hx₀⟩ : U) ⟨x, hx⟩
  have h := congrArg (fun ρ : PathTransport U (unitary ℍ[ℝ]) => ρ.toFun p)
    ((hτ.eq_gauge hA hA' continuous_subtype_val hU Subtype.prop hflat hflat' hg he hτ').symm.trans
      (hτ.eq_gauge hA hA' continuous_subtype_val hU Subtype.prop hflat hflat' hg' he' hτ'))
  simp only [PathTransport.gauge_toFun, Function.comp_apply, heq] at h
  exact mul_left_cancel h

end FarTopology.InstantonClosed.Casson

end
