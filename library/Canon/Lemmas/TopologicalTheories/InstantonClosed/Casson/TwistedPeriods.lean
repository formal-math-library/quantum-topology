/-
Primitives of twisted closed forms with vanishing periods.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistedPoincare

/-!
# Twisted periods

A primitive along a map is a function which near each point is a primitive of the form read along
the map.  Along paths in an open set where the connection is flat and the form closed they exist
with every starting value and are determined by it, and along homotopic paths they have the same
end.  So the loops along which the primitive from `0` returns to `0` form a subgroup, and if it is
everything the form is a covariant derivative on the set.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsPrimitiveOn`,
  `FarTopology.InstantonClosed.Casson.IsPrimitiveAlong`,
  `FarTopology.InstantonClosed.Casson.HasZeroPeriod`.

## Main results

* `FarTopology.InstantonClosed.Casson.IsPrimitiveAlong.eq`,
  `FarTopology.InstantonClosed.Casson.exists_isPrimitiveAlong`.
* `FarTopology.InstantonClosed.Casson.exists_isPrimitiveOn_of_periods`: vanishing periods on a
  generating set give a primitive on the whole open set.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A smooth function with values in the Lie algebra and covariant derivative `b` on `V`. -/
def IsPrimitiveOn (A b : Form M) (V : Set M) (ψ : M → ℍ[ℝ]) : Prop :=
  ∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ x ∧ (ψ x).re = 0 ∧
    ∀ a, covDeriv e A ψ a x = b a x

/-- A primitive of `b` along a map: near each point a primitive read along the map. -/
def IsPrimitiveAlong (A b : Form M) {Z : Type*} [TopologicalSpace Z] (γ : Z → M)
    (v : Z → ℍ[ℝ]) : Prop :=
  ∀ z, ∃ (V : Set M) (ψ : M → ℍ[ℝ]), IsOpen V ∧ γ z ∈ V ∧ IsPrimitiveOn e A b V ψ ∧
    ∀ᶠ z' in 𝓝 z, v z' = ψ (γ z')

variable {e} {A b : Form M} {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {v v' : Z → ℍ[ℝ]}

/-- Primitives along a map have values in the Lie algebra. -/
theorem IsPrimitiveAlong.re_eq_zero (h : IsPrimitiveAlong e A b γ v) (z : Z) : (v z).re = 0 := by
  obtain ⟨V, ψ, -, hz, hψ, hev⟩ := h z
  rw [hev.self_of_nhds]
  exact (hψ _ hz).2.1

/-- A primitive along a map is one along its composition with a map. -/
theorem IsPrimitiveAlong.comp (h : IsPrimitiveAlong e A b γ v) {Z' : Type*} [TopologicalSpace Z']
    {φ : Z' → Z} (hφ : Continuous φ) : IsPrimitiveAlong e A b (γ ∘ φ) (v ∘ φ) := fun z => by
  obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := h (φ z)
  exact ⟨V, ψ, hV, hz, hψ, hφ.continuousAt.eventually hev⟩

/-- Two primitives near a point which agree at the point agree near it, and else nowhere. -/
theorem eventually_eq_iff_of_isPrimitiveOn (hA : IsConnection A) {V V' : Set M} {ψ ψ' : M → ℍ[ℝ]}
    (hV : IsOpen V) (hV' : IsOpen V') (hψ : IsPrimitiveOn e A b V ψ)
    (hψ' : IsPrimitiveOn e A b V' ψ') {x : M} (hx : x ∈ V) (hx' : x ∈ V') :
    ∀ᶠ y in 𝓝 x, ψ y = ψ' y ↔ ψ x = ψ' x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
    ((hV.inter hV').mem_nhds (x := x) ⟨hx, hx'⟩)
  filter_upwards [hNo.mem_nhds hxN] with y hy
  have key : ∀ {z w : M}, z ∈ N → w ∈ N → ψ z = ψ' z → ψ w = ψ' w := fun hz hw he =>
    eqOn_of_covDeriv_eq (e := e) hA hNo hNc.isConnected.isPreconnected
      (fun q hq => (hψ q (hNsub hq).1).1.mdifferentiableAt (by simp))
      (fun q hq => (hψ' q (hNsub hq).2).1.mdifferentiableAt (by simp))
      (fun q hq a => by rw [(hψ q (hNsub hq).1).2.2 a, (hψ' q (hNsub hq).2).2.2 a]) hz he hw
  exact ⟨key hy hxN, key hxN hy⟩

/-- **Uniqueness**: primitives along a map of a connected space are determined by one value. -/
theorem IsPrimitiveAlong.eq (hA : IsConnection A) [PreconnectedSpace Z] (hγ : Continuous γ)
    (h : IsPrimitiveAlong e A b γ v) (h' : IsPrimitiveAlong e A b γ v') {z₀ : Z}
    (h₀ : v z₀ = v' z₀) : v = v' := by
  have hlc : IsLocallyConstant fun z => v z = v' z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := h z
      obtain ⟨V', ψ', hV', hz', hψ', hev'⟩ := h' z
      filter_upwards [hev, hev', hγ.continuousAt.eventually
        (eventually_eq_iff_of_isPrimitiveOn hA hV hV' hψ hψ' hz hz')] with y e1 e2 hy
      rw [e1, e2, hev.self_of_nhds, hev'.self_of_nhds]
      exact propext hy
  funext z
  rw [hlc.apply_eq_of_preconnectedSpace z z₀]
  exact h₀

variable [T2Space M] {U : Set M}

/-- Primitives near a point with any value there. -/
theorem exists_isPrimitiveOn_nhds (hA : IsConnection A) (hb : IsConnection b) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hcl : ∀ x ∈ U, ∀ a, starCovCurl e A b a x = 0) {x : M} (hx : x ∈ U) {η : ℍ[ℝ]}
    (hη : η.re = 0) :
    ∃ (V : Set M) (ψ : M → ℍ[ℝ]), IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ V ⊆ U ∧ ψ x = η ∧
      IsPrimitiveOn e A b V ψ := by
  obtain ⟨V, ψ, hV, hxV, hVU, hVc, h0, hs, hd⟩ :=
    exists_covDeriv_eq_nhds hA hb hU hflat hcl hx hη
  exact ⟨V, ψ, hV, hxV, hVc, hVU, h0, fun y hy => ⟨(hs y hy).1, (hs y hy).2, hd y hy⟩⟩

/-- **Existence** along maps of simply connected spaces into the open set, with any value at a
point. -/
theorem exists_isPrimitiveAlong (hA : IsConnection A) (hb : IsConnection b) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hcl : ∀ x ∈ U, ∀ a, starCovCurl e A b a x = 0) [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (hγ : Continuous γ) (hγU : ∀ z, γ z ∈ U) (z₀ : Z) {η : ℍ[ℝ]}
    (hη : η.re = 0) : ∃ v, IsPrimitiveAlong e A b γ v ∧ v z₀ = η := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hone : ∀ {q : ℍ[ℝ]}, ‖q‖ = 1 → q * star q = 1 ∧ star q * q = 1 := fun {q} hq => by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  -- the gauges of the connection continued along the map
  choose W₀ h₀ hW₀ hzW₀ hh₀ using fun i : Z =>
    exists_isUnitGauge (e := e) hA ((eventually_mem_nhds_iff.2 (hU.mem_nhds (hγU i))).mono
      fun y hy => hflat y (mem_of_mem_nhds hy))
  obtain ⟨dv, hdv⟩ := exists_forall_eventually_eq_smul (B := Z) (G := unitary ℍ[ℝ])
    (Y := unitary ℍ[ℝ]) (U := fun i => γ ⁻¹' W₀ i) (f := fun i z => h₀ i (γ z))
    (fun i => (hW₀ i).preimage hγ) (fun z => ⟨z, hzW₀ z⟩)
    (fun i j z hz => ⟨h₀ j (γ z) * (h₀ i (γ z))⁻¹, (hγ.continuousAt.eventually
      ((hh₀ i).eventually_mul_inv_eq hA (hW₀ i) (hW₀ j) (hh₀ j) hz.1 hz.2)).mono fun y hy => by
        rw [smul_eq_mul, ← hy, inv_mul_cancel_right]⟩)
    (fun i z _ c hc => mul_eq_right.1 hc.self_of_nhds)
  let w : Z → ℍ[ℝ] := fun z => (dv z : ℍ[ℝ])
  have hw1 : ∀ z, w z * star (w z) = 1 ∧ star (w z) * w z = 1 := fun z =>
    hone (CStarRing.norm_coe_unitary _)
  have hw : ∀ z, ∃ (V : Set M) (g : M → ℍ[ℝ]), IsOpen V ∧ γ z ∈ V ∧
      (∀ x ∈ V, ‖g x‖ = 1 ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g x ∧
        ∀ a, e.deriv a g x = g x * A a x) ∧ ∀ᶠ y in 𝓝 z, w y = g (γ y) := fun z => by
    obtain ⟨c, hc⟩ := hdv z z (hzW₀ z)
    refine ⟨W₀ z, fun x => ((c * h₀ z x : unitary ℍ[ℝ]) : ℍ[ℝ]), hW₀ z, hzW₀ z,
      fun x hx => ?_, hc.mono fun y hy => congrArg Subtype.val hy⟩
    have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q => (h₀ z q : ℍ[ℝ])) x :=
      (hh₀ z).1.contMDiffAt ((hW₀ z).mem_nhds hx)
    refine ⟨CStarRing.norm_coe_unitary _,
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt (contMDiffAt_const.prodMk_space hs),
      fun a => ?_⟩
    have hd : e.deriv a (fun q => (c : ℍ[ℝ]) * (h₀ z q : ℍ[ℝ])) x =
        (c : ℍ[ℝ]) * e.deriv a (fun q => (h₀ z q : ℍ[ℝ])) x :=
      Manifold.frameDeriv_clm_apply e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ] c)
        (hs.mdifferentiableAt (by simp))
    refine hd.trans ?_
    show _ = (c : ℍ[ℝ]) * (h₀ z x : ℍ[ℝ]) * A a x
    rw [(hh₀ z).2 x hx a, mul_assoc, ← mul_assoc (h₀ z x : ℍ[ℝ]),
      (Unitary.mem_iff.1 (h₀ z x).2).2, one_mul]
  -- read in a development, two primitives differ by a constant
  have hstep : ∀ (V V' : Set M) (ψ ψ' : M → ℍ[ℝ]), IsOpen V → IsOpen V' →
      IsPrimitiveOn e A b V ψ → IsPrimitiveOn e A b V' ψ' → ∀ z, γ z ∈ V → γ z ∈ V' →
      ∀ᶠ y in 𝓝 z, w y * ψ' (γ y) * star (w y) - w y * ψ (γ y) * star (w y) =
        w z * ψ' (γ z) * star (w z) - w z * ψ (γ z) * star (w z) := by
    intro V V' ψ ψ' hV hV' hψ hψ' z hz hz'
    obtain ⟨W, g, hW, hzW, hg, hev⟩ := hw z
    obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
      (((hV.inter hV').inter hW).mem_nhds (x := γ z) ⟨⟨hz, hz'⟩, hzW⟩)
    set c : ℍ[ℝ] := g (γ z) * (ψ' (γ z) - ψ (γ z)) * star (g (γ z))
    obtain ⟨k, hk, hkg⟩ := exists_gaugeGroup_eventuallyEq hW
      (fun y hy => (hg y hy).2.1.contMDiffWithinAt) (fun y hy => (hg y hy).1) hzW
    obtain ⟨N', hN's, hN'o, hzN'⟩ := mem_nhds_iff.1
      (hkg.eventuallyEq_nhds.and (hNo.mem_nhds hxN))
    obtain ⟨N₁, hN₁o, hzN₁, hN₁sub, hN₁c⟩ := PathTransport.exists_isOpen_isPathConnected
      (hN'o.mem_nhds hzN')
    have hcs : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun q => star (k q) * c * k q) y :=
      fun y => ((mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hk) y).mul
        mdifferentiableAt_const).mul (mdifferentiableAt_of_mem_gaugeGroup hk y)
    have heq := eqOn_of_covDeriv_eq (e := e) hA hN₁o hN₁c.isConnected.isPreconnected
      (γ := fun q => ψ q + star (k q) * c * k q) (γ' := ψ')
      (fun y hy => ((hψ y (hNsub (hN's (hN₁sub hy)).2).1.1).1.mdifferentiableAt (by simp)).add
        (hcs y))
      (fun y hy => (hψ' y (hNsub (hN's (hN₁sub hy)).2).1.2).1.mdifferentiableAt (by simp))
      (fun y hy a => by
        obtain ⟨hky, hyN⟩ := hN's (hN₁sub hy)
        obtain ⟨⟨hyV, hyV'⟩, hyW⟩ := hNsub hyN
        have hkA : ∀ a, e.deriv a k y = k y * A a y := fun a => by
          rw [deriv_congr_germ e a hky, hky.eq_of_nhds, (hg y hyW).2.2 a]
        have hpar : covDeriv e A (fun q => star (k q) * c * k q) a y = 0 := by
          rw [covDeriv_star_mul_mul hk mdifferentiableAt_const hkA a]
          simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, zero_apply]
          show star (k y) * (0 : ℍ[ℝ]) * k y = 0
          simp
        have hd : e.deriv a (fun q => ψ q + star (k q) * c * k q) y =
            e.deriv a ψ y + e.deriv a (fun q => star (k q) * c * k q) y :=
          e.deriv_fun_add a (p := ψ) (q := fun q => star (k q) * c * k q)
            ((hψ y hyV).1.mdifferentiableAt (by simp)) (hcs y)
        rw [(hψ' y hyV').2.2 a, ← (hψ y hyV).2.2 a, ← add_zero (covDeriv e A ψ a y), ← hpar]
        simp only [covDeriv, hd, Ring.lie_def, mul_add, add_mul]
        abel)
      hzN₁ (by
        show ψ (γ z) + star (k (γ z)) * c * k (γ z) = ψ' (γ z)
        have hn := hone (hg _ hzW).1
        rw [hkg.eq_of_nhds]
        simp only [c, ← mul_assoc, hn.2, one_mul]
        rw [mul_assoc (ψ' (γ z) - ψ (γ z)), hn.2, mul_one, add_sub_cancel])
    filter_upwards [hev, hγ.continuousAt.eventually (hN₁o.mem_nhds hzN₁)] with y e1 hy
    obtain ⟨hky, hyN⟩ := hN's (hN₁sub hy)
    have hn := hone (hg _ (hNsub hyN).2).1
    have hh : ψ (γ y) + star (k (γ y)) * c * k (γ y) = ψ' (γ y) := heq hy
    rw [e1, hev.self_of_nhds, ← hh, hky.eq_of_nhds]
    simp only [mul_add, add_mul, ← mul_assoc, hn.1, one_mul, add_sub_cancel_left]
    rw [mul_assoc c, hn.1, mul_one]
    simp [c, mul_sub, sub_mul]
  choose V ψ hV hxV hVc hVU hψ0 hψ using fun i : Z =>
    exists_isPrimitiveOn_nhds hA hb hU hflat hcl (hγU i) (η := 0) (by simp)
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := Z) (G := Multiplicative ℍ[ℝ])
    (Y := ℍ[ℝ]) (U := fun i => γ ⁻¹' V i) (f := fun i z => w z * ψ i (γ z) * star (w z))
    (fun i => (hV i).preimage hγ) (fun z => ⟨z, hxV _⟩)
    (fun i j z hz => ⟨Multiplicative.ofAdd
      (w z * ψ j (γ z) * star (w z) - w z * ψ i (γ z) * star (w z)),
      (hstep _ _ _ _ (hV i) (hV j) (hψ i) (hψ j) z hz.1 hz.2).mono fun y hy => by
        rw [← hy]
        exact (sub_add_cancel _ _).symm⟩)
    (fun i z _ c hc => by
      have h := hc.self_of_nhds
      exact Multiplicative.toAdd.injective (add_eq_right.1 h))
  refine ⟨fun z => star (w z) * (dev z + (w z₀ * η * star (w z₀) - dev z₀)) * w z, fun z => ?_,
    ?_⟩
  · obtain ⟨c, hc⟩ := hdev z z (hxV z)
    set C : ℍ[ℝ] := c.toAdd + (w z₀ * η * star (w z₀) - dev z₀) with hC
    have hre : ∀ {q p : ℍ[ℝ]}, q.re = 0 → star p * p = 1 → (star p * q * p).re = 0 :=
      fun {q p} hq hp => (re_star_mul_mul hp q).trans hq
    have hre' : ∀ {q p : ℍ[ℝ]}, q.re = 0 → p * star p = 1 → (p * q * star p).re = 0 :=
      fun {q p} hq hp => by simpa using hre (p := star p) hq (by simpa using hp)
    have hdre : IsLocallyConstant fun i => (dev i).re :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun i => by
        obtain ⟨d, hd⟩ := hdev i i (hxV i)
        filter_upwards [hd, hγ.continuousAt.eventually ((hV i).mem_nhds (hxV i))] with y hy hyV
        rw [hy, hd.self_of_nhds]
        show (d.toAdd + _).re = (d.toAdd + _).re
        rw [Quaternion.re_add, Quaternion.re_add, hre' (hψ i _ hyV).2.1 (hw1 y).1,
          hre' (hψ i _ (hxV i)).2.1 (hw1 i).1]
    have hCre : C.re = 0 := by
      have h1 : (dev z).re = c.toAdd.re := by
        rw [hc.self_of_nhds]
        show (c.toAdd + _).re = _
        rw [Quaternion.re_add, hre' (hψ z _ (hxV z)).2.1 (hw1 z).1, add_zero]
      rw [hC, Quaternion.re_add, Quaternion.re_sub, hre' hη (hw1 z₀).1, ← h1,
        hdre.apply_eq_of_preconnectedSpace z z₀]
      ring
    set η' : ℍ[ℝ] := star (w z) * C * w z + ψ z (γ z) with hη'
    obtain ⟨V', ψ', hV', hzV', -, -, hψ'0, hψ'⟩ :=
      exists_isPrimitiveOn_nhds hA hb hU hflat hcl (hγU z) (η := η') (by
        rw [hη', Quaternion.re_add, hre hCre (hw1 z).2, (hψ z _ (hxV z)).2.1, add_zero])
    refine ⟨V', ψ', hV', hzV', hψ', ?_⟩
    filter_upwards [hc, hstep _ _ _ _ (hV z) hV' (hψ z) hψ' z (hxV z) hzV'] with y hy hst
    have hC' : w y * ψ' (γ y) * star (w y) = C + w y * ψ z (γ y) * star (w y) := by
      rw [← sub_eq_iff_eq_add, hst, hψ'0, hη', mul_add, add_mul, add_sub_cancel_right]
      simp only [← mul_assoc, (hw1 z).1, one_mul]
      rw [mul_assoc, (hw1 z).1, mul_one]
    show star (w y) * (dev y + _) * w y = ψ' (γ y)
    have hsum : dev y + (w z₀ * η * star (w z₀) - dev z₀) = w y * ψ' (γ y) * star (w y) := by
      rw [hC', hy, hC]
      show c.toAdd + _ + _ = _
      abel
    rw [hsum]
    simp only [← mul_assoc, (hw1 y).2, one_mul]
    rw [mul_assoc, (hw1 y).2, mul_one]
  · simp only [add_sub_cancel, ← mul_assoc, (hw1 z₀).2, one_mul]
    rw [mul_assoc, (hw1 z₀).2, mul_one]

variable (e) in
/-- The primitive from `0` along the loop returns to `0`. -/
def HasZeroPeriod (A b : Form M) {x : M} (p : Path x x) : Prop :=
  ∃ v, IsPrimitiveAlong e A b p v ∧ v 0 = 0 ∧ v 1 = 0

variable {x y z : M}

omit [T2Space M] in
/-- Primitives along two paths which agree at the common end are one along the composite. -/
theorem IsPrimitiveAlong.trans (hA : IsConnection A) {p : Path x y} {q : Path y z} {v w : I → ℍ[ℝ]}
    (hv : IsPrimitiveAlong e A b p v) (hw : IsPrimitiveAlong e A b q w) (h : v 1 = w 0) :
    ∃ u, IsPrimitiveAlong e A b (p.trans q) u ∧ u 0 = v 0 ∧ u 1 = w 1 := by
  let φ₁ : I → I := fun t => projIcc 0 1 zero_le_one (2 * t)
  let φ₂ : I → I := fun t => projIcc 0 1 zero_le_one (2 * t - 1)
  have hc₁ : Continuous φ₁ := continuous_projIcc.comp (by fun_prop)
  have hc₂ : Continuous φ₂ := continuous_projIcc.comp (by fun_prop)
  have e₁ : ∀ t : I, (t : ℝ) ≤ 1 / 2 → (p.trans q) t = p (φ₁ t) := fun t ht => by
    rw [Path.trans_apply, dif_pos ht]
    exact congrArg p (Subtype.ext (by
      simp [φ₁, projIcc_of_mem _ (show (2 * (t : ℝ)) ∈ Icc 0 1 from
        ⟨by linarith [t.2.1], by linarith⟩)]))
  have e₂ : ∀ t : I, 1 / 2 ≤ (t : ℝ) → (p.trans q) t = q (φ₂ t) := fun t ht => by
    rw [Path.trans_apply]
    have hmem : (2 * (t : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    split_ifs with h'
    · have hh : (t : ℝ) = 1 / 2 := le_antisymm h' ht
      have h1 : φ₂ t = 0 := Subtype.ext (by simp [φ₂, projIcc_of_mem _ hmem, hh])
      rw [h1, q.source]
      refine Eq.trans (congrArg p (Subtype.ext ?_)) p.target
      simp [hh]
    · exact congrArg q (Subtype.ext (by simp [φ₂, projIcc_of_mem _ hmem]))
  let u : I → ℍ[ℝ] := fun t => if (t : ℝ) ≤ 1 / 2 then v (φ₁ t) else w (φ₂ t)
  refine ⟨u, fun t => ?_, ?_, ?_⟩
  · rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := hv (φ₁ t)
      refine ⟨V, ψ, hV, (e₁ t ht.le).symm ▸ hz, hψ, ?_⟩
      filter_upwards [hc₁.continuousAt.eventually hev,
        continuous_subtype_val.continuousAt.eventually (gt_mem_nhds ht)] with s hs hs'
      rw [e₁ s hs'.le, ← hs]
      exact if_pos hs'.le
    · have h1 : φ₁ t = 1 := Subtype.ext (by simp [φ₁, ht])
      have h2 : φ₂ t = 0 := Subtype.ext (by simp [φ₂, ht])
      obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := hv (φ₁ t)
      obtain ⟨V', ψ', hV', hz', hψ', hev'⟩ := hw (φ₂ t)
      rw [h1, p.target] at hz
      rw [h2, q.source] at hz'
      have heq : ψ y = ψ' y := by
        have a1 := hev.self_of_nhds
        have a2 := hev'.self_of_nhds
        rw [h1, p.target] at a1
        rw [h2, q.source] at a2
        rw [← a1, ← a2, h]
      have hxy : (p.trans q) t = y := by rw [e₁ t ht.le, h1, p.target]
      refine ⟨V, ψ, hV, hxy.symm ▸ hz, hψ, ?_⟩
      have hnear := ((p.trans q).continuous.tendsto' t y hxy).eventually
        (eventually_eq_iff_of_isPrimitiveOn hA hV hV' hψ hψ' hz hz')
      filter_upwards [hc₁.continuousAt.eventually hev, hc₂.continuousAt.eventually hev', hnear]
        with s hs hs' hn
      by_cases hs1 : (s : ℝ) ≤ 1 / 2
      · rw [e₁ s hs1, ← hs]
        exact if_pos hs1
      · have hn' := hn.2 heq
        rw [e₂ s (le_of_not_ge hs1)] at hn' ⊢
        rw [hn', ← hs']
        exact if_neg hs1
    · obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := hw (φ₂ t)
      refine ⟨V, ψ, hV, (e₂ t ht.le).symm ▸ hz, hψ, ?_⟩
      filter_upwards [hc₂.continuousAt.eventually hev,
        continuous_subtype_val.continuousAt.eventually (lt_mem_nhds ht)] with s hs hs'
      rw [e₂ s hs'.le, ← hs]
      exact if_neg hs'.not_ge
  · have h0 : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
    simp only [u, Icc.coe_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte, h0]
  · have h0 : φ₂ 1 = 1 := Subtype.ext (by norm_num [φ₂])
    show (if _ then _ else _) = _
    rw [if_neg (by norm_num), h0]

omit [T2Space M] in
/-- A path reversed has the primitive read backwards. -/
theorem IsPrimitiveAlong.symm {p : Path x y} {v : I → ℍ[ℝ]} (hv : IsPrimitiveAlong e A b p v) :
    IsPrimitiveAlong e A b p.symm (v ∘ unitInterval.symm) :=
  hv.comp unitInterval.continuous_symm

/-- Primitives along homotopic paths in the open set with one start have one end. -/
theorem IsPrimitiveAlong.eq_of_homotopic (hA : IsConnection A) (hb : IsConnection b)
    (hU : IsOpen U) (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hcl : ∀ x ∈ U, ∀ a, starCovCurl e A b a x = 0) {u u' : ↥U} {p q : Path u u'}
    (h : p.Homotopic q) {v w : I → ℍ[ℝ]}
    (hv : IsPrimitiveAlong e A b (p.map continuous_subtype_val) v)
    (hw : IsPrimitiveAlong e A b (q.map continuous_subtype_val) w) (h0 : v 0 = w 0) :
    v 1 = w 1 := by
  obtain ⟨F⟩ := h
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hFc : Continuous fun st : I × I => (F st : M) := continuous_subtype_val.comp F.continuous
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_isPrimitiveAlong hA hb hU hflat hcl hFc (fun st => (F st).2)
    (0, 0) (hv.re_eq_zero 0)
  have hside : ∀ t : I, (t = 0 ∨ t = 1) → ∀ s, Φ (s, t) = Φ (0, t) := fun t ht s => by
    have hc := hΦ.comp (φ := fun s : I => (s, t)) (by fun_prop)
    have hconst : ∀ r, (F (r, t) : M) = (F (0, t) : M) := fun r => by
      rcases ht with rfl | rfl <;> simp
    obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := hΦ (0, t)
    have hc' : IsPrimitiveAlong e A b (fun r : I => (F (r, t) : M)) fun _ => Φ (0, t) := fun r =>
      ⟨V, ψ, hV, by
        show (F (r, t) : M) ∈ V
        rw [hconst r]
        exact hz, hψ, Eventually.of_forall fun r' => by
        show Φ (0, t) = ψ (F (r', t) : M)
        rw [hconst r']
        exact hev.self_of_nhds⟩
    exact congrFun (hc.eq hA (hFc.comp (by fun_prop)) hc' (z₀ := 0) rfl) s
  have hedge : ∀ (s : I) {r : Path u u'}, (∀ t, F (s, t) = r t) → ∀ {k : I → ℍ[ℝ]},
      IsPrimitiveAlong e A b (r.map continuous_subtype_val) k → k 0 = Φ (0, 0) →
      k 1 = Φ (0, 1) := fun s r hr k hk h0' => by
    have hc : IsPrimitiveAlong e A b (r.map continuous_subtype_val) fun t => Φ (s, t) := by
      rw [show (r.map continuous_subtype_val : I → M) = fun t => (F (s, t) : M) from
        funext fun t => (congrArg Subtype.val (hr t)).symm]
      exact hΦ.comp (φ := fun t : I => (s, t)) (by fun_prop)
    rw [congrFun (hk.eq hA (r.map continuous_subtype_val).continuous hc
      (z₀ := 0) (by rw [h0', hside 0 (Or.inl rfl) s])) 1, hside 1 (Or.inr rfl) s]
  rw [hedge 0 F.apply_zero hv hΦ0.symm, hedge 1 F.apply_one hw (h0.symm.trans hΦ0.symm)]

/-- **Primitives from vanishing periods.**  A closed form whose periods vanish on generators of
the group of a path connected open set where the connection is flat is a covariant derivative on
the set, of a function vanishing at the base point. -/
theorem exists_isPrimitiveOn_of_periods (hA : IsConnection A) (hb : IsConnection b)
    (hU : IsOpen U) (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hcl : ∀ x ∈ U, ∀ a, starCovCurl e A b a x = 0) [PathConnectedSpace U] (x₀ : U)
    {S : Set (FundamentalGroup U x₀)} (hS : Subgroup.closure S = ⊤)
    (hper : ∀ g ∈ S, ∃ p : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g ∧
        HasZeroPeriod e A b (p.map continuous_subtype_val)) :
    ∃ γ, γ (x₀ : M) = 0 ∧ IsPrimitiveOn e A b U γ := by
  classical
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hlift : ∀ {u u' : ↥U} (p : Path u u') {η : ℍ[ℝ]}, η.re = 0 →
      ∃ v, IsPrimitiveAlong e A b (p.map continuous_subtype_val) v ∧ v 0 = η := fun p η hη =>
    exists_isPrimitiveAlong hA hb hU hflat hcl (p.map continuous_subtype_val).continuous
      (fun t => (p t).2) 0 hη
  let P : FundamentalGroup U x₀ → Prop := fun g => ∀ p : Path x₀ x₀,
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g →
      HasZeroPeriod e A b (p.map continuous_subtype_val)
  have hP : ∀ {g : FundamentalGroup U x₀}, (∃ p : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g ∧
        HasZeroPeriod e A b (p.map continuous_subtype_val)) → P g := by
    rintro g ⟨q, hq, w, hw, hw0, hw1⟩ p hp
    obtain ⟨v, hv, hv0⟩ := hlift p (η := 0) (by simp)
    refine ⟨v, hv, hv0, ?_⟩
    have hhom : p.Homotopic q := Path.Homotopic.Quotient.exact (hp.trans hq.symm)
    rw [hv.eq_of_homotopic hA hb hU hflat hcl hhom hw (hv0.trans hw0.symm), hw1]
  have hall : ∀ g, P g := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hP (hper g hg)
    | one =>
      refine hP ⟨Path.refl x₀, rfl, fun _ => 0, fun t => ?_, rfl, rfl⟩
      obtain ⟨V, ψ, hV, hxV, -, -, h0, hψ⟩ :=
        exists_isPrimitiveOn_nhds hA hb hU hflat hcl x₀.2 (η := 0) (by simp)
      exact ⟨V, ψ, hV, hxV, hψ, Eventually.of_forall fun _ => h0.symm⟩
    | mul g h _ _ hg hh =>
      obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g :=
        Path.Homotopic.Quotient.mk_surjective g
      obtain ⟨q, rfl⟩ : ∃ q : Path x₀ x₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = h :=
        Path.Homotopic.Quotient.mk_surjective h
      obtain ⟨v, hv, hv0, hv1⟩ := hg p rfl
      obtain ⟨w, hw, hw0, hw1⟩ := hh q rfl
      obtain ⟨k, hk, hk0, hk1⟩ := hw.trans hA hv (hw1.trans hv0.symm)
      refine hP ⟨q.trans p, rfl, k, ?_, hk0.trans hw0, hk1.trans hv1⟩
      rwa [Path.map_trans]
    | inv g _ hg =>
      obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g :=
        Path.Homotopic.Quotient.mk_surjective g
      obtain ⟨v, hv, hv0, hv1⟩ := hg p rfl
      refine hP ⟨p.symm, rfl, v ∘ unitInterval.symm, ?_, by simp [hv1], by simp [hv0]⟩
      rw [show p.symm.map continuous_subtype_val = (p.map continuous_subtype_val).symm from
        Path.ext rfl]
      exact hv.symm
  choose v hv hv0 using fun u : ↥U => hlift (PathConnectedSpace.somePath x₀ u) (η := 0) (by simp)
  -- the end of a primitive from zero does not depend on the path
  have hend : ∀ {u : ↥U} (p : Path x₀ u) {w : I → ℍ[ℝ]},
      IsPrimitiveAlong e A b (p.map continuous_subtype_val) w → w 0 = 0 → w 1 = v u 1 := by
    intro u p w hw hw0
    let q := PathConnectedSpace.somePath x₀ u
    obtain ⟨k, hk, hk0, hk1⟩ := hall _ (p.trans q.symm) rfl
    obtain ⟨r, hr, hr1⟩ := hlift q.symm (η := w 1) (hw.re_eq_zero 1)
    obtain ⟨j, hj, hj0, hj1⟩ := hw.trans hA hr hr1.symm
    rw [← Path.map_trans] at hj
    have hkj : k = j := hk.eq hA ((p.trans q.symm).map continuous_subtype_val).continuous hj
      (z₀ := 0) (by rw [hk0, hj0, hw0])
    have hr0 : r 1 = 0 := by rw [← hj1, ← hkj, hk1]
    have hrs : IsPrimitiveAlong e A b (q.map continuous_subtype_val) (r ∘ unitInterval.symm) := by
      have h := hr.symm
      rwa [show (q.symm.map continuous_subtype_val).symm = q.map continuous_subtype_val from
        Path.ext (funext fun t => by simp)] at h
    have he := congrFun (hrs.eq hA (q.map continuous_subtype_val).continuous (hv u) (z₀ := 0)
      (by simp [hr0, hv0])) 1
    simp only [Function.comp_apply, unitInterval.symm_one, hr1] at he
    exact he
  let γ : M → ℍ[ℝ] := fun y => if hy : y ∈ U then v ⟨y, hy⟩ 1 else 0
  refine ⟨γ, ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, hw0, hw1⟩ := hall _ (Path.refl x₀) rfl
    show dite _ _ _ = _
    rw [dif_pos x₀.2, ← hend (Path.refl x₀) hw hw0, hw1]
  · obtain ⟨V, ψ, hV, hxV, -, hVU, hψ0, hψ⟩ := exists_isPrimitiveOn_nhds hA hb hU hflat hcl hx
      (η := v ⟨x, hx⟩ 1) ((hv _).re_eq_zero 1)
    obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
      (hV.mem_nhds hxV)
    have hev : γ =ᶠ[𝓝 x] ψ := by
      filter_upwards [hNo.mem_nhds hxN] with y hy
      have hj := hNc.joinedIn x hxN y hy
      have hyU : y ∈ U := hVU (hNsub hy)
      let r : Path (⟨x, hx⟩ : U) ⟨y, hyU⟩ :=
        hj.somePath.subtypeMk fun t => hVU (hNsub (hj.somePath_mem t))
      have hr : IsPrimitiveAlong e A b (r.map continuous_subtype_val)
          fun t => ψ (r t : M) := fun t =>
        ⟨V, ψ, hV, hNsub (hj.somePath_mem t), hψ, Eventually.of_forall fun _ => rfl⟩
      obtain ⟨k, hk, hk0, hk1⟩ := (hv ⟨x, hx⟩).trans hA hr (by simp [hψ0])
      rw [← Path.map_trans] at hk
      show dite _ _ _ = _
      rw [dif_pos hyU, ← hend _ hk (hk0.trans (hv0 _)), hk1]
      simp
    obtain ⟨h1, h2, h3⟩ := hψ x hxV
    refine ⟨h1.congr_of_eventuallyEq hev, by rw [hev.eq_of_nhds, h2], fun a => ?_⟩
    rw [← h3 a]
    simp only [covDeriv, deriv_congr_germ e a hev, hev.eq_of_nhds]

end FarTopology.InstantonClosed.Casson

end
