import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelSystem
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates

/-!
# The low part of a flow as a ball of the flow

In dimension four the low part of a low system over `k` saddles is, by an orientation-preserving
map, the ball less the bowls of the model with `k` pairs, continued by the orbits through a section
over the sphere less their rims. Composed with a corner map it is a ball of the flow.

## Main results

* `Canon.IsModelConjugacy.isFlowBall`
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology Manifold

namespace Canon

open SpinBall

namespace DottedModel

variable {k : ℕ}

/-- Far from the pairs the flow is dilation, as long as it stays below the radius `2`. -/
theorem flow_eq_exp_smul {x : EuclideanSpace ℝ (Fin 4)} (hx : radialRadius < ‖x‖) {t : ℝ}
    (ht : 0 ≤ t) (ht2 : exp t * ‖x‖ ≤ 2) : flow k t x = exp t • x := by
  have h := eqOn_flow (k := k) (γ := fun u : ℝ => exp u • x) le_rfl ht (fun u hu => by
    have hn : ‖exp u • x‖ = exp u * ‖x‖ := by rw [norm_smul, norm_of_nonneg (exp_pos u).le]
    have h1 : 1 ≤ exp u := one_le_exp hu.1
    rw [field_eq_radial_of_norm, fadeOut_eq_one, one_smul]
    · exact (hasDerivAt_exp u).smul_const x
    · rw [hn]
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 hu.2) (norm_nonneg x)).trans ht2
    · rw [hn]
      exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg x) h1))
  simpa using h ⟨ht, le_rfl⟩

/-- The pairs change nothing in the collar of the sphere. -/
theorem radialRadius_lt_inv_sqrt_two : radialRadius < (√2)⁻¹ := by
  rw [radialRadius, exp_neg]
  refine inv_strictAnti₀ (by positivity) ?_
  have h := add_one_lt_exp (x := (3 / 4 : ℝ)) (by norm_num)
  have h2 : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- A point comes from the centre or a lower zero exactly when it is inside the radius `3` and off
the bowls. -/
theorem mem_lowBasin_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j) ↔
      ‖x‖ < 3 ∧ ∀ j : Fin k, x ∉ pairBowl j := by
  refine ⟨fun h => ?_, fun ⟨h3, hb⟩ => ?_⟩
  · have h3 : ‖x‖ < 3 := by
      by_contra! h3
      have hr : radialRadius < ‖x‖ := radialRadius_lt_one.trans (by linarith)
      have h0 : field k x = 0 := by
        rw [field_eq_radial_of_norm hr, fadeOut_eq_zero h3, zero_smul]
      have hc : Tendsto (fun t => flow k t x) atBot (𝓝 x) := by
        simp only [flow_eq_self h0]
        exact tendsto_const_nhds
      rcases h with h | ⟨j, h⟩
      · rw [tendsto_nhds_unique hc h, norm_zero] at h3
        norm_num at h3
      · rw [tendsto_nhds_unique hc h] at h3
        simp only [lowPair, norm_place] at h3
        have : exp ((1 : ℝ) - 3) < 1 := exp_lt_one_iff.2 (by norm_num)
        linarith
    refine ⟨h3, fun j hj => ?_⟩
    have hh := (tendsto_atBot_highPair_iff h3 j).2 hj
    rcases h with h | ⟨i, h⟩
    · exact place_ne_zero _ _ (tendsto_nhds_unique hh h)
    · exact lowPair_ne_highPair i j (tendsto_nhds_unique h hh)
  · rcases tendsto_atBot_trichotomy (k := k) h3 with h | ⟨j, h⟩ | ⟨j, h⟩
    · exact .inl h
    · exact .inr ⟨j, h⟩
    · exact absurd ((tendsto_atBot_highPair_iff h3 j).1 h) (hb j)

/-- The points from the centre and the lower zeros are invariant. -/
theorem flow_mem_lowBasin {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j)) (t : ℝ) :
    flow k t x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j) :=
  hx.imp (tendsto_flow_atBot_shift t).2 (Exists.imp fun _ => (tendsto_flow_atBot_shift t).2)

/-- Through a point of the sphere the flow is dilation while the radius is between the pairs and
`2`. -/
theorem flow_sphere (q : SphereThree) {s : ℝ} (hs : -(3 / 4) < s) (hs2 : exp s ≤ 2) :
    flow k s q = exp s • (q : EuclideanSpace ℝ (Fin 4)) := by
  have hq : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere q
  rcases le_total 0 s with h0 | h0
  · exact flow_eq_exp_smul (by rw [hq]; exact radialRadius_lt_one) h0
      (by rw [hq, mul_one]; exact hs2)
  · have hn : ‖exp s • (q : EuclideanSpace ℝ (Fin 4))‖ = exp s := by
      rw [norm_smul, hq, mul_one, norm_of_nonneg (exp_pos _).le]
    have hback : flow k (-s) (exp s • (q : EuclideanSpace ℝ (Fin 4))) = q := by
      rw [flow_eq_exp_smul (by rw [hn]; exact exp_lt_exp.2 hs) (neg_nonneg.2 h0)
        (by rw [hn, ← exp_add]; norm_num), smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    rw [← hback, ← DottedModel.flow_add k, add_neg_cancel, flow_zero, hback]

/-- The directions of the rims. -/
def rims (k : ℕ) : Set SphereThree :=
  {q | ∃ j : Fin k, (q : EuclideanSpace ℝ (Fin 4)) ∈ pairBowl j}

/-- A direction is off the rims exactly when its point of the sphere is in the low part. -/
theorem notMem_rims_iff {q : SphereThree} :
    q ∉ rims k ↔
      (q : EuclideanSpace ℝ (Fin 4)) ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j) := by
  rw [mem_lowBasin_iff]
  simp [rims, norm_eq_of_mem_sphere]

end DottedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {k : ℕ}

open DottedModel in
/-- An orientation-preserving identification of the low part of the model with `low` that commutes
with the flows in positive time outside `K`, a set inside the radius `ε`. -/
structure IsModelConjugacy (k : ℕ) (o : ManifoldOrientation (𝓡 4) M) (φ : ℝ → M → M) (low : Set M)
    (ε : ℝ) (K : Set (EuclideanSpace ℝ (Fin 4))) (e : EuclideanSpace ℝ (Fin 4) → M)
    (e' : M → EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The radius is below that of the collar. -/
  radius_le : ε ≤ radialRadius
  /-- `K` lies inside the radius. -/
  subset_ball : K ⊆ ball 0 ε
  /-- The low part of the model goes into `low`. -/
  mapsTo : MapsTo e (lowBasin (flow k) 0 (fun j : Fin k => lowPair j)) low
  /-- `low` goes back into the low part of the model. -/
  mapsTo_inv : MapsTo e' low (lowBasin (flow k) 0 (fun j : Fin k => lowPair j))
  /-- The maps are inverse. -/
  leftInvOn : LeftInvOn e' e (lowBasin (flow k) 0 (fun j : Fin k => lowPair j))
  /-- The maps are inverse. -/
  rightInvOn : LeftInvOn e e' low
  /-- The low part of the model is open. -/
  isOpen : IsOpen (lowBasin (flow k) 0 (fun j : Fin k => lowPair j))
  /-- It is a local diffeomorphism, preserving orientations. -/
  smooth : ∀ x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j),
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ e x ∧
      PreservesOrientationAt (standardOrientation 4) o e x
  /-- Outside `K` it commutes with the flows in positive time. -/
  forward : ∀ x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j), x ∉ K → ∀ t, 0 ≤ t →
    e (flow k t x) = φ t (e x)

open DottedModel in
/-- An identification with the model and a corner map carrying `B` onto the unit ball less the
bowls give a ball of the flow, which with the forward orbits of its section makes up `low`. -/
theorem IsModelConjugacy.isFlowBall {o : ManifoldOrientation (𝓡 4) M} {low : Set M} {ε : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 4))} {e : EuclideanSpace ℝ (Fin 4) → M}
    {e' : M → EuclideanSpace ℝ (Fin 4)} (hc : IsModelConjugacy k o φ low ε K e e')
    (hφ : IsFlowOf φ X) (hlow : ∀ x ∈ low, ∀ t, φ t x ∈ low)
    {B : Set (EuclideanSpace ℝ (Fin 4))}
    {C : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hB : IsOpen B)
    (hB1 : B ⊆ ball 0 1)
    (hCd : ∀ x ∈ B, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ C x ∧
      PreservesOrientationAt (standardOrientation 4) (standardOrientation 4) C x)
    (hCi : InjOn C B) (hC : C '' B = {y | ‖y‖ < 1 ∧ ∀ j : Fin k, y ∉ pairBowl j})
    (hCid : ∀ x, (√2)⁻¹ < ‖x‖ → ‖x‖ < 1 → C x = x ∧ (x ∈ B ↔ ∀ j : Fin k, x ∉ pairBowl j)) :
    FlowHandle.IsFlowBall φ (rims k) B (e ∘ C) (fun q : SphereThree => e q) ∧
      (∀ x ∈ B, PreservesOrientationAt (standardOrientation 4) o (e ∘ C) x) ∧
      (∀ q ∉ rims k, ∀ t < 0, φ t (e (q : EuclideanSpace ℝ (Fin 4))) ∈ (e ∘ C) '' B) ∧
      (e ∘ C) '' B ∪ {y | ∃ q ∉ rims k, ∃ t ≥ 0, φ t (e (q : EuclideanSpace ℝ (Fin 4))) = y} =
        low := by
  set L := lowBasin (flow k) 0 (fun j : Fin k => lowPair j)
  obtain ⟨hε, hKN, he, he', hl, hr, hLo, hed, hflow⟩ := hc
  have hK : ∀ {x}, radialRadius ≤ ‖x‖ → x ∉ K := fun hx hxK =>
    (mem_ball_zero_iff.1 (hKN hxK)).not_ge (hε.trans hx)
  have hinj : InjOn e L := hl.injOn
  have hsphere : ∀ q : SphereThree, ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun q =>
    norm_eq_of_mem_sphere q
  have hCL : ∀ x ∈ B, C x ∈ L ∧ ‖C x‖ < 1 := fun x hx => by
    obtain ⟨h1, h2⟩ : C x ∈ {y | ‖y‖ < 1 ∧ ∀ j : Fin k, y ∉ pairBowl j} := by
      rw [← hC]; exact mem_image_of_mem C hx
    exact ⟨mem_lowBasin_iff.2 ⟨h1.trans (by norm_num), h2⟩, h1⟩
  -- the orbit of a point of the section
  have horb : ∀ q ∉ rims k, ∀ t, 0 ≤ t →
      φ t (e (q : EuclideanSpace ℝ (Fin 4))) = e (flow k t q) := fun q hq t ht =>
    (hflow _ (notMem_rims_iff.1 hq) (hK (by rw [hsphere]; exact radialRadius_lt_one.le)) t ht).symm
  have hinflow : ∀ q ∉ rims k, ∀ t, φ t (e (q : EuclideanSpace ℝ (Fin 4))) ∈ low := fun q hq t =>
    hlow _ (he (notMem_rims_iff.1 hq)) t
  -- near the sphere
  have hexp : ∀ q ∉ rims k, ∀ s, -(3 / 4) < s → exp s ≤ 2 →
      φ s (e (q : EuclideanSpace ℝ (Fin 4))) = e (exp s • (q : EuclideanSpace ℝ (Fin 4))) := by
    intro q hq s hs hs2
    have hn : ‖exp s • (q : EuclideanSpace ℝ (Fin 4))‖ = exp s := by
      rw [norm_smul, hsphere, mul_one, norm_of_nonneg (exp_pos _).le]
    rcases le_total 0 s with h0 | h0
    · rw [horb q hq s h0, flow_eq_exp_smul (by rw [hsphere]; exact radialRadius_lt_one) h0
        (by rw [hsphere, mul_one]; exact hs2)]
    · have hr' : radialRadius < ‖exp s • (q : EuclideanSpace ℝ (Fin 4))‖ := by
        rw [hn]; exact exp_lt_exp.2 hs
      have hback : flow k (-s) (exp s • (q : EuclideanSpace ℝ (Fin 4))) = q := by
        rw [← flow_sphere q hs hs2, ← DottedModel.flow_add k, neg_add_cancel, flow_zero]
      have hmem : exp s • (q : EuclideanSpace ℝ (Fin 4)) ∈ L := by
        rw [← flow_sphere (k := k) q hs hs2]
        exact flow_mem_lowBasin (notMem_rims_iff.1 hq) s
      have := hflow _ hmem (hK hr'.le) (-s) (neg_nonneg.2 h0)
      rw [hback] at this
      rw [this, hφ.apply_neg]
  set κ : SphereThree → M := fun q => e (q : EuclideanSpace ℝ (Fin 4))
  have hBall : FlowHandle.IsFlowBall φ (rims k) B (e ∘ C) κ := by
    refine ⟨?_, hB, hB1, fun q r hr => ?_, fun x hx => ?_, ?_, fun q hq r hr => ?_,
      fun q hq t => ?_, ?_, fun x hx q hq t ht => ?_⟩
    · rw [← isOpen_compl_iff, show (rims k)ᶜ = Subtype.val ⁻¹' L from
        Set.ext fun q => notMem_rims_iff]
      exact hLo.preimage continuous_subtype_val
    · have hn : ‖r • (q : EuclideanSpace ℝ (Fin 4))‖ = r := by
        rw [norm_smul, hsphere, mul_one, norm_of_nonneg (FlowHandle.inv_sqrt_two_pos.trans hr.1).le]
      rw [((hCid _ (hn.symm ▸ hr.1) (hn.symm ▸ hr.2))).2, notMem_rims_iff]
      have hlo : radialRadius < r := radialRadius_lt_inv_sqrt_two.trans hr.1
      have hback : flow k (-log r) (r • (q : EuclideanSpace ℝ (Fin 4))) = q := by
        have hr0 := FlowHandle.inv_sqrt_two_pos.trans hr.1
        rw [flow_eq_exp_smul (hn.symm ▸ hlo) (neg_nonneg.2 (log_nonpos hr0.le hr.2.le))
          (by rw [hn, exp_neg, exp_log hr0, inv_mul_cancel₀ hr0.ne']; norm_num), smul_smul, exp_neg,
          exp_log hr0, inv_mul_cancel₀ hr0.ne', one_smul]
      constructor
      · intro hb
        rw [← hback]
        exact flow_mem_lowBasin (mem_lowBasin_iff.2 ⟨by rw [hn]; linarith [hr.2], hb⟩) _
      · intro hq
        have := flow_mem_lowBasin hq (log r)
        rw [← hback, ← DottedModel.flow_add k, add_neg_cancel, flow_zero] at this
        exact (mem_lowBasin_iff.1 this).2
    · exact (hCd x hx).1.comp (K := 𝓡 4) (P := M) (g := e) (hg := (hed _ (hCL x hx).1).1)
    · intro x hx y hy exy
      exact hCi hx hy (hinj (hCL x hx).1 (hCL y hy).1 exy)
    · have hr0 := FlowHandle.inv_sqrt_two_pos.trans hr.1
      have hn : ‖r • (q : EuclideanSpace ℝ (Fin 4))‖ = r := by
        rw [norm_smul, hsphere, mul_one, norm_of_nonneg hr0.le]
      change e (C _) = φ (log r) (e q)
      rw [(hCid _ (hn.symm ▸ hr.1) (hn.symm ▸ hr.2)).1, hexp q hq (log r) ?_ ?_, exp_log hr0]
      · rw [lt_log_iff_exp_lt hr0]
        exact radialRadius_lt_inv_sqrt_two.trans hr.1
      · rw [exp_log hr0]; linarith [hr.2]
    · -- local diffeomorphism of the orbit map
      have hqL : (q : EuclideanSpace ℝ (Fin 4)) ∈ L := notMem_rims_iff.1 hq
      have hP := isLocalDiffeomorphAt_exp_smul ((0 : ℝ), q)
      have hP0 : exp 0 • (q : EuclideanSpace ℝ (Fin 4)) = q := by simp
      have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
          (FlowHandle.orbitMap φ κ) ((0 : ℝ), q) := by
        refine (hP.comp (K := 𝓡 4) (P := M) (g := e) (hg := hP0.symm ▸ (hed _ hqL).1)
          ).congr_of_eventuallyEq ?_
        have h1 : ∀ᶠ w : ℝ × SphereThree in 𝓝 ((0 : ℝ), q),
            w.2 ∉ rims k ∧ -(3 / 4) < w.1 ∧ exp w.1 ≤ 2 := by
          refine (continuousAt_snd.eventually ((hLo.preimage continuous_subtype_val).mem_nhds
            (show q ∈ Subtype.val ⁻¹' L from hqL))).and
            ((continuousAt_fst.eventually (lt_mem_nhds (by norm_num))).and
              (((continuous_exp.comp continuous_fst).tendsto' ((0 : ℝ), q) 1 (by simp)).eventually
                (Iic_mem_nhds (by norm_num)))) |>.mono fun w hw => ⟨?_, hw.2.1, hw.2.2⟩
          exact notMem_rims_iff.2 hw.1
        filter_upwards [h1] with w hw
        exact hexp w.2 hw.1 w.1 hw.2.1 hw.2.2
      have hshift : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun w : ℝ × SphereThree => (w.1 - t, w.2)) (t, q) := by
        let T : (ℝ × SphereThree) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × SphereThree) :=
          { toFun := fun w => (w.1 - t, w.2)
            invFun := fun w => (w.1 + t, w.2)
            left_inv := fun w => by simp
            right_inv := fun w => by simp
            contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
            contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
        exact T.isLocalDiffeomorph _
      refine ((hshift.comp (K := 𝓡 4) (P := M) (g := FlowHandle.orbitMap φ κ)
        (hg := by simpa using h0)).comp (K := 𝓡 4) (P := M) (g := φ t)
        (hg := hφ.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun w => ?_)
      change φ w.1 (κ w.2) = φ t (φ (w.1 - t) (κ w.2))
      rw [← hφ.map_add, add_sub_cancel]
    · rintro ⟨s, a⟩ ⟨-, ha⟩ ⟨s', b⟩ ⟨-, hb⟩ heq
      change φ s (e a) = φ s' (e b) at heq
      suffices key : ∀ {s s' : ℝ} {a b : SphereThree}, a ∉ rims k → b ∉ rims k → s ≤ s' →
          φ s (e a) = φ s' (e b) → (s, a) = (s', b) by
        rcases le_total s s' with hle | hle
        exacts [key ha hb hle heq, (key hb ha hle heq.symm).symm]
      intro s s' a b ha hb hle heq
      have h' := congrArg (φ (-s)) heq
      rw [hφ.neg_apply, ← hφ.map_add, horb b hb _ (by linarith)] at h'
      have hab := hinj (notMem_rims_iff.1 ha) (flow_mem_lowBasin (notMem_rims_iff.1 hb) _) h'
      have := eq_of_norm_eq_one (k := k) (x := (b : EuclideanSpace ℝ (Fin 4))) (s := -s + s')
        (t := 0) (by rw [← hab, hsphere]) (by rw [flow_zero, hsphere])
      rw [this, flow_zero] at hab
      exact Prod.ext (by linarith) (Subtype.ext hab)
    · by_contra! ht0
      rw [show κ q = e q from rfl, horb q hq t ht0] at ht
      have hab := hinj (hCL x hx).1 (flow_mem_lowBasin (notMem_rims_iff.1 hq) t) ht
      have h1 := le_norm_flow (k := k) (x := (q : EuclideanSpace ℝ (Fin 4)))
        (by rw [hsphere]; exact radialRadius_lt_one) ht0
      rw [← hab, hsphere] at h1
      exact (hCL x hx).2.not_ge h1
  have hcover : ∀ y ∈ low, y ∈ (e ∘ C) '' B ∨
      ∃ q ∉ rims k, ∃ t, 0 ≤ t ∧ φ t (κ q) = y := fun y hy => by
      have hx := he' hy
      obtain ⟨h3, hb⟩ := mem_lowBasin_iff.1 hx
      by_cases h1 : ‖e' y‖ < 1
      · have hmem : e' y ∈ C '' B := hC ▸ ⟨h1, hb⟩
        obtain ⟨z, hz, hzy⟩ := hmem
        exact .inl ⟨z, hz, by rw [comp_apply, hzy, hr hy]⟩
      · obtain ⟨T, hT, hT1⟩ := exists_norm_le_one (k := k) h3
        obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc hT
          (continuous_flow (k := k) (e' y)).norm.continuousOn
          (show (1 : ℝ) ∈ Icc _ _ from ⟨hT1, by rw [flow_zero]; exact not_lt.1 h1⟩)
        let q : SphereThree := ⟨flow k s (e' y), by simpa using hs1⟩
        have hq : q ∉ rims k := notMem_rims_iff.2 (flow_mem_lowBasin hx s)
        refine .inr ⟨q, hq, -s, neg_nonneg.2 hs.2, ?_⟩
        change φ (-s) (e q) = y
        rw [horb q hq _ (neg_nonneg.2 hs.2)]
        change e (flow k (-s) (flow k s (e' y))) = y
        rw [← DottedModel.flow_add k, neg_add_cancel, flow_zero, hr hy]
  refine ⟨hBall, fun x hx => ?_, fun q hq t ht => ?_, ?_⟩
  · exact (hed _ (hCL x hx).1).2.comp (hCd x hx).2
      ((hed _ (hCL x hx).1).1.mdifferentiableAt (by simp))
      ((hCd x hx).1.mdifferentiableAt (by simp))
  · rcases hcover _ (hinflow q hq t) with hmem | ⟨q', hq', t', ht', heq⟩
    · exact hmem
    · have := hBall.injOn_orbit (x₁ := (t', q')) (x₂ := (t, q)) ⟨mem_univ _, hq'⟩ ⟨mem_univ _, hq⟩
        heq
      linarith [congrArg Prod.fst this]
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, t, -, rfl⟩)
      · exact he (hCL x hx).1
      · exact hinflow q hq t
    · rcases hcover y hy with hmem | ⟨q, hq, t, ht, heq⟩
      exacts [.inl hmem, .inr ⟨q, hq, t, ht, heq⟩]

end Canon

end
