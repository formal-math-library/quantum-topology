/-
Two lines of a plug have the same curves where the fields in the handles are exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines

/-!
# The curves of two lines in an exchange

Near the rays of the handles the wide curves of the lines in a plug are explicit. So where two lines
exchange the fields in the handles, their sections, their unit fields and their functions on the
wide strip are the same.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.angle_eq`: the angle of the exchange on the
  curve is that on the wide strip.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.curve_eq_of_isOverStrip`: the curves are the
  same where the handles are exchanged.
-/

open Complex Filter Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.PlugLine

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u}
  {Λ' : N.PlugLine s Z f he' u'} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

/-- **The angle of the exchange on the curve is that on the wide strip.** -/
theorem angle_eq (hN : N.IsExchangeScale s Z) {t : ℝ} {y : M} (h0 : Λ.curve.σ t y = 0) {j : Fin g}
    (h : Λ.curve.π (t, y) ∈ stripPart Z.r Λ.curve.Z Z.q' j)
    (hj : ∃ b, Λ.curve.L (t, y) (.single j b) ≠ 0 ∨ Λ.curve.L' (t, y) (.single j b) ≠ 0) :
    N.exchangeAngle s y =
      s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) (Λ.curve.π (t, y)).re :=
  Λ.isRayCurve.exchangeAngle_eq hN h0 ⟨notMem_empty _, h.2⟩ hj

/-- **In the tubes about the rays a line is explicit**: the unit field is the direction of the field
`N`, and the section is known. -/
private theorem eventually_ray_eq (hN : N.IsExchangeScale s Z) (Λ : N.PlugLine s Z f he u)
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (s.right + s.room))
    (h1 : p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room))
    (h2 : p 1 ^ 2 + p 2 ^ 2 ≤ Λ.width ^ 2)
    (hc : Real.cos (N.exchangeAngle s (N.handle j p)) ≠ 0) :
    (∀ᶠ q in 𝓝 p, ∀ t, Λ.curve.v t (N.handle j q) =
        (√(N.field (N.handle j q) ⬝ᵥ N.field (N.handle j q)))⁻¹ • N.field (N.handle j q) ∧
      Λ.curve.σ t (N.handle j q) =
        (2 * μ / H.rate (q 0)) • N.axisSection (direction he u) j (N.handle j q)) ∧
    ∀ t, ‖Λ.curve.σ t (N.handle j p)‖ < Λ.curve.d →
      Λ.curve.foot (t, N.handle j p) = (t, N.handle j (spacePoint (p 0, 0))) := by
  obtain ⟨e1, e2, -, -, e3, -⟩ := Λ.curve_eq
  have hpB := ball_subset_ball hN.right_add_le hp
  have hw := Λ.width_mem.1
  have h3 : N.handle j p ∈ N.rayTube (s.strip - 4 - Λ.width)
      (s.right + 3 / 4 * s.room + Λ.width) Λ.width :=
    mem_iUnion.2 ⟨j, p, ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩, rfl⟩
  refine ⟨?_, fun t ht => ?_⟩
  · have h4 := eventually_nhdsSet_iff_forall.1 Λ.agreesNear.eventually_eq _ h3
    have h5 := Λ.surface.still.isClosed_carrier.isOpen_compl.mem_nhds
      (disjoint_left.1 Λ.disjoint_carrier h3)
    have h6 := (Real.continuous_cos.comp
      (N.contMDiff_exchangeAngle s hN.right_add_le).continuous).continuousAt.eventually_ne hc
    rw [← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ hpB), eventually_map] at h4 h6
    rw [← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ hpB), mem_map] at h5
    filter_upwards [h4, h5, h6, isOpen_ball.mem_nhds hpB] with q h4 h5 h6 h7 t
    have h8 := Λ.surface.unit_eq (t := t) fun h8 => h5 (interior_subset h8)
    rw [Λ.field_eq t _ h6] at h8
    rw [e1, e2, (h4 t).1, N.raySection_handle j h7, h8]
    exact ⟨rfl, rfl⟩
  · rw [e2] at ht
    rw [e3, ((eventually_nhdsSet_iff_forall.1 Λ.agreesNear.eventually_foot_eq _ h3).self_of_nhds t
      ht).1, N.axisFoot_handle j hpB]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The handles are disjoint. -/
private theorem eq_of_handle_eq {i j : Fin g ⊕ Fin g} {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (hq : q ∈ ball 0 B) (h : N.handle i p = N.handle j q) : i = j ∧ p = q := by
  have h1 (i : Fin g ⊕ Fin g) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (h1 i ▸ hp)))
      (.inl (h ▸ (N.handle j).map_source (h1 j ▸ hq)))
  exact ⟨rfl, (N.handle i).injOn (h1 i ▸ hp) (h1 i ▸ hq) h⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- In two handles of the same kind the field `N` is the same. -/
private theorem axisSection_eq {i j : Fin g ⊕ Fin g} (hij : (zeroSign i : ℝ) = zeroSign j)
    {n n' : M → Fin 3 → ℝ} {r : ℝ} (hr : r ≤ B)
    (hn : ∀ p ∈ ball 0 r, n' (N.handle j p) = n (N.handle i p)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 r) : N.field (N.handle j p) = N.field (N.handle i p) ∧
      N.axisSection n' j (N.handle j p) = N.axisSection n i (N.handle i p) := by
  have h1 : N.field (N.handle j p) = N.field (N.handle i p) := by
    rw [(N.isScaled i).field_apply p (ball_subset_ball hr hp),
      (N.isScaled j).field_apply p (ball_subset_ball hr hp), hij]
  refine ⟨h1, ?_⟩
  rw [axisSection, axisSection, axisSpinor, axisSpinor, h1, hn p hp, hij,
    hn 0 (mem_ball_self (pos_of_mem_ball hp))]

/-- **Where the lines are exchanged, both are near the rays**, if one of them is over the strip. -/
private theorem mem_tube_of_isOverStrip (hN : N.IsExchangeScale s Z) {i j : Fin g ⊕ Fin g}
    (hij : (zeroSign i : ℝ) = zeroSign j) (hdir : ∀ p ∈ ball 0 (s.right + s.room),
      direction he' u' (N.handle j p) = direction he u (N.handle i p))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (s.right + s.room))
    (hc : Real.cos (N.exchangeAngle s (N.handle i p)) ≠ 0) {t : ℝ}
    (hσ : ‖Λ.curve.σ t (N.handle i p)‖ < min Λ.curve.d Λ'.curve.d)
    (h : Λ.curve.IsOverStrip Z (Λ.curve.foot (t, N.handle i p))) :
    p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room) ∧ s.strip - 4 * (1 - 2 * ε) < p 0 ∧
      p 1 ^ 2 + p 2 ^ 2 ≤ Λ.width ^ 2 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ Λ'.width ^ 2 := by
  have hpB := ball_subset_ball hN.right_add_le hp
  have hd := hσ.trans_le (min_le_left _ _)
  obtain ⟨h1, h2⟩ := Λ.mem_tube i hp hd h hc
  obtain ⟨h3, h4⟩ := eventually_ray_eq hN Λ i hp h1 h2 hc
  have h0 := s.nine_le_room
  have hs := s.right_pos
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have hax {r : ℝ} (hr : r ∈ Ioo 0 (s.right + s.room)) :
      spacePoint (r, 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room) := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq]
    simpa using pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
  have hp0 := hax (r := p 0) ⟨by linarith [h1.1, s.hasLongRay.one_le], by linarith [h1.2]⟩
  refine ⟨h1, ?_, h2, ?_⟩
  · obtain ⟨k, b, h5, h6⟩ := h
    rw [h4 t hd] at h5 h6
    have h7 : Λ.curve.σ t (N.handle i (spacePoint (p 0, 0))) = 0 := by
      have h7 := Λ.start.isCurveSetting.isRetraction.eq_zero (t, N.handle i p)
        (Λ.curve_eq.2.1 ▸ hd.trans_le Λ.curve_eq.2.2.2.2.2.2)
      rwa [← Λ.curve_eq.2.1, ← Λ.curve_eq.2.2.2.2.1, h4 t hd] at h7
    obtain ⟨e, r, hr, h8⟩ | ⟨h8, -⟩ := Λ.isRayCurve.cases h7 h5 ⟨b, h6⟩
    · have h9 := (eq_of_handle_eq (ball_subset_ball hN.right_add_le (hax
        ⟨by linarith [hr.1, hN.ε_mem.1, s.hasLongRay.one_le], hr.2⟩))
        (ball_subset_ball hN.right_add_le hp0) h8).2
      have h10 : r = p 0 := by simpa [spacePoint] using congrArg (fun q => q 0) h9
      exact h10 ▸ hr.1
    · exact (h8 i ⟨_, hp0, rfl⟩).elim
  · have h5 := (h3.self_of_nhds t).2
    rw [← (axisSection_eq hij hN.right_add_le hdir hp).2] at h5
    rw [h5] at hσ
    have h6 := Λ'.mem_rayTube (y := N.handle j p) (mem_iUnion.2 ⟨j, p, ⟨h1,
      h2.trans (pow_le_pow_left₀ Λ.width_mem.1.le Λ.width_mem.2 2)⟩, rfl⟩) (by
        rw [N.raySection_handle j hpB]
        exact hσ.trans_le (min_le_right _ _))
    obtain ⟨k, q, ⟨h7, h8⟩, h9⟩ := mem_iUnion.1 h6
    refine (eq_of_handle_eq (ball_subset_ball hN.right_add_le ?_) hpB h9).2 ▸ h8
    have h10 := pow_le_pow_left₀ Λ'.width_mem.1.le Λ'.width_mem.2 2
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg q) (by linarith),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [h7.1, h7.2, s.hasLongRay.one_le]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The tangent vectors of the handles have the same components in all handles. -/
private theorem exists_tangentVector_eq (hμ : μ ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (V : EuclideanSpace ℝ (Fin 3)) : ∃ h : ℍ[ℝ], (V ≠ 0 → h ≠ 0) ∧
      ∀ (i : Fin g ⊕ Fin g) (t : ℝ), tangentVector N.frame (t, N.handle i p) h =
        ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle i) p V) : ℝ × EuclideanSpace ℝ (Fin 3)) ∧
        ∀ σ : ℝ → M → ℍ[ℝ], MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t) (N.handle i p) →
          VortexSurface.pathDeriv N.frame σ t (N.handle i p) h =
            mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t ∘ N.handle i) p V := by
  let c (k : Fin 3) : ℝ := H.isFrame.coeff k p V
  have h1 : V = ∑ k, c k • H.frame k p := H.isFrame.coeff_sum_eq (fun _ => V) (mem_univ p)
  have h2 (i : Fin g ⊕ Fin g) : mfderiv (𝓡 3) (𝓡 3) (N.handle i) p V =
      ∑ k, (μ * c k) • N.frame k (N.handle i p) := by
    conv_lhs => rw [h1]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, (N.isScaled i).mfderiv_frame p hp, smul_smul, mul_comm]
  refine ⟨⟨0, μ * c 0, μ * c 1, μ * c 2⟩, fun hV h => hV ?_, fun i t => ⟨?_, fun σ hσ => ?_⟩⟩
  · have h3 (k : Fin 3) : c k = 0 := by
      have h3 := congrArg QuaternionAlgebra.imI h
      have h4 := congrArg QuaternionAlgebra.imJ h
      have h5 := congrArg QuaternionAlgebra.imK h
      fin_cases k
      exacts [(mul_eq_zero.1 h3).resolve_left hμ, (mul_eq_zero.1 h4).resolve_left hμ,
        (mul_eq_zero.1 h5).resolve_left hμ]
    rw [h1]
    exact Finset.sum_eq_zero fun k _ => by
      rw [h3]
      exact zero_smul ℝ _
  · rw [h2, Fin.sum_univ_three]
    rfl
  · have h3 := mfderiv_comp p hσ (((N.isScaled i).isSmoothChart.contMDiffOn.contMDiffAt
      ((N.handle i).open_source.mem_nhds ((N.isScaled i).source_eq ▸ hp))).mdifferentiableAt
        (by simp))
    have h4 : VortexSurface.pathDeriv N.frame σ t (N.handle i p) ⟨0, μ * c 0, μ * c 1, μ * c 2⟩ =
        ∑ k, (μ * c k) • frameDeriv N.frame k (σ t) (N.handle i p) := by
      simp [VortexSurface.pathDeriv, Fin.sum_univ_three]
    rw [h3, h4]
    refine Eq.trans ?_ (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t) (N.handle i p)) (h2 i)).symm
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (map_sum _ _ _).symm
    exact (map_smul _ _ _).symm

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The functions over the rays are determined by the section and the unit field. -/
private theorem eq_of_isRayLift (hμ : 0 < μ) (hε : 2 * ε < 1) {i j : Fin g ⊕ Fin g}
    (hij : (zeroSign i : ℝ) = zeroSign j) {r : ℝ}
    (hr : spacePoint (r, 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) {σ σ' : ℝ → M → ℍ[ℝ]}
    {v v' : ℝ → M → Fin 3 → ℝ} {t : ℝ} (hσ : MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t))
    (hσ' : MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ' t))
    (h : σ' t ∘ N.handle j =ᶠ[𝓝 (spacePoint (r, 0))] σ t ∘ N.handle i)
    (hv : v' t (N.handle j (spacePoint (r, 0))) = v t (N.handle i (spacePoint (r, 0)))) {b : ℂ}
    {x y x' y' : ℍ[ℝ]} (h1 : N.IsRayLift i r σ v t b x y) (h2 : N.IsRayLift j r σ' v' t b x' y') :
    x' = x ∧ y' = y := by
  obtain ⟨q, -, h3⟩ := exists_tangentVector_eq (N := N) hμ.ne' hr
    (spacePoint ((μ⁻¹ * b.re : ℝ) * I, μ⁻¹ * zeroSign i * b.im))
  obtain ⟨q', h4, h5⟩ := exists_tangentVector_eq (N := N) hμ.ne' hr
    (spacePoint (((-zeroSign i * (1 - 2 * ε) / μ : ℝ) : ℂ), 0))
  obtain ⟨rfl, h6⟩ := h1 q q' (h3 i t).1 (h5 i t).1
  rw [hij] at h3 h5
  obtain ⟨rfl, h7⟩ := h2 q q' (h3 j t).1 (h5 j t).1
  have h8 := ((h3 j t).2 σ' (hσ' _)).trans ((congrArg
    (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => L _) h.mfderiv_eq).trans
      ((h3 i t).2 σ (hσ _)).symm)
  refine ⟨h8, mul_left_cancel₀ (h4 fun h9 => ?_) (h7.trans (Eq.trans ?_ h6.symm))⟩
  · have h10 : -zeroSign i * (1 - 2 * ε) / μ = 0 := by
      simpa [spacePoint] using congrArg (fun q => q 0) h9
    have h11 : (zeroSign i : ℝ) ≠ 0 := by cases i <;> simp [zeroSign]
    have h12 : 1 - 2 * ε ≠ 0 := by linarith
    simp [h11, h12, hμ.ne'] at h10
  · rw [hv, h8]

/-- **Near the rays the sections of two lines are the same**, and so are the unit fields. -/
private theorem eventually_eq_of_mem_tube (hN : N.IsExchangeScale s Z) {i j : Fin g ⊕ Fin g}
    (hij : (zeroSign i : ℝ) = zeroSign j) (hdir : ∀ p ∈ ball 0 (s.right + s.room),
      direction he' u' (N.handle j p) = direction he u (N.handle i p))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (s.right + s.room))
    (h : p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room))
    (h1 : p 1 ^ 2 + p 2 ^ 2 ≤ Λ.width ^ 2) (h2 : p 1 ^ 2 + p 2 ^ 2 ≤ Λ'.width ^ 2)
    (hc : ∀ k, Real.cos (N.exchangeAngle s (N.handle k p)) ≠ 0) : ∀ᶠ q in 𝓝 p, ∀ t,
      Λ'.curve.v t (N.handle j q) = Λ.curve.v t (N.handle i q) ∧
        Λ'.curve.σ t (N.handle j q) = Λ.curve.σ t (N.handle i q) := by
  filter_upwards [(eventually_ray_eq hN Λ i hp h h1 (hc i)).1,
    (eventually_ray_eq hN Λ' j hp h h2 (hc j)).1, isOpen_ball.mem_nhds hp] with q h4 h5 h6 t
  obtain ⟨h7, h8⟩ := axisSection_eq hij hN.right_add_le hdir h6
  rw [(h4 t).1, (h4 t).2, (h5 t).1, (h5 t).2, h7, h8]
  exact ⟨rfl, rfl⟩

private theorem mdifferentiable_section (Λ : N.PlugLine s Z f he u) (t : ℝ) :
    MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Λ.curve.σ t) := by
  rw [Λ.curve_eq.2.1]
  exact ((Λ.start.isSteady 0).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) _ ∞ fun y : M => (t, y))).mdifferentiable
      (by simp)

/-- **The curves of two lines are the same where the handles are exchanged.** -/
theorem curve_eq_of_isOverStrip (hN : N.IsExchangeScale s Z) (hΛ : Λ.AgreesWith Λ' m) {i j : Fin g}
    {x : Bool} (h : m (edgeHandle i x) (edgeHandle j x) ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 (s.right + s.room))
    (hc : Real.cos (N.exchangeAngle s (N.handle (edgeHandle i x) p)) ≠ 0) (t : ℝ) :
    let y := N.handle (edgeHandle i x) p
    let y' := N.handle (edgeHandle j x) p
    ((‖Λ.curve.σ t y‖ < min Λ.curve.d Λ'.curve.d ∧ Λ.curve.IsOverStrip Z (Λ.curve.foot (t, y))) ∨
      ‖Λ'.curve.σ t y'‖ < min Λ.curve.d Λ'.curve.d ∧
        Λ'.curve.IsOverStrip Z (Λ'.curve.foot (t, y'))) →
    Λ'.curve.v t y' = Λ.curve.v t y ∧ (∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t, p),
      Λ'.curve.σ q.1 (N.handle (edgeHandle j x) q.2) =
        Λ.curve.σ q.1 (N.handle (edgeHandle i x) q.2)) ∧
      ∃ t₀, ∃ p₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room),
        Λ.curve.foot (t, y) = (t₀, N.handle (edgeHandle i x) p₀) ∧
        Λ'.curve.foot (t, y') = (t₀, N.handle (edgeHandle j x) p₀) ∧
        Λ'.curve.π (t₀, N.handle (edgeHandle j x) p₀) =
          Λ.curve.π (t₀, N.handle (edgeHandle i x) p₀) ∧
        decide (1 / 2 < (Λ.curve.π (t₀, N.handle (edgeHandle i x) p₀)).re) = x ∧
        ∀ b b' : EuclideanSpace ℂ (Fin g), b i = b' j →
          Λ'.curve.L (t₀, N.handle (edgeHandle j x) p₀) b' =
              Λ.curve.L (t₀, N.handle (edgeHandle i x) p₀) b ∧
            Λ'.curve.L' (t₀, N.handle (edgeHandle j x) p₀) b' =
              Λ.curve.L' (t₀, N.handle (edgeHandle i x) p₀) b := by
  intro y y' hσ
  have hpB := ball_subset_ball hN.right_add_le hp
  have hij : (zeroSign (edgeHandle i x) : ℝ) = zeroSign (edgeHandle j x) := by cases x <;> rfl
  have hdir (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ ball 0 (s.right + s.room)) :=
    hΛ.direction_eq h hq
  have hcp (k : Fin g ⊕ Fin g) : Real.cos (N.exchangeAngle s (N.handle k p)) ≠ 0 := by
    rwa [N.exchangeAngle_handle s _ hpB, ← N.exchangeAngle_handle s (edgeHandle i x) hpB]
  obtain ⟨h1, h2, h3, h4⟩ : p 0 ∈ Icc (s.strip - 4) (s.right + 3 / 4 * s.room) ∧
      s.strip - 4 * (1 - 2 * ε) < p 0 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ Λ.width ^ 2 ∧
        p 1 ^ 2 + p 2 ^ 2 ≤ Λ'.width ^ 2 := by
    obtain ⟨hσ, hS⟩ | ⟨hσ, hS⟩ := hσ
    · exact mem_tube_of_isOverStrip hN hij hdir hp hc hσ hS
    · obtain ⟨h1, h2, h3, h4⟩ := mem_tube_of_isOverStrip hN hij.symm
        (fun q hq => (hdir q hq).symm) hp (hcp _) (min_comm Λ.curve.d _ ▸ hσ) hS
      exact ⟨h1, h2, h4, h3⟩
  have h5 := eventually_eq_of_mem_tube hN hij hdir hp h1 h3 h4 hcp
  have hσp : ‖Λ.curve.σ t y‖ < Λ.curve.d ∧ ‖Λ'.curve.σ t y'‖ < Λ'.curve.d := by
    rw [(h5.self_of_nhds t).2]
    exact lt_min_iff.1 (hσ.elim (·.1) fun h => (h5.self_of_nhds t).2 ▸ h.1)
  -- the points of the axes
  have h0 := s.nine_le_room
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have hp0 : p 0 ∈ Ioo 0 (s.right + s.room) :=
    ⟨by linarith [h1.1, s.hasLongRay.one_le], by linarith [h1.2]⟩
  have hax : spacePoint (p 0, 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room) := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (hp0.1.trans hp0.2).le, norm_spacePoint_sq]
    simpa using pow_lt_pow_left₀ hp0.2 hp0.1.le two_ne_zero
  have hr : p 0 ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room) := ⟨h2, hp0.2⟩
  obtain ⟨-, h6, h7⟩ := Λ.isRayCurve.ray i x hr t
  obtain ⟨-, h8, h9⟩ := Λ'.isRayCurve.ray j x hr t
  have hk : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [hN.ε_mem.2]) hN.μ_pos
  rw [edgePlaces, hN.rayPlace_eq _ hp0.2.le, hN.rayPlace_eq _ hp0.2.le] at h6 h8
  refine ⟨(h5.self_of_nhds t).1, (continuousAt_snd.eventually h5).mono fun q hq => (hq q.1).2, t, _,
    hax, (eventually_ray_eq hN Λ _ hp h1 h3 hc).2 t hσp.1,
    (eventually_ray_eq hN Λ' _ hp h1 h4 (hcp _)).2 t hσp.2, h8.trans h6.symm, ?_, fun b b' hb => ?_⟩
  · have h10 : (p 0 - s.right) / ((1 - 2 * ε) / μ) < -N.barrierPlace s := by
      rw [div_lt_iff₀ hk]
      linarith [hp0.2, hN.room_le]
    rw [h6]
    cases x <;> simp <;> linarith
  · have h10 (k : Fin g ⊕ Fin g) :
        Real.cos (N.exchangeAngle s (N.handle k (spacePoint (p 0, 0)))) ≠ 0 := by
      have h11 : s.exchangePart (p 0) ≠ 0 := fun h => hc (by
        rw [N.exchangeAngle_handle s _ hpB, FineScale.exchangeBox, h, zero_mul, zero_mul, sub_zero,
          mul_one, Real.cos_pi_div_two])
      have h12 : 0 < s.exchangePart (p 0) := (Real.smoothTransition.nonneg _).lt_of_ne' h11
      have h13 : s.exchangePart (p 0) ≤ 1 := Real.smoothTransition.le_one _
      rw [N.exchangeAngle_axis s k ⟨hp0.1.le, hp0.2.trans_le hN.right_add_le⟩]
      exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
    have h11 (r : ℝ) : (spacePoint (p 0, 0)) 1 ^ 2 + (spacePoint (p 0, 0)) 2 ^ 2 ≤ r ^ 2 := by
      simpa [spacePoint] using sq_nonneg r
    have h12 := eventually_eq_of_mem_tube (Λ := Λ) (Λ' := Λ') hN hij hdir hax h1 (h11 _) (h11 _) h10
    have h13 := h9 b'
    rw [← hb] at h13
    exact eq_of_isRayLift hN.μ_pos (by linarith [hN.ε_mem.2]) hij
      (ball_subset_ball hN.right_add_le hax) (Λ.mdifferentiable_section t)
      (Λ'.mdifferentiable_section t) (h12.mono fun q hq => (hq t).2) (h12.self_of_nhds t).1 (h7 b)
      h13

end SeibergWitten.HeegaardPlug.AlignedField.PlugLine
