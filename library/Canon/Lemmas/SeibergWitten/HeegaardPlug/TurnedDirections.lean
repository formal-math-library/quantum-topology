/-
The directions of fields that are wound about the axis of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentSaddles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WindingVectors

/-!
# Directions of wound fields

An aligned field is nowhere opposite to the field of the plug. This remains true if its handles are
turned, and if one of the handles is then wound about its axis.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles.vector_ne_of_pullback`: **wound fields
  are nowhere opposite to the field of the plug.**
-/

open Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- A vector that leads away from the axis, or to the plane, is not opposite to a linear zero. -/
private theorem Handle.IsOutward.ne {H : Handle w d} {l C k : ℝ} {p y : EuclideanSpace ℝ (Fin 3)}
    (h : H.IsOutward l C p y) (hp : H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|)
    (hk : 0 ≤ k) : y ≠ -k • !₂[p 0, p 1, -2 * p 2] := by
  intro hy
  have h0 : 0 ≤ C := (norm_nonneg _).trans h.norm_le
  have h1 (i : Fin 3) := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hy
  have h2 : y 0 = -k * p 0 := h1 0
  have h3 : y 1 = -k * p 1 := h1 1
  have h4 : y 2 = -k * (-2 * p 2) := h1 2
  by_cases hr : H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2)
  · have h5 := h.one_le hr
    rw [h2, h3] at h5
    nlinarith [mul_nonneg (mul_nonneg h0 hk) (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)))]
  · have h5 := h.one_le_neg (not_le.1 hr) (hp.resolve_left hr)
    rw [h4] at h5
    nlinarith [mul_nonneg (mul_nonneg h0 hk) (sq_nonneg (p 2))]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {F₀ : PlugField o ι a b c thin' T L} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- A diffeomorphism that carries the two-form of an exact field carries its lines. -/
private theorem exists_mfderiv_vector_eq [T2Space M] {E G : ExactField o} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (ho : o.Preserves o Φ)
    (h : pullback (𝓡 3) (𝓡 3) Φ (extDeriv (𝓡 3) G.form) = extDeriv (𝓡 3) E.form) (y : M) :
    ∃ c : ℝ, 0 < c ∧ G.vector (G.field (Φ y)) (Φ y) =
      c • mfderiv (𝓡 3) (𝓡 3) Φ y (E.vector (E.field y) y) := by
  obtain ⟨E', -, hE⟩ := exists_exactField E.isPositiveFrame (G.isSmoothForm.pullback Φ.contMDiff)
  obtain ⟨k, hk, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := E) (N := E') (x := y)
    (by rw [hE, extDeriv_pullback_diffeomorph, h])
  obtain ⟨m, hm, h2⟩ := ExactField.exists_mfderiv_vector_eq ho hE.symm y
  refine ⟨m⁻¹ * k, by positivity, ?_⟩
  rw [h1] at h2
  rw [mul_smul, ← inv_smul_smul₀ hm.ne' (G.vector (G.field (Φ y)) (Φ y)), ← h2]
  exact congrArg (m⁻¹ • ·) (map_smul (mfderiv (𝓡 3) (𝓡 3) Φ y) k _)

namespace AlignedField

/-- Lines that lead away from the axis, or to the plane, are not opposite to those of the plug. -/
private theorem vector_ne_of_isOutward {N : AlignedField F A H P ν ε δ μ B} (hF : F.form = F₀.form)
    (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) {G : ExactField o} {j : Fin g ⊕ Fin g}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) {l C : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hp' : H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|) (hy : H.IsOutward l C p y) {m : ℝ}
    (hm : 0 < m) (hG : G.vector (G.field (N.handle j p)) (N.handle j p) =
      (zeroSign j * m) • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) {k : ℝ} (hk : 0 ≤ k) :
    G.vector (G.field (N.handle j p)) (N.handle j p) ≠
      -k • F.vector (F.field (N.handle j p)) (N.handle j p) := by
  obtain ⟨c, hc, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀.toExactField)
    (N := F.toExactField) (x := N.handle j p) (by rw [hF])
  have h2 := hN.vector_field F₀.isFlatZero F₀.scale_pos j hp
  have h3 := F₀.scale_pos
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  have hD : Function.Injective D := (N.isScaled j).isSmoothChart.mdifferentiable.mfderiv_injective
    ((N.isScaled j).source_eq.ge hp)
  have hs : (zeroSign j : ℝ) ≠ 0 := by cases j <;> simp [zeroSign]
  rw [hG, h1, h2]
  intro h4
  refine hy.ne (k := k * c / (2 * F₀.scale) / m) hp' (by positivity) (hD ?_)
  have h5 : (zeroSign j * m) • D y =
      -k • c • (zeroSign j / (2 * F₀.scale)) • D !₂[p 0, p 1, -2 * p 2] := h4
  rw [← inv_smul_smul₀ (mul_ne_zero hs hm.ne') (D y), h5, map_smul]
  simp only [smul_smul]
  congr 1
  field_simp

/-- Off the shells the two-form of a field with turned handles is that of a segment. -/
private theorem HasTurnedHandles.extDeriv_eq [T2Space M] {N : AlignedField F A H P ν ε δ μ B}
    {l C t : ℝ} {G : ExactField o} (hG : N.HasTurnedHandles l C t G) (hC : C < B) {x : M}
    (hx : ∀ j, x ∉ N.handle j '' H.shell l C) :
    extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) ((1 - t) • F.form + t • N.form) x := by
  have h1 : IsClosed (⋃ j, N.handle j '' H.shell l C) := isClosed_iUnion_of_finite
    (N.isClosed_handle_image (H.isCompact_shell l C) fun p hp =>
      mem_ball_zero_iff.2 (hp.1.trans_lt hC))
  refine extDeriv_congr_of_eventuallyEq ?_
  filter_upwards [h1.isOpen_compl.mem_nhds (by simpa using hx)] with y hy
  exact hG.form_eq y fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)

/-- **Fields with turned handles are nowhere opposite to the field of the plug.** -/
theorem HasTurnedHandles.vector_ne [T2Space M] {N : AlignedField F A H P ν ε δ μ B} {l C : ℝ}
    {G : ExactField o} (hG : N.HasTurnedHandles l C 1 G) (hC : C < B) (hF : F.form = F₀.form)
    (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) {x : M} (hx : G.field x ≠ 0) {k : ℝ}
    (hk : 0 ≤ k) : G.vector (G.field x) x ≠ -k • F.vector (F.field x) x := by
  by_cases h : ∃ j, x ∈ N.handle j '' H.shell l C
  · obtain ⟨j, p, hp, rfl⟩ := h
    obtain ⟨y, hy, m, hm, h1⟩ := hG.exists_vector_eq j p hp
    exact vector_ne_of_isOutward hF hN (mem_ball_zero_iff.2 (hp.1.trans_lt hC)) hp.2 hy hm h1 hk
  · have h1 : extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) N.form x := by
      rw [hG.extDeriv_eq hC (not_exists.1 h), sub_self, zero_smul, zero_add, one_smul]
    obtain ⟨c, hc, h2⟩ := ExactField.exists_vector_eq_smul_vector (F := N.toExactField) h1
    intro h3
    refine N.vector_ne x (fun h4 => hx ((ExactField.field_eq_zero_iff h1).2 h4)) (c⁻¹ * k)
      (by positivity) ?_
    rw [← inv_smul_smul₀ hc.ne' (N.vector (N.field x) x), ← h2, h3, smul_smul, mul_neg]

/-- The differential of a diffeomorphism in the coordinates of a handle. -/
private theorem mfderiv_handle (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g}
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) (hp' : Ψ p ∈ ball 0 B) (y : EuclideanSpace ℝ (Fin 3)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p)
      (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y)) =
        mfderiv (𝓡 3) (𝓡 3) (N.handle j) (Ψ p) (fderiv ℝ Ψ p y) := by
  have h1 {p} (hp : p ∈ ball 0 B) := ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt
    ((N.isScaled j).source_eq.ge hp)).hasMFDerivAt
  have h2 := (Φ.mdifferentiable (by simp) (N.handle j p)).hasMFDerivAt.comp p (h1 hp)
  have h3 := (h1 hp').comp p (Ψ.mdifferentiable (by simp) p).hasMFDerivAt
  have h4 : Φ ∘ N.handle j =ᶠ[𝓝 p] N.handle j ∘ Ψ := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hΦ q hq
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A y)
    (h2.mfderiv.symm.trans (h4.mfderiv_eq.trans h3.mfderiv))

/-- **Wound fields are nowhere opposite to the field of the plug.** The diffeomorphism `Φ` winds the
handle `j`. It carries a field `G` with turned handles to `K`, and the field of the plug to `F'`,
which is again that of the plug off the shells. -/
theorem HasTurnedHandles.vector_ne_of_pullback [T2Space M] {N : AlignedField F A H P ν ε δ μ B}
    {l C C₀ : ℝ} {G F' K : ExactField o} (hG : N.HasTurnedHandles l C 1 G)
    (hF' : N.HasTurnedHandles l C 0 F') (hl : H.core < l) (hC : C < B) (hC₀ : C₀ < B) (hB : 2 < B)
    (hF : F.form = F₀.form) (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper))
    {j : Fin g ⊕ Fin g} {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : IsWinding (H.radius 1) l Ψ) (hΨ₀ : ∀ p, C₀ ≤ ‖p‖ → Ψ p = p) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (ho : o.Preserves o Φ) (hΦ : ∀ p ∈ ball 0 B, Φ (N.handle j p) = N.handle j (Ψ p))
    (hΦ' : ∀ x ∉ (N.handle j).target, Φ x = x)
    (hΦG : pullback (𝓡 3) (𝓡 3) Φ (extDeriv (𝓡 3) K.form) = extDeriv (𝓡 3) G.form)
    (hΦF : pullback (𝓡 3) (𝓡 3) Φ (extDeriv (𝓡 3) F'.form) = extDeriv (𝓡 3) F.form) {x : M}
    (hx : K.field x ≠ 0) {k : ℝ} (hk : 0 ≤ k) :
    K.vector (K.field x) x ≠ -k • F.vector (F.field x) x := by
  -- larger shells
  obtain ⟨C', hC₀, hB, hG, hF'⟩ : ∃ C', C₀ ≤ C' ∧ C' < B ∧ N.HasTurnedHandles l C' 1 G ∧
      N.HasTurnedHandles l C' 0 F' := by
    have h (t) (G) (hG : N.HasTurnedHandles l C t G) :=
      hG.mono hl hF.symm F₀.scale_pos F₀.isFlatZero hN (le_max_left C (max C₀ 2)) (by simp)
        (max_lt hC (max_lt hC₀ hB))
    exact ⟨_, by simp, max_lt hC (max_lt hC₀ hB), h 1 G hG, h 0 F' hF'⟩
  obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := Φ.surjective x
  obtain ⟨c, hc, h1⟩ := exists_mfderiv_vector_eq ho hΦG y
  by_cases h : Φ y ∈ N.handle j '' H.shell l C'
  · obtain ⟨q, hq, hqy⟩ := h
    obtain ⟨p, rfl⟩ : ∃ p, Ψ p = q := Ψ.surjective q
    have hp : p ∈ H.shell l C' := by
      refine ⟨le_of_not_gt fun h2 => h2.not_ge ?_, or_iff_not_imp_left.2 fun h2 => ?_⟩
      · rw [← hΨ₀ p (hC₀.trans h2.le)]
        exact hq.1
      · rw [← hΨ.apply_two p (.inl (not_le.1 h2).le)]
        exact hq.2.resolve_left (by rwa [hΨ.sq_add_sq])
    have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hB)
    have hqB : Ψ p ∈ ball 0 B := mem_ball_zero_iff.2 (hq.1.trans_lt hB)
    obtain rfl : N.handle j p = y := Φ.injective ((hΦ p hpB).trans hqy)
    obtain ⟨v, hv, m, hm, h2⟩ := hG.exists_vector_eq j p hp
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p)
    let u : EuclideanSpace ℝ (Fin 3) := G.vector (G.field (N.handle j p)) (N.handle j p)
    let v' : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p v
    have h3 (x : M) (hx : Φ (N.handle j p) = x) : K.vector (K.field x) x = c • D u := by
      subst hx
      exact h1
    have h4 : c • D u = (zeroSign j * (c * m)) • D v' := by
      rw [show u = (zeroSign j * m) • v' from h2, map_smul, smul_smul, mul_left_comm]
    have h5 := vector_ne_of_isOutward hF hN hqB hq.2 (hΨ.isOutward (H.core_pos.trans hl) hv
      (le_max_left _ ‖fderiv ℝ Ψ p v‖) (le_max_right _ _)) (mul_pos hc hm)
      ((h3 _ (hΦ p hpB)).trans (h4.trans (congrArg _ (N.mfderiv_handle hΦ hpB hqB v)))) hk
    rwa [hqy] at h5
  · -- the field of the plug is carried to a multiple of itself
    have h2 : extDeriv (𝓡 3) F'.form (Φ y) = extDeriv (𝓡 3) F.form (Φ y) := by
      by_cases h3 : ∃ i, Φ y ∈ N.handle i '' H.shell l C'
      · obtain ⟨i, q, hq, hqy⟩ := h3
        have hij : i ≠ j := fun hij => h (hij ▸ ⟨q, hq, hqy⟩)
        have h4 : Φ y ∈ (N.handle i).target := hqy ▸ (N.handle i).map_source
          ((N.isScaled i).source_eq.ge (mem_ball_zero_iff.2 (hq.1.trans_lt hB)))
        have h5 : Φ =ᶠ[𝓝 (Φ y)] id := by
          filter_upwards [(N.handle i).open_target.mem_nhds h4] with z hz
          exact hΦ' z fun hz' => disjoint_left.1 (N.disjoint hij) (.inl hz) (.inl hz')
        rw [← hΦF, pullback_congr h5, pullback_id]
      · rw [hF'.extDeriv_eq hB (not_exists.1 h3), sub_zero, one_smul, zero_smul, add_zero]
    obtain ⟨b, hb, h3⟩ := exists_mfderiv_vector_eq ho hΦF y
    obtain ⟨e, he, h4⟩ := ExactField.exists_vector_eq_smul_vector (F := F.toExactField) h2
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) Φ y
    let u : EuclideanSpace ℝ (Fin 3) := G.vector (G.field y) y
    let v : EuclideanSpace ℝ (Fin 3) := F.vector (F.field y) y
    have hD : Function.Injective D := (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective
    have hy : G.field y ≠ 0 := fun h5 => hx <| by
      rw [← (K.coord _).symm.map_eq_zero_iff, K.coord_symm_apply, h1, h5, ← G.coord_symm_apply,
        map_zero]
      exact (congrArg (c • ·) (map_zero D)).trans (smul_zero c)
    intro h5
    refine hG.vector_ne hB hF hN hy (k := c⁻¹ * (k * (e⁻¹ * b))) (by positivity) (hD ?_)
    have h6 : c • D u = -k • e⁻¹ • b • D v := by
      refine h1.symm.trans (h5.trans (congrArg (-k • ·) ?_))
      exact (inv_smul_smul₀ he.ne' _).symm.trans (congrArg (e⁻¹ • ·) (h4.symm.trans h3))
    change D u = D (-(c⁻¹ * (k * (e⁻¹ * b))) • v)
    rw [← inv_smul_smul₀ hc.ne' (D u), h6, map_smul]
    simp only [smul_smul]
    congr 1
    ring

end AlignedField

end SeibergWitten.HeegaardPlug
