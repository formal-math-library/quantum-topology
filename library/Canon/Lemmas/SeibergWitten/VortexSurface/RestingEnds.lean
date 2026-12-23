/-
Coupled static operators of two curves have bounded inverses.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledLines
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearLines

/-!
# Partners at rest

A wide curve at rest is exchanged with a partner. The coupled static operators of both curves have
bounded inverses, with a constant which does not depend on the scale, and this is so while both
copies become complex linear beside each other.

## Main results

* `SeibergWitten.VortexSurface.exists_areBoundedEnds`: **partners at rest have bounded inverses.**
* `SeibergWitten.VortexSurface.WideCurve.HasLine.eventually_isInvertible`: the linearised equations
  at the explicit pairs are invertible.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

open private linearised_const from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe u v

variable {g : ℕ}

/-- Properties of strips without holes. -/
private theorem HoldsForStrips.of_empty {B : StripBounds}
    {P : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop} (h : HoldsForStrips B P) :
    HoldsForStrips B fun Z η _ _ => P Z η 1 ∅ := by
  obtain ⟨M, h⟩ := h
  refine ⟨M, fun M' K₁ hM => ?_⟩
  obtain ⟨L, h₀, r₀, hL, hr, h⟩ := h M' K₁ hM
  refine ⟨L, h₀, r₀, hL, hr, fun Z h1 h2 h3 h4 h5 h6 h7 _ _ _ η hη => ?_⟩
  obtain ⟨δ, hδ, h⟩ := h Z h1 h2 h3 h4 h5 h6 h7 ∅ finite_empty (fun _ h => h.elim) η hη
  obtain ⟨t, ht, h⟩ := h 1
    ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun h => h.elim, fun _ => rfl⟩
  exact ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ => h ∅ (empty_subset _)⟩⟩

/-- Coupled operators are bounded below if one of them is so without the coupling. -/
private theorem exists_norm_greenSum_le {H₁ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {R₁ : PathOperator H₁} {β₁ : H₁ →L[ℝ] H₁}
    (h₁ : (greenOperator R₁ (.const ℝ β₁)).IsInvertible) {C κ₀ : ℝ} (hC : 0 ≤ C) (hκ₀ : 0 ≤ κ₀) :
    ∃ K, ∀ {H₂ : Type u} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
      {R₂ : PathOperator H₂} {β₂ : H₂ →L[ℝ] H₂} {n n' : H₁ →L[ℝ] H₂} {κ : ℝ}, κ ∈ Icc 0 κ₀ →
      (∀ x y, ‖adjoint R₂ y‖ + ‖adjoint (n'.compLpL 2 volume) (adjoint R₂ y)‖ ≤
        C * (‖greenOperator R₁ (.const ℝ β₁) x - κ • adjoint (n'.compLpL 2 volume) (adjoint R₂ y)‖ +
          ‖greenOperator (adjoint R₂) (adjointTerm (.const ℝ β₂)) y +
            κ • n.compLpL 2 volume (R₁ x)‖)) → ∀ f,
      ‖greenSum R₁ (adjoint R₂) f‖ ≤ K * ‖greenOperator (greenSum R₁ (adjoint R₂))
        (.const ℝ (termSum β₁ (adjoint β₂) + κ • coupling n n')) f‖ := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨C₁, hC₁, h1⟩ : ∃ C₁ ≥ 0, ∀ x, ‖R₁ x‖ ≤ C₁ * ‖greenOperator R₁ (.const ℝ β₁) x‖ := by
    refine ⟨‖R₁ ∘L e.symm.toContinuousLinearMap‖, norm_nonneg _, fun x => ?_⟩
    have h1 := (R₁ ∘L e.symm.toContinuousLinearMap).le_opNorm (e x)
    rw [← he]
    simpa using h1
  refine ⟨2 * (C₁ * (1 + κ₀ * C) + C), fun {H₂ _ _ _ R₂ β₂ n n' κ} hκ h f => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (lpProd H₁ H₂ (volume : Measure ℝ)).symm.surjective f
  have h2 := lpProd_coupledOperator (R₁ := R₁) (R₂ := R₂) (N := n.compLpL 2 volume)
    (N' := n'.compLpL 2 volume) (b₁ := .const ℝ β₁) (b₂ := .const ℝ β₂) (κ := κ) x y
  rw [← greenOperator_coupling] at h2
  have h3 (f : SquarePaths (WithLp 2 (H₁ × H₂))) : ‖f‖ ^ 2 =
      ‖(lpProd H₁ H₂ volume f).1‖ ^ 2 + ‖(lpProd H₁ H₂ volume f).2‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact inner_eq_add_inner_lpProd f f
  have h4 : ‖greenSum R₁ (adjoint R₂) ((lpProd H₁ H₂ volume).symm (x, y))‖ ≤
      ‖R₁ x‖ + ‖adjoint R₂ y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h3, lpProd_greenSum, ContinuousLinearEquiv.apply_symm_apply, add_sq]
    have := mul_nonneg (norm_nonneg (R₁ x)) (norm_nonneg (adjoint R₂ y))
    change ‖R₁ x‖ ^ 2 + ‖adjoint R₂ y‖ ^ 2 ≤ _
    linarith
  generalize greenOperator (greenSum R₁ (adjoint R₂)) _ _ = T at h2 ⊢
  have h5 := h3 T
  have h6 := h x y
  rw [h2] at h5
  obtain ⟨c, hc⟩ : ∃ c, adjoint (n'.compLpL 2 volume) (adjoint R₂ y) = c := ⟨_, rfl⟩
  rw [hc] at h5 h6
  dsimp only at h5
  have h7 := h1 x
  have h8 : ‖greenOperator R₁ (.const ℝ β₁) x‖ ≤
      ‖greenOperator R₁ (.const ℝ β₁) x - κ • c‖ + κ₀ * ‖c‖ := by
    refine (norm_le_norm_sub_add _ (κ • c)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ.1]
    gcongr
    exact hκ.2
  generalize greenOperator R₁ (.const ℝ β₁) x - κ • c = a at h5 h6 h8
  generalize greenOperator (adjoint R₂) _ y + κ • _ = b at h5 h6
  have h9 : ‖a‖ ≤ ‖T‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [h5]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have h10 : ‖b‖ ≤ ‖T‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [h5]
    exact le_add_of_nonneg_left (sq_nonneg _))
  have h11 : ‖adjoint R₂ y‖ + ‖c‖ ≤ C * (2 * ‖T‖) := h6.trans (by gcongr; linarith)
  have h12 : ‖R₁ x‖ ≤ C₁ * (‖T‖ + κ₀ * (C * (2 * ‖T‖))) := h7.trans (by
    gcongr
    refine h8.trans ?_
    gcongr
    linarith [norm_nonneg (adjoint R₂ y)])
  have h13 := mul_nonneg hC₁ (norm_nonneg T)
  refine h4.trans ((add_le_add h12 ((le_add_of_nonneg_right (norm_nonneg c)).trans h11)).trans ?_)
  linarith

/-- **Static coupled operators have bounded inverses**, with a constant which does not depend on the
scale. -/
private theorem exists_norm_greenSum_le_path (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η _ _ => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
      {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}, X.Z = ∅ →
      X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z →
      (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible →
      ∃ K, ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ t, X.stripTerm Z t = s.β₁) → IsPairOperator he u ι R (.const ℝ s.β₂) (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η 1 ε ρ (A ρ) (φ ρ) ι (s.n.compLpL 2 volume)
        (s.n'.compLpL 2 volume) → ∀ (x : unitInterval) f, ‖greenSum Z.green (adjoint R) f‖ ≤
          K * ‖greenOperator (greenSum Z.green (adjoint R))
            (.const ℝ (s.path (Z.M / Z.r) x)) f‖ := by
  refine (exists_norm_le_coupledOperator.{v} 0 B hf).of_empty.mono ?_
  intro Z η _ _ _ _ h1 Y _ _ _ _ _ _ _ e he u θ A φ z X hX h hS
  obtain ⟨ε, hε, C, h1⟩ := h1 hX h
  have hM : 0 ≤ Z.M / Z.r := (div_pos Z.M_pos Z.r_pos).le
  obtain ⟨K, h2⟩ := exists_norm_greenSum_le hS (abs_nonneg C) hM
  refine ⟨K, ε, hε, h1.mono fun ρ h1 H _ _ _ ι R s hι hb hR hN x f => ?_⟩
  rw [hb 0] at h2
  refine h2 (κ := x * (Z.M / Z.r))
    ⟨mul_nonneg x.2.1 hM, mul_le_of_le_one_left hM x.2.2⟩ (fun a y => ?_) f
  have h3 := h1 hι hR hN (x * (Z.M / Z.r)) ⟨mul_nonneg x.2.1 hM, mul_le_of_le_one_left hM x.2.2⟩
    nofun nofun a y 0
  rw [show X.stripTerm Z = .const ℝ s.β₁ from BoundedContinuousFunction.ext hb, norm_zero, add_zero,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h3
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg x.2.1 hM) (norm_nonneg _))).trans
    (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))

/-- Static operators beside each other which become complex linear, without further unknowns. -/
private theorem norm_copiesGreen_le {H S H' S' : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S'] {R₁ : PathOperator H}
    {R₂ : PathOperator S} {R₁' : PathOperator H'} {R₂' : PathOperator S'}
    {J C : Copies H S H' S' →L[ℝ] Copies H S H' S'} {s : CoupledEnd H S} {s' : CoupledEnd H' S'}
    {K κ : ℝ} {z : unitInterval} {c : Fin 0 → SquarePaths (WithLp 2 (H × S))}
    (hJ : IsComplexFor (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C)
    (h : ∀ x, ‖copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂') x.1‖ + ‖x.2‖ ≤
      K * ‖linearised (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂')) J C z
        (greenTogether (withColumns (coupledOperator R₁ R₂ (s.n.compLpL 2 volume)
          (s.n'.compLpL 2 volume) (.const ℝ s.β₁) (.const ℝ s.β₂) κ) c) (withoutBorder
            (greenOperator (greenSum R₁' (adjoint R₂')) (.const ℝ (s'.path κ 1))))) x‖)
    (f : SquarePaths (Copies H S H' S')) : ‖copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂') f‖ ≤
      K * ‖greenOperator (copiesGreen R₁ (adjoint R₂) R₁' (adjoint R₂'))
        (.const ℝ (linearTerm J C z (termSum (s.path κ 1) (s'.path κ 1)))) f‖ := by
  have h1 : withColumns (coupledOperator R₁ R₂ (s.n.compLpL 2 volume) (s.n'.compLpL 2 volume)
      (.const ℝ s.β₁) (.const ℝ s.β₂) κ) c =
        withoutBorder (greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ 1))) := by
    rw [CoupledEnd.path_one, greenOperator_coupling]
    exact eq_of_corner_eq (corner_withColumns _ _)
  rw [h1, greenTogether_withoutBorder, linearised_const hJ] at h
  have h2 := h (f, 0)
  rw [norm_zero, add_zero] at h2
  refine h2.trans_eq (congrArg (K * ·) ((Prod.norm_def _).trans (max_eq_left ?_)))
  exact (norm_zero (E := Fin 0 → ℝ)).trans_le (norm_nonneg _)

/-- **Partners at rest have bounded inverses**, with a constant which does not depend on the scale,
and this is so while both copies become complex linear beside each other. -/
theorem exists_areBoundedEnds (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η _ _ => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
      {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {Q : Partner Y g}, X.Z = ∅ →
      X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z →
      X.HasPartner he u w Z f θ (m := 0) nofun A φ Q →
      (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible →
      (greenOperator Z.green (.const ℝ (Q.curve.stripTerm Z 0))).IsInvertible →
      ∃ K ≥ 1, ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ t, X.stripTerm Z t = s.β₁) → IsPairOperator he u ι R (.const ℝ s.β₂) (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η 1 ε ρ (A ρ) (φ ρ) ι (s.n.compLpL 2 volume)
        (s.n'.compLpL 2 volume) → Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C →
        AreBoundedEnds K Z.green (adjoint R) Z.green (adjoint R') J C (Z.M / Z.r) s s' := by
  refine ((exists_norm_greenSum_le_path.{v} B hf).and
    (exists_norm_le_linearised.{v} 0 B hf).of_empty).mono ?_
  intro Z η _ _ _ _ ⟨h1, h2⟩ Y _ _ _ _ _ _ _ e he u w θ A φ z X Q hX h hQ hS hS'
  obtain ⟨K₁, ε₁, hε₁, h3⟩ := h1 hX h hS
  obtain ⟨K₂, ε₂, hε₂, h4⟩ := h1 hQ.eq_empty hQ.exists_hasLine hS'
  obtain ⟨K₃, ε₃, hε₃, h5⟩ := h2 hX h hQ
  refine ⟨max 1 (max K₁ (max K₂ K₃)), le_max_left _ _, min ε₁ ε₃, by positivity, ?_⟩
  filter_upwards [h3, h4, h5] with ρ h3 h4 h5
  intro H H' _ _ _ _ _ _ ι R s ι' R' s' B J C hι hb hR hN hJ
  have h6 := h5 hι hR (hN.mono (min_le_right _ _)) hJ nofun nofun
    fun y => by simpa [Subsingleton.elim y 0] using mul_nonneg hε₃.le (norm_nonneg _)
  rw [show X.stripTerm Z = .const ℝ s.β₁ from BoundedContinuousFunction.ext hb] at h6
  have hA : Q.form ρ = fun _ => Q.form ρ 0 := funext fun t => (hQ.form_eq ρ t).1
  have hφ : Q.spinor ρ = fun _ => Q.spinor ρ 0 := funext fun t => (hQ.form_eq ρ t).2
  have hs := hJ.isStaticEnd
  refine ⟨fun z f => (h3 hι hb hR (hN.mono (min_le_left _ _)) z f).trans ?_,
    fun z f => (h4 (fun _ _ => hJ.inner_eq) hs.stripTerm_eq
      (by rw [hA, hφ]; exact hs.isPairOperator)
      (by rw [hA, hφ]; exact hs.isNearCoupling.mono hε₂.le) z f).trans ?_,
    fun z f => (norm_copiesGreen_le hJ.isComplexFor (h6 z) f).trans ?_⟩
  all_goals gcongr; simp

/-! ### Solutions near explicit pairs -/

section

/-- Operators `1 + B R` are invertible if they and their adjoints are bounded below. -/
private theorem isInvertible_of_isBelow_adjoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {R B : X →L[ℝ] X}
    (h : IsBelow (.id ℝ X + B ∘L R)) (h' : IsBelow (.id ℝ X + adjoint B ∘L adjoint R)) :
    (.id ℝ X + B ∘L R).IsInvertible := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  set T := .id ℝ X + B ∘L R
  have h1 : AntilipschitzWith ⟨c⁻¹, (inv_pos.2 hc).le⟩ T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun x => (le_inv_mul_iff₀ hc).2 (h x)
  have : CompleteSpace T.range := (h1.isClosed_range T.uniformContinuous).completeSpace_coe
  have h2 : T.range = ⊤ := by
    refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun p hp => ?_)
    -- the adjoint equation
    have h3 : p + adjoint R (adjoint B p) = 0 := ext_inner_left ℝ fun x => by
      have h3 := hp (T x) ⟨x, rfl⟩
      rw [inner_zero_right, ← h3, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, ← inner_add_left]
      rfl
    have h4 := h' (adjoint B p)
    have h5 := congrArg (adjoint B) h3
    rw [map_add, map_zero] at h5
    replace h4 := h4.trans_eq (congrArg norm h5)
    rw [norm_zero] at h4
    rw [norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 hc'), map_zero, add_zero] at h3
    exact h3
  exact ⟨.ofBijective T (LinearMap.ker_eq_bot.2 h1.injective) h2, rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}

/-- **The linearised equations at the explicit pairs of a line without clocks** are invertible. -/
theorem WideCurve.HasLine.eventually_isInvertible
    (h : X.HasLine he u Z f θ (m := 0) (n := 0) nofun (fun _ => nofun) A φ z) :
    ∀ᶠ ρ in atTop, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) → (greenOperator R b).IsInvertible := by
  obtain ⟨K, τ₀, τ, -, -, -, h1⟩ := h.exists_near
  have hu := h.isWide.isCurveSetting.contMDiff_field
  have hu0 := h.isWide.isCurveSetting.field_ne_zero
  refine h1.mono fun ρ ⟨v, m, w, V, hS, _, hV⟩ H _ _ _ ι R b hι hR => ?_
  have h2 := hV 0 (left_mem_Icc.2 zero_le_one)
  simp only [zero_smul, WithLp.zero_fst, WithLp.zero_snd, star_zero, mul_zero, sub_zero,
    add_zero] at h2
  obtain ⟨⟨C, hC⟩, C', hC'⟩ := h2
  have hL {F : ℝ → Y → SpinorPair} (hF : IsTestField univ F) (s : ℝ) :=
    hF.pathHessian (he := he) hu hu0 hS.contMDiff_form hS.contMDiff_spinor s
  refine isInvertible_of_isBelow_adjoint (isBelow_id_add_comp hR.dense (c := C') ?_) ?_
  · rintro f ⟨F, hF, hf⟩
    have h3 := hC' F hF
    rw [norm_of_subsingleton, add_zero,
      ← norm_eq_pathMean_of_inner hι hF, ← norm_eq_pathMean_of_inner hι (hL hF 1),
      ← hR.apply_eq hF hf, ← hf] at h3
    exact h3
  · rw [adjoint_fibreMul]
    refine isBelow_id_add_comp hR.dense_adjoint (c := C) ?_
    rintro f ⟨F, hF, hf⟩
    have h3 := hC F hF
    rw [← norm_eq_pathMean_of_inner hι hF, ← norm_eq_pathMean_of_inner hι (hL hF (-1)),
      ← hR.adjoint_apply_eq hF hf, ← hf] at h3
    exact h3

end

end SeibergWitten.VortexSurface
