/-
Couplings of static ends along legs which rest near these ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StripSupports
import Canon.Lemmas.MonopoleFloer.Levels.TurnedEnds
import Canon.Lemmas.MonopoleFloer.Levels.TurnedPairs
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLeg
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeMasses
import Canon.Lemmas.SeibergWitten.VortexSurface.MixedPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# Couplings along resting legs

The linearised equations at a static end of the plug are coupled to operators on a wide strip. While
the exact field moves along a resting leg, the monopole near this end moves, too. We compare it with
a pair over the beginning of the leg, which is this monopole near the curve of the end. There the
coupled operators are the same at both pairs, and elsewhere they have a large mass.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsRestingLeg.exists_isChangedEnd`
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Data

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {s t : V}

/-- The limits of coupled operators at the pair `z` over the data `s`, while the couplings belong to
the data `t`. Over `O` nothing changes, and there the pair `x` over `t` is `z`, read backwards. -/
private theorem exists_isChangedEnd {θ : C(Y, ℝ)} {ε : ℝ} {β : (Q.datum s).ZeroTerm}
    {T T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hm : Q.HasLargeMass θ ε β (β - (Q.datum s).fieldTerm T))
    (hβ : ((Q.datum s).line (.const ℝ β)).IsInvertible) (hβs : β.toLinearMap.IsSymmetric)
    (ha : adjoint ((Q.datum s).fieldTerm T) = (Q.datum s).fieldTerm T) {z : MonopoleFloer.Field Y}
    (hT : ∀ y p, T y p = VortexSurface.fieldTerm 1 (SeibergWitten.direction (Q.isLocalFrameOn s)
      (Q.datum s).field y) (imQ (z.1 y)) (z.2 y) p) {v w v₀ w₀ : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (h : ∀ y, 0 < 1 + w y ⬝ᵥ v y) (hT₁ : ∀ y, T₁ y = (Q.datum s).turnedPart v w T 1 y)
    (hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀)
    (hw₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w₀) {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ y, c ≤ 1 + w₀ y ⬝ᵥ v₀ y) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    {L O : Set Y} (hO : IsOpen O)
    (hst : ∀ y ∈ O, (∀ k, Q.frame s k y = Q.frame t k y) ∧ v y = v₀ y ∧ w y = w₀ y ∧
      z.1 y = (oppositeField x).1 y ∧ z.2 y = (oppositeField x).2 y)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (ho : AreOpposite e (Q.frame t) u (Q.datum t).field 0 0)
    {β₀ : (Q.datum t).ZeroTerm} (hβ₀ : ((Q.datum t).line (.const ℝ β₀)).IsInvertible)
    (hβ₀s : β₀.toLinearMap.IsSymmetric) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a : CoupledEnd H (Completion (SmoothSection (Q.datum t).pairs))}
    (hn : ∃ n, Q.HasValuesIn L t n ∧ ‖a.n - n‖ ≤ ε)
    (hn' : ∃ n, Q.HasValuesIn L t n ∧ ‖a.n' - n‖ ≤ ε) :
    ∃ (T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)) (b : (Q.datum t).ZeroTerm),
      Q.IsChangedEnd L O θ ε β β₀ T₁ T₀ { a with β₂ := b } ∧
      IsPairOperator he u (fun V => (Q.datum t).oppositePath 1 (turnBack (fun _ => v₀) w₀ 1 V))
        (oppositeOperator ((Q.datum t).green β₀)) (.const ℝ b) (fun _ q => imQ (x.1 q))
          fun _ => x.2 := by
  obtain ⟨S, S', h1, h2, h3, h4⟩ :=
    Q.exists_isPairOperator_turnedPart (he := he) ho hβ₀ hβ₀s hv₀ hw₀ hc h₀ 1 hx
  refine ⟨S', β₀ - (Q.datum t).fieldTerm S', hm.isChangedEnd hβ hβs ha hv hw h hT₁ h2 hO
    (fun y hy => ?_) hβ₀ hβ₀s h3 hn hn', h4⟩
  obtain ⟨h5, h6, h7, h8, h9⟩ := hst y hy
  refine ⟨h5, h6, h7, ContinuousLinearMap.ext fun p => ?_⟩
  rw [hT, h1, h8, h9, Q.direction_datum, Q.direction_datum]

end Data

variable [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ}
  {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ}

/-- **Couplings along a resting leg.** The monopole `z` over the time `ψ v` of the leg `K` is near
the explicit pair over `B₁`, and off `B₀` its spinor is large. Over the beginning of the leg there
is a pair `ξ` near the explicit pair everywhere, such that the couplings of the label `l`, with the
term `b` of `ξ`, only change away from `B₀` if one goes from `ξ` to `z`. -/
theorem AlignedField.StripLabel.IsRestingLeg.exists_isChangedEnd (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hB : 1 / 10 < B) (hH : H.core < B) {Z : StripSize (E.genus + 1 - 1)}
    (hZ : N.IsStripSize s Z) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) {l : N.StripLabel Ω s n₀ m} {k : ℕ}
    (hk : Z.toStripBounds.IsAtLeast k) (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) {ε₁ : ℝ}
    {K : ℝ → ExactField (-o)} {B₀ B₁ : Set Y} (hK : l.IsRestingLeg ε₁ K B₀ B₁) {P₀ : DataPath Y}
    (hP₀ : P₀.direction = m) (hP₀f : ∀ t, P₀.form t = 0)
    (hP₀K : ∀ t, P₀.frame t = fun k y => -(K t).frame k y) {O : Set Y} (hO : IsOpen O)
    (hO₁ : closure O ⊆ interior B₁) {ϕ θ : C(Y, ℝ)} (hϕ : DataPath.AreCutoffs B₀ O ϕ θ) (C : ℝ)
    {c : ℝ} (hc : 0 < c) :
    let he := l.1.1.1.isFrame
    let u (y : Y) : TangentSpace (𝓡 3) y := l.1.1.1.vector (m y) y
    ∃ C₁ ≥ 0, ∀ᶠ r in atTop, ∀ {A φ : Y → ℍ[ℝ]} {w n : Y → Fin 3 → ℝ}, Continuous w → Continuous n →
      (∃ V₀, IsNearbyOver he u w n (1 / 128) √r A φ univ V₀ (l.curve.monopole r)) →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {γ : ℝ → V}
        {ψ : ℝ → ℝ} {v v₀ : ℝ}, Q.direction = m → (∀ z, Q.form z = 0) → ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ ψ → ψ v ∈ Icc 0 1 → ψ v₀ = 0 →
      (∀ t, Q.frame (γ t) = fun k y => -(K (ψ t)).frame k y) →
      ∀ {β : (Q.datum (γ v)).ZeroTerm} {β₀ : (Q.datum (γ v₀)).ZeroTerm},
      ((Q.datum (γ v)).line (.const ℝ β)).IsInvertible → β.toLinearMap.IsSymmetric →
      ((Q.datum (γ v₀)).line (.const ℝ β₀)).IsInvertible → β₀.toLinearMap.IsSymmetric →
      ∀ {x₀ a₀}, l.IsPath Q (γ v₀) Z r β₀ x₀ a₀ → ∀ {z : MonopoleFloer.Field Y}, IsSmoothField z →
      (∃ U, IsNearbyOver he u w n (1 / 128) √r A φ B₁ U (oppositeField z)) →
      (∀ y ∉ B₀, ‖z.2 y‖ ≤ C * √r ∧ c * √r ^ 2 + ∑ j, ‖VortexSurface.spinorDeriv
        (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y
          (VortexSurface.unit j)‖ ≤ ‖z.2 y‖ ^ 2) →
      ∀ {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)}, (∀ y p, T₀ y p = VortexSurface.fieldTerm 1
        (SeibergWitten.direction (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field y) (imQ (z.1 y))
          (z.2 y) p) →
      (∀ y, T₁ y = (Q.datum (γ v)).turnedPart (N.exchangeUnit (K (ψ v)).field)
        (N.exchangeUnit (N.inFrame (K (ψ v))).field) T₀ 1 y) →
      ∃ (T' : C(Y, SpinorPair →L[ℝ] SpinorPair)) (b : (Q.datum (γ v₀)).ZeroTerm)
        (ξ : MonopoleFloer.Field Y),
        Q.IsChangedEnd B₀ O θ (C₁ / √r) β β₀ T₁ T' { a₀.toCoupledEnd with β₂ := b } ∧
        (∃ V₀, IsNearbyOver he u w n (1 / 64) √r A φ univ V₀ ξ) ∧
        IsPairOperator he u (fun V => (Q.datum (γ v₀)).oppositePath 1
          (turnBack (fun _ => N.exchangeUnit l.curve.form)
            (N.exchangeUnit (N.inFrame l.1.1.1).field) 1 V))
          (oppositeOperator ((Q.datum (γ v₀)).green β₀)) (.const ℝ b) (fun _ q => imQ (ξ.1 q))
            fun _ => ξ.2 := by
  intro he u
  have hu : Continuous (direction he u) := by
    have h1 : direction he u = m := funext fun y =>
      direction_sum_smul he ((Finset.sum_congr rfl fun j _ => sq _).trans (hm1 y))
    rw [h1, ← hP₀]
    exact P₀.contMDiff_direction.continuous
  have hα : Z.α ≤ 0 := by
    rw [hZ.α_eq]
    have h1 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [Z.r_pos, hZ.r_eq]
  have hX : l.curve.curve.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' ∧
      l.curve.curve.Z = ∅ := by
    obtain ⟨Λ, hΛ, -, hΛX, -⟩ := hl.exists_line hZ hk
    exact ⟨hΛX ▸ Λ.hasLine.isWide, hΛX ▸ hΛ.region_eq⟩
  -- the directions
  have e₀ (G : ExactField (-o)) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (N.exchangeUnit (N.inFrame G).field) :=
    AlignedField.contMDiff_exchangeUnit hB hH (N.inFrame G).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame G) rfl).1
  have e₁ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (N.exchangeUnit (K t).field) :=
    AlignedField.contMDiff_exchangeUnit hB hH (K t).contMDiff fun _ => hK.eq_zero ht
  have e₂ : l.curve.form = (K 0).field := hl.form_eq.trans hK.field_eq
  have e₃ : N.inFrame l.1.1.1 = N.inFrame (K 0) := ExactField.eq_of_form_eq hK.frame_eq rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the constants
  refine (P₀.exists_forall_hasLargeMass (fun y => hP₀ ▸ hm1 y)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hϕ.contMDiff_snd C hc).elim fun C₁ h1 =>
    h1.elim fun ρ₁ h1 =>
    (DataPath.exists_norm_sub_le_of_isOverStrip hX.1 hX.2
      (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
      (StripSize.isEdgeCutoff_cutoff hη) hα (by linarith [hZ.β_eq])
      (hK.closure_zeros_subset hZ)).elim fun C₂ h2 => h2.elim fun ρ₂ h2 => ?_
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_⟩
  have hρ := Real.tendsto_sqrt_atTop
  filter_upwards [hρ.eventually (eventually_ge_atTop ρ₁), hρ.eventually (eventually_ge_atTop ρ₂),
    hρ.eventually (eventually_gt_atTop 0), hρ.eventually ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 64 - 1 / 128)).eventually (eventually_ge_atTop 2))]
        with r hr₁ hr₂ hr hr₃
  rintro A φ w n hw hn ⟨V₀, hV₀⟩ V _ _ Q γ ψ v v₀ hQ hQf hγ hψ hv hv₀ hQK β β₀ hβ hβs hβ₀ hβ₀s x₀ a₀
    ha z hz ⟨U, hU⟩ hz' T₀ T₁ hT₀ hT₁
  obtain ⟨κ, hκ, e₄⟩ := hK.exists_le
  -- the pair over the beginning of the leg
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (isOpen_interior (s := B₁)).isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.2 hO₁)
  let ξ := mixedPair χ (l.curve.monopole r) (oppositeField z)
  have hξ : IsSmoothField ξ := by
    obtain ⟨-, h3, -⟩ := ha.2.isLimitAt
    have h4 : IsSmoothField (Y := Y)
      (oppositeField (reverseField (fun _ => l.curve.monopole r) 0)) := ⟨h3.1.neg, h3.2⟩
    rw [reverseField, oppositeField_oppositeField] at h4
    exact ⟨h4.1.add (χ.contMDiff.smul (hz.1.neg.sub h4.1)),
      h4.2.add (χ.contMDiff.smul (hz.2.sub h4.2))⟩
  have hξV := hV₀.mixedPair hU hu hw hn hr hr₃ χ.contMDiff hχ fun q hq =>
    hχ0 fun h => hq (interior_subset h)
  have h3 (y : Y) (hy : y ∈ O) : (∀ k, Q.frame (γ v) k y = Q.frame (γ v₀) k y) ∧
      N.exchangeUnit (K (ψ v)).field y = N.exchangeUnit (K 0).field y ∧
      N.exchangeUnit (N.inFrame (K (ψ v))).field y = N.exchangeUnit (N.inFrame (K 0)).field y ∧
      z.1 y = (oppositeField ξ).1 y ∧ z.2 y = (oppositeField ξ).2 y := by
    have h4 : y ∈ closure O := subset_closure hy
    obtain ⟨h5, h6⟩ := hK.eventually_eq.self_of_nhdsSet y (interior_subset (hO₁ h4)) _ hv
    have h7 := mixedPair_of_eq_one (x := l.curve.monopole r) (y := oppositeField z) (hχ1 h4)
    have h8 := ExactField.inFrame_field_eq (N := N.inFrame (K 0)) h5
    refine ⟨fun k => ?_, ?_, ?_, (neg_neg _).symm.trans (congrArg Neg.neg h7.1.symm), h7.2.symm⟩
    · rw [hQK, hQK, hv₀]
      exact congrArg Neg.neg (h5 k)
    · rw [AlignedField.exchangeUnit, AlignedField.exchangeUnit, h6]
    · rw [AlignedField.exchangeUnit, AlignedField.exchangeUnit, ← h8]
      rfl
  -- the large mass
  have h4 : (Q.datum (γ v)).limitTerm hz = (Q.datum (γ v)).fieldTerm T₀ :=
    SliceDatum.limitTerm_eq_fieldTerm (D := Q.datum (γ v)) rfl hz hT₀
  have h5 : Q.HasLargeMass θ (max 0 (max C₁ C₂) / √r) β (β - (Q.datum (γ v)).fieldTerm T₀) := by
    have h6 := h1 √r hr₁ hγ hψ (DataPath.eq_of_frame_eq
      (funext fun t => (hQK t).trans (hP₀K (ψ t)).symm) (hQ.trans hP₀.symm)
        (funext fun t => (hQf _).trans (hP₀f _).symm)) hv hβ hz fun y hy => hz' y (hϕ.notMem hy)
    rw [h4] at h6
    refine fun f => (h6 f).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  -- the couplings
  have h6 : AreOpposite l.1.1.1.frame (Q.frame (γ v₀)) u (Q.datum (γ v₀)).field 0 0 := by
    subst hQ
    refine ⟨ha.1, funext fun (y : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    simp only [u, DataPath.datum, ExactField.vector, ha.1, smul_neg, Finset.sum_neg_distrib]
    rfl
  have h7 := ha.2.isStaticEnd
  have h8 : N.wholeTurn 0 = 1 := funext fun _ => congrFun Orientation.middleTurn_zero _
  rw [hK.turns_eq, h8, WideCurve.turned_one, e₂, e₃] at h7
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  obtain ⟨n₁, n₂, h9, h10, h11, h12⟩ := h2 hr₂ hβ₀s hβ₀ h6 (e₁ h0) (e₀ (K 0))
    (fun y => hκ.trans_le (e₄ 0 h0 y)) h7
  have h13 : C₂ / √r ≤ max 0 (max C₁ C₂) / √r := by
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T', b, h14, h15⟩ := exists_isChangedEnd h5 hβ hβs
    (h4 ▸ (Q.datum (γ v)).adjoint_limitTerm hz) hT₀ (e₁ hv) (e₀ (K (ψ v)))
    (fun y => hκ.trans_le (e₄ _ hv y)) hT₁ (e₁ h0) (e₀ (K 0)) hκ (e₄ 0 h0) hξ hO h3 (he := he) h6
    hβ₀ hβ₀s (a := a₀.toCoupledEnd) ⟨n₁, h9, h10.trans h13⟩ ⟨n₂, h11, h12.trans h13⟩
  rw [← e₂, ← e₃] at h15
  exact ⟨T', b, ξ, h14, ⟨_, hξV⟩, h15⟩

end SeibergWitten.HeegaardPlug
