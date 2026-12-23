/-
Static ends of two copies of a plug along resting legs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegCouplings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopBounds

/-!
# Static ends of two copies along resting legs

Two copies of a plug are exchanged beside each other, and each copy has a static end. On resting
legs nothing moves near the lines of these ends. So their couplings with the strip also belong to
the monopoles on the legs, and the coupled operators over both copies stay partners.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.exists_isTurnedPart`
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology UniformSpace
open scoped ContDiff Matrix Quaternion

open private AreBoundedEnds.mono from Canon.Lemmas.SeibergWitten.VortexSurface.RestingBounds

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ}

/-- Small errors for large `r`. -/
private theorem eventually_div_sqrt_le (C D : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ r : ℝ in atTop, C / √r ≤ κ ∧ C / √r * D ≤ κ := by
  have h1 : Tendsto (fun r : ℝ => C / √r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  exact (h1.eventually_le_const hκ).and
    ((h1.mul_const D).eventually_le_const ((zero_mul D).trans_lt hκ))

omit [ConnectedSpace Y] in
/-- The limit on the strip of a label without turns. -/
private theorem AlignedField.StripLabel.term_eq {l : N.StripLabel Ω s n₀ m} (h : l.1.2 = 0)
    {Z : StripSize (E.genus + 1 - 1)} : l.term Z = l.curve.curve.stripTerm Z 0 := by
  have h1 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  rw [term, h, h1, WideCurve.turned_one]

set_option maxHeartbeats 400000 in -- the types over both copies are long
/-- **Two static ends along resting legs**, one for each copy of the plug, if the monopoles `z i`
with the limits `x` and `x'` are given. At `v₀` the ends have the paths `a₀` and `a₀'`. The parts of
order zero turn along the legs, and with the couplings at `v₀` the ends stay partners. -/
theorem AlignedField.StripLabel.exists_isTurnedPart (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    -- the strip
    {Z : StripSize (E.genus + 1 - 1)} (hN : N.IsExchangeScale s Z) {k : ℕ}
    (hk : Z.toStripBounds.IsAtLeast k) (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hP : Z.HasRestingBounds vortexProfile Z.cutoff)
    {M : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hM : ∀ i j, M i j ≠ 0 → i.isLeft = j.isLeft)
    -- the labels, their lines and the legs
    {l : Fin 2 → N.StripLabel Ω s n₀ m} (hl : ∀ i, N.IsEndCurve Ω s k m (l i).1.1 (l i).curve)
    {Λ : ∀ i, N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame fun y => (l i).1.1.1.vector (m y) y}
    (hΛ : ∀ i, (l i).IsLine (Λ i))
    (hS : ∀ i, (greenOperator Z.green (.const ℝ ((l i).curve.curve.stripTerm Z 0))).IsInvertible)
    {ε₁ : ℝ} {K : Fin 2 → ℝ → ExactField (-o)} {B₀ B' : Fin 2 → Set Y}
    (hK : ∀ i, (l i).IsRestingLeg ε₁ (K i) (B₀ i) (B' i))
    -- data over the legs without one-forms
    {P₀ : Fin 2 → DataPath Y ℝ} (hP₀ : ∀ i, (P₀ i).direction = m) (hP₀f : ∀ i t, (P₀ i).form t = 0)
    (hP₀K : ∀ i t, (P₀ i).frame t = fun k y => -(K i t).frame k y) (c C D τ₀ : Fin 2 → ℝ)
    (hc : ∀ i, 0 < c i) (hτ₀ : ∀ i, τ₀ i ≤ 1 / 64) :
    ∀ᶠ r in atTop, ∀ w n : Fin 2 → Y → Fin 3 → ℝ,
      (∀ i, IsMovingStart (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y)
        (fun _ => r • (l i).1.1.1.field) (fun _ => w i) (fun _ => n i) (D i) (τ₀ i) √r
          (fun _ _ => 1) ![] (fun _ => (Λ i).start.A √r 0) fun _ => (Λ i).start.φ √r 0) →
      (∀ i, ∃ V₀, IsNearbyOver (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y) (w i) (n i)
        (1 / 128) √r ((Λ i).start.A √r 0) ((Λ i).start.φ √r 0) univ V₀ ((l i).curve.monopole r)) →
      -- the data with the references
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : Fin 2 → DataPath Y V) {S : Set V}
        (γ : ℝ → S) (ψ : ℝ → ℝ) (v₀ : unitInterval), (∀ i, (Q i).direction = m) →
      (∀ i z, (Q i).form z = 0) → ContDiff ℝ ∞ (fun v => (γ v : V)) → ContDiff ℝ ∞ ψ →
      (∀ v, ψ v ∈ Icc 0 1) → ψ v₀ = 0 →
      (∀ i v, (Q i).frame (γ v) = fun k y => -(K i (ψ v)).frame k y) →
      ∀ {t t' u u' J C' f}, (Q 0).AreSignsOver (Q 1) S Z.green t t' u u' J C' f →
      (∀ z : S, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
        N.IsExchange s Z G G' M (t z).term (t' z).term (J z) (C' z)) →
      -- the monopoles
      ∀ (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (U : Fin 2 → ℝ → Y → SpinorPair)
        (x : ∀ v : unitInterval, ((Q 0).datum (γ v)).Limit)
        (x' : ∀ v : unitInterval, ((Q 1).datum (γ v)).Limit),
      (∀ i, ContinuousOn (fun q : ℝ × Y => ((z i q.1).1 q.2, (z i q.1).2 q.2)) (Icc 0 1 ×ˢ univ)) →
      (∀ v : unitInterval, ((Q 0).datum (γ v)).IsLimitAt (r • (K 0 (ψ v)).field) (z 0 v) (x v)) →
      (∀ v : unitInterval, ((Q 1).datum (γ v)).IsLimitAt (r • (K 1 (ψ v)).field) (z 1 v) (x' v)) →
      (∀ i, ∀ v ∈ Icc (0 : ℝ) 1, IsNearbyOver (l i).1.1.1.isFrame
        (fun y => (l i).1.1.1.vector (m y) y) (w i) (n i) (1 / 128) √r ((Λ i).start.A √r 0)
          ((Λ i).start.φ √r 0) (B' i) (U i v) (oppositeField (z i v))) →
      (∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∉ interior (B₀ i), ‖(z i v).2 y‖ ≤ C i * √r ∧
        c i * √r ^ 2 + ∑ j, ‖VortexSurface.spinorDeriv ((Q i).isLocalFrameOn (γ v))
          ((Q i).datum (γ v)).field (fun _ y => imQ ((z i v).1 y)) (fun _ => (z i v).2) 0 y
            (VortexSurface.unit j)‖ ≤ ‖(z i v).2 y‖ ^ 2 ∧
        ‖betaPart ((√((K i (ψ v)).field y ⬝ᵥ (K i (ψ v)).field y))⁻¹ • (K i (ψ v)).field y) (m y)
          ((z i v).2 y)‖ ≤ C i) →
      -- the ends
      ∀ a₀ a₀', (l 0).IsPath (Q 0) (γ v₀) Z r (t (γ v₀)).term (x v₀) a₀ →
        (l 1).IsPath (Q 1) (γ v₀) Z r (t' (γ v₀)).term (x' v₀) a₀' →
      ∃ (T₀ T₁ T₀' T₁' : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair))
        (T : ∀ v, Path (T₀ v) (T₁ v)) (T' : ∀ v, Path (T₀' v) (T₁' v)),
        (∀ v : unitInterval, N.IsTurnedPart (K 0 (ψ v)) (x v) (T v)) ∧
        (∀ v : unitInterval, N.IsTurnedPart (K 1 (ψ v)) (x' v) (T' v)) ∧
        DataPath.AreCarriedEnds Z.green t t' J C' (fun v => γ v) ((l 0).term Z) ((l 1).term Z) x x'
          (fun v => ((Q 0).carriedEnd (fun v => t (γ v)) T a₀.toCoupledEnd v).path (Z.M / Z.r))
          fun v => ((Q 1).carriedEnd (fun v => t' (γ v)) T' a₀'.toCoupledEnd v).path
            (Z.M / Z.r) := by
  -- the goal is long, so it is put aside while the numbers are found
  refine by_contradiction fun hg => ?_
  have hr : s.right + s.room ≤ B := hN.right_add_le
  have hmM (i j) (hij : M i j ≠ 0) (p)
      (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (s.right + s.room)) :
      m (N.handle j p) = m (N.handle i p) := by
    have h1 (i) : m (N.handle i p) = ![-1, 0, 0] :=
      hmN i _ ((N.handle i).map_source ((N.isScaled i).source_eq ▸ ball_subset_ball hr hp))
    rw [h1, h1]
  obtain ⟨M₀, hM₀, hb⟩ := (hΛ 0).exists_areBoundedEnds (hΛ 1) hP hN hH hs hA (hl 0) (hl 1)
    (hK 0).turns_eq (hK 1).turns_eq (hS 0) (hS 1) hM hmM
  -- room between the lines and the places where the legs move
  have h1 (i) : ∃ O, IsOpen O ∧ B₀ i ⊆ O ∧ closure O ⊆ interior (B' i) :=
    normal_exists_closure_subset (hK i).isCompact₀.isClosed isOpen_interior (hK i).subset_interior
  choose O hO hBO hOB using h1
  have h2 (i) := DataPath.exists_areCutoffs (hK i).isCompact₀.isClosed (hO i) (hBO i)
  choose ϕ θ hϕ using h2
  have h3 (i) (y : Y) : (P₀ i).direction y ⬝ᵥ (P₀ i).direction y = 1 := (hP₀ i).symm ▸ hm1 y
  have h4 (i) : N.exchangeRoom s ⊆ B₀ i :=
    subset_closure.trans ((hK i).closure_exchangeRoom_subset.trans interior_subset)
  -- the complex structures, which rest near the lines
  obtain ⟨I, I', hI, hI', hIO, hIO', κ, hκ, hX⟩ := AlignedField.exists_forall_areCarriedEnds hr hH M
    (G := fun t => N.inFrame (K 0 t)) (G' := fun t => N.inFrame (K 1 t)) (fun _ => rfl)
    (fun _ => rfl) (hP₀K 0) (hP₀K 1) (h3 0) (h3 1) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hK 0).isCompact₀.isClosed (hO 0) (hBO 0) (hK 1).isCompact₀.isClosed (hO 1) (hBO 1) (hϕ 0)
    (hϕ 1) (h4 0) (h4 1) (hM₀.trans (le_max_left M₀ |Z.M / Z.r|))
  rw [hP₀] at hI hI'
  have h5 (i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : Y} (hy : y ∈ O i) (k : Fin 3) :
      (P₀ i).frame t k y = (P₀ i).frame 0 k y := by
    have h6 := (hK i).eventually_eq.self_of_nhdsSet y
      (interior_subset (hOB i (subset_closure hy))) t ht
    rw [hP₀K, hP₀K]
    exact congrArg (-·) (h6.1 k)
  obtain ⟨C₀, D₀, hC₀, hD₀, h₀⟩ := (hK 0).exists_isCarriedCoupling hm1 hH hN hη hk (hl 0) (hP₀ 0)
    (hP₀f 0) (hP₀K 0) (hO 0) (hOB 0) (hϕ 0) (τ := -1) (by norm_num) (fun t _ => hI t)
    (fun t ht y hy => hIO t 0 y (h5 0 ht hy)) (C := C 0) (hc 0)
  obtain ⟨C₁, D₁, hC₁, hD₁, h₁⟩ := (hK 1).exists_isCarriedCoupling hm1 hH hN hη hk (hl 1) (hP₀ 1)
    (hP₀f 1) (hP₀K 1) (hO 1) (hOB 1) (hϕ 1) (τ := 1) (by norm_num) (fun t _ => hI' t)
    (fun t ht y hy => hIO' t 0 y (h5 1 ht hy)) (C := C 1) (hc 1)
  refine hg ?_
  filter_upwards [hb, h₀, h₁, eventually_div_sqrt_le (C₀ + C₁) (D₀ + D₁) hκ] with r hb h₀ h₁ hr
  intro w n hw hw0 V _ _ Q S γ ψ v₀ hQ hQf hγ hψ hψI hψ0 hQK t t' u u' J J' f hs hex z U x x' hz hx
    hx' hU hzn a₀ a₀' ha₀ ha₀'
  refine by_contradiction fun hg => ?_
  -- the couplings along both legs
  have hwc (i) : Continuous (w i) := (hw i).contMDiff_unit.continuous.comp (.prodMk_right 0)
  have hnc (i) : Continuous (n i) := (hw i).isUniformlyOnto.continuous_plane.comp (.prodMk_right 0)
  obtain ⟨T₀, T₁, S₀, T, b, ξ, hT, hT₀, hξ⟩ := h₀ (hwc 0) (hnc 0) (hw0 0) (hQ 0) (hQf 0) hγ hψ hψI
    hψ0 (hQK 0) hs.isSymmetric (hz 0) hx (hU 0) (hzn 0) ha₀
  obtain ⟨T₀', T₁', S₀', T', b', ξ', hT', hT₀', hξ'⟩ := h₁ (hwc 1) (hnc 1) (hw0 1) (hQ 1) (hQf 1) hγ
    hψ hψI hψ0 (hQK 1) hs.isSymmetric' (hz 1) hx' (hU 1) (hzn 1) ha₀'
  have h6 (v : unitInterval) : N.IsExchange s Z (N.inFrame (K 0 (ψ v))) (N.inFrame (K 1 (ψ v))) M
      (t (γ v)).term (t' (γ v)).term (J (γ v)) (J' (γ v)) := by
    obtain ⟨G, G', hG, hG', hGf, hGf', h⟩ := hex (γ v)
    have h7 {i : Fin 2} {G : ExactField (-o)} (hG : G.form = N.form)
        (hGf : (Q i).frame (γ v) = fun k y => -G.frame k y) : G = N.inFrame (K i (ψ v)) :=
      ExactField.eq_of_form_eq (funext₂ fun k y => neg_injective
        (congrFun₂ (hGf.symm.trans (hQK i v)) k y)) hG
    rwa [← h7 hG hGf, ← h7 hG' hGf']
  have h7 (i) : (Q i).comp hγ = (P₀ i).comp hψ :=
    DataPath.eq_of_frame_eq (funext fun v => (hQK i v).trans (hP₀K i (ψ v)).symm)
      ((hQ i).trans (hP₀ i).symm) (funext fun v => (hQf i _).trans (hP₀f i _).symm)
  have h8 (i) {q : V} {β : ((Q i).datum q).ZeroTerm} {y a} (ha : (l i).IsPath (Q i) q Z r β y a) :
      a.β₁ = (l i).term Z ∧ (greenOperator Z.green (.const ℝ a.β₁)).IsInvertible := by
    have h9 : a.β₁ = (l i).term Z := (ha.2.isStaticEnd.stripTerm_eq 0).symm
    exact ⟨h9, h9 ▸ StripLabel.term_eq (hK i).turns_eq ▸ hS i⟩
  have h9 (i) {ξ : MonopoleFloer.Field Y} (h : ∃ V₀, IsNearbyOver (l i).1.1.1.isFrame
      (fun y => (l i).1.1.1.vector (m y) y) (w i) (n i) (1 / 64) √r ((Λ i).start.A √r 0)
        ((Λ i).start.φ √r 0) univ V₀ ξ) :
      IsNearStart (l i).1.1.1.isFrame (fun y => (l i).1.1.1.vector (m y) y) √r
        ((Λ i).start.A √r 0) ((Λ i).start.φ √r 0) ξ :=
    h.elim fun V₀ h => ⟨_, _, _, _, _, V₀, hτ₀ i, hw i, h⟩
  -- the ends stay partners
  refine hg ⟨T₀, T₁, T₀', T₁', T, T', hT, hT', ?_⟩
  refine (congrArg₂ (fun β β' => DataPath.AreCarriedEnds (Q := Q 0) (Q' := Q 1) Z.green t t' J J'
    (fun v => γ v) β β' x x' _ _) (h8 0 ha₀).1 (h8 1 ha₀').1).mp ?_
  refine hX ((C₀ + C₁) / √r) (D₀ + D₁) (by positivity) (by positivity) hr.1 hr.2 hγ hψ (h7 0) (h7 1)
    (fun v => hψI v) hs.isMovingLimit hs.isMovingLimit' h6
    (hT₀.mono (by gcongr; linarith) (by linarith)) (hT₀'.mono (by gcongr; linarith) (by linarith))
    (h8 0 ha₀).2 (h8 1 ha₀').2 (le_max_right _ _) fun v => ?_
  have h10 := (hξ v).2
  have h11 := (hξ' v).2
  rw [(hl 0).form_eq] at h10
  rw [(hl 1).form_eq] at h11
  exact AreBoundedEnds.mono (hb (G := N.inFrame (K 0 (ψ v₀))) (G' := N.inFrame (K 1 (ψ v₀)))
    (h9 0 (hξ v).1) (h9 1 (hξ' v).1) (hQ 0) (hQ 1) (hs.isSymmetric _) (hs.isSymmetric' _)
    (t (γ v₀)).isInvertible_line (t' (γ v₀)).isInvertible_line ha₀ ha₀' h10 h11 rfl rfl (hQK 0 v₀)
    (hQK 1 v₀) (h6 v₀)) (le_max_left _ _)

end SeibergWitten.HeegaardPlug
