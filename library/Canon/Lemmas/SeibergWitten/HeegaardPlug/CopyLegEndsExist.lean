/-
Ends of both copies of a Heegaard plug exist along two legs of a way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AgreeingEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LegStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# Ends of both copies exist along two legs

Static ends of two copies of a Heegaard plug are compared along ways of fields. On the leg `2` of
such a way the fields rest near the ends, and on the leg `3` they are copies of one field. In fine
plugs both legs carry the ends from one stop to the next.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasCopyLegEnds`: **both copies have ends along the legs
  `2` and `3`** of two turns.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Data

variable {M : Type} {S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}

/-- Data along a leg of a turn, without one-forms. -/
private theorem AlignedField.IsTurnWay.exists_dataPath (hK : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
    {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (u : ℝ) : ∃ Q : DataPath M ℝ, Q.direction = m ∧ ∀ t, Q.form t = 0 ∧
      Q.frame t = fun k y => -(K (u + t, 0)).frame k y := by
  obtain ⟨X, h1, h2, h3⟩ := hK.isVariantFamily.exists_dataPath hm
    (fun y h => by simpa [h] using hm1 y) 0
  have hp : ContDiff ℝ ∞ fun t : ℝ => (u + t, (0 : ℝ)) := by fun_prop
  exact ⟨X.comp hp, h2, fun t => ⟨(h3 _).trans (zero_smul ..), h1 _⟩⟩

private theorem isLeft_eq_of_swapMatrix_ne_zero {j h k l : Fin g ⊕ Fin g}
    (hj : j.isLeft = h.isLeft) (hkl : swapMatrix j h k l ≠ 0) : k.isLeft = l.isLeft := by
  obtain ⟨B, -, -, hB, h1⟩ := exists_continuous_swapMatrix j h
  obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (h1 1).2 k l (hB.symm ▸ hkl)
  exacts [rfl, hj, hj.symm]

end Data

section Core

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The numbers of fine fields. -/
private theorem holdsWithScale_numbers (hw : 0 < w) : HoldsWithScale F w A P ν ε δ
    fun {_ d H μ B} s _ N => 156 ≤ s.room ∧ 2 < d ∧ 0 < μ ∧ 1 / 10 < B ∧
      (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) ∧
        N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  refine .of_forall fun n => .of_forall fun K => .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_gt_atTop (1 / 10 : ℝ),
    eventually_gt_atTop (H'.radius d + w * 1 / (Real.pi * H'.core ^ 2))] with B h1 h2
  refine .of_forall fun η => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N hN
  exact ⟨hl, by linarith, hμ, h1, fun p hp hp' => (H'.norm_neckPoint_le hw.le hp' hp).trans_lt h2,
    hN⟩

set_option maxHeartbeats 1000000 in -- the types of both copies are compared
/-- **The ends of both copies on the legs `2` and `3`** of two turns. The leg `2` rests, and it
begins at the static ends `l`. On the leg `3` the fields are copies, and it ends at `e`. -/
theorem holdsWithScale_hasCopyLegEnds (hD : IsPlugDiagram E.upper E.lower c T) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) (Ω : StripSigns E or P ν δ₀)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {y₀ : E.Generator} {x₀ : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy : ∀ j, P j (x₀ j) ∈ points y₀.1)
    {j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
    (hj : (j 0).isLeft = (j 1).isLeft) (n₀ : ℕ) (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ)
    (hk : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
      -- the turns
      ∀ {y : Fin 2 → SymmetricProductSpace E.Surface (E.genus + 1 - 1)}
        {x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {ζ : ℝ}
        {G₀ : ExactField (-o)} {Z₀ Z₁ : Fin 2 → ExactField (-o)}
        {Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
        {K K' : Fin 2 → ℝ × ℝ → ExactField (-o)},
        (∀ i, N.HasBentNecks (Z₁ i) ∧
          N.IsTurnWay (y i) (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i)) →
      -- the static ends `l` at the stop `2`, and `e` at the stop `4`
      ∀ {l e : Fin 2 → N.StripLabel Ω s n₀ m},
        (∀ i, N.IsEndCurve Ω s (k n s) m (l i).1.1 (l i).curve ∧
        N.IsEndCurve Ω s (k n s) m (e i).1.1 (e i).curve ∧ (e i).1.1.2 = (l i).1.1.2 ∧
        (l i).1.1.2.1.1 = y i ∧ (l i).1.2 = 0 ∧ (e i).1.2 = 0 ∧ (l i).1.1.1 = K i (2, 0) ∧
        (e i).1.1.1 = K i (4, 0)) →
      -- the leg `2` rests
      ∀ {ε₁ : ℝ}, (F n).IsFine ε₁ → ∀ {B₀ B : Fin 2 → Set Y},
        (∀ i, (l i).IsRestingLeg ε₁ (fun t => K i (2 + t, 0)) (B₀ i) (B i)) →
      -- the monopoles of the leg `3` keep their label
      (∀ᶠ r in atTop, ∀ (i : Fin 2) {ψ : ℝ → ℝ}, ContinuousOn ψ (Icc 0 1) →
        MapsTo ψ (Icc 0 1) (Icc 0 1) → ψ 0 = 0 → ∀ {W : DataPath Y} {I : ℝ → PairIso Y Y}
          {z : ℝ → MonopoleFloer.Field Y}, W.direction = m →
        (∀ t ∈ Icc (0 : ℝ) 1, W.frame t = (fun q y => -(K i (3 + ψ t, 0)).frame q y) ∧
          W.form t = r • (K i (3 + ψ t, 0)).field) →
        (∀ t, (I t).CarriesGradient (W.isLocalFrameOn 0) (W.datum 0).field (W.datum 0).perturbation
          (W.isLocalFrameOn t) (W.datum t).field (W.datum t).perturbation) →
        IsSmoothFamily z → (∀ t, z t = (I t).pair (z 0)) →
        z 0 ∈ (F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 →
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : DataPath Y V} {τ : ℝ → V},
          X.direction = m →
        (∀ t ∈ Icc (0 : ℝ) 1, X.frame (τ t) = (fun q y => -(K i (3 + ψ t, 0)).frame q y) ∧
          X.form (τ t) = r • (K i (3 + ψ t, 0)).field) →
        IsStationary (X.isLocalFrameOn (τ 0)) (X.datum (τ 0)).field (X.datum (τ 0)).perturbation
          (z 0) → X.IsMonopolePath τ ((F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) z) →
      ∀ᶠ r in atTop,
      -- the data of the turns, and the labels of the monopoles
      ∀ X : Fin 2 → DataPath Y (ℝ × ℝ), (∀ i, IsFieldFamily m r (K i) (X i)) →
      ∀ {Λ : Type} {act : Λ → ℝ} (lab : GradedLabel act → Set (MonopoleFloer.Field Y))
        (g : Fin 2 → Λ),
        (∀ i, (F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2 = ⋃ d, lab ⟨g i, d⟩) →
      -- both parts in the disc
      ∀ Q p, N.IsLegDisc m j K Q p → ∀ Z, N.IsStripSize s Z →
      ∀ {ψ : Fin 2 → ℝ → ℝ} {γ : Fin 2 → ℝ → ℂ} (hγ : ∀ k v, γ k v ∈ closedBall (0 : ℂ) 1),
        (∀ k, ContDiff ℝ ∞ (ψ k) ∧ (∀ t, ψ k t ∈ Icc 0 1) ∧ ψ k 0 = 0 ∧ ψ k 1 = 1 ∧
          ContDiff ℝ ∞ (γ k) ∧ ∀ i t, (Q i).frame (γ k t) =
            fun q y => -(K i ((![2, 3] k : ℝ) + ψ k t, 0)).frame q y) → γ 0 1 = γ 1 0 →
      ∀ {t t' u u' J C f}, (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u u' J C f →
        (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
          ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
            N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z)) →
        N.HasCopyLegEnds Ω n₀ s m r Z lab g X (fun t => (2 + ψ 0 t, 0)) (fun t => (3 + ψ 1 t, 0))
          (Q 0) (Q 1) (fun v => ⟨γ 0 v, hγ 0 v⟩) (fun v => ⟨γ 1 v, hγ 1 v⟩) t t' J C f
            (fun i => (l i).1.1) fun i => (e i).1.1 := by
  refine ((hA.holdsWithScale_exists_arrivedCopies hF hD hwind hw Ω hy hm hm1 n₀ k).and
    ((holdsWithScale_numbers hw).and ((hA.holdsWithScale_isRaised hF hwind).and
      ((hA.holds_exists_partnerStrip hw k hk).and
        (holdsWithScale_exists_areStripSigns hA Ω n₀))))).mono ?_
  intro n d H μ B s η N h1
  obtain ⟨hcurves, ⟨hs, hd, hμ, hB, hHB, hflat⟩, ⟨hsH, hH, hε, hμ1, hdis⟩,
    ⟨Z, hZ, hN, hkZ, hP, hP', hη⟩, hsig⟩ := h1
  intro hmN y x ζ G₀ Z₀ Z₁ Θ K K' hK l e hle ε₁ hε₁ B₀ B' hleg hM
  have hε' : ε n < 1 / 2 := hε.2.trans_lt (by norm_num)
  -- the lines
  have h1 (i) : ∃ Λ : N.PlugLine s Z vortexProfile (l i).1.1.1.isFrame
      fun y => (l i).1.1.1.vector (m y) y, (l i).IsLine Λ := by
    obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := (hle i).1.exists_line hZ hkZ
    exact ⟨Λ, h1, h2, h3, h4, h5⟩
  choose Λ hΛ using h1
  obtain ⟨σ, hσ⟩ := hsig (m := m) hZ
  have hinv (i) :
      (greenOperator Z.green (.const ℝ ((l i).curve.curve.stripTerm Z 0))).IsInvertible := by
    have h2 := hσ.isGreenLine.isInvertible (l i)
    have h3 : N.wholeTurn (l i).1.2 = 1 := by
      rw [(hleg i).turns_eq]
      exact funext fun t => congrFun Orientation.middleTurn_zero _
    rwa [AlignedField.StripLabel.term, h3, WideCurve.turned_one] at h2
  -- the data of the leg `2` without one-forms
  have h2 (i) := (hK i).2.exists_dataPath hm hm1 2
  choose P₀ hP₀ hP₀K using h2
  have h2 (i) := (P₀ i).exists_norm_sliceChange_le
  choose C₁ hC₁ using h2
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, ∀ i, C₁ i ≤ C₀ :=
    ⟨max (C₁ 0) (C₁ 1), Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩⟩
  obtain ⟨D, τ₀, hτ₀, hT⟩ := AlignedField.StripLabel.exists_areCarriedEnds hm1 hmN hB hH hε hμ1.2
    hsH hdis hZ hN hkZ hη hP' (fun _ _ => isLeft_eq_of_swapMatrix_ne_zero hj) (fun i => (hle i).1)
    hΛ hinv hε₁ hleg hP₀ (fun i t => (hP₀K i t).1) fun i t => (hP₀K i t).2
  obtain ⟨R, hR, hR'⟩ := N.exists_areAgreeingEnds hs hw hd hε' hμ
    (hA.barrierPlace_spec N s hs hw hd hε' hμ) hsH hHB hH hflat (hF.form_eq n).symm hm hm1 hmN hj
    (fun i => (hK i).2) (fun i => (hK i).1) fun i => (hK i).1.frame_eq
  obtain ⟨X₁, X₂, C, C', δ₁, hterm, hC⟩ := hcurves hmN hN hkZ hP hP' hη hK hle hleg hΛ hR C₀
  filter_upwards [hT, hC, hM, eventually_gt_atTop 0,
    eventually_all.2 fun i => (hle i).2.1.isStationary,
    eventually_all.2 fun i => (hle i).2.1.eventually_mem_labelSet hε₁] with r hT hC hM hr hst hlab
  intro X hX Λ' act lab g hg Q p hQ Z' hZ' ψ γ hγ hψ hγ1 t t' u u' J C₂ f hf hex
  obtain ⟨b, rfl⟩ := hZ.exists_eq hZ'
  obtain ⟨w₁, n₁, -, hT⟩ := hT
  obtain ⟨h0, h3, hE⟩ := hC
  have hM' (i : Fin 2) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ01 : ∀ v, ψ v ∈ Icc (0 : ℝ) 1)
      (hψ0 : ψ 0 = 0) {Q : DataPath Y ℂ} {γ : unitInterval → ℂ}
      {β : ∀ v, (Q.datum (γ v)).ZeroTerm} {z : ℝ → MonopoleFloer.Field Y}
      {x : ∀ v, (Q.datum (γ v)).Limit}
      {a₀ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
      {a₁ : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum (γ 1)).pairs))}
      (h : N.IsCarriedEnd m r (R i) (fun v => K i (3 + ψ v, 0)) β z x a₀ a₁)
      (hz : z 0 ∈ (F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2)
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath Y V) (τ : ℝ → V)
      (hX : X.direction = m) (_ : ContDiff ℝ ∞ τ)
      (hXf : ∀ t, X.frame (τ t) = fun k y => -(K i (3 + t, 0)).frame k y)
      (hXr : ∀ t ∈ Icc (0 : ℝ) 1, X.form (τ t) = r • (K i (3 + t, 0)).field)
      (hst : IsStationary (X.isLocalFrameOn (τ 0)) (X.datum (τ 0)).field
        (X.datum (τ 0)).perturbation (z 0)) :
      X.IsMonopolePath (fun v => τ (ψ v))
        ((F n).labelSet m ε₁ r (l i).1.1.2.1.1 (l i).1.1.2.2) z := by
    obtain ⟨W, Φ, I, h1, h2, -, h3, h4, h5⟩ := h.exists_isCopied
    refine hM i hψ.continuous.continuousOn (fun v _ => hψ01 v) hψ0 h1 h2 h3 h4 h5 hz hX
      (fun t ht => ⟨hXf _, hXr _ (hψ01 t)⟩) ?_
    rw [hψ0]
    exact hst
  exact AlignedField.hasCopyLegEnds (Λ := Λ) (R := R) (X₁ := X₁) (X₂ := X₂) (B' := B') (w₁ := w₁)
    (n₁ := n₁) (ε₁ := ε₁) (C₀ := C₀) (C := C) (C' := C') (δ₁ := δ₁)
    (γ := fun k v => ⟨γ k v, hγ k v⟩) hj (fun i => (hle i).2.2.2.2.1)
    (fun i => ⟨(hle i).2.2.2.2.2.1, (hle i).2.2.1, hterm i,
      congrArg ExactField.frame (hle i).2.2.2.2.2.2.2,
      congrArg ExactField.field (hle i).2.2.2.2.2.2.2⟩) hT
    (fun i Q γ ψ hγ hψ hf hd h0 v v' h h' => (hC₁ i Q hγ hψ
      (fun v => (hf v).trans (hP₀K i _).2.symm) (hd.trans (hP₀ i).symm)
        (fun v => (h0 _).trans (hP₀K i _).1.symm) h h').trans (hC₀ i))
    (h0 w₁ n₁) (hR' hZ hr) hM' h3 (fun i => ⟨hst i, (hle i).2.2.1 ▸ hlab i⟩) hE hg
    (fun i => (hX i).direction_eq) (by fun_prop) (by fun_prop)
    (fun i t => ⟨((hX i).eq _).1, ((hX i).eq _).1⟩)
    (fun i t _ => ⟨((hX i).eq _).2, ((hX i).eq _).2⟩)
    hQ hψ (Subtype.ext hγ1) hf fun z => by
      obtain ⟨G, G', h1, h2, h3, h4, h5⟩ := hex z
      exact ⟨G, G', h1, h2, h3, h4, h5.of_bounds⟩

end Core

end SeibergWitten.HeegaardPlug
