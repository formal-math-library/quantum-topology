/-
Signs of generators near a monopole, by operators near a given one.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearGenerators
import Canon.Lemmas.MonopoleFloer.Lines.NearSigns
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorOperators
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds

/-!
# Signs of generators near a monopole

Let a monopole for a one-form be nondegenerate, and alone with its label.  For late data near the
one-form one generator has this label, and it has a sign, seen from the monopole.  Let an invertible
operator on paths lead from a complex linear limit to the monopole.  Then an operator near it leads
to the generator, and its official sign is the product of both signs.  For a family of data this
gives the signs of generators near the monopoles at near times.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_forall_eventually_line`:
  operators which lead to late generators.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasNearSigns`: **the signs of late generators.**
-/

open Filter MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {κ : D.LimitPath → ℤ}

/-- The limits of late data near a monopole are near its limit. -/
private theorem IsLimitAt.eventually_norm_term_sub_le {w : D.Slice → Fin 3 → ℝ}
    {x : MonopoleFloer.Field D.Slice} {s : D.Limit} (hs : D.IsLimitAt w x s)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q w)
    {y : ℕ → MonopoleFloer.Field D.Slice} (hy : ∀ n, IsSmoothField (y n))
    (hyx : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ {β : D.ZeroTerm}, D.IsPairTerm (q n) (y n) β → ‖β - s.term‖ ≤ r := by
  obtain ⟨F, _, _, _, Q, ε, hε, hqQ⟩ := hq
  obtain rfl : q = fun i => (fun _ => (w, 0)) + Q.map (ε i) := funext₂ hqQ
  obtain ⟨hv, hx', T, hT, rfl⟩ := hs
  choose β hβ using fun n => exists_isPairTerm (D := D)
    ((D.perturb hv).change Q (ε n)).isTame (hy n)
  have h1 := tendsto_of_isPairTerm Q hε hv (hyx 2) hβ (isPairTerm_limitTerm (D := D.perturb hv) hx')
  rw [← show T.1.2 = (D.perturb hv).limitTerm hx' from congrArg Prod.snd hT] at h1
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually_le_const hr] with n h2 β' h3
  rwa [h3.eq (hβ n) fun _ _ => rfl]

/-- The sign of a generator is seen from any monopole with its label. -/
private theorem LabelledDatum.HasSign.exists_hasEndSign {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X : D.LabelledDatum lab a}
    {r : ℝ} {w : D.Slice → Fin 3 → ℝ} {g : X.toChange.datum.CriticalClass} {μ : ℤ}
    (h : X.HasSign ρ κ r w g μ) (hκ : IsPathSign ρ κ) {x : MonopoleFloer.Field D.Slice}
    (hu : ∀ {y l}, IsStationary D.isLocalFrameOn D.field (fun _ => (w, 0)) y → y ∈ lab l →
      l.label = X.label g → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x)
    {s : D.Limit} (hs : D.IsLimitAt w x s) :
    ∃ e, X.toChange.IsLimitSign X.isRegular.hasRegularLines ρ X.counted.normalSigns.line e ∧
      X.toChange.HasEndSign X.isRegular.hasRegularLines κ e r s g μ := by
  obtain ⟨x', s', e, ⟨d, h1⟩, h2, h3, h4, h5⟩ := h
  obtain ⟨G, hG, rfl⟩ := hu h2 h1 rfl
  obtain ⟨G, rfl⟩ : ∃ G' : D.turns, (fun p => (G'.1 p : ℂ)) = G :=
    ⟨⟨fun p => ⟨G p, mem_sphere_zero_iff_norm.2 (hG.2 p)⟩, hG.1⟩, rfl⟩
  exact ⟨e, h4, (h3.smul G).eq hs ▸ h5.smul hκ h4.smul G⟩

/-- **Operators which lead to late generators** near a monopole that is alone with its label. -/
theorem IsClusterLabelling.exists_forall_eventually_line {Λ : Type*} {A : Λ → ℝ}
    {w : ℝ → D.Slice → Fin 3 → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {c a η E t : ℝ} {β : ℝ → ℝ} (h : D.IsClusterLabelling lab w c β a η E) (ht : t ∈ Icc 0 1)
    {x : MonopoleFloer.Field D.Slice} (hx : (D.perturb (h.isTame t)).IsNondegenerate x)
    {m : GradedLabel A} (hm : x ∈ lab m) (hma : A m.label ≤ a)
    (hu : ∀ {y l}, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x)
    {s : D.Limit} (hs : D.IsLimitAt (w t) x s) (hρ : D.IsLimitLine ρ) (hκ : IsPathSign ρ κ)
    {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))}
    (hτ : IsPathLine s.term ρ τ) {b : D.ComplexTerm} {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) (D.green s.term) (b.1 - s.term) 0) (iS : S.IsInvertible)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ {q' : ℕ → MonopoleFloer.Field D.Slice →
      MonopoleFloer.Field D.Slice}, D.TendsToForm q' (w t) → ∃ y : ℕ → MonopoleFloer.Field D.Slice,
      (∀ n, IsSmoothField (y n)) ∧
      (∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q' n → ∀ {g μ},
        X.label g = m.label → X.HasSign ρ κ r (w t) g μ →
        ∃ A : X.toChange.datum.Monopole, A.1 = y n ∧ A.toClass = g ∧ ∃ T₁ : D.PlacedTerm,
          X.toChange.toLimit X.isRegular.hasRegularLines (.inl A) = .inl T₁ ∧
          ∃ T : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
              Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ),
            corner T ∈ D.lines (-1) (by norm_num) b.1 T₁.1.2 ∧ T.IsInvertible ∧
            ‖carried (jetPaths T₁.2.2) D.valuePaths T - S‖ ≤ ε ∧
            X.counted.normalSigns.line (.inr b) (.inl A) T =
              μ * (κ (.const s) * τ (.inr b) s S) := by
  have h1 := hs.exists_line_of_hasEndSign hρ hκ hτ hS iS hε
  obtain ⟨r, hr, h1⟩ := h1
  refine ⟨r, hr, fun {q'} hq => ?_⟩
  have h2 := h.exists_tendsto_isRepresentedBy ht hq hx hm hma hu
  obtain ⟨y, hy, hyx, h2⟩ := h2
  refine ⟨y, hy, hyx, ?_⟩
  filter_upwards [h2, hs.eventually_norm_term_sub_le hq hy hyx hr] with n h4 h5 X hX g μ hg hμ
  have h6 := h4 X hX
  obtain ⟨σ, h6, h7⟩ := h6
  have h8 := (h6 g).1 hg
  have h9 := hμ.exists_hasEndSign hκ (fun h1 h2 h3 => hu h1 h2 (h3.trans hg)) hs
  obtain ⟨e, h9, h10⟩ := h9
  let A : X.toChange.datum.Monopole := ⟨y n, h7.isGenerator⟩
  have hA : A.toClass = g := (A.isRepresentedBy.eq h7).trans h8.symm
  have h14 : D.IsPairTerm (q' n) (y n) (X.toChange.datum.limitTerm A.2.smooth) :=
    hX ▸ isPairTerm_limitTerm (D := X.toChange.datum) A.2.smooth
  have h11 := h1 h9 (hA.symm ▸ h10) rfl (h5 h14)
  exact ⟨A, rfl, hA, _, rfl, h11⟩

end SliceDatum

/-- The sign of a monopole by an operator over the cylinder. -/
private theorem exists_of_toLimit {D : SliceDatum} {c : D.Change} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {y : H →L[ℝ] H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)} {δ : ℝ}
    (C : Completion (SmoothSection D.pairs) ≃L[ℝ] H) {hr : c.datum.IsRegular}
    {d : c.datum.OrientationData} {A : c.datum.Monopole} {e : ℤ} {b : D.ComplexTerm}
    {T₁ : D.PlacedTerm} (h1 : c.toLimit hr.hasRegularLines (.inl A) = .inl T₁)
    {T : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hb : ‖C.arrowCongr C b.1 - y‖ ≤ δ) (hT : corner T ∈ D.lines (-1) (by norm_num) b.1 T₁.1.2)
    (iT : T.IsInvertible) (hS : ‖carried (pathEquiv C) (pathEquiv C)
      (carried (SliceDatum.jetPaths T₁.2.2) D.valuePaths T) - S‖ ≤ δ)
    (he : (hr.counted d).normalSigns.line (.inr b) (.inl A) T = e) :
    let C : Completion (SmoothSection c.datum.pairs) ≃L[ℝ] H := C
    ∃ (b : c.datum.ComplexTerm)
      (h : (c.datum.line (.const ℝ (c.datum.limitTerm A.2.smooth))).IsInvertible)
      (T : c.datum.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
        Lp PairSpace 2 c.datum.metric.cylinder.volume × (Fin q → ℝ)),
      ‖C.arrowCongr C b.1 - y‖ ≤ δ ∧
      corner T ∈ c.datum.lines (-1) (by norm_num) b.1 (c.datum.limitTerm A.2.smooth) ∧
      T.IsInvertible ∧ ‖carried ((SliceDatum.jetPaths h).trans (pathEquiv C))
        (c.datum.valuePaths.trans (pathEquiv C)) T - S‖ ≤ δ ∧
      (hr.counted d).normalSigns.line (.inr b) (.inl A) T = e := by
  have h2 := Sum.inl_injective h1
  subst h2
  exact ⟨b, SliceDatum.isInvertible_line hr.hasRegularLines (.inl A), T, hb, hT, iT, hS, he⟩

namespace DataPath

/-- Carried operators depend continuously on the operators. -/
private theorem exists_norm_carried_sub_le {E F E' F' U W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (S' : E × U →L[ℝ] F × W) {S₀ : E' × U →L[ℝ] F' × W} {δ : ℝ} (h : ‖carried a b S' - S₀‖ < δ) :
    ∃ ε > 0, ∀ S, ‖S - S'‖ ≤ ε → ‖carried a b S - S₀‖ ≤ δ := by
  have h1 : Continuous fun S : E × U →L[ℝ] F × W => carried a b S :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((h1.sub continuous_const).norm.continuousAt.eventually_lt_const h)
  exact ⟨ε, hε, fun S hS => (h2 (mem_closedBall_iff_norm.2 hS)).le⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- Signs of monopoles by operators over the cylinder of a datum. -/
private theorem hasNearSign_of_toLimit {t s : ℝ} {y : (P.datum t).ZeroTerm} {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)} {δ : ℝ}
    {c : (P.datum s).Change} {hr : c.datum.IsRegular} {d : c.datum.OrientationData}
    {A : c.datum.Monopole} {e : ℤ} {b : (P.datum s).ComplexTerm} {T₁ : (P.datum s).PlacedTerm}
    (h1 : c.toLimit hr.hasRegularLines (.inl A) = .inl T₁)
    {T : (P.datum s).spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 (P.datum s).metric.cylinder.volume × (Fin q → ℝ)}
    (hb : ‖(P.sliceChange s t).arrowCongr (P.sliceChange s t) b.1 - y‖ ≤ δ)
    (hT : corner T ∈ (P.datum s).lines (-1) (by norm_num) b.1 T₁.1.2) (iT : T.IsInvertible)
    (hS : ‖carried (pathEquiv (P.sliceChange s t)) (pathEquiv (P.sliceChange s t))
      (carried (SliceDatum.jetPaths T₁.2.2) (P.datum s).valuePaths T) - S‖ ≤ δ)
    (he : (hr.counted d).normalSigns.line (.inr b) (.inl A) T = e) :
    HasNearSign y S δ hr d A e :=
  exists_of_toLimit (P.sliceChange s t) h1 hb hT iT hS he

omit [ConnectedSpace Y] in
/-- Fields which tend to a field are near after a transfer. -/
private theorem eventually_fieldNorm_transfer_le [MeasurableSpace Y] [BorelSpace Y] {v t : ℝ}
    {y : ℕ → MonopoleFloer.Field Y} (hy : ∀ n, IsSmoothField (y n)) {x z : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hz : IsSmoothField z)
    (hyz : ∀ k, Tendsto (fun n => fieldNorm (P.frame v) k (y n - z)) atTop (𝓝 0)) {k : ℕ} {δ : ℝ}
    (h : fieldNorm (P.frame t) k (P.transfer v t z - x) < δ) :
    ∀ᶠ n in atTop, fieldNorm (P.frame t) k (P.transfer v t (y n) - x) ≤ δ := by
  have he := P.isLocalFrameOn t
  have h1 := P.tendsto_fieldNorm_transfer he (s := fun _ => v) (t := fun _ => t) tendsto_const_nhds
    tendsto_const_nhds hy hz (tendsto_fieldNorm_of_frame (P.isLocalFrameOn v) he hy hz hyz) k
  filter_upwards [h1.eventually_le_const (sub_pos.2 h)] with n h1
  have h2 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) : IsSmoothField (P.transfer v t y) :=
    isSmoothField_transfer hy
  have h3 := fieldNorm_add_le he k (isSmoothField_sub (h2 (hy n)) (h2 hz))
    (isSmoothField_sub (h2 hz) hx)
  rw [sub_add_sub_cancel] at h3
  linarith

/-- **The signs of late generators** near a monopole are the signs of operators near a given one. -/
theorem exists_hasNearSigns [MeasurableSpace Y] [BorelSpace Y] {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a κ' η E b' v t : ℝ} {l : Λ}
    (h : (P.datum v).IsClusterLabelling lab (fun _ => P.form v) κ' (fun _ => b') a η E)
    (hl : A l ≤ a) {z : MonopoleFloer.Field Y} (hz : (P.datum v).IsNondegenerate z)
    (hzl : ∃ m, z ∈ lab m ∧ m.label = l) (hu : ∀ y, IsStationary (P.isLocalFrameOn v)
      (P.datum v).field (P.datum v).perturbation y → ∀ m, y ∈ lab m → m.label = l →
        ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn v) (P.datum v).field g z = y)
    {x : (P.datum v).Limit} (hx : (P.datum v).IsLimitAt (P.form v) z x)
    {ρ : (P.datum v).Limit → (P.datum v).Limit → BorderFunction (P.datum v).spinc.pairs.jets
      (Lp PairSpace 2 (P.datum v).metric.cylinder.volume)} (hρ : (P.datum v).IsLimitLine ρ)
    {κ : (P.datum v).LimitPath → ℤ} (hκ : SliceDatum.IsPathSign ρ κ)
    {τ : (P.datum v).Limit → (P.datum v).Limit → BorderFunction
      (SquarePaths (Completion (SmoothSection (P.datum v).pairs)))
        (SquarePaths (Completion (SmoothSection (P.datum v).pairs)))}
    (hτ : SliceDatum.IsPathLine x.term ρ τ) {b : (P.datum v).ComplexTerm} {p q : ℕ}
    {S' : SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin q → ℝ)}
    (hS' : corner S' ∈ greenOperators (-1) ((P.datum v).green x.term) (b.1 - x.term) 0)
    (iS' : S'.IsInvertible) {x₀ : MonopoleFloer.Field Y} (hx₀ : IsSmoothField x₀)
    {y : (P.datum t).ZeroTerm}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)} {δ : ℝ} {k : ℕ}
    (h1 : fieldNorm (P.frame t) k (P.transfer v t z - x₀) < δ)
    (h2 : ‖(P.sliceChange v t).arrowCongr (P.sliceChange v t) b.1 - y‖ ≤ δ)
    (h3 : ‖carried (pathEquiv (P.sliceChange v t)) (pathEquiv (P.sliceChange v t)) S' - S‖ < δ) :
    ∃ r > 0, ∀ {w}, (P.datum v).TendsToForm w (P.form v) → ∀ᶠ n in atTop,
      ∀ (X : (P.datum v).LabelledDatum lab a) g μ, X.perturbation = w n → X.label g = l →
        X.HasSign ρ κ r (P.form v) g μ → ∃ B : X.toChange.datum.Monopole, B.toClass = g ∧
          fieldNorm (P.frame t) k (P.transfer v t B.1 - x₀) ≤ δ ∧
          HasNearSign y S δ X.isRegular X.orientation B
            (μ * (κ (.const x) * τ (.inr b) x S')) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨m, hm, rfl⟩ := hzl
  have h4 := exists_norm_carried_sub_le _ _ S' h3
  obtain ⟨ε, hε, h4⟩ := h4
  have h5 := h.exists_forall_eventually_line (t := 0) ⟨le_rfl, zero_le_one⟩ hz hm hl
    (fun hy hyl hlm => by
      obtain ⟨g, hg, rfl⟩ := hu _ hy _ hyl hlm
      exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (P.datum v).field_ne_zero hg _⟩)
    hx hρ hκ hτ hS' iS' hε
  obtain ⟨r, hr, h5⟩ := h5
  refine ⟨r, hr, fun {w} hw => ?_⟩
  have h6 := h5 hw
  obtain ⟨y', hy, hyz, h6⟩ := h6
  have h7 := eventually_fieldNorm_transfer_le hy hx₀ hz.1.smooth hyz h1
  refine (h6.and h7).mono fun n h6 X g μ hX hg hμ => ?_
  have h8 := h6.1 X hX hg hμ
  obtain ⟨B, hB, hBg, T₁, hT₁, T, hT, iT, hTS, h8⟩ := h8
  exact ⟨B, hBg, hB ▸ h6.2, hasNearSign_of_toLimit hT₁ h2 hT iT (h4 _ hTS) h8⟩

end DataPath

end FurtherProofs.MonopoleKnot
