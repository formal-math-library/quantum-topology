/-
Equations on the moving cylinder of a rigid solution that follows a curve.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.MonopoleFloer.Lines.LabelledExists
import Canon.Lemmas.MonopoleFloer.Lines.LowLines
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialEquations

/-!
# Equations for a rigid solution that follows a curve

The one-forms of a rigid solution move for a bounded time only. So they are the one-forms of a
moving cylinder. We choose data near the early one-form, for which one generator has the first
label, and regular equations on this cylinder from them to given data near the late one-form.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.labelledOnPath`: labelled data on a path of one-forms.
* `FurtherProofs.MonopoleKnot.DataPath.CurveEquations L X`: equations for the line `L` that end at
  the data `X n`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_nonempty_curveEquations`: they exist.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The range of a time is compact. -/
private theorem TimeLine.isCompact_range {s s' : ℝ} (L : TimeLine s s') :
    IsCompact (range L.toFun) := by
  have h : range L.toFun = L.toFun '' Icc (-(L.bound + 1)) (L.bound + 1) := by
    refine (image_subset_range _ _).antisymm' (range_subset_iff.2 fun τ => ?_)
    have h0 := L.one_le_bound
    rcases lt_or_ge τ (-L.bound) with h | h
    · exact ⟨-(L.bound + 1), ⟨le_rfl, by linarith⟩,
        (L.eq_left _ (by linarith)).trans (L.eq_left _ h).symm⟩
    · rcases lt_or_ge L.bound τ with h' | h'
      · exact ⟨L.bound + 1, ⟨by linarith, le_rfl⟩,
          (L.eq_right _ (by linarith)).trans (L.eq_right _ h').symm⟩
      · exact ⟨τ, ⟨by linarith, by linarith⟩, rfl⟩
  rw [h]
  exact isCompact_Icc.image L.contDiff.continuous

namespace SliceDatum

variable {D : SliceDatum} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : D.Slice → Fin 3 → ℝ} {k : κ} {q : Q}

/-- Subsequences tend to the same one-form. -/
theorem TendsToForm.comp {p : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {w : D.Slice → Fin 3 → ℝ} (h : D.TendsToForm p w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    D.TendsToForm (fun n => p (φ n)) w := by
  obtain ⟨E, _, _, _, Q, e, he, h⟩ := h
  exact ⟨E, _, _, inferInstance, Q, e ∘ φ, he.comp hφ, fun n => h (φ n)⟩

/-- Changes which allow low pairs do so for their own perturbation. -/
theorem eq_lowChange {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {hp : IsTame D.isLocalFrameOn D.field p} {c : D.Change} (h : c = D.lowChange hp α) :
    c = D.lowChange c.isTame α := by
  subst h
  rfl

/-- **One generator has the label** of a monopole that is alone with it. -/
theorem IsOnlyPair.eventually_exists {ξ : D.Slice → Fin 3 → ℝ}
    (h : D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ) {m : GradedLabel A} (hm : A m.label ≤ a)
    {y : MonopoleFloer.Field D.Slice} (hy : D.IsOnlyPair lab m ξ y)
    (hξ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ))
    (hn : (D.perturb hξ).IsNondegenerate y)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (exactForm D.isLocalFrameOn ξ)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      ∃ σ, X.label σ = m.label ∧ (∀ g, X.label g = m.label → g = σ) ∧
        (∀ k, (D.perturb hξ).HasDegree y k → X.degree σ = k - m.degree) ∧
        ∃ x', σ.IsRepresentedBy x' ∧ IsNearPair D.isLocalFrameOn D.field 0 r x' y := by
  obtain ⟨b, hb⟩ := h.exists_isClusterLabelling
  exact hb.eventually_exists_isRepresentedBy (t := 0) (by simp) hq hn hy.mem hm hy.exists_eq hr

/-- Whether a pair is nondegenerate depends on the one-form only. -/
private theorem isNondegenerate_of_eq {ξ ξ' : D.Slice → Fin 3 → ℝ} (hξ : ξ = ξ')
    {h : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ)}
    {h' : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ')}
    {x : MonopoleFloer.Field D.Slice} (hx : (D.perturb h).IsNondegenerate x) :
    (D.perturb h').IsNondegenerate x := by
  subst hξ
  exact hx

variable (L : D.CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)

/-- The early monopole of a line is nondegenerate. -/
theorem CurveLine.isNondegenerate_left (h : IsTame D.isLocalFrameOn D.field
      (exactPerturbation D.isLocalFrameOn (L.primitive (-L.time)))) :
    (D.perturb h).IsNondegenerate L.left :=
  isNondegenerate_of_eq (L.eq_left (by linarith)) L.isRigidLine.isNondegenerate_left

/-- The late monopole of a line is nondegenerate. -/
theorem CurveLine.isNondegenerate_right
    (h : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₁)) :
    (D.perturb h).IsNondegenerate L.right :=
  isNondegenerate_of_eq (L.eq_right (by linarith)) L.isRigidLine.isNondegenerate_right

/-- **Early data for a line.**  One generator has the first label. -/
private theorem CurveLine.exists_labelledDatum {u₀ : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = fun _ => (u₀, 0)) (hC : 0 < C) (hv : α < v') (ha : ∃ l, a < A l)
    (hla : A (l 0).label ≤ a) :
    let u τ := fieldNorm D.frame 0 (timeDeriv 1 (fun τ => (L.primitive τ, 0)) τ)
    ∃ α₀ δ : ℝ, 0 < δ ∧ α₀ + (∫ τ, u τ * (3 * u τ + fieldNorm D.frame 0
        (exactForm D.isLocalFrameOn (L.primitive τ), 0) + C)) + δ ≤ α ∧
      ∃ (X : ℕ → D.LabelledDatum lab a) (σ : ∀ n, (X n).toChange.datum.CriticalClass),
        D.TendsToForm (fun n => (X n).perturbation)
          (exactForm D.isLocalFrameOn (L.primitive (-L.time))) ∧
        (∀ n, (X n).toChange = D.lowChange (X n).isTame α₀) ∧
        (∀ n, (X n).label (σ n) = (l 0).label ∧ (∀ g, (X n).label g = (l 0).label → g = σ n) ∧
          ∀ k, D.HasDegree L.left k → (X n).degree (σ n) = k - (l 0).degree) ∧
        ∀ r > 0, ∀ᶠ n in atTop, ∃ x', (σ n).IsRepresentedBy x' ∧
          IsNearPair D.isLocalFrameOn D.field 0 r x' L.left := by
  intro u
  let I := ∫ τ, u τ * (3 * u τ + fieldNorm D.frame 0
    (exactForm D.isLocalFrameOn (L.primitive τ), 0) + C)
  have hI : 0 ≤ I := integral_nonneg fun τ => by
    have h1 : 0 ≤ u τ := Real.sqrt_nonneg _
    have h2 : 0 ≤ fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (L.primitive τ), 0) :=
      Real.sqrt_nonneg _
    positivity
  obtain ⟨b, hb⟩ := L.isCurveEnd.exists_isClusterLabelling
  have hξ := hb.isTame 0
  have hn := L.isNondegenerate_left hξ
  obtain ⟨α₀, δ, v₁, v₁', hδ, hα, hα₀, hT⟩ : ∃ α₀ δ v₁ v₁' : ℝ, 0 < δ ∧ α₀ + I + δ ≤ α ∧
      α₀ ∈ Ioo v₁ v₁' ∧ (HasFlatConnection D.isLocalFrameOn D.field → ∀ x,
        IsStationary D.isLocalFrameOn D.field
          (fun _ => (exactForm D.isLocalFrameOn (L.primitive (-L.time)), 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → (D.perturb hξ).value x 0 ≤ v₁) ∧
          (x.2 = 0 → v₁' ≤ (D.perturb hξ).value x 0)) := by
    by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
    · have h1 : v + I < α := L.add_integral_lt hf
      exact ⟨v + (α - v - I) / 2, (α - v - I) / 2, v, v', by linarith, by linarith,
        ⟨by linarith, by linarith⟩, fun _ x hx => L.isCurveEnd.value_mem hξ hf hx⟩
    · exact ⟨α - I - 1, 1, α - I - 2, α - I, one_pos, by linarith, ⟨by linarith, by linarith⟩,
        fun h => (hf h).elim⟩
  obtain ⟨l₀, hl₀⟩ := ha
  obtain ⟨q₀, hq₀, ha₀, hqw⟩ := exists_tendsToForm hξ
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hb.exists_labelledDatum_lowChange (t := 0) (by simp) hT hl₀
    hqw hq₀ ha₀ hα₀).and (L.isOnlyPair_left.eventually_exists L.isCurveEnd hla hξ hn hqw one_pos))
  choose X hX using fun n => (hN (n + N) (by lia)).1
  choose σ hσ using fun n => (hN (n + N) (by lia)).2 (X n) (congrArg Change.perturbation (hX n))
  refine ⟨α₀, δ, hδ, hα, X, σ, ?_, fun n => eq_lowChange (hX n), fun n => ⟨(hσ n).1, (hσ n).2.1,
    fun k hk => (hσ n).2.2.1 k ((hasDegree_iff_of_const hD hξ hn.1.smooth).2 hk)⟩, fun r hr => ?_⟩
  · have h1 (n : ℕ) : (X n).perturbation = q₀ (n + N) := congrArg Change.perturbation (hX n)
    simpa only [h1] using hqw.comp (tendsto_add_atTop_nat N)
  · filter_upwards [tendsto_add_atTop_nat N (L.isOnlyPair_left.eventually_exists L.isCurveEnd hla hξ
      hn hqw hr)] with n h
    obtain ⟨g, h1, -, -, h2⟩ := h (X n) (congrArg Change.perturbation (hX n))
    exact (hσ n).2.1 g h1 ▸ h2

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Labels

variable (P : DataPath Y) {s : ℝ} {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) (u : ℝ)
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- Labelled data at the time `s` are data on the path of exact one-forms. -/
def labelledOnPath (X : (P.datum s).LabelledDatum lab a) :
    ((P.exactPath s hl).datum u).LabelledDatum lab a where
  __ := P.onPath hl u X.toChange
  isAdmissible := X.isAdmissible
  isRegular := X.isRegular
  orientation := X.orientation
  point := X.point
  cut := X.cut
  label := X.label
  degree := X.degree
  hasClusters := X.hasClusters
  mem_allowed := X.mem_allowed

/-- Shifts of the labels are the same on the path of exact one-forms. -/
theorem hasShifts_exactPath (h : (P.datum s).HasShifts lab) :
    ((P.exactPath s hl).datum u).HasShifts lab := by
  have hd {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {k : ℤ} :
      ((P.exactPath s hl).datum u).HasDegree x k ↔ (P.datum s).HasDegree x k :=
    SliceDatum.hasDegree_iff_of_const (D := P.datum s) rfl ((P.exactPath s hl).isTame u) hx
  have hn := SeibergWitten.contMDiff_direction (P.datum s).isLocalFrameOn (P.datum s).field
    (P.datum s).contMDiff_field (P.datum s).field_ne_zero
  intro m m' y y' hm hm' hy hy' hmm
  obtain ⟨g, hg, h1⟩ := h hm hm' hy hy' hmm
  exact ⟨g, hg, fun x hx => ⟨(h1 x hx).1, fun k hk =>
    (hd (isSmoothField_gaugeField hn hg hx)).2 ((h1 x hx).2 k ((hd hx).1 hk))⟩⟩

end Labels

section Line

variable {P : DataPath Y} {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)

/-- The path of the one-forms of a line. -/
abbrev curvePath : DataPath Y := P.exactPath s L.isSmooth

/-- The time of a line. -/
abbrev curveTime : TimeLine (-(L.time + 1)) (L.time + 1) := TimeLine.stopped L.nonneg

/-- The primitives on the moving cylinder of a line are those of the line. -/
private theorem primitive_curveTime (t : ℝ) : L.primitive ((curveTime L).toFun t) = L.primitive t :=
  TimeLine.apply_stopped (f := L.primitive) L.nonneg (fun _ => L.eq_left)
    (fun _ ht => (L.eq_right ht).trans (L.eq_right le_rfl).symm) t

/-- The one-forms on the moving cylinder of a line are those of the line. -/
theorem form_curveTime : (fun t => (curvePath L).form ((curveTime L).toFun t)) =
    fun t => exactForm (P.datum s).isLocalFrameOn (L.primitive t) :=
  funext fun t => congrArg (exactForm (P.datum s).isLocalFrameOn) (primitive_curveTime L t)

/-- The perturbations of the data act before and after this time. -/
theorem bound_curveTime : (curveTime L).bound + 21 = L.time + 22 :=
  show L.time + 1 + 21 = _ by ring

/-- The moving cylinder of a line between labelled data. -/
abbrev curveEnds (X X' : (P.datum s).LabelledDatum lab a) :
    ((curvePath L).line (curveTime L)).Continuation
      (P.labelledOnPath L.isSmooth (-(L.time + 1)) X).counted
      (P.labelledOnPath L.isSmooth (L.time + 1) X').counted :=
  (((curvePath L).toLine (curveTime L)).change (P.onPath L.isSmooth _ X.toChange)
    (P.onPath L.isSmooth _ X'.toChange)).ends

/-- Regular equations on the moving cylinder of the line `L` from early data, for which one
generator has the first label, to the data `X n`.  They tend to those of the line. -/
structure CurveEquations (X : ℕ → (P.datum s).LabelledDatum lab a) where
  /-- The early data. -/
  early : ℕ → (P.datum s).LabelledDatum lab a
  tendsToForm : (P.datum s).TendsToForm (fun n => (early n).perturbation)
    (exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time)))
  /-- The early generator. -/
  generator (n : ℕ) : (early n).toChange.datum.CriticalClass
  label_generator (n : ℕ) : (early n).label (generator n) = (l 0).label
  eq_generator (n : ℕ) (g : (early n).toChange.datum.CriticalClass) :
    (early n).label g = (l 0).label → g = generator n
  degree_generator (n : ℕ) {k : ℤ} : (P.datum s).HasDegree L.left k →
    (early n).degree (generator n) = k - (l 0).degree
  eventually_isNearPair (r : ℝ) : 0 < r → ∀ᶠ n in atTop, ∃ x', (generator n).IsRepresentedBy x' ∧
    IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r x' L.left
  /-- The equations. -/
  family : ℕ → ((curvePath L).line (curveTime L)).Family Unit
  isRegularOver (n : ℕ) :
    (family n).IsRegularOver (curveEnds L (early n) (X n)) (fun _ _ => ()) univ 1
  hasRoom (n : ℕ) : (family n).HasRoom (curveEnds L (early n) (X n))
  exists_isSmallChange : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H)
    (_ : CompleteSpace H) (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H)
    (e : ℕ → H × H) (θ : ℕ → ℝ → Y → Fin 3 → ℝ), Tendsto e atTop (𝓝 0) ∧
    (∀ n (y : MonopoleFloer.Field (P.datum s).Slice), (early n).perturbation y =
        ((exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time)), 0) :
          MonopoleFloer.Field (P.datum s).Slice) + Q.map (e n).1 y ∧
      (X n).perturbation y = ((exactForm (P.datum s).isLocalFrameOn ξ₁, 0) :
          MonopoleFloer.Field (P.datum s).Slice) + Q.map (e n).2 y) ∧
    (∀ n, IsSmoothFunctionFamily (θ n) ∧ ∀ t, L.time + 22 ≤ |t| → θ n t = 0) ∧
    TendsToPath (P.datum s).frame univ (fun n t => (θ n t, 0)) 0 ∧
    ∀ n, IsSmallChange (curvePath L) (curveTime L) Q (e n) (θ n) (family n)

end Line

/-- **The equations exist** for late data that tend to the late one-form. -/
theorem exists_forall_nonempty_curveEquations (P : DataPath Y) (hP : ∀ t, P.frame t = P.frame 0) :
    ∃ C > 0, ∀ {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
      {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
      {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
      {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E v α v' : ℝ}
      {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
      (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q), α < v' →
      (∃ l, a < A l) → A (l 0).label ≤ a → ∀ {X : ℕ → (P.datum s).LabelledDatum lab a},
      (∀ n, (X n).toChange = (P.datum s).lowChange (X n).isTame α) →
      (P.datum s).TendsToForm (fun n => (X n).perturbation)
        (exactForm (P.datum s).isLocalFrameOn ξ₁) →
      ∃ N, Nonempty (CurveEquations L fun n => X (n + N)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC, hK⟩ := exists_forall_keepsAllowed P
  refine ⟨C, hC, ?_⟩
  intro s Λ κ Q A lab l ρ η x c V J r R E₀ h a ε E v α v' ξ₁ k q L hv ha hla X hX hXt
  obtain ⟨α₀, δ, hδ, hα, X₀, σ, h1, h2, h3, h4⟩ := L.exists_labelledDatum rfl hC hv ha hla
  have hl₀ : (curvePath L).form (-(L.time + 1)) =
      exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time)) :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (L.eq_left (by linarith))
  have hl₁ : (curvePath L).form (L.time + 1) = exactForm (P.datum s).isLocalFrameOn ξ₁ :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (L.eq_right (by linarith))
  have h5 := exists_isSmallChange_isRegularOver (P := curvePath L) (L := curveTime L) (fun _ => rfl)
    (c := fun n => P.onPath L.isSmooth _ (X₀ n).toChange)
    (c' := fun n => P.onPath L.isSmooth _ (X n).toChange) (hl₀ ▸ h1) (hl₁ ▸ hXt)
    (fun n => (X₀ n).isRegular) (fun n => (X n).isRegular) fun m => by
      obtain ⟨ρ, hρ, h6⟩ := hK (P' := curvePath L) (fun _ => hP s) rfl L.isSmooth (fun _ _ _ => rfl)
        (curveTime L).isCompact_range m hδ
      refine ⟨ρ, hρ, .of_forall fun n F hF hF' => ?_⟩
      have h7 := h6 (L := curveTime L) (mem_range_self) (X₀ n).isTame (X n).isTame (a := α₀)
        (a' := α) ?_ hF hF'
      · rw [h2 n, hX n]
        exact h7
      · have h8 (τ : ℝ) := congrFun (form_curveTime L) τ
        simp only [primitive_curveTime, h8, ← hP s]
        exact hα
  obtain ⟨H, _, _, _, Q, e, θ, h6, h7, h8, h9, h10⟩ := h5
  rw [hl₀, hl₁] at h7
  obtain ⟨N, hN⟩ := eventually_atTop.1 h10
  choose F hF hFr hFh using fun n => hN (n + N) (by lia)
  have hN' := tendsto_add_atTop_nat N
  exact ⟨N, ⟨{
    early := fun n => X₀ (n + N)
    tendsToForm := h1.comp hN'
    generator := fun n => σ (n + N)
    label_generator := fun n => (h3 _).1
    eq_generator := fun n => (h3 _).2.1
    degree_generator := fun n k => (h3 _).2.2 k
    eventually_isNearPair := fun r hr => hN'.eventually (h4 r hr)
    family := F
    isRegularOver := hFr
    hasRoom := hFh
    exists_isSmallChange := ⟨H, _, _, inferInstance, Q, fun n => e (n + N), fun n => θ (n + N),
      h6.comp hN', fun n => h7 (n + N), fun n => ⟨(h8 _).1, fun t ht =>
        (h8 _).2 t ((bound_curveTime L).trans_le ht)⟩,
      fun a ha b hb k => (h9 a ha b hb k).comp hN', hF⟩ }⟩⟩

end DataPath

end FurtherProofs.MonopoleKnot
