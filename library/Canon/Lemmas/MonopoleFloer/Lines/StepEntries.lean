/-
Entries of normal maps between clusters of one generator, from signs of operators near a monopole.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterValues
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Lines.StepSigns
import Canon.Lemmas.MonopoleFloer.Lines.WayEntries

/-!
# Entries of steps

Let the data of a path have one generator with the label `l`.  All monopoles on a short step
between these generators have the same sign, the product of the signs of operators near the ends.  A
labelled step is an equivalence, so its entry is this sign.  If near each point of the path the
signs `σ` of the generators are signs of operators near one operator, then normal maps between any
two points have the product of the signs `σ` as entry.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.HasEntryOn`: the entry of normal maps of one net.
* `FurtherProofs.MonopoleKnot.DataPath.HasNearSigns`: signs of late data by operators near a given
  one.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_forall_isLabelledStep_apply`: the entry
  of a labelled step is a multiple of the sign.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_pos_forall_hasEntryOn`: the entries of
  normal maps.
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

variable {Λ : Type*} {A : Λ → ℝ} {a : ℝ}

section Restrictions

variable {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  {X X' : D.LabelledDatum lab a}
  {E : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}
  {g : X.toChange.datum.CriticalClass} {g' : X'.toChange.datum.CriticalClass}

/-- A restriction keeps common generators. -/
theorem SliceDatum.LabelledDatum.IsRestriction.map_single (hE : X.IsRestriction X' E)
    {x : MonopoleFloer.Field D.Slice} (hg : g.IsRepresentedBy x) (hg' : g'.IsRepresentedBy x) :
    E (single g 1) = single g' 1 := by
  classical
  ext h
  rw [hE.2, single_apply]
  refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h1 => ⟨x, hg, h1 ▸ hg'⟩⟩ rfl rfl
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hE.1
  exact Subtype.ext (hg'.choose_spec.symm.trans (hg.choose_spec.trans
    (hy.choose_spec.symm.trans hy'.choose_spec)))

/-- A restriction keeps the coefficients of common generators. -/
theorem SliceDatum.LabelledDatum.IsRestriction.apply_apply (hE : X.IsRestriction X' E)
    {x : MonopoleFloer.Field D.Slice} (hg : g.IsRepresentedBy x) (hg' : g'.IsRepresentedBy x)
    (f : X.toChange.datum.CriticalClass →₀ ℤ) : E f g' = f g := by
  classical
  suffices h : lapply g' ∘ₗ E = lapply (R := ℤ) g from LinearMap.congr_fun h f
  refine lhom_ext' fun h => LinearMap.ext_ring ?_
  change E (single h 1) g' = single h (1 : ℤ) g
  rw [hE.2, single_apply]
  refine if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h1 => ⟨x, h1 ▸ hg, hg'⟩⟩ rfl rfl
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hE.1
  exact Subtype.ext (hy.choose_spec.symm.trans (hy'.choose_spec.trans
    (hg'.choose_spec.symm.trans hg.choose_spec)))

/-- Monopoles with small labels are monopoles of other allowed pairs. -/
theorem SliceDatum.LabelledDatum.IsVariant.exists_monopole (h : X.IsVariant X')
    (B : X.toChange.datum.Monopole) (hB : A (X.label B.toClass) ≤ a) :
    ∃ B' : X'.toChange.datum.Monopole, B.1 = B'.1 := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨h1, -⟩ := X.hasClusters.exists_label_eq hc hm B.toClass hB
  exact ⟨⟨B.1, SliceDatum.CriticalClass.IsRepresentedBy.isGenerator
    (D := SliceDatum.Change.datum { X.toChange with allowed := S, gaugeField_mem := hS })
    (a := ⟨B.toClass.1, h1⟩) B.isRepresentedBy⟩, rfl⟩

end Restrictions

namespace DataPath

section Signs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {P : DataPath Y} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The signs of monopoles do not depend on the allowed pairs. -/
theorem HasNearSign.of_isVariant {t : ℝ} {y : (P.datum t).ZeroTerm} {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)} {δ s : ℝ}
    {X X' : (P.datum s).LabelledDatum lab a} (hX : X.IsVariant X') {B : X.toChange.datum.Monopole}
    {B' : X'.toChange.datum.Monopole} (hB : B.1 = B'.1) {e : ℤ}
    (h : HasNearSign y S δ X.isRegular X.orientation B e) :
    HasNearSign y S δ X'.isRegular X'.orientation B' e := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hX
  obtain ⟨B, hBX⟩ := B
  obtain ⟨B', hBX'⟩ := B'
  obtain rfl : B = B' := hB
  obtain ⟨b, h1, T, h2, h3, h4, h5, h6⟩ := h
  refine ⟨b, h1, T, h2, h3, h4, h5, ?_⟩
  rw [CountedDatum.line_normalSigns] at h6 ⊢
  exact h6

end Signs

section Steps

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {C : Set V}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {κ γ η E i : ℝ} {b : V → ℝ}

/-- The pairs of values less than `α` give another datum. -/
theorem HasClusters.eventually_exists_isVariant (h : P.HasClusters C lab a κ b γ η E i) {p : V}
    (hp : p ∈ C) {q} (hq : (P.datum p).TendsToForm q (P.form p)) {α : ℝ}
    (hα : α ∈ Ioo (i / 2) (4 * i)) : ∀ᶠ n in atTop, ∀ X : (P.datum p).LabelledDatum lab a,
      X.perturbation = q n → ∃ Z : (P.datum p).LabelledDatum lab a,
        Z.toChange = (P.datum p).lowChange X.isTame α ∧ X.IsVariant Z ∧ Z.IsVariant X := by
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  filter_upwards [(h.isClusterLabelling hp).eventually_isRegular_lowChange ⟨le_rfl, zero_le_one⟩
    (h.value hp) hq hα] with n h1 X hX
  generalize q n = w at h1 hX
  subst hX
  obtain ⟨h2, h3⟩ := h1 X.isTame X.isAdmissible
  obtain ⟨l, deg, hc⟩ := (h.isClusterLabelling hp).exists_hasClusters h₀
    ((P.datum p).lowChange X.isTame α)
  exact ⟨X.withAllowed ((P.datum p).lowChange X.isTame α).gaugeField_mem h2 hc h3, rfl,
    ⟨_, _, _, _, _, _, _, rfl⟩, ⟨_, X.gaugeField_mem, X.isRegular, _, _, X.hasClusters,
      X.mem_allowed, rfl⟩⟩

end Steps

section Entries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {P : DataPath Y} {C : Set ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {κ γ η E i t : ℝ} {b : ℝ → ℝ}

/-- **The entries of a labelled step** between monopoles near `x` are multiples of the product of
their signs. -/
theorem HasClusters.exists_forall_isLabelledStep_apply (h : P.HasClusters C lab a κ b γ η E i)
    {x : MonopoleFloer.Field Y} (hx : (P.datum t).IsNondegenerate x) (y : (P.datum t).ComplexTerm)
    {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum t).green ((P.datum t).limitTerm hx.1.smooth))
      (y.1 - (P.datum t).limitTerm hx.1.smooth) 0) (iS : S.IsInvertible) :
    ∃ δ > 0, ∀ ρ > 0, ∃ ε > 0, ∀ s ∈ C, ∀ s' ∈ C, |s - t| ≤ ε → |s' - t| ≤ ε → ∀ {w w'},
      (P.datum s).TendsToForm w (P.form s) → (P.datum s').TendsToForm w' (P.form s') →
      ∀ᶠ n in atTop, ∀ (X : (P.datum s).LabelledDatum lab a) (X' : (P.datum s').LabelledDatum lab a)
        (B : X.toChange.datum.Monopole) (B' : X'.toChange.datum.Monopole) {e e' : ℤ},
        X.perturbation = w n → X'.perturbation = w' n → A (X.label B.toClass) ≤ a →
        A (X'.label B'.toClass) ≤ a → fieldNorm (P.frame t) 7 (P.transfer s t B.1 - x) ≤ δ →
        fieldNorm (P.frame t) 7 (P.transfer s' t B'.1 - x) ≤ δ →
        HasNearSign y.1 S δ X.isRegular X.orientation B e →
        HasNearSign y.1 S δ X'.isRegular X'.orientation B' e' →
        ∃ F, P.IsLabelledStep ρ i (2 * i) X X' F ∧
          ∃ m : ℕ, F (single B.toClass 1) B'.toClass = m * (e * e') := by
  have hi := h.pos
  obtain ⟨δ, hδ, h1⟩ := P.exists_forall_eventually_entries_eq t hx hx.1.spinor_ne_zero y
    (subset_hull _ hS) iS
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  obtain ⟨ρ₀, hρ₀, h2⟩ := P.exists_forall_keepsNear t 98 (half_pos hi)
  obtain ⟨δ', hδ', h3⟩ := P.exists_forall_isShortMap_equation t hρ₀ one_pos
  obtain ⟨r, hr, hrρ, hrδ⟩ : ∃ r > 0, r ≤ ρ ∧ r ≤ δ' :=
    ⟨min ρ δ', lt_min hρ hδ', min_le_left _ _, min_le_right _ _⟩
  have hθ : 0 < |η| + 1 := by positivity
  refine ⟨min δ (min δ' (r / 8)), by positivity, fun s hs s' hs' hst hst' w w' hw hw' => ?_⟩
  simp only [le_min_iff] at hst hst'
  have hss' : ‖s' - s‖ ≤ r / 4 := by
    rw [Real.norm_eq_abs]
    linarith [abs_sub_le s' t s, abs_sub_comm t s]
  have hS {u : ℝ} (hu : u ∈ C) {w} (hw : (P.datum u).TendsToForm w (P.form u)) :
      ∀ᶠ n in atTop, ∀ X : (P.datum u).LabelledDatum lab a, X.perturbation = w n →
        P.IsStop r κ (b u) (|η| + 1) i i X :=
    eventually_isStop (h.isClusterLabelling hu) (h.value hu) hw hr hθ
      (by linarith [le_abs_self η]) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  filter_upwards [h1 hst.1 hst'.1 hw hw', h.eventually_exists_isVariant hs hw (α := i)
    ⟨by linarith, by linarith⟩, h.eventually_exists_isVariant hs' hw' (α := 2 * i)
    ⟨by linarith, by linarith⟩, hS hs hw, hS hs' hw'] with n ⟨ε, hε, h1⟩ h4 h5 h6 h7 X X' B B' e e'
    hX hX' hB hB' hBx hBx' he he'
  obtain ⟨Z, hZ, hXZ, -⟩ := h4 X hX
  obtain ⟨Z', hZ', hXZ', hZX'⟩ := h5 X' hX'
  obtain ⟨D, -, hD⟩ := SliceDatum.LabelledDatum.exists_isEquiv_of_isVariant hXZ
  obtain ⟨D', -, hD'⟩ := SliceDatum.LabelledDatum.exists_isEquiv_of_isVariant hZX'
  obtain ⟨U, hU⟩ := hXZ.exists_monopole B hB
  obtain ⟨U', hU'⟩ := hXZ'.exists_monopole B' hB'
  have hZn : Z.perturbation = w n := (congrArg SliceDatum.Change.perturbation hZ).trans hX
  have hZn' : Z'.perturbation = w' n := (congrArg SliceDatum.Change.perturbation hZ').trans hX'
  have hk : P.KeepsNear t ρ₀ 98 Z.toChange Z'.toChange := by
    rw [hZ, hZ']
    exact h2 _ _ (by linarith)
  obtain ⟨G, hG, χ, β, Q, hQ, hχ, hβ, hQ1, -, hQt, hGQ⟩ := h3 r hr hrδ hst.2.1 hss'
    (h6 Z hZn).isNearChange (h7 Z' hZn').isNearChange hk Z.isRegular Z.orientation Z'.isRegular
    Z'.orientation hε
  refine ⟨D' ∘ₗ G ∘ₗ D, IsLabelledStep.mono
    ⟨Z, Z', D, G, D', ⟨hXZ, hD⟩, ⟨hZX', hD'⟩, hZ, hZ', hG, rfl⟩ hrρ, ?_⟩
  obtain ⟨m, hm⟩ := h1 hZn hZn' hχ hQ.hasRegularEnds.toIsCylindrical hQ1 hβ
    (fun v => hZn ▸ hZn' ▸ hQt v) (hU ▸ hBx) (hU' ▸ hBx') (he.of_isVariant hXZ hU)
    (he'.of_isVariant hXZ' hU')
  refine ⟨m, ?_⟩
  have h8 : D (single B.toClass 1) = single U.toClass 1 :=
    SliceDatum.LabelledDatum.IsRestriction.map_single ⟨hXZ, hD⟩ B.isRepresentedBy
      (hU ▸ U.isRepresentedBy)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h8,
    SliceDatum.LabelledDatum.IsRestriction.apply_apply ⟨hZX', hD'⟩ (g := U'.toClass)
      U'.isRepresentedBy (hU' ▸ B'.isRepresentedBy), ← hGQ]
  have := Z'.isRegular.finite_criticalClass
  refine (congrArg (χ • ·) ((AdmissibleFloer.mapOfMatrix_single_apply _ _ _ _).trans
    ((one_mul _).trans hm))).trans ?_
  have h9 : (χ : ℤ) * χ = 1 := Int.units_coe_mul_self χ
  rw [Units.smul_def, smul_eq_mul]
  linear_combination (m * (e * e') : ℤ) * h9

end Entries

section Core

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {K : Set V}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Λ} {i : ℝ} {u u' u'' : V}

/-- Between the only generators with the label `l` some normal maps of the net `N` have the product
of their signs as entry, for late data at the points `u` and `u'`. -/
def HasEntryOn (N : Q.Net K) (i : ℝ) (l : Λ) (σ : GeneratorSigns (Q.datum u) lab a)
    (σ' : GeneratorSigns (Q.datum u') lab a) : Prop :=
  ∀ q q', Q.TendsTo u q → Q.TendsTo u' q' → ∀ᶠ k in atTop,
    ∀ (X : (Q.datum u).LabelledDatum lab a) (X' : (Q.datum u').LabelledDatum lab a) (g g')
      (μ μ' : ℤ), X.perturbation = q k → X'.perturbation = q' k → (∀ j, X.label j = l ↔ j = g) →
      (∀ j, X'.label j = l ↔ j = g') → σ X g μ → σ' X' g' μ' → ∃ F, IsNormalWay N i X X' F ∧
        IsClusterMap A a X.label X.degree X'.label X'.degree 0 F ∧ F (single g 1) g' = μ * μ'

/-- One way after the other. -/
theorem HasEntryOn.trans {N : Q.Net K} (hl : A l ≤ a) {σ : GeneratorSigns (Q.datum u) lab a}
    {σ' σ₁ σ₂ : GeneratorSigns (Q.datum u') lab a} {σ'' : GeneratorSigns (Q.datum u'') lab a}
    (h1 : HasEntryOn N i l σ σ₁) (h2 : HasEntryOn N i l σ₂ σ'')
    (h3 : (Q.datum u').HasOnly (Q.form u') l σ')
    (h4 : ∀ {X g μ}, σ' X g μ → σ₁ X g μ ∧ σ₂ X g μ) : HasEntryOn N i l σ σ'' := by
  intro q q'' hq hq''
  obtain ⟨q', hq', h3⟩ := h3
  filter_upwards [h1 _ _ hq hq', h2 _ _ hq' hq'', h3] with k h1 h2 h3 X X'' g g'' μ μ'' hX hX'' hg
    hg'' hμ hμ''
  obtain ⟨X', g', μ', hX', hg', hμ'⟩ := h3
  obtain ⟨F, hF, hFc, hFg⟩ := h1 X X' g g' μ μ' hX hX' hg hg' hμ (h4 hμ').1
  obtain ⟨F', hF', hFc', hFg'⟩ := h2 X' X'' g' g'' μ' μ'' hX' hX'' hg' hg'' (h4 hμ').2 hμ''
  have hgl : X.label g = l := (hg g).2 rfl
  refine ⟨_, hF.comp hF', by simpa using hFc.comp hFc', ?_⟩
  rw [LinearMap.comp_apply, hFc.comp_apply hFc'.isFilteredMap (hgl ▸ hl) (hgl ▸ hg')
    (hgl ▸ (hg'' g'').2 rfl), hFg, hFg']
  have h4 : (μ' : ℤ) * μ' = 1 := Int.units_coe_mul_self μ'
  linear_combination μ * μ'' * h4

/-- Fewer signs. -/
theorem HasEntryOn.imp {N : Q.Net K} {σ σ₁ : GeneratorSigns (Q.datum u) lab a}
    {σ' σ₁' : GeneratorSigns (Q.datum u') lab a} (h : HasEntryOn N i l σ σ')
    (h1 : ∀ {X g μ}, σ₁ X g μ → σ X g μ) (h2 : ∀ {X g μ}, σ₁' X g μ → σ' X g μ) :
    HasEntryOn N i l σ₁ σ₁' :=
  fun _ _ hq hq' => (h _ _ hq hq').mono fun _ h X X' g g' μ μ' hX hX' hg hg' hμ hμ' =>
    h X X' g g' μ μ' hX hX' hg hg' (h1 hμ) (h2 hμ')

variable [MeasurableSpace Y] [BorelSpace Y] {P : DataPath Y} {C : Set ℝ} {κ γ η E t : ℝ} {b : ℝ → ℝ}

/-- The signs `σ` of late data are those of operators near `S` from the complex linear limit `y` to
monopoles near `x`, up to the sign `k`. -/
def HasNearSigns {t : ℝ} (x : MonopoleFloer.Field Y) (y : (P.datum t).ZeroTerm) {p q : ℕ}
    (S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)) (δ : ℝ) (k : ℤˣ)
    (l : Λ) {v : ℝ} (σ : GeneratorSigns (P.datum v) lab a) : Prop :=
  ∀ {w}, P.TendsTo v w → ∀ᶠ n in atTop, ∀ (X : (P.datum v).LabelledDatum lab a) (g) (μ : ℤ),
    X.perturbation = w n → (∀ j, X.label j = l ↔ j = g) → σ X g μ →
      ∃ B : X.toChange.datum.Monopole, B.toClass = g ∧
        fieldNorm (P.frame t) 7 (P.transfer v t B.1 - x) ≤ δ ∧
        HasNearSign y S δ X.isRegular X.orientation B (k * μ)

/-- **The entries near one point**: all late data near `t` whose signs are those of operators near
`S` are joined by normal maps with the product of these signs as entry. -/
theorem HasClusters.exists_forall_hasEntryOn (h : P.HasClusters C lab a κ b γ η E i) (ht : t ∈ C)
    (hN : ∃ N : P.Net C, N.IsFine i lab a) (hl : A l ≤ a) {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) (y : (P.datum t).ComplexTerm) {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum t).green ((P.datum t).limitTerm hx.1.smooth))
      (y.1 - (P.datum t).limitTerm hx.1.smooth) 0) (iS : S.IsInvertible) (k : ℤˣ) :
    ∃ δ > 0, ∀ N : P.Net C, ∃ ε > 0, ∀ s ∈ C, ∀ s' ∈ C, |s - t| ≤ ε → |s' - t| ≤ ε →
      ∀ {σ : GeneratorSigns (P.datum s) lab a} {σ' : GeneratorSigns (P.datum s') lab a},
        HasNearSigns x y.1 S δ k l σ → HasNearSigns x y.1 S δ k l σ' → HasEntryOn N i l σ σ' := by
  obtain ⟨N₀, hN₀⟩ := hN
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isLabelledStep_apply hx y hS iS
  refine ⟨δ, hδ, fun N => ?_⟩
  let M := N.inf N₀
  obtain ⟨ε₁, hε₁, h1⟩ := h1 M.size M.size_pos
  obtain ⟨ε₂, hε₂, h2⟩ := h.exists_forall_isLabelledStep ht M.size_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs s' hs' hst hst' σ σ' hσ hσ' w w' hw hw' => ?_⟩
  rw [le_min_iff] at hst hst'
  filter_upwards [h1 s hs s' hs' hst.1 hst'.1 hw.1 hw'.1, h2 s hs s' hs' hst.2 hst'.2 hw.1 hw'.1,
    M.eventually_mem hs hw, M.eventually_mem hs' hw', hσ hw, hσ' hw',
    h.eventually_isClusterMap hs hw.1, h.eventually_isClusterMap hs' hw'.1] with n h1 h2 h3 h4 h5 h6
    h7 h8 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  obtain ⟨B, rfl, hB, hBe⟩ := h5 X g μ hX hg hμ
  obtain ⟨B', rfl, hB', hBe'⟩ := h6 X' g' μ' hX' hg' hμ'
  have hgl : X.label B.toClass = l := (hg _).2 rfl
  have hgl' : X'.label B'.toClass = l := (hg' _).2 rfl
  obtain ⟨F, hF, m, hm⟩ := h1 X X' B B' hX hX' (hgl ▸ hl) (hgl' ▸ hl) hB hB' hBe hBe'
  obtain ⟨G, hG, hGe⟩ := h2 X X' hX hX'
  have hFM : IsNormalWay M i X X' F := .step hs hs' (hX ▸ h3) (hX' ▸ h4) hF
  have hGM : IsNormalWay M i X X' G := .step hs hs' (hX ▸ h3) (hX' ▸ h4) hG
  have h9 := (hN₀.areFilteredHomotopic hFM.right hGM.right).apply_eq (h7 X hX) (h8 X' hX')
    (g := B.toClass) (g' := B'.toClass) (hgl ▸ hl) (fun j hj => (hg j).1 (hj.trans hgl)) (hgl ▸ hg')
  obtain ⟨G', hG'⟩ := hGe.exists_inverse
  have h10 := hG'.isUnit_apply_single (h7 X hX) (s := B.toClass) (s' := B'.toClass) (hgl ▸ hl)
    (fun j hj => (hg j).1 (hj.trans hgl)) fun j hj => (hg' j).1 (hj.trans hgl)
  refine ⟨G, hGM.left, hG'.isClusterMap, ?_⟩
  rw [← h9, hm] at h10 ⊢
  obtain rfl : m = 1 := by simpa using Int.ofNat_isUnit.1 (isUnit_of_mul_isUnit_left h10)
  have h11 : (k : ℤ) * k = 1 := Int.units_coe_mul_self k
  push_cast
  linear_combination μ * μ' * h11

/-- **The entries of normal maps** between the only generators with the label `l`.  Near each point
`t` the signs `σ` of late data are signs of operators near one operator `S`, up to a sign `k`. -/
theorem HasClusters.exists_pos_forall_hasEntryOn (h : P.HasClusters C lab a κ b γ η E i)
    (hC : IsPreconnected C) (hN : ∃ N : P.Net C, N.IsFine i lab a) (hl : A l ≤ a)
    {σ : ℝ → ∀ v, GeneratorSigns (P.datum v) lab a}
    (hσ : ∀ {r r'}, r ≤ r' → ∀ {v X g μ}, σ r v X g μ → σ r' v X g μ)
    (hg : ∀ v ∈ C, ∀ r > 0, (P.datum v).HasOnly (P.form v) l (σ r v))
    (hs : ∀ t ∈ C, ∃ (x : MonopoleFloer.Field Y) (hx : (P.datum t).IsNondegenerate x)
      (y : (P.datum t).ComplexTerm) (p q : ℕ)
      (S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
        SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)) (k : ℤˣ),
      corner S ∈ greenOperators (-1) ((P.datum t).green ((P.datum t).limitTerm hx.1.smooth))
        (y.1 - (P.datum t).limitTerm hx.1.smooth) 0 ∧ S.IsInvertible ∧
      ∀ δ > 0, ∀ᶠ v in 𝓝[C] t, ∃ r > 0, HasNearSigns x y.1 S δ k l (σ r v)) {v v' : ℝ} (hv : v ∈ C)
    (hv' : v' ∈ C) : ∃ r > 0, ∀ N : P.Net C, HasEntryOn N i l (σ r v) (σ r v') := by
  -- near each point
  have h1 (t : ℝ) (ht : t ∈ C) : ∃ r₀ > 0, ∀ N : P.Net C, HasEntryOn N i l (σ r₀ t) (σ r₀ t) ∧
      ∀ᶠ u in 𝓝[C] t, ∃ r > 0, HasEntryOn N i l (σ r t) (σ r u) ∧
        HasEntryOn N i l (σ r u) (σ r t) := by
    obtain ⟨x, hx, y, p, q, S, k, hS, iS, h1⟩ := hs t ht
    obtain ⟨δ, hδ, h2⟩ := h.exists_forall_hasEntryOn ht hN hl hx y hS iS k
    obtain ⟨r₀, hr₀, h3⟩ := (h1 δ hδ).self_of_nhdsWithin ht
    refine ⟨r₀, hr₀, fun N => ?_⟩
    obtain ⟨ε, hε, h2⟩ := h2 N
    have h0 : |t - t| ≤ ε := by simpa using hε.le
    refine ⟨h2 t ht t ht h0 h0 h3 h3, ?_⟩
    filter_upwards [h1 δ hδ, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hε)] with u ⟨r, hr, h4⟩ hu hut
    rw [Metric.mem_closedBall, Real.dist_eq] at hut
    exact ⟨min r₀ r, lt_min hr₀ hr,
      (h2 t ht u hu h0 hut h3 h4).imp (hσ (min_le_left _ _)) (hσ (min_le_right _ _)),
      (h2 u hu t ht hut h0 h4 h3).imp (hσ (min_le_right _ _)) (hσ (min_le_left _ _))⟩
  obtain ⟨r₀, hr₀, h2⟩ := h1 v hv
  obtain ⟨r₀', hr₀', h3⟩ := h1 v' hv'
  refine ⟨min r₀ r₀', lt_min hr₀ hr₀', fun N => ?_⟩
  have h4 {u t u' : ℝ} {r r' : ℝ} (ht : t ∈ C) (hr : 0 < r) (hr' : 0 < r') {σ₁ σ₂}
      (h1 : HasEntryOn N i l (u := u) σ₁ (σ r t)) (h2 : HasEntryOn N i l (u' := u') (σ r' t) σ₂) :
      HasEntryOn N i l σ₁ σ₂ :=
    h1.trans hl h2 (hg t ht _ (lt_min hr hr')) fun h =>
      ⟨hσ (min_le_left _ _) h, hσ (min_le_right _ _) h⟩
  obtain ⟨r, hr, h5⟩ : ∃ r > 0, HasEntryOn N i l (σ r v) (σ r v') := by
    refine hC.induction₂' (fun u u' => ∃ r > 0, HasEntryOn N i l (σ r u) (σ r u')) (fun t ht => ?_)
      (fun u t u' _ ht _ ⟨r, hr, h5⟩ ⟨r', hr', h6⟩ => ?_) hv hv'
    · exact ((h1 t ht).elim fun _ h => (h.2 N).2).mono fun u ⟨r, hr, h5⟩ =>
        ⟨⟨r, hr, h5.1⟩, r, hr, h5.2⟩
    · exact ⟨min r r', lt_min hr hr',
        (h4 ht hr hr' h5 h6).imp (hσ (min_le_left _ _)) (hσ (min_le_right _ _))⟩
  exact (h4 hv' hr hr₀' (h4 hv hr₀ hr (h2 N).1 h5) (h3 N).1).imp (hσ (min_le_left _ _))
    (hσ (min_le_right _ _))

end Core

end DataPath

end FurtherProofs.MonopoleKnot
