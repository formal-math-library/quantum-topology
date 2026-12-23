/-
A rigid solution that follows a curve gives a cycle for the clock of this curve.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.GenericRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.NearCurveLine

/-!
# A cycle for each curve

Data for monopole Floer homology lie near an exact one-form, and the trajectories from one cluster
to the next one follow finitely many curves.  For each curve there is a rigid solution for moving
one-forms which follows it.  The solutions on the moving cylinder with the clock of this curve are
near this one, so their number is a unit.  They lead to a cycle in the first cluster, and the number
of trajectories with this clock from it to the second one is a unit.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.CurveEquations.IsSeen`: a functional sees the cycle of a
  line.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.CurveEquations.eventually_exists_cycle`: its value at the
  cycle is a unit.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_of_isSeen`: the clock of each curve is such a
  functional.
-/

open Filter Finsupp Function Manifold MeasureTheory Module MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- What holds in the end for all sequences holds in the end for all elements. -/
private theorem eventually_forall_mem {α : Type*} {s : Set α} (hs : s.Nonempty) {p : ℕ → α → Prop}
    (h : ∀ u : ℕ → α, (∀ n, u n ∈ s) → ∀ᶠ n in atTop, p n (u n)) :
    ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
  obtain ⟨x₀, hx₀⟩ := hs
  have h1 (n : ℕ) : ∃ x ∈ s, p n x → ∀ x ∈ s, p n x := by
    by_cases h : ∃ x ∈ s, ¬p n x
    · obtain ⟨x, hx, h⟩ := h
      exact ⟨x, hx, fun h' => (h h').elim⟩
    · push Not at h
      exact ⟨x₀, hx₀, fun _ => h⟩
  choose u hu h1 using h1
  exact (h u hu).mono h1

namespace DataPath

open InstantonKnot FurtherProofs.AdmissibleFloer SpincBundle

section Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  {L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q}
  {X : ℕ → (P.datum s).LabelledDatum lab a} (S : CurveEquations L X)

/-- At the index `n` the functional `ζ` sees the monopoles on the moving cylinder of the line `L`
that begin with the first label.  They are a cycle `z` of the late data in the cluster of this
label, and the number of those with the clock of `L` is the value of `ζ` at `z`, up to a universal
sign. -/
def CurveEquations.IsSeen (β : ℝ) (n : ℕ) (t : (X n).toChange.datum.CriticalClass)
    (ζ : ((X n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ) : Prop :=
  let V := curveEnds L (S.early n) (X n)
  let T (v : ℝ × Y → PairSpace) :=
    (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2
  let B (v : ℝ × Y → PairSpace) := fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2
  ∃ (hV : V.IsRegion (S.family n) fun v => B v - β)
    (z : (X n).toChange.datum.CriticalClass →₀ ℤ),
    (∀ g, z g ≠ 0 → (X n).label g = (l 0).label) ∧
    (∀ g, (X n).label g = (l 0).label → (X n).counted.differential z g = 0 ∧
      z g = mapOfMatrix (V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical
        (fun _ => ()) fun v => B v - β) (single (S.generator n) 1) g) ∧
    V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical
      (fun v => T v k - (P.datum s).curvatureMeans ρ η L.path k)
      (fun v => jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r) (B v)) (S.generator n) t =
        Continuation.lateClockSign * ζ z

variable (hη : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) (hR : 0 < R)
  (hJ : ∑ j ∈ J, ((P.datum s).curvatureMeans ρ η L.path j - c q 0 j) ^ 2 < r)
  {τ : ∀ n, (X n).toChange.datum.CriticalClass}
  (hτ : ∀ r > 0, ∀ᶠ n in atTop, ∃ y, (τ n).IsRepresentedBy y ∧
    IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y L.right)
include hη hR hJ hτ

/-- **The number of solutions for a line** is a unit. -/
private theorem eventually_isUnit_clockEntries : ∀ᶠ n in atTop,
    let V := curveEnds L (S.early n) (X n)
    let T (v : ℝ × Y → PairSpace) :=
      (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2
    let e₀ := (P.datum s).curvatureMeans ρ η L.path k
    let b v := jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r)
      (fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2)
    (∀ v, ((), v) ∈ ((S.family n).problem fun _ v => T v k - e₀).solutions
      (Ends.ofDimension V ((S.family n).problem fun _ v => T v k - e₀)
        (Continuation.limits (S.generator n) (τ n)) 0) → b v < 0 →
          ((S.family n).problem fun _ v => T v k - e₀).IsRegular ((), v)) ∧
      IsUnit (V.clockEntries (S.isRegularOver n).hasRegularEnds.toIsCylindrical
        (fun v => T v k - e₀) b (S.generator n) (τ n)) := by
  refine (S.eventually_exists_isOnlySolution hR hJ hη hτ).mono fun n ⟨hn, _, hu⟩ => ⟨hn,
    (Continuation.exists_clockEntries_eq ?_ hu).elim fun χ hχ => hχ ▸ χ.isUnit⟩
  have h2 := isCondition_curvatureMeans (P := curvePath L) (fun _ => rfl) (L := curveTime L)
    (w := ρ) (φ := fun _ : Unit => 0) (hη k) contDiff_const (by simp)
  simp only [add_zero] at h2
  exact h2.comp (f := fun y => y.2 - (P.datum s).curvatureMeans ρ η L.path k) (by fun_prop)

/-- **The clock of a line** sees a cycle. -/
private theorem exists_eventually_isSeen (hsh : (P.datum s).HasShifts lab)
    (hl : (l 0).degree = (l 1).degree + 1) (hla : A (l 0).label ≤ a) (h0 : 0 < h) (hε : ε ≤ 1 / 2)
    (hE : 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E)
    (hend : (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁) {ν : ℝ}
    (hk : |(P.datum s).curvatureMeans ρ η L.path k - c q 0 k| < ν) {δ : κ → κ}
    {W : Set ((κ → ℝ) × (κ → ℝ))} (hpass : ∀ h' r', |h' - c q 0 k| < ν → |r' - r| < ν →
      IsPassage δ (range x) c W q k h' fun y => ∑ j ∈ J, (y j - c q 0 j) ^ 2 - r') {t₀ : ℝ}
    (ht₀ : ∀ j ∈ insert k (J : Set κ), ∀ t, t₀ < |t| → (ρ j).1 t = 0)
    (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (P.datum s).isLocalFrameOn ξ₁)) (hσ : ∀ n, (S.early n).degree (S.generator n) = 0)
    (hτ' : ∀ n, (X n).label (τ n) = (l 1).label ∧ (X n).degree (τ n) = 0 ∧
      ∀ g, (X n).label g = (l 1).label → g = τ n)
    (hfol : ∀ {β : ℕ → ℝ}, Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop, FollowsBetween (S.family n)
      (P.labelledOnPath L.isSmooth _ (S.early n)) (P.labelledOnPath L.isSmooth _ (X n)) l
        ((P.datum s).curvatureMeans ρ η) x c W E fun z => fluxRegion L z - β n) :
    ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ {h' r' : ℝ}, |h' - c q 0 k| < ν → |r' - r| < ν →
        let T (v : ℝ × Y → PairSpace) := (P.datum s).curvatureMeans ρ η fun t =>
          ((X n).counted.pathEquiv.symm v).2 (t + t₀)
        let H v := T v k - h'
        let b v := ∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r'
        (X n).counted.IsClock H b →
          S.IsSeen (β n) n (τ n) ((X n).clockNumber H b (l 0).label (τ n)) := by
  choose β hβ hreg using fun n : ℕ => Continuation.exists_isRegion
    (V := curveEnds L (S.early n) (X n)) (by simp) (S.isRegularOver n) (isCondition_fluxRegion L)
    ⟨-R ^ 2 - 1, fun v => by
      simp only [fluxRegion]
      linarith [sq_nonneg ((P.datum s).velocityFlux L.primitive
        (((curvePath L).datum 0).pathEquiv.symm v).2 -
          (P.datum s).velocityFlux L.primitive L.path)]⟩ 0
            (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  simp only [sub_zero] at hβ
  have h1 : ∀ᶠ n in atTop, ∀ u ∈ Icc (0 : ℝ) 1, FollowsBetween (S.family n)
      (P.labelledOnPath L.isSmooth _ (S.early n)) (P.labelledOnPath L.isSmooth _ (X n)) l
        ((P.datum s).curvatureMeans ρ η) x c W E fun z => fluxRegion L z - u * β n :=
    eventually_forall_mem ⟨0, by simp⟩ fun u hu => hfol (β := fun n => u n * β n) <|
      squeeze_zero_norm (fun n => by
        rw [norm_mul, Real.norm_of_nonneg (hu n).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hu n).2).trans (hβ n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨β, squeeze_zero_norm (fun n => (hβ n).le) tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  obtain ⟨b₀, hb₀⟩ := L.isCurveEnd.exists_isClusterLabelling
  obtain ⟨b₁, hb₁⟩ := hend.exists_isClusterLabelling
  obtain ⟨ρ₀, hρ₀, h2⟩ := S.tendsToForm.exists_keepsLabels hb₀.isLabelling (hb₀.isTame 0)
    (hb₀.keepsLabels (t := 0) (by simp) (fun _ => 1) 0)
  obtain ⟨ρ₁, hρ₁, h3⟩ := hX.exists_keepsLabels hb₁.isLabelling (hb₁.isTame 0)
    (hb₁.keepsLabels (t := 0) (by simp) (fun _ => 1) 0)
  filter_upwards [h1, h2, h3,
    hb₀.eventually_isLevelled rfl (t := 0) (by simp) S.tendsToForm (ε := 1) (by linarith) one_pos,
    hb₁.eventually_isLevelled rfl (t := 0) (by simp) hX (ε := 1) (by linarith) one_pos,
    eventually_isUnit_clockEntries S hη hR hJ hτ] with n h1 h2 h3 h4 h5 h6 h' r' hh' hr'
  have hE₀ : 0 ≤ E₀ := by simpa using L.integral_le 0 0 le_rfl
  have h7 : 5 * ((a + 4) / h) + 2 ≤ E := by
    have h7 : (a + 4) / h ≤ (a + 5) / h := div_le_div_of_nonneg_right (by linarith) h0.le
    linarith
  have h8 : (S.early n).toChange.datum.IsLevelled lab h b₀ a 1 := by
    have h8 := h4 (S.early n).isTame
    exact ⟨h8.neg_two_le, h8.exists_mem, h8.abs_sub_le⟩
  have h9 : (X n).toChange.datum.IsLevelled lab h b₁ a 1 := by
    have h9 := h5 (X n).isTame
    exact ⟨h9.neg_two_le, h9.exists_mem, h9.abs_sub_le⟩
  have hF : (S.family n).metric () = 1 := by
    obtain ⟨H, _, _, _, Q, e, θ, he, -, hθ, hθ0, hF⟩ := S.exists_isSmallChange
    exact (hF n).metric_eq_one
  have h10 := exists_cycle_of_followsBetween (P := curvePath L) (fun _ => rfl) (L := curveTime L)
    (F := S.family n) hF (lab := lab) hb₀.isLabelling (P.hasShifts_exactPath L.isSmooth 0 hsh)
    ⟨L.left, L.isOnlyPair_left.mem, L.isRigidLine.isNondegenerate_left.1.smooth⟩ hl hla
    (X := P.labelledOnPath L.isSmooth (-(L.time + 1)) (S.early n))
    (X' := P.labelledOnPath L.isSmooth (L.time + 1) (X n))
    (h2.anti le_rfl hρ₀.le) (h3.anti le_rfl hρ₁.le) h0 h8 h9 h7 (S.label_generator n) (hσ n)
    (S.eq_generator n) (hτ' n).1 (hτ' n).2.1 (hτ' n).2.2 h1 (isCondition_fluxRegion L) hη hpass ht₀
    hh' hk hr' (hreg n) (S.hasRoom n) h6.1
  intro T H b hclock
  exact (h10 hclock).elim fun z hz => ⟨hreg n, z, hz⟩

/-- **The value at the cycle of a line** is a unit for each functional that sees the cycle. -/
theorem CurveEquations.eventually_exists_cycle (β : ℕ → ℝ) : ∀ᶠ n in atTop,
    ∀ ζ, S.IsSeen (β n) n (τ n) ζ → ∃ z, (∀ g, z g ≠ 0 → (X n).label g = (l 0).label) ∧
      (∀ g, (X n).label g = (l 0).label → (X n).counted.differential z g = 0) ∧ IsUnit (ζ z) :=
  (eventually_isUnit_clockEntries S hη hR hJ hτ).mono fun _ hn _ ⟨_, z, hz, hz', h1⟩ =>
    ⟨z, hz, fun g hg => (hz' g hg).1, isUnit_of_mul_isUnit_right (h1 ▸ hn.2)⟩

end Line

variable {κ Q : Type*} {δ : κ → κ} {x : Fin 2 → κ → ℝ} (hx : x 0 ≠ x 1) {c : Q → ℝ → κ → ℝ}
  (hc : ∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ)
  (hcx : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
  (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ i, c q τ ≠ x i) {k : Q → κ}
  (hk : ∀ q, c q 0 (δ (k q)) ≠ 0)
include hx hc hcx hci hcn hk

/-- **Clocks for each line** between the first cluster and the second one. What holds in the end for
all functionals that see the cycle of the line holds for the clocks. -/
theorem exists_forall_of_isSeen [Finite Q] :
    ∃ (K₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (K : Q → Finset κ) (r : Q → ℝ),
      (∀ q, K₀ q ⊆ K q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ ν > 0, ∃ V₀ ∈ 𝓤 (κ → ℝ), ∀ V ⊆ V₀,
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y),
      (∀ t, P.frame t = P.frame 0) → ∃ C > 0, ∀ {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
        {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
        {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {h a ε R E₀ E v α v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ},
      (P.datum s).HasShifts lab → A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 →
      A (l 0).label ≤ a → (∃ l, a < A l) → (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) →
      0 < h → ε ≤ 1 / 2 → 0 < R → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → α < v' →
      (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁ → ∀ {q : Q}
      (L : (P.datum s).CurveLine lab l ρ η x c V (K q) (r q) R E₀ h a ε E C v α v' ξ₁ (k q) q),
      ∑ j ∈ K q, ((P.datum s).curvatureMeans ρ η L.path j - c q 0 j) ^ 2 < r q ∧
      ∀ {S : ℝ}, (∀ j ∈ insert (k q) (K q : Set κ), ∀ t, S < |t| → (ρ j).1 t = 0) →
      ∀ {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (P.datum s).TendsToForm p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
      ∀ {Φ : ℕ → ∀ X : (P.datum s).LabelledDatum lab a, X.toChange.datum.CriticalClass →
          ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ) → Prop},
        (∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {X : ℕ → (P.datum s).LabelledDatum lab a}
          (F : CurveEquations L X) {t : ∀ n, (X n).toChange.datum.CriticalClass} {β : ℕ → ℝ},
          (∀ n, (X n).toChange = (P.datum s).lowChange (hp (φ n)) α) →
          (∀ r > 0, ∀ᶠ n in atTop, ∃ y, (t n).IsRepresentedBy y ∧
            IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y L.right) →
          (∀ n, (F.early n).degree (F.generator n) = 0) → Tendsto β atTop (𝓝 0) →
          ∀ᶠ n in atTop, ∀ ζ, F.IsSeen (β n) n (t n) ζ → Φ (φ n) (X n) (t n) ζ) →
        ∀ᶠ n in atTop,
          ∀ X : (P.datum s).LabelledDatum lab a, X.toChange = (P.datum s).lowChange (hp n) α →
          ∀ t, X.label t = (l 1).label → X.degree t = 0 → (∀ g, X.label g = (l 1).label → g = t) →
          ∀ {h' r' : ℝ}, |h' - c q 0 (k q)| < ν → |r' - r q| < ν →
            let T (v : ℝ × Y → PairSpace) := (P.datum s).curvatureMeans ρ η fun t =>
              (X.counted.pathEquiv.symm v).2 (t + S)
            let H v := T v (k q) - h'
            let b v := ∑ j ∈ K q, (T v j - c q 0 j) ^ 2 - r'
            X.counted.IsClock H b → Φ n X t (X.clockNumber H b (l 0).label t) := by
  choose K₀ r₀ hr₀ hK₀ using fun q => exists_isPassage (finite_range x) hc
    (fun q => ⟨x 0, ⟨0, rfl⟩, x 1, ⟨1, rfl⟩, hcx q⟩) hci (fun q τ ⟨i, hi⟩ => hcn q τ i hi.symm) q
      (hk q)
  refine ⟨K₀, r₀, hr₀, fun K r hK => ?_⟩
  choose ν' hν' W' hW' hpass using fun q => hK₀ q (K q) (hK q).1 (r q) (hK q).2
  obtain ⟨ν, hν, hνν⟩ : ∃ ν > 0, ∀ q, ν < ν' q :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun q =>
      nhdsWithin_le_nhds (Iio_mem_nhds (hν' q)))).exists (f := 𝓝[>] 0)
  obtain ⟨V₁, hV₁, h1⟩ := SliceDatum.exists_forall_followsCurves_smallChange hx hcx
    (iInter_mem.2 hW')
  refine ⟨ν, hν, V₁ ∩ {p | ∀ q, |p.2 (k q) - p.1 (k q)| < ν ∧
    ∑ j ∈ K q, (p.2 j - p.1 j) ^ 2 < r q}, inter_mem hV₁ ?_, fun V hV Y _ _ _ _ _ _ P hP => ?_⟩
  · have h2 (j : κ) : Tendsto (fun p : (κ → ℝ) × (κ → ℝ) => p.2 j - p.1 j) (𝓤 (κ → ℝ)) (𝓝 0) := by
      have h2 := Pi.uniformContinuous_proj (fun _ : κ => ℝ) j
      rw [UniformContinuous, uniformity_eq_comap_nhds_zero ℝ] at h2
      exact tendsto_comap_iff.1 h2
    exact eventually_all.2 fun q => ((h2 (k q)).abs.eventually_lt_const (by simpa using hν)).and
      ((tendsto_finsetSum (K q) fun j _ => (h2 j).pow 2).eventually_lt_const
        (by simpa using (hK q).2.1))
  obtain ⟨C, hC, h2⟩ := exists_forall_nonempty_curveEquations P hP
  refine ⟨C, hC, ?_⟩
  intro s Λ A lab l ρ η h a ε R E₀ E v α v' ξ₁ hsh hA hl hla ha hη h0 hε hR hE hv hend q L
  have hLV := (hV (L.mem 0)).2 q
  simp only [add_zero] at hLV
  refine ⟨hLV.2, fun {S} hS {p} hp hpt {Φ} hΦ => ?_⟩
  -- a sequence of data without such a cycle
  by_contra h3
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop (not_eventually.1 h3)
  simp only [not_forall] at h3
  choose X hX τ hτ hτ0 hτ1 h' r' hh' hr' hclock h3 using h3
  have hXt : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (P.datum s).isLocalFrameOn ξ₁) := by
    have h4 (n : ℕ) : (X n).perturbation = p (φ n) :=
      congrArg SliceDatum.Change.perturbation (hX n)
    simp only [h4]
    exact hpt.comp hφ.tendsto_atTop
  -- the late generator
  obtain ⟨b₁, hb₁⟩ := hend.exists_isClusterLabelling
  have hn := L.isNondegenerate_right (hb₁.isTame 0)
  have h4 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      (∀ k, (P.datum s).HasDegree L.right k → k = (l 1).degree) ∧
        ∃ y', (τ n).IsRepresentedBy y' ∧
          IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 ε y' L.right := by
    filter_upwards [L.isOnlyPair_right.eventually_exists hend (hA.le.trans hla) (hb₁.isTame 0) hn
      hXt hε] with n h4
    obtain ⟨g, h5, -, h6, h7⟩ := h4 (X n) rfl
    obtain rfl := hτ1 n g h5
    refine ⟨fun k hk => ?_, h7⟩
    have h8 := h6 k ((SliceDatum.hasDegree_iff_of_const rfl (hb₁.isTame 0) hn.1.smooth).2 hk)
    linarith [hτ0 n]
  obtain ⟨N, ⟨F⟩⟩ := h2 L hv ha hla (fun n => SliceDatum.eq_lowChange (hX n)) hXt
  have hN := tendsto_add_atTop_nat N
  have h5 (n : ℕ) : (F.early n).degree (F.generator n) = 0 := by
    have h5 : IsSmoothField L.left := L.isRigidLine.isNondegenerate_left.1.smooth
    obtain ⟨i, hi⟩ := SliceDatum.exists_hasFlow
      (SliceDatum.zeroPart_mem_symmOps (D := P.datum s) h5)
    obtain ⟨j, hj⟩ := SliceDatum.exists_hasFlow
      (SliceDatum.zeroPart_mem_symmOps (D := P.datum s) hn.1.smooth)
    have h6 : i - j = 1 := (SliceDatum.HasDegree.sub_eq_flow hi hj h5 hn.1.smooth).trans
      ((SliceDatum.flow_eq_of_const (D := P.datum s) rfl (L.isRigidLine.isTame 0) h5
        hn.1.smooth).symm.trans L.isRigidLine.flow_eq)
    obtain ⟨m, hm⟩ := (h4 1 one_pos).exists
    linarith [F.degree_generator n hi, hm.1 j hj]
  obtain ⟨H, _, _, _, Q', e, θ, he, heq, hθ, hθ0, hF⟩ := F.exists_isSmallChange
  obtain ⟨β, hβ, h6⟩ := exists_eventually_isSeen F hη hR hLV.2 (τ := fun n => τ (n + N))
    (fun ε hε => hN.eventually ((h4 ε hε).mono fun _ => And.right)) hsh hl hla h0 hε hE hend hLV.1
    (W := ⋂ q, W' q) (fun h' r' hh hr => (hpass q h' r' (hh.trans (hνν q)) (hr.trans (hνν q))).mono
      (iInter_subset W' q)) hS (hXt.comp hN) h5 (fun n => ⟨hτ _, hτ0 _, hτ1 _⟩) fun {β} hβ =>
      (h1 V (fun _ h => (hV h).1) rfl hA hl hla hη h0 hε hR hE hend L Q' he hθ hθ0 hβ).mono
        fun n hn => ⟨_, form_curveTime L ▸ bound_curveTime L ▸ (hF n).term_eq,
          ⟨hn.1.exists_le, hn.1.follows⟩, hn.2 (c := (F.early n).toChange)
            (c' := (X (n + N)).toChange) (fun y => (heq n y).1) fun y => (heq n y).2⟩
  obtain ⟨n, h6, h7⟩ := (h6.and (hΦ (φ := fun n => φ (n + N)) (hφ.comp fun _ _ h => by
    simpa using h) F (fun n => hX _) (fun ε hε => hN.eventually ((h4 ε hε).mono fun _ => And.right))
      h5 hβ)).exists
  exact h3 (n + N) (h7 _ (h6 (hh' _) (hr' _) (hclock _)))

end DataPath

end FurtherProofs.MonopoleKnot
