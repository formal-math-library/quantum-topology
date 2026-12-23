/-
The signs of the solutions near a rigid one for moving one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.ClockNumbers
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.GivenEnds

/-!
# The signs of the solutions for lines

Exact one-forms move from one time to another one.  An exact solution of the monopole equations on
this moving cylinder is isolated for given means of its curvature.  Data for monopole Floer homology
near the two one-forms have one solution near it, so the number of these solutions is a sign.  This
is the sign of the linearised equations at the exact solution, times the signs of its ends.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_clockEntries_eq`: **the number of solutions**
  near a rigid one.
* `FurtherProofs.MonopoleKnot.DataPath.exists_eventually_clockEntries_eq`: the number for a line
  that follows a curve.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot FurtherProofs.AdmissibleFloer SpincBundle

section Still

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {l : ℝ → Y → Fin 3 → ℝ} {hl : IsSmoothFunctionFamily l} {u u' : ℝ} {L : TimeLine u u'}

variable (P s hl L) in
/-- The moving cylinder of a path of exact one-forms is the one over the datum. -/
private theorem isIdentification_still :
    (P.datum s).spinc.plus.IsIdentification ((P.exactPath s hl).line L).plus
      (OpenPartialHomeomorph.ofSet (univ : Set (ℝ × Y)) isOpen_univ) :=
  (((P.exactPath s hl).comp L.contDiff).isIdentification_lineSpinors (Q := P) rfl isOpen_univ
    (s := s) fun _ _ => rfl).1

/-- The linearised equations on this cylinder are equations over the datum. -/
private theorem isLinearization_still {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {F : ((P.exactPath s hl).line L).Family Unit} (hF : F.metric () = 1)
    {C : (ℝ × Y → PairSpace) → Φ} {v : ℝ × Y → PairSpace}
    (hv : ((P.exactPath s hl).line L).pairs.IsSmooth v)
    {K : Unit × ((P.exactPath s hl).line L).pairs.jets →L[ℝ]
      Lp PairSpace 2 ((P.exactPath s hl).lineFrame L).volume × Φ}
    (hK : (F.problem fun _ => C).IsLinearization ((), v) K) :
    ({ metric := fun _ => 1, term := F.term, condition := fun _ => C } :
      Problem (P.datum s).spinc.theory Unit Φ).IsLinearization ((), v)
        (identifiedOperator (isIdentification_still P s hl L) rfl rfl K) := by
  refine isLinearization_identifiedOperator (isIdentification_still P s hl L) rfl rfl
    (P := F.problem fun _ => C) ?_ ?_ ?_ hv hK
  · intro _ x
    show (F.metric ()).toFun x = 1
    rw [hF]
    rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ => rfl

end Still

section Exact

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {l : ℝ → Y → Fin 3 → ℝ} {hl : IsSmoothFunctionFamily l} {u u' : ℝ} {L : TimeLine u u'}
  {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y} {ς : (P.datum s).Limit → (P.datum s).Limit →
    BorderFunction (P.datum s).spinc.pairs.jets (Lp PairSpace 2 (P.datum s).metric.cylinder.volume)}
  (hς : (P.datum s).IsLimitLine ς) {σ : (P.datum s).LimitPath → ℤ} (hσ : SliceDatum.IsPathSign ς σ)
  {s₀ s₁ : (P.datum s).Limit} {n₀ : ℤ} (hn : (P.datum s).HasClockSign ς b η s₀ s₁ z n₀)
  (h : (P.datum s).IsRigidLine (fun t => (P.exactPath s hl).form (L.toFun t)) (L.bound + 21) b η x y
    z)
  (h₀ : (P.datum s).IsLimitAt ((P.exactPath s hl).form u) x s₀)
  (h₁ : (P.datum s).IsLimitAt ((P.exactPath s hl).form u') y s₁)
  {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  (Λ : (Fin m → ℝ) ≃L[ℝ] Φ)
include hς hσ hn h h₀ h₁

/-- **The number of solutions near a rigid one** is the sign of the linearised equations with the
clocks. -/
theorem exists_forall_clockEntries_eq : ∃ r₀ > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field E) {ε : ℕ → E × E}
      {θ : ℕ → ℝ → Y → Fin 3 → ℝ} {c c' : ℕ → (P.datum s).Change}
      {hr : ∀ n, (c n).datum.IsRegular} {d : ∀ n, (c n).datum.OrientationData}
      {hr' : ∀ n, (c' n).datum.IsRegular} {d' : ∀ n, (c' n).datum.OrientationData}
      {F : ℕ → ((P.exactPath s hl).line L).Family Unit}
      {a : ∀ n, (c n).datum.CriticalClass} {a' : ∀ n, (c' n).datum.CriticalClass}
      {B : (ℝ → MonopoleFloer.Field Y) → ℝ} {β : ℕ → ℝ},
    let V (n : ℕ) : ((P.exactPath s hl).line L).Continuation ((hr n).counted (d n))
        ((hr' n).counted (d' n)) :=
      (((P.exactPath s hl).toLine L).change (P.onPath hl u (c n)) (P.onPath hl u' (c' n))).ends
    ∀ (hF : ∀ n, (F n).IsCylindrical (V n)), Tendsto ε atTop (𝓝 0) →
    (∀ n, IsSmoothFunctionFamily (θ n) ∧ ∀ t, L.bound + 21 ≤ |t| → θ n t = 0) →
    TendsToPath (P.datum s).frame univ (fun n t => (θ n t, 0)) 0 →
    (∀ n (y : MonopoleFloer.Field (P.datum s).Slice), (c n).perturbation y =
        (((P.exactPath s hl).form u, 0) : MonopoleFloer.Field (P.datum s).Slice) +
          Q.map (ε n).1 y ∧
      (c' n).perturbation y = (((P.exactPath s hl).form u', 0) :
        MonopoleFloer.Field (P.datum s).Slice) + Q.map (ε n).2 y) →
    (∀ n, IsSmallChange (P.exactPath s hl) L Q (ε n) (θ n) (F n)) →
    (∀ r > 0, ∀ᶠ n in atTop, (∃ x', (a n).IsRepresentedBy x' ∧
      IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r x' x) ∧
        ∃ y', (a' n).IsRepresentedBy y' ∧
          IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y' y) →
    (((P.exactPath s hl).line L).theory.IsCondition fun (_ : Unit) v =>
      B ((P.datum s).pathEquiv.symm v).2) →
    (P.datum s).IsPathCondition B → h.IsOnlyIn Q B → B z < 0 → Tendsto β atTop (𝓝 0) →
    ∀ᶠ n in atTop,
    ∀ {η₀ : ℤˣ}, (V n).IsComplexSign η₀ → ∀ {e e' E₀ E₁},
      (c n).IsLimitSign (hr n).hasRegularLines ς ((hr n).counted (d n)).normalSigns.line e →
      (c' n).IsLimitSign (hr' n).hasRegularLines ς ((hr' n).counted (d' n)).normalSigns.line e' →
      (c n).HasEndSign (hr n).hasRegularLines σ e r₀ s₀ (a n) E₀ →
      (c' n).HasEndSign (hr' n).hasRegularLines σ e' r₀ s₁ (a' n) E₁ →
      (V n).clockEntries (hF n) (fun v => Λ ((P.exactPath s hl).clock b η z v))
        (fun v => B ((P.datum s).pathEquiv.symm v).2 - β n) (a n) (a' n) =
          basisSign Λ * η₀ * (E₀ * E₁) * n₀ := by
  have hw : (P.exactPath s hl).form (L.toFun (-(L.bound + 21))) = (P.exactPath s hl).form u :=
    congrArg _ (L.eq_left _ (by linarith))
  have hw' : (P.exactPath s hl).form (L.toFun (L.bound + 21)) = (P.exactPath s hl).form u' :=
    congrArg _ (L.eq_right _ (by linarith))
  have hD : (P.datum s).perturbation = fun _ => (P.form s, 0) := rfl
  obtain ⟨r₀, hr₀, hN⟩ := h.exists_eventually_mul_eq hς hσ hD hn
    ((congrArg (fun w => (P.datum s).IsLimitAt w x s₀) hw).mpr h₀)
    ((congrArg (fun w => (P.datum s).IsLimitAt w y s₁) hw').mpr h₁)
  refine ⟨r₀, hr₀, fun {E} _ _ _ Q ε θ c c' hr d hr' d' F a a' B β => ?_⟩
  intro V hF hε hθ hθ0 hc hs hac hB hB' hzB hBz hβ
  obtain ⟨h', hzB'⟩ := exists_isRigidLine_exactPath h hl 0
  obtain ⟨z', hz, h1⟩ := exists_eventually_isOnlySolution (P := P.exactPath s hl) (fun _ => rfl) Q
    h' Λ hε (hr := hr) (d := d) (hr' := hr') (d' := d') hF hs (fun n => (hθ n).2) hac
      (fun n => (hθ n).1) hθ0 hB hB' (hzB' Q hzB) hBz hβ
  obtain ⟨N, h2⟩ := eventually_atTop.1 h1
  choose x₁ y₁ hx hy hzy hxy using fun n => (h2 (n + N) (Nat.le_add_left N n)).1
  let x' (n : ℕ) : (c (n + N)).datum.Monopole := ⟨x₁ n, (hx n).isGenerator⟩
  let y' (n : ℕ) : (c' (n + N)).datum.Monopole := ⟨y₁ n, (hy n).isGenerator⟩
  have hN' := tendsto_add_atTop_nat N
  have h3 := hN Q (ε := fun n => ε (n + N)) (θ := fun n => θ (n + N)) (c := fun n => c (n + N))
    (c' := fun n => c' (n + N)) (fun n => (hr (n + N)).hasRegularLines)
    (fun n => (hr' (n + N)).hasRegularLines) (x' := x') (y' := y') (z' := fun n => z' (n + N))
    (F := fun n => {
      metric := fun _ => 1
      term := (F (n + N)).term
      condition := fun _ => (P.exactPath s hl).clock b η z })
    (hε.comp hN') (fun n => (hθ _).1) (fun n => (hθ _).2)
    (fun a ha b hb k => (hθ0 a ha b hb k).comp hN')
    (fun n x => (hc (n + N) x).1.trans (congrArg (fun w => (w, 0) + _) hw.symm))
    (fun n x => (hc (n + N) x).2.trans (congrArg (fun w => (w, 0) + _) hw'.symm)) hxy hzy
    (fun r hr => hN'.eventually (hz r hr)) (fun _ => rfl)
    (fun n v hv => (hs (n + N)).term_eq v
      ⟨(isSmooth_line (P := P.exactPath s hl) fun _ => rfl).2 hv.1, hv.2⟩) fun _ _ _ => rfl
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [h3] with n h3
  intro η₀ hη₀ e e' E₀ E₁ he he' hE₀ hE₁
  have hu := (h2 (n + N) (Nat.le_add_left N n)).2.2
  have hC := isCondition_clock (P := P.exactPath s hl) (L := L) (fun _ => rfl)
    (fun i => (h.contDiff_weight i).continuous) h.hasCompactSupport_weight h.contMDiff_test z
  obtain ⟨K, hK, -⟩ := (Problem.isRegular_change_iff
    (P := (F (n + N)).problem fun _ => (P.exactPath s hl).clock b η z)
      (z := ((), (P.datum s).pathEquiv (0, z' (n + N)))) (.refl ℝ Unit) Λ).1 hu.isRegular
  have hG := (hs (n + N)).metric_eq_one
  obtain ⟨-, h4, h5⟩ := h3 _ (isLinearization_still hG hu.isSolution.isField.1 hK)
  have h6 := h5 he.smul he'.smul (((x' n).isRepresentedBy.eq (hx n)).symm ▸ hE₀)
    (((y' n).isRepresentedBy.eq (hy n)).symm ▸ hE₁)
  refine (hη₀.clockEntries_eq (isIdentification_still P s _ L) rfl rfl (r := L.bound + 20)
    (r' := L.bound + 20) ?_ ?_ hς he he' _ hG (Λ := Λ) (x := x' n) (y := y' n) (hx n) (hy n) hC hu
      ?_ hK h4).trans ?_
  · exact fun p _ => Prod.ext
      (show p.1 + -1 * 20 + -1 * L.bound = p.1 + -1 * (L.bound + 20) by ring) rfl
  · exact fun p _ => Prod.ext
      (show p.1 + 1 * 20 + 1 * L.bound = p.1 + 1 * (L.bound + 20) by ring) rfl
  · have h7 := (isAsymptotic_of_isPerturbedLine (P := P.exactPath s hl) (L := L)
      (c := P.onPath _ _ (c (n + N))) (c' := P.onPath _ _ (c' (n + N))) (W := V (n + N))
      (fun _ => rfl) (SpincBundle.Ends.isShift_late _ _) (hF (n + N)) (hs (n + N)) (hxy n) (hzy n)
      ((hr (n + N)).isNondegenerate (hx n).isMonopole)
      ((hr' (n + N)).isNondegenerate (hy n).isMonopole)).2
    exact IsAsymptotic.mem_near (W := V (n + N)) ((congrArg (IsAsymptotic (Ends.toEnd _) _)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mpr h7)
  · linear_combination (basisSign Λ * η₀) * h6

end Exact

section Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)
  (hη : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) (hR : 0 < R)
  (hJ : ∑ j ∈ J, ((P.datum s).curvatureMeans ρ η L.path j - c q 0 j) ^ 2 < r)
  {ς : (P.datum s).Limit → (P.datum s).Limit → BorderFunction (P.datum s).spinc.pairs.jets
    (Lp PairSpace 2 (P.datum s).metric.cylinder.volume)} (hς : (P.datum s).IsLimitLine ς)
  {σ : (P.datum s).LimitPath → ℤ} (hσ : SliceDatum.IsPathSign ς σ) {s₀ s₁ : (P.datum s).Limit}
  (h₀ : (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time)))
    L.left s₀)
  (h₁ : (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn ξ₁) L.right s₁) {n₀ : ℤ}
  (hn : (P.datum s).HasClockSign ς (fun _ : Fin 1 => (ρ k).1) (fun _ => η k) s₀ s₁ L.path n₀)
include hη hR hJ hς hσ h₀ h₁ hn

/-- **The number of solutions for a line** that follows a curve is the sign of the linearised
equations with its clock, times the signs of the two generators. -/
theorem exists_eventually_clockEntries_eq : ∃ r₀ > 0,
    ∀ {X : ℕ → (P.datum s).LabelledDatum lab a} (S : CurveEquations L X)
      {τ : ∀ n, (X n).toChange.datum.CriticalClass},
    (∀ r > 0, ∀ᶠ n in atTop, ∃ y, (τ n).IsRepresentedBy y ∧
      IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y L.right) → ∀ᶠ n in atTop,
    let V := curveEnds L (S.early n) (X n)
    let T (v : ℝ × Y → PairSpace) :=
      (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2
    let e₀ := (P.datum s).curvatureMeans ρ η L.path k
    let b v := jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r)
      (fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2)
    ∀ {η₀ : ℤˣ}, V.IsComplexSign η₀ → ∀ {e e' E₀ E₁},
      (S.early n).toChange.IsLimitSign (S.early n).isRegular.hasRegularLines ς
        (S.early n).counted.normalSigns.line e →
      (X n).toChange.IsLimitSign (X n).isRegular.hasRegularLines ς
        (X n).counted.normalSigns.line e' →
      (S.early n).toChange.HasEndSign (S.early n).isRegular.hasRegularLines σ e r₀ s₀
        (S.generator n) E₀ →
      (X n).toChange.HasEndSign (X n).isRegular.hasRegularLines σ e' r₀ s₁ (τ n) E₁ →
      V.clockEntries (S.isRegularOver n).hasRegularEnds.toIsCylindrical (fun v => T v k - e₀) b
        (S.generator n) (τ n) =
          basisSign (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ) * η₀ * (E₀ * E₁) * n₀ := by
  obtain ⟨hL, hL'⟩ := exists_isRigidLine_curvePath L
  have hw : (curvePath L).form (-(L.time + 1)) =
      exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time)) :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (L.eq_left (by linarith))
  have hw' : (curvePath L).form (L.time + 1) = exactForm (P.datum s).isLocalFrameOn ξ₁ :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (L.eq_right (by linarith))
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_clockEntries_eq (P := P) (L := curveTime L) hς hσ hn hL
    (hw ▸ h₀) (hw' ▸ h₁) (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  refine ⟨r₀, hr₀, fun {X} S τ hτ => ?_⟩
  obtain ⟨H, _, _, _, Q', e, θ, he, hc, hθ, hθ0, hF⟩ := S.exists_isSmallChange
  have h2 := h1 Q' (c := fun n => (S.early n).toChange) (c' := fun n => (X n).toChange)
    (hr := fun n => (S.early n).isRegular) (d := fun n => (S.early n).orientation)
    (hr' := fun n => (X n).isRegular) (d' := fun n => (X n).orientation)
    (a := S.generator) (a' := τ) (β := fun _ => 0)
    (fun n => (S.isRegularOver n).hasRegularEnds.toIsCylindrical) he
    (fun n => ⟨(hθ n).1, fun t ht => (hθ n).2 t ((bound_curveTime L).symm.trans_le ht)⟩) hθ0
    (by rw [hw, hw']; exact hc) hF (fun r hr => (S.eventually_isNearPair r hr).and (hτ r hr))
    (isCondition_jointRegion L hη) (isPathCondition_jointRegion L hη)
    (hL' Q' (isOnlyIn_jointRegion L Q')) (jointRegion_path_neg L hR hJ) tendsto_const_nhds
  simp only [sub_zero] at h2
  exact h2

end Line

end FurtherProofs.MonopoleKnot.DataPath
