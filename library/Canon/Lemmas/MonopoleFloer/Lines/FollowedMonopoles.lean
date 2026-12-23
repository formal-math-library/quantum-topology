/-
Monopoles on moving cylinders that follow curves.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FallingLabels
import Canon.Lemmas.MonopoleFloer.Lines.Following
import Canon.Lemmas.MonopoleFloer.Lines.LimitLabels
import Canon.Lemmas.MonopoleFloer.Lines.MonopolePaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.EndClocks

/-!
# Monopoles on moving cylinders follow curves

Let the perturbation on a cylinder move between those of two data with labels, and let the
trajectories for this perturbation follow curves between two labels.  Then the labels fall along the
monopoles on the cylinder, too.  If two generators belong to these labels, then every monopole that
may be left of those from one generator to the other one follows the curves.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_le_of_isLower`: the labels fall at the ends.
* `FurtherProofs.MonopoleKnot.DataPath.exists_le_of_mem_solutions`: the labels fall.
* `FurtherProofs.MonopoleKnot.DataPath.followsIn_of_followsCurves`: **monopoles follow curves**.
-/

open Filter MonopoleFloer Relation Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SliceDatum LabelledDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0)

section

variable {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a t : ℝ}
  {X : (P.datum t).LabelledDatum lab a} {m : GradedLabel A} {g : X.toChange.datum.CriticalClass}
include hP

/-- A class with the label of `m` has a representative with this label and its degree. -/
theorem exists_mem_of_label_eq (hsh : (P.datum 0).HasShifts lab)
    (h₀ : ∃ x ∈ lab m, IsSmoothField x) (hm : A m.label ≤ a) (hg : X.label g = m.label) :
    ∃ y ∈ lab m, g.IsRepresentedBy y := by
  obtain ⟨y, hy, m', hm'⟩ := X.hasClusters.exists_mem (hg ▸ hm)
  obtain ⟨x₀, hx₀, hx₀s⟩ := h₀
  obtain ⟨γ, hγ, h3⟩ := hsh hm' hx₀ hy.isMonopole.smooth hx₀s
    ((label_eq (X := X) ⟨y, hm', hy⟩).symm.trans hg)
  exact ⟨_, (h3 y hy.isMonopole.smooth).1 hm',
    datum_congr (P := P) rfl (hP t) (fun he u => gaugeField he u γ y) ▸ hy.gaugeField hγ⟩

/-- **The labels fall along chains of trajectories.** -/
theorem exists_le_of_isLower (hlab : IsLabelling (P.datum 0).isLocalFrameOn (P.datum 0).field lab)
    {N : ℕ} {ρ E κ b ε : ℝ} (hρ : 0 ≤ ρ)
    (hk : KeepsLabels (P.datum 0).isLocalFrameOn (P.datum 0).field lab
      (fun _ : Unit => X.perturbation) (fun _ => 1) N ρ E) (hκ : 0 < κ)
    (hl : X.toChange.datum.IsLevelled lab κ b a ε) (hε : ε ≤ 1) (haE : 5 * ((a + 4) / κ) + 2 ≤ E)
    {l : GradedLabel A} (ha : A l.label ≤ a) (hm : m ≤ l) {g' : X.toChange.datum.CriticalClass}
    {k k' : ℤ} (hg : ∃ y ∈ lab m, g.IsRepresentedBy y)
    (h : ReflTransGen X.counted.IsLower (g, k) (g', k')) :
    ∃ m' ≤ m, (∃ z ∈ lab m', g'.IsRepresentedBy z) ∧
      X.degree g' + m'.degree = X.degree g + m.degree - (k - k') := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hlab' : IsLabelling (P.datum t).isLocalFrameOn (P.datum t).field lab :=
    (datum_congr (P := P) rfl (hP t) fun he u => IsLabelling he u lab).mpr hlab
  have hk' : KeepsLabels (P.datum t).isLocalFrameOn (P.datum t).field lab
      (fun _ : Unit => X.perturbation) (fun _ => 1) N ρ E :=
    (datum_congr (P := P) rfl (hP t) fun he u => KeepsLabels he u lab
      (fun _ : Unit => X.perturbation) (fun _ => 1) N ρ E).mpr hk
  have hE : 4 * ((a + 4) / κ) ≤ E := by
    obtain ⟨y, hym, hy⟩ := hg
    obtain ⟨j, hj⟩ := exists_hasFlow
      (zeroPart_mem_symmOps (D := X.toChange.datum) hy.isMonopole.smooth)
    have h1 := (abs_le.1 (hl.abs_sub_le hy.isMonopole.toIsStationary hj hym)).2
    have h2 := hl.neg_two_le hy.isMonopole.toIsStationary hj
    have h3 : A m.label ≤ A l.label := by
      obtain rfl | h := hm
      exacts [le_rfl, h.1.le]
    have : 0 ≤ (a + 4) / κ := div_nonneg (by linarith) hκ.le
    linarith
  exact LabelledDatum.exists_le_of_isLower hlab' ha hκ hl hε hE hk'
    (fun hz hE _ => hk'.exists_le (isBlend_const _ hρ) hz hE) hm hg h

end

variable {s s' : ℝ} {L : TimeLine s s'} {F : (P.line L).Family Unit}
  (hF : F.metric () = 1) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : ∀ v, (P.line L).theory.IsField v → F.term () v =
    (P.datum 0).pathEquiv (0, fun t => p t (((P.datum 0).pathEquiv.symm v).2 t)))
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  (hlab : IsLabelling (P.datum 0).isLocalFrameOn (P.datum 0).field lab)
  (hsh : (P.datum 0).HasShifts lab) {l : Fin 2 → GradedLabel A}
  (h₀ : ∃ x ∈ lab (l 0), IsSmoothField x) (h₂ : (l 0).degree = (l 1).degree + 1) {a : ℝ}
  (h₃ : A (l 0).label ≤ a) {N : ℕ} {ρ E : ℝ} (hρ : 0 ≤ ρ)
  {X : (P.datum s).LabelledDatum lab a} {X' : (P.datum s').LabelledDatum lab a}
  (hk : KeepsLabels (P.datum 0).isLocalFrameOn (P.datum 0).field lab
    (fun _ : Unit => X.perturbation) (fun _ => 1) N ρ E)
  (hk' : KeepsLabels (P.datum 0).isLocalFrameOn (P.datum 0).field lab
    (fun _ : Unit => X'.perturbation) (fun _ => 1) N ρ E) {κ b b' ε : ℝ} (hκ : 0 < κ)
  (hl : X.toChange.datum.IsLevelled lab κ b a ε) (hl' : X'.toChange.datum.IsLevelled lab κ b' a ε)
  (hε : ε ≤ 1) (haE : 5 * ((a + 4) / κ) + 2 ≤ E) {σ : X.toChange.datum.CriticalClass}
  {τ : X'.toChange.datum.CriticalClass} (hσ : X.label σ = (l 0).label) (hσ0 : X.degree σ = 0)
  (hσ1 : ∀ g, X.label g = (l 0).label → g = σ) (hτ : X'.label τ = (l 1).label)
  (hτ0 : X'.degree τ = 0) (hτ1 : ∀ g, X'.label g = (l 1).label → g = τ) {K Q : Type*}
  {T : (ℝ → MonopoleFloer.Field Y) → K → ℝ} {x : Fin 2 → K → ℝ} {c : Q → ℝ → K → ℝ}
  {W : Set ((K → ℝ) × (K → ℝ))} {B : (ℝ → MonopoleFloer.Field Y) → ℝ}
  (h : (P.datum 0).FollowsCurves lab l T x c W B E p)
  (hE : ∀ {z : ℝ → MonopoleFloer.Field Y} {x' y' m k k'},
    IsFlowOn (P.datum 0).isLocalFrameOn (P.datum 0).field p univ z →
    TendsToField (P.frame 0) atBot z x' → TendsToField (P.frame 0) atTop z y' →
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x' →
    IsStationary (P.datum s').isLocalFrameOn (P.datum s').field X'.perturbation y' →
    X.toChange.datum.HasDegree x' k → X'.toChange.datum.HasDegree y' k' → k' ≤ k → m ≤ l 0 →
    x' ∈ lab m → B z ≤ 0 → ∀ a b, a ≤ b →
      ∫ t in a..b, fieldNorm (P.datum 0).frame 0 (timeDeriv 1 z t) ^ 2 ≤ E)
  (hB : (P.line L).theory.IsCondition fun (_ : Unit) v => B ((P.datum 0).pathEquiv.symm v).2)
include hP hF hp hlab hk' h hE hB

/-- **The labels fall along monopoles on a moving cylinder.**  Between two labels the monopoles
follow the curves. -/
theorem exists_le_of_mem_solutions
    (hFc : F.IsCylindrical ((P.toLine L).change X.toChange X'.toChange).ends)
    {g : X.toChange.datum.CriticalClass} {g' : X'.toChange.datum.CriticalClass} {d : ℤ}
    {v : ℝ × Y → PairSpace}
    (hv : let V : (P.line L).Continuation X.counted X'.counted :=
        ((P.toLine L).change X.toChange X'.toChange).ends
      ((), v) ∈ (F.problem fun _ _ => ()).solutions (SpincBundle.Ends.ofDimension V
        (F.problem fun _ _ => ()) (SpincBundle.Continuation.limits g g') d))
    (hd : 0 ≤ d) (hBv : B ((P.datum 0).pathEquiv.symm v).2 ≤ 0) {m : GradedLabel A} (hm : m ≤ l 0)
    (hg : ∃ y ∈ lab m, g.IsRepresentedBy y) :
    ∃ m' ≤ m, (∃ y ∈ lab m', g'.IsRepresentedBy y) ∧
      X'.degree g' + m'.degree = X.degree g + m.degree - d ∧
      ∃ z, (P.line L).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)) ∧
        ∀ {i j}, m = l i → m' = l j →
          B z < 0 ∧ (i = j ∧ (∀ t, (x i, T fun t' => z (t' + t)) ∈ W) ∨
            i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ t, (c q t, T fun t' => z (t' + (σ + t))) ∈ W) := by
  obtain ⟨x₀, hx₀m, hx₀⟩ := hg
  obtain ⟨z, y, hz, hzx, hzy, hy, hzv, hdeg⟩ :=
    exists_isFlowOn_of_mem_solutions hP hF hp hFc hv hx₀
  have hx₀s := hx₀.isMonopole.smooth
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hx₀s)
  have hBz : B z ≤ 0 := by
    have h1 := hB.eq_of_isGaugeEquivalent () hv.1.isField ((P.line L).theory.equivalence.symm hzv)
    simp only [Equiv.symm_apply_apply] at h1
    exact h1.ge.trans hBv
  have hbot := hlab.eventually_mem hz.1 hx₀s hzx hx₀m
  have hEz := hE hz hzx hzy hx₀.isMonopole.toIsStationary hy.isMonopole.toIsStationary hk
    (hdeg k hk) (by omega) hm hx₀m hBz
  obtain ⟨m', hm', htop⟩ := h.exists_le hz hEz hBz hm hbot
  have hym : y ∈ lab m' := hk'.mem_of_tendsToField hlab hz.1
    ((datum_congr (P := P) rfl (hP s') fun he u => IsStationary he u X'.perturbation y).mp
      hy.isMonopole.toIsStationary) hzy htop
  have h1 := X.hasClusters.eq_of_mem hx₀ hk hx₀m
  have h2 := X'.hasClusters.eq_of_mem hy (hdeg k hk) hym
  refine ⟨m', hm', ⟨y, hym, hy⟩, by omega, z, (P.line L).theory.equivalence.symm hzv, ?_⟩
  rintro i j rfl rfl
  exact h.follows hz hEz hBz hbot htop

include hsh h₀ h₂ h₃ hρ hk hκ hl hl' hε haE hσ hσ0 hσ1 hτ hτ0 hτ1

/-- **Monopoles on a moving cylinder follow the curves**, as far as they matter for monopoles of
dimension one between two labels. -/
theorem followsIn_of_followsCurves
    (hT : ∀ t k, (P.line L).theory.IsCondition fun (_ : Unit) v =>
      T (fun t' => ((P.datum 0).pathEquiv.symm v).2 (t' + t)) k)
    (hreg : F.IsRegularOver ((P.toLine L).change X.toChange X'.toChange).ends (fun _ _ => ()) univ
      1) :
    let V : (P.line L).Continuation X.counted X'.counted :=
      ((P.toLine L).change X.toChange X'.toChange).ends
    V.FollowsIn F σ τ (fun t v => T fun t' => ((P.datum 0).pathEquiv.symm v).2 (t' + t)) x c W
      fun v => B ((P.datum 0).pathEquiv.symm v).2 := by
  intro V g g' d v hg hv hBv
  obtain ⟨k, hgσ, hgτ⟩ := hg
  have hσ' := exists_mem_of_label_eq hP hsh h₀ h₃ hσ
  have hd : 0 ≤ d := by
    by_contra! h3
    exact h3.not_ge ((hreg.isRegularTo _).nonneg ⟨hv.1, hv.2.1, subset_closure (mem_univ _)⟩ hv.2.2
      (by omega))
  -- the labels fall along the trajectories
  obtain ⟨m, hm, hgm, h3⟩ :=
    exists_le_of_isLower hP hlab hρ hk hκ hl hε haE h₃ le_rfl hσ' hgσ
  obtain ⟨m', hm', hgm', h4, z, hz, h5⟩ := exists_le_of_mem_solutions hP hF hp hlab hk' h hE hB
    hreg.hasRegularEnds.toIsCylindrical hv hd hBv hm hgm
  obtain ⟨m'', hm'', hτ', h6⟩ :=
    exists_le_of_isLower hP hlab hρ hk' hκ hl' hε haE h₃ (hm'.trans hm) hgm' hgτ
  obtain rfl : m'' = l 1 :=
    GradedLabel.ext ((label_eq (X := X') hτ').symm.trans hτ) (by omega)
  -- no label lies between the two labels
  have h7 {m} (h8 : m ≤ l 0) (h9 : l 1 ≤ m) : ∃ i, m = l i := by
    obtain h8 | h8 := h8
    · exact ⟨0, h8⟩
    · obtain h9 | h9 := h9
      · exact ⟨1, h9.symm⟩
      · omega
  obtain ⟨i, rfl⟩ := h7 hm (hm''.trans hm')
  obtain ⟨j, rfl⟩ := h7 (hm'.trans hm) hm''
  obtain ⟨h8, h9⟩ := h5 rfl rfl
  have h10 := hB.eq_of_isGaugeEquivalent () hv.1.isField hz
  have h11 (t : ℝ) : (T fun t' => z (t' + t)) =
      T fun t' => ((P.datum 0).pathEquiv.symm v).2 (t' + t) := funext fun k => by
    have h9 := (hT t k).eq_of_isGaugeEquivalent () hv.1.isField hz
    simpa only [Equiv.symm_apply_apply] using h9.symm
  simp only [Equiv.symm_apply_apply] at h10
  simp only [h11] at h9
  refine ⟨h10.trans_lt h8, h9.imp (fun h => ⟨i, h.2⟩) fun ⟨h12, h13, h14⟩ => ⟨?_, h14⟩⟩
  subst h12 h13
  obtain rfl := hσ1 g (label_eq hgm)
  obtain rfl := hτ1 g' (label_eq hgm')
  omega

end FurtherProofs.MonopoleKnot.DataPath
