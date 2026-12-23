/-
Chains of monopoles in a region that are cycles of a cluster.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CurveClocks
import Canon.Lemmas.MonopoleFloer.Lines.FollowedMonopoles

/-!
# Monopoles that begin with a label

Monopoles on a moving cylinder follow curves between two labels, and labels do not rise along them.
We count those in a region which begin with the single generator of the first label.  The part of
this chain with the same label is a cycle, up to smaller labels, and clocks on the trajectories to
the generator of the second label only see this part.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_cycle_of_followsCurves`
-/

open Filter Finsupp Module MonopoleFloer Set
open FurtherProofs.AdmissibleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SliceDatum LabelledDatum

/-- The other generators of a chain do not count. -/
private theorem mapOfMatrix_filter_apply {α : Type*} [Finite α] {f : α → α → ℤ} {v : α →₀ ℤ} {y : α}
    {p : α → Prop} [DecidablePred p] (h : ∀ x, v x ≠ 0 → f x y ≠ 0 → p x) :
    mapOfMatrix f (v.filter p) y = mapOfMatrix f v y := by
  have := Fintype.ofFinite α
  rw [mapOfMatrix_apply, mapOfMatrix_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x
  · rw [filter_apply_pos _ _ hx]
  · rw [filter_apply_neg _ _ hx, zero_mul]
    by_contra h1
    exact hx (h x (left_ne_zero_of_mul (Ne.symm h1)) (right_ne_zero_of_mul (Ne.symm h1)))

/-- The numbers of monopoles in a region come from monopoles of dimension zero. -/
theorem SpincBundle.Continuation.exists_mem_solutions {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
    {N N' : CountedDatum} {V : S.Continuation N N'} {P : S.Family Unit} {hP : P.IsCylindrical V}
    {b : (M → PairSpace) → ℝ} {s : N.CriticalClass} {t : N'.CriticalClass}
    (hst : V.clockEntries hP (fun _ => ()) b s t ≠ 0) :
    ∃ v, ((), v) ∈ (P.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (P.problem fun _ _ => ()) (limits s t) 0) ∧ b v < 0 := by
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hst (finsum_eq_zero_of_forall_eq_zero h)
  exact ⟨c.out.1.2, ⟨c.out.2.1, c.out.2.2.1, by_contra fun h => hc (if_neg fun hr =>
    h hr.hasDimension)⟩, c.out.2.2.2⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {L : TimeLine s s'} {F : (P.line L).Family Unit}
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
include hP hF hp hlab hsh h₀ h₂ h₃ hρ hk hk' hκ hl hl' hε haE hσ hσ0 hσ1 hτ hτ0 hτ1 h hE hB

/-- **The monopoles that begin with the first label** form a chain whose part in the cluster of this
label is a cycle, up to smaller labels. -/
theorem exists_cycle_of_followsCurves :
    let V : (P.line L).Continuation X.counted X'.counted :=
      ((P.toLine L).change X.toChange X'.toChange).ends
    let e (v : ℝ × Y → PairSpace) := B ((P.datum 0).pathEquiv.symm v).2
    ∀ hV : V.IsRegion F e,
      let g := mapOfMatrix (V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical
        (fun _ => ()) e) (single σ 1)
      ∃ z : X'.toChange.datum.CriticalClass →₀ ℤ,
        (∀ t, z t ≠ 0 → X'.label t = (l 0).label ∧ X'.degree t = 0) ∧
        (∀ t, X'.label t = (l 0).label → X'.counted.differential z t = 0 ∧ z t = g t) ∧
        ∀ {H b}, X'.counted.IsClock H b →
          X'.clockNumber H b (l 0).label τ z = mapOfMatrix (X'.counted.clockEntries H b) g τ := by
  intro V e hV g
  have hVs := hV.isRegularOver.hasRegularEnds.toHasRegularSlices
  have : Finite X.toChange.datum.CriticalClass := X.isRegular.finite_criticalClass
  have : Finite X'.toChange.datum.CriticalClass := X'.isRegular.finite_criticalClass
  have : Finite X'.counted.CriticalClass := X'.isRegular.finite_criticalClass
  have hσ' := exists_mem_of_label_eq hP hsh h₀ h₃ hσ
  have key {m} (hm : m ≤ l 0) {s t d v} (hs) (hv) (hd) (he) :=
    exists_le_of_mem_solutions (g := s) (g' := t) (d := d) (v := v) hP hF hp hlab hk' h hE hB
      hVs.toIsCylindrical hv hd he hm hs
  have heq {m : GradedLabel A} (hm : m ≤ l 0) (h : m.label = (l 0).label) : m = l 0 := by
    obtain rfl | h1 := hm
    exacts [rfl, (h1.1.ne (congrArg A h)).elim]
  -- the labels of the chain
  have hg {t} (ht : g t ≠ 0) : ∃ m ≤ l 0, (∃ y ∈ lab m, t.IsRepresentedBy y) ∧
      X'.degree t + m.degree = (l 0).degree := by
    obtain ⟨v, hv, hev⟩ := SpincBundle.Continuation.exists_mem_solutions
      (((mapOfMatrix_single_apply _ σ 1 t).trans (one_mul _)).symm.trans_ne ht)
    obtain ⟨m, hm, h1, h2, -⟩ := key le_rfl hσ' hv le_rfl hev.le
    exact ⟨m, hm, h1, by omega⟩
  -- trajectories of index one
  have hflow {m} (hm : m ≤ l 0) {t t' : X'.toChange.datum.CriticalClass}
      (ht : ∃ y ∈ lab m, t.IsRepresentedBy y) (h1 : ∃ x y w, t.IsRepresentedBy x ∧
        t'.IsRepresentedBy y ∧ IsFlowLine (P.datum s').isLocalFrameOn (P.datum s').field
          X'.perturbation x y w ∧ X'.toChange.datum.flow x y = 1) :=
    exists_le_of_isLower (k := 1) (k' := 0) hP hlab hρ hk' hκ hl' hε haE h₃ hm ht (.single h1)
  classical
  let z := g.filter fun t => X'.label t = (l 0).label
  have hz {t} (ht : z t ≠ 0) : X'.label t = (l 0).label ∧ X'.degree t = 0 := by
    have h1 : X'.label t = (l 0).label := by_contra fun h => ht (filter_apply_neg _ _ h)
    obtain ⟨m, hm, h2, h3⟩ := hg ((filter_apply_pos _ g h1).symm.trans_ne ht)
    obtain rfl := heq hm ((label_eq h2).symm.trans h1)
    exact ⟨h1, by omega⟩
  refine ⟨z, fun t => hz, fun t ht => ?_, fun {H b} hH => ?_⟩
  · have h1 : X'.counted.differential z t = X'.counted.differential g t :=
      mapOfMatrix_filter_apply fun s hs hst => by
        obtain ⟨m, hm, h1, -⟩ := hg hs
        obtain ⟨m', hm', h2, -⟩ := hflow hm h1 (exists_isFlowLine_of_differential
          (((mapOfMatrix_single_apply _ s 1 t).trans (one_mul _)).trans_ne hst))
        obtain rfl := heq (hm'.trans hm) ((label_eq h2).symm.trans ht)
        exact (label_eq h1).trans (congrArg _ (hm.antisymm hm'))
    have h2 := hV.differential_comp_clockEntries (by simp) (s := σ) (t := t) fun u hu => by
      obtain ⟨m, hm, h2, -, w, h3, h4⟩ := key le_rfl hσ'
        (SpincBundle.Ends.mem_solutions_of_eq_zero { hVs with isCondition := hV.isCondition } hVs
          ⟨rfl, rfl⟩ hu (by simp [finrank_zero_of_subsingleton (M := Unit)]) rfl) zero_le_one
            hu.1.condition_eq_zero.le
      have h5 := hB.eq_of_isGaugeEquivalent () hu.1.isField h3
      simp only [Equiv.symm_apply_apply] at h5
      exact (h4 (i := 0) (j := 0) rfl (heq hm ((label_eq h2).symm.trans ht))).1.ne
        (h5.symm.trans hu.1.condition_eq_zero)
    refine ⟨h1.trans (h2.trans ?_), filter_apply_pos _ _ ht⟩
    by_contra h3
    have : Fintype X.counted.CriticalClass := Fintype.ofFinite X.toChange.datum.CriticalClass
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((mapOfMatrix_apply ..).symm.trans_ne h3)
    obtain ⟨m, hm, h4, h5⟩ := exists_le_of_isLower (k := 1) (k' := 0) hP hlab hρ hk hκ hl hε haE h₃
      le_rfl hσ' (.single (exists_isFlowLine_of_differential (left_ne_zero_of_mul hs)))
    obtain ⟨v, hv, hev⟩ := SpincBundle.Continuation.exists_mem_solutions (right_ne_zero_of_mul hs)
    obtain ⟨m', hm', h6, -⟩ := key hm h4 hv le_rfl hev.le
    obtain rfl := heq (hm'.trans hm) ((label_eq h6).symm.trans ht)
    obtain rfl := hm.antisymm hm'
    obtain rfl := hσ1 s (label_eq h4)
    omega
  · refine (clockNumber_eq fun t ht _ => hz ht).trans (mapOfMatrix_filter_apply fun s hs hst => ?_)
    obtain ⟨m, hm, h1, h2⟩ := hg hs
    obtain ⟨m', hm', h3, h4⟩ := hflow hm h1 (hH.exists_isFlowLine hst)
    have h5 : m' = l 1 := GradedLabel.ext ((label_eq h3).symm.trans hτ) (by omega)
    obtain rfl | h6 := hm
    · exact label_eq h1
    obtain rfl | h7 := hm'
    · obtain rfl := hτ1 s ((label_eq h1).trans (congrArg _ h5))
      omega
    · omega

end DataPath

end FurtherProofs.MonopoleKnot
