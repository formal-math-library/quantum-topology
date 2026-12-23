/-
A clock on a moving cylinder sees a cycle of the late data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterCycles
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxCondition

/-!
# Clocks on moving cylinders

The monopoles on a moving cylinder that begin with the first label give a cycle of the late data.
Means of the curvature are clocks on the cylinder and on its late end.  The number of monopoles with
the clock on the cylinder is that of trajectories from this cycle with the clock on the end, up to a
universal sign.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.FollowsBetween F X X' l T x c W E B`: the trajectories of
  the equations `F` follow curves.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isCondition_curvatureMeans`: means of the curvature at a
  moving time.
* `FurtherProofs.MonopoleKnot.DataPath.exists_cycle_of_followsBetween`: the cycle of a clock.
-/

open Filter Finsupp MeasureTheory MonopoleFloer Set
open FurtherProofs.AdmissibleFloer SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The pairs at a time are known from the field at this time. -/
private theorem SliceDatum.pathEquiv_symm_congr (D : SliceDatum) {u v : ℝ × D.Slice → PairSpace}
    {t : ℝ} (h : ∀ y, u (t, y) = v (t, y)) : (D.pathEquiv.symm u).2 t = (D.pathEquiv.symm v).2 t :=
  (D.neck.time_slice_eq (u := u) (c := (D.pathEquiv.symm v).1) (z := (D.pathEquiv.symm v).2)
    fun y => (h y).trans (congrFun (D.pathEquiv.apply_symm_apply v) (t, y)).symm).2

/-- Means with weights of bounded support see bounded times only. -/
private theorem SliceDatum.curvatureMeans_congr {D : SliceDatum} {κ : Type*} {w : κ → Weight}
    {η : κ → D.Slice → Fin 3 → ℝ} {j : κ} {S : ℝ} (hS : ∀ t, S < |t| → (w j).1 t = 0)
    {z z' : ℝ → MonopoleFloer.Field D.Slice} (h : ∀ t, |t| ≤ S → z t = z' t) :
    D.curvatureMeans w η z j = D.curvatureMeans w η z' j := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  rcases le_or_gt |t| S with ht | ht
  · simp only [h t ht]
  · simp only [hS t ht, zero_mul]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'}

/-- **Means of the curvature at a moving time** are conditions. -/
theorem isCondition_curvatureMeans (hP : ∀ t, P.frame t = P.frame 0) {Λ κ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {w : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {j : κ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : Bornology.IsBounded (range φ)) :
    (P.line L).theory.IsCondition fun l v => (P.datum 0).curvatureMeans w η
      (fun t => ((P.datum 0).pathEquiv.symm v).2 (t + φ l)) j := by
  obtain ⟨R, hR⟩ := (w j).2.2.isCompact.isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := hb.exists_norm_le
  have h := isCondition_curvatureFlux hP (L := L) (α := fun l t => (w j).1 (t - φ l) • η j)
    (R := R + R' + 1) ?_ fun l t ht => ?_
  · convert h using 3 with l v
    refine Eq.trans ?_ (curvatureFlux_smul _ _ _ _ _).symm
    refine Eq.trans ?_ (integral_add_right_eq_self _ (φ l))
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [add_sub_cancel_right]
  · have h1 : ContDiff ℝ ∞ fun p : Λ × ℝ => (w j).1 (p.2 - φ p.1) := (w j).2.1.comp (by fun_prop)
    exact (h1.contMDiff.comp contMDiff_fst).smul (hη.comp contMDiff_snd)
  · have h2 : (w j).1 (t - φ l) = 0 := by_contra fun h2 => by
      have h3 := hR _ (subset_tsupport _ h2)
      have h4 := hR' _ (mem_range_self l)
      rw [Real.norm_eq_abs] at h3 h4
      linarith [abs_sub_abs_le_abs_sub t (φ l)]
    simp only [h2, zero_smul]

/-- In the region `B ≤ 0` the trajectories of the equations `F` follow the curves.  Those from
monopoles of `X` to monopoles of `X'` of no larger degree have energy at most `E`. -/
def FollowsBetween {Λ K Q : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {a : ℝ} (F : (P.line L).Family Unit) (X : (P.datum s).LabelledDatum lab a)
    (X' : (P.datum s').LabelledDatum lab a) (l : Fin 2 → GradedLabel A)
    (T : (ℝ → MonopoleFloer.Field Y) → K → ℝ) (x : Fin 2 → K → ℝ) (c : Q → ℝ → K → ℝ)
    (W : Set ((K → ℝ) × (K → ℝ))) (E : ℝ) (B : (ℝ → MonopoleFloer.Field Y) → ℝ) : Prop :=
  ∃ p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y,
    (∀ v, (P.line L).theory.IsField v → F.term () v =
      (P.datum 0).pathEquiv (0, fun t => p t (((P.datum 0).pathEquiv.symm v).2 t))) ∧
    (P.datum 0).FollowsCurves lab l T x c W B E p ∧
    ∀ {z x' y' m k k'}, IsFlowOn (P.datum 0).isLocalFrameOn (P.datum 0).field p univ z →
      TendsToField (P.datum 0).frame atBot z x' → TendsToField (P.datum 0).frame atTop z y' →
      IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x' →
      IsStationary (P.datum s').isLocalFrameOn (P.datum s').field X'.perturbation y' →
      X.toChange.datum.HasDegree x' k → X'.toChange.datum.HasDegree y' k' → k' ≤ k → m ≤ l 0 →
      x' ∈ lab m → B z ≤ 0 → ∀ a b, a ≤ b →
        ∫ t in a..b, fieldNorm (P.datum 0).frame 0 (timeDeriv 1 z t) ^ 2 ≤ E

open SpincBundle in
/-- **The cycle of a clock.** The monopoles on the moving cylinder that begin with the first label
form a chain. Its part in the cluster of this label is a cycle, up to smaller labels. The number of
trajectories from this cycle with the clock on the late end is the number of monopoles with the
clock on the moving cylinder, up to a universal sign. -/
theorem exists_cycle_of_followsBetween (hP : ∀ t, P.frame t = P.frame 0)
    {F : (P.line L).Family Unit} (hF : F.metric () = 1) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    (hlab : IsLabelling (P.datum 0).isLocalFrameOn (P.datum 0).field lab)
    (hsh : (P.datum 0).HasShifts lab) {l : Fin 2 → GradedLabel A}
    (h₀ : ∃ x ∈ lab (l 0), IsSmoothField x) (h₂ : (l 0).degree = (l 1).degree + 1) {a : ℝ}
    (h₃ : A (l 0).label ≤ a) {E : ℝ} {X : (P.datum s).LabelledDatum lab a}
    {X' : (P.datum s').LabelledDatum lab a}
    (hk : KeepsLabels (P.datum 0).isLocalFrameOn (P.datum 0).field lab
      (fun _ : Unit => X.perturbation) (fun _ => 1) 0 0 E)
    (hk' : KeepsLabels (P.datum 0).isLocalFrameOn (P.datum 0).field lab
      (fun _ : Unit => X'.perturbation) (fun _ => 1) 0 0 E) {κ b b' : ℝ} (hκ : 0 < κ)
    (hl : X.toChange.datum.IsLevelled lab κ b a 1) (hl' : X'.toChange.datum.IsLevelled lab κ b' a 1)
    (haE : 5 * ((a + 4) / κ) + 2 ≤ E) {σ : X.toChange.datum.CriticalClass}
    {τ : X'.toChange.datum.CriticalClass} (hσ : X.label σ = (l 0).label) (hσ0 : X.degree σ = 0)
    (hσ1 : ∀ g, X.label g = (l 0).label → g = σ) (hτ : X'.label τ = (l 1).label)
    (hτ0 : X'.degree τ = 0) (hτ1 : ∀ g, X'.label g = (l 1).label → g = τ) {K Q : Type*}
    {w : K → Weight} {η : K → Y → Fin 3 → ℝ} {x : Fin 2 → K → ℝ} {c : Q → ℝ → K → ℝ}
    {W : Set ((K → ℝ) × (K → ℝ))} {B : (ℝ → MonopoleFloer.Field Y) → ℝ} {β : ℝ}
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, FollowsBetween F X X' l ((P.datum 0).curvatureMeans w η) x c W E
      fun z => B z - θ * β)
    (hB : (P.line L).theory.IsCondition fun (_ : Unit) v => B ((P.datum 0).pathEquiv.symm v).2)
    (hη : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) {δ : K → K} {J : Finset K} {k : K} {q : Q}
    {r ν : ℝ} (hpass : ∀ h r', |h - c q 0 k| < ν → |r' - r| < ν →
      IsPassage δ (range x) c W q k h fun y => ∑ j ∈ J, (y j - c q 0 j) ^ 2 - r')
    {S : ℝ} (hS : ∀ j ∈ insert k (J : Set K), ∀ t, S < |t| → (w j).1 t = 0) {e e₀ r' : ℝ}
    (he : |e - c q 0 k| < ν) (he₀ : |e₀ - c q 0 k| < ν) (hr' : |r' - r| < ν) :
    let V : (P.line L).Continuation X.counted X'.counted :=
      ((P.toLine L).change X.toChange X'.toChange).ends
    let T (v : ℝ × Y → PairSpace) := (P.datum 0).curvatureMeans w η ((P.datum 0).pathEquiv.symm v).2
    let B' (v : ℝ × Y → PairSpace) := B ((P.datum 0).pathEquiv.symm v).2
    let b v := jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r) (B' v)
    let G (v : ℝ × X'.toChange.datum.Slice → PairSpace) := (P.datum 0).curvatureMeans w η fun t =>
      (X'.counted.pathEquiv.symm v).2 (t + S)
    let H v := G v k - e
    let b' v := ∑ j ∈ J, (G v j - c q 0 j) ^ 2 - r'
    ∀ (hV : V.IsRegion F fun v => B' v - β), F.HasRoom V →
      (∀ v, ((), v) ∈ (F.problem fun _ v => T v k - e₀).solutions
        (Ends.ofDimension V (F.problem fun _ v => T v k - e₀) (Continuation.limits σ τ) 0) →
          b v < 0 → (F.problem fun _ v => T v k - e₀).IsRegular ((), v)) →
      X'.counted.IsClock H b' → ∃ z, (∀ g, z g ≠ 0 → X'.label g = (l 0).label) ∧
        (∀ g, X'.label g = (l 0).label → X'.counted.differential z g = 0 ∧
          z g = mapOfMatrix (V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical
            (fun _ => ()) fun v => B' v - β) (single σ 1) g) ∧
          V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical (fun v => T v k - e₀) b
            σ τ = Continuation.lateClockSign * X'.clockNumber H b' (l 0).label τ z := by
  intro V T B' b G H b' hV hFV hreg hclock
  have hB1 (θ : ℝ) : (P.line L).theory.IsCondition fun (_ : Unit) v => B' v - θ * β :=
    hB.comp (f := fun y => y.2 - θ * β) (by fun_prop)
  obtain ⟨p, hp, h4, h5⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul] at h4 h5
  obtain ⟨z, h6, h7, h8⟩ := exists_cycle_of_followsCurves hP hF hp hlab hsh h₀ h₂ h₃ le_rfl hk hk'
    hκ hl hl' le_rfl haE hσ hσ0 hσ1 hτ hτ0 hτ1 h4 h5 (by simpa only [one_mul] using hB1 1) hV
  refine ⟨z, fun g hg => (h6 g hg).1, h7, ?_⟩
  rw [h8 hclock]
  have h9 (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : V.FollowsIn F σ τ (fun t v =>
      (P.datum 0).curvatureMeans w η fun t' => ((P.datum 0).pathEquiv.symm v).2 (t' + t)) x c W
        fun v => B' v - θ * β := by
    obtain ⟨p, hp, h4, h5⟩ := h θ hθ
    exact followsIn_of_followsCurves hP hF hp hlab hsh h₀ h₂ h₃ le_rfl hk hk' hκ hl hl' le_rfl haE
      hσ hσ0 hσ1 hτ hτ0 hτ1 h4 h5 (hB1 θ) (fun t j => isCondition_curvatureMeans hP (hη j)
        contDiff_const (by simp)) hV.isRegularOver
  -- the means at a time of the late end
  let R := S + L.bound + 20
  let f (τ : ℝ) (v : ℝ × Y → PairSpace) := (P.datum 0).curvatureMeans w η fun t =>
    ((P.datum 0).pathEquiv.symm v).2 (t + (τ + R))
  have hf : f (-R) = T := by simp [f, T]
  have h10 : ∀ τ > 0, ∀ (v : ℝ × Y → PairSpace) (u : ℝ × X'.counted.Slice → PairSpace),
      (∀ p : ℝ × X'.counted.Slice, 0 ≤ p.1 →
        v ((Ends.toEnd V (.inr ())).map (p.1 + τ, p.2)) = u p) →
          ∀ j ∈ insert k (J : Set K), f τ v j = G u j := by
    intro τ hτ v u hu j hj
    refine SliceDatum.curvatureMeans_congr (hS j hj) fun t ht => ?_
    have h12 : X'.counted.pathEquiv = (P.datum 0).pathEquiv := P.pathEquiv_datum rfl s' 0
    have h13 := congrFun (congrArg Prod.snd
      ((P.datum 0).pathEquiv_symm_translate v (L.bound + (τ + 20)))) (t + S)
    rw [show t + (τ + R) = t + S + (L.bound + (τ + 20)) by ring, h12]
    refine h13.symm.trans ((P.datum 0).pathEquiv_symm_congr fun y => ?_)
    have h14 : 0 ≤ t + S := by linarith [neg_le_of_abs_le ht]
    refine Eq.trans (congrArg v ?_) (hu (t + S, y) h14)
    refine Eq.trans ?_ (((P.toLine L).change X.toChange X'.toChange).map_inr (t + S + τ + 1 * 20) y
      (by linarith)).symm
    exact Prod.ext (show t + S + (L.bound + (τ + 20)) = L.bound + (t + S + τ + 1 * 20) by ring) rfl
  have h11 : ∀ θ ∈ Icc (0 : ℝ) 1, V.FollowsIn F σ τ f x c W fun v => B' v - β - θ * -β := by
    intro θ hθ a a' d v h1 h2 h3
    have h4 : B' v - β - θ * -β = B' v - (1 - θ) * β := by ring
    obtain ⟨h5, h6⟩ := h9 (1 - θ) (Icc.mem_iff_one_sub_mem.1 hθ) h1 h2 (h4.ge.trans h3)
    refine ⟨h4.trans_lt h5, h6.imp (fun ⟨i, h6⟩ => ⟨i, fun τ => h6 _⟩) fun ⟨hd, q, σ, h6⟩ =>
      ⟨hd, q, σ - R, fun τ => ?_⟩⟩
    have h7 : σ - R + τ + R = σ + τ := by ring
    simpa only [f, h7] using h6 τ
  have h12 : ∀ {φ : Unit × ℝ → ℝ}, ContDiff ℝ ∞ φ → Bornology.IsBounded (range φ) → ∀ j,
      (P.line L).theory.IsCondition fun l v => f (φ l) v j := fun {φ} hφ hb j =>
    isCondition_curvatureMeans hP (φ := fun l => φ l + R) (hη j) (by fun_prop)
      ((hb.add Bornology.isBounded_singleton).subset (range_subset_iff.2 fun l =>
        Set.add_mem_add (mem_range_self l) (mem_singleton R)))
  have h13 := hV.clockEntries_eq_mul (by simp) hFV (f := f) h12 (g := G) (J := J) (k := k)
    h10 (δ := δ) (x := x) (c := c) (W := W) (q := q) (r := r) (ν := ν) hpass (s := σ) (t := τ)
    (β := -β) h11 (h := e) (h₀ := e₀) (r' := r') (τ₀ := -R) he he₀ hr' hclock (by
      simpa only [hf, sub_neg_eq_add, sub_add_cancel] using hreg)
  simp only [hf, sub_neg_eq_add, sub_add_cancel] at h13
  exact h13

end DataPath

end FurtherProofs.MonopoleKnot
