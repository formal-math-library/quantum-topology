/-
The ends of official solutions near a rigid path.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPerturbations
import Canon.Lemmas.SeibergWitten.VortexSurface.OneMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallChange

/-!
# The ends of solutions near a rigid path

On a moving cylinder whose metric does not change we consider paths that solve the equations with
small further terms. If they are near a rigid path, then their ends are in the classes of monopoles
near the ends of this path.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isNearPair`: the ends are near those of the
  rigid path.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_isRepresentedBy`: their classes.
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {D : SliceDatum} {l : Filter ℝ} [l.NeBot] {z : ℝ → MonopoleFloer.Field D.Slice}
  {x : MonopoleFloer.Field D.Slice} {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  {x' : ℕ → MonopoleFloer.Field D.Slice}

/-- The ends of paths near a path are near its ends. -/
theorem SliceDatum.eventually_isNearPair (hz : IsSmoothFamily z) (hx : IsSmoothField x)
    (hzx : TendsToField D.frame l z x) (hz' : ∀ n, IsSmoothFamily (z' n))
    (hx' : ∀ n, IsSmoothField (x' n)) (hzx' : ∀ n, TendsToField D.frame l (z' n) (x' n))
    (h : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' n) x := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hV := Real.sqrt_nonneg ((frameVolume D.frame).real univ)
  set V := √((frameVolume D.frame).real univ)
  have h1 {ρ : ℝ} {y y' : MonopoleFloer.Field D.Slice} (h : fieldNorm D.frame 0 (y - y') ≤ ρ) :
      IsNearPair he D.field 0 ρ y y' :=
    ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
  filter_upwards [h (r / (4 * (V + 1))) (by positivity)] with n ⟨γ, hγ, h⟩
  obtain ⟨t, h2, h3⟩ := ((((tendsToField_iff he (isSmoothField_slice (hz' n)) (hx' n)).1
    (hzx' n) 0).eventually_le_const (by positivity : 0 < r / 4)).and
      (((tendsToField_iff he (isSmoothField_slice hz) hx).1 hzx 0).eventually_le_const
        (by positivity : 0 < r / 4))).exists
  have hg : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (h t q).1⟩
  have hzs := isSmoothField_slice hz t
  have hzs' := isSmoothField_slice (hz' n) t
  have hgs := isSmoothField_gaugeField hn hg hzs'
  have h4 : IsNearPair he D.field 0 (r / 2) (z' n t) (z t) := ⟨_, hg,
    (fieldNorm_zero_le_of_forall_norm_le ⟨hgs.1.sub hzs.1, hgs.2.sub hzs.2⟩ (by positivity)
      fun q => (h t q).2.2).trans (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith)⟩
  exact (IsNearPair.trans hu hu0 ((IsNearPair.trans hu hu0 (h1 h2) h4 hzs' (hx' n) hzs).symm hu hu0
    (hx' n) hzs) (h1 h3) hzs (hx' n) hx).mono le_rfl (by linarith)


namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0)
include hP

/-- The frames are the same at all times. -/
private theorem rec_datum (t : ℝ) {p : (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) →
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : Y) → TangentSpace (𝓡 3) y) → Prop}
    (h : p (P.frame 0) (P.datum 0).isLocalFrameOn (P.datum 0).field) :
    p (P.frame t) (P.datum t).isLocalFrameOn (P.datum t).field := by
  have h1 {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (h : e' = e)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (h0 : p e he fun y => ∑ k, P.direction y k • e k y) :
      p e' he' fun y => ∑ k, P.direction y k • e' k y := by
    subst h
    exact h0
  exact h1 (hP t) _ _ h

/-- The gauge transformations are the same at all times. -/
theorem gaugeField_datum (t : ℝ) :
    gaugeField (P.datum t).isLocalFrameOn (P.datum t).field =
      gaugeField (P.datum 0).isLocalFrameOn (P.datum 0).field :=
  rec_datum hP t (p := fun _ he u => gaugeField he u =
    gaugeField (P.datum 0).isLocalFrameOn (P.datum 0).field) rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E)

/-- Solutions near a monopole are in the class near it. -/
private theorem eventually_isRepresentedBy_end {r : ℝ} {v : Y → Fin 3 → ℝ}
    {hv : IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field fun _ => (v, 0)}
    {x : MonopoleFloer.Field Y} (hx : ((P.datum 0).perturb hv).IsNondegenerate x) {δ : ℕ → E}
    (hδ : Tendsto δ atTop (𝓝 0)) {c : ℕ → (P.datum r).Change} (hr : ∀ n, (c n).datum.IsRegular)
    (hc : ∀ n y, IsSmoothField y →
      (c n).perturbation y = (((P.datum 0).perturb hv).change Q (δ n)).perturbation y)
    {a : ∀ n, (c n).datum.CriticalClass}
    (ha : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ ρ > 0, ∀ᶠ n in atTop, ∃ x₀, (a n).IsRepresentedBy x₀ ∧
        IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 ρ x₀ x)
    {x' : ℕ → MonopoleFloer.Field Y} (hxx : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ ρ > 0, ∀ᶠ n in atTop,
        IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 ρ (x' n) x)
    {σ T : ℝ} (hσ : σ * σ = 1) {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz' : ∀ n, IsSmoothFamily (z' n))
    (hflow : ∀ n t, T ≤ σ * t → timeDeriv 1 (z' n) t = -MonopoleFloer.gradient
      (P.datum 0).isLocalFrameOn (P.datum 0).field
        (((P.datum 0).perturb hv).change Q (δ n)).perturbation (z' n t))
    (hlim : ∀ n, TendsToField (P.datum 0).frame atTop (fun t => z' n (σ * t)) (x' n)) :
    ∀ᶠ n in atTop, (a n).IsRepresentedBy (x' n) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  choose x₀ hx₀ using fun n => (a n).exists_isRepresentedBy
  have h0 := gaugeField_datum hP r
  have h1 (n : ℕ) {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :
      MonopoleFloer.gradient (P.datum 0).isLocalFrameOn (P.datum 0).field
        (((P.datum 0).perturb hv).change Q (δ n)).perturbation y = MonopoleFloer.gradient
          (P.datum r).isLocalFrameOn (P.datum r).field (c n).perturbation y := by
    refine rec_datum hP r (p := fun _ he u => MonopoleFloer.gradient (P.datum 0).isLocalFrameOn
      (P.datum 0).field (((P.datum 0).perturb hv).change Q (δ n)).perturbation y =
        MonopoleFloer.gradient he u (c n).perturbation y) ?_
    simp only [MonopoleFloer.gradient, hc n _ hy]
    rfl
  have h2 {n : ℕ} {y : MonopoleFloer.Field Y}
      (hy : IsStationary (P.datum r).isLocalFrameOn (P.datum r).field (c n).perturbation y) :
      IsStationary (P.datum 0).isLocalFrameOn (P.datum 0).field
        (((P.datum 0).perturb hv).change Q (δ n)).perturbation y :=
    ⟨hy.smooth, (h1 n hy.smooth).trans hy.gradient_eq_zero⟩
  have h3 : ∀ ρ > 0, ∀ᶠ n in atTop,
      IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 ρ (x₀ n) x := by
    intro ρ hρ
    filter_upwards [ha ρ hρ] with n ⟨y, hy, h2⟩
    obtain ⟨g, hg, h3⟩ := (SliceDatum.CriticalClass.IsRepresentedBy.iff hy).1 (hx₀ n)
    have h4 := h2.gaugeField (P.datum 0).field_ne_zero hg
    rw [← h0] at h4
    exact h3 ▸ h4
  have h4 (n : ℕ) : IsStationary (P.datum r).isLocalFrameOn (P.datum r).field (c n).perturbation
      (x' n) := by
    have h5 : ∀ t, IsSmoothField (z' n (σ * t)) := fun t => isSmoothField_slice (hz' n) (σ * t)
    have h6 : (fun t => z' n (σ * (σ * t))) = z' n := funext fun t => by
      rw [← mul_assoc, hσ, one_mul]
    refine (hr n).isStationary_of_tendsToField hσ (T := T) (z := fun t => z' n (σ * t)) ?_
      ((hlim n).isSmoothField (P.isLocalFrameOn 0) h5) (rec_datum hP r
        (p := fun e _ _ => TendsToField e atTop (fun t => z' n (σ * t)) (x' n)) (hlim n))
    rw [h6]
    exact ⟨hz' n, fun t ht => (hflow n t ht).trans
      (congrArg Neg.neg (h1 n (isSmoothField_slice (hz' n) t)))⟩
  filter_upwards [hx.eventually_gaugeField_eq_of_isNearPair Q hδ (x' := ![x', x₀])
    (Fin.forall_fin_two.2 ⟨fun n => h2 (h4 n), fun n => h2 (hx₀ n).isMonopole.toIsStationary⟩)
    (Fin.forall_fin_two.2 ⟨hxx, h3⟩)] with n ⟨g, hg, hn⟩
  refine (SliceDatum.CriticalClass.IsRepresentedBy.iff (hx₀ n)).2 ⟨_, inv_mem_gaugeGroup hg, ?_⟩
  refine ((congrArg (gaugeField (P.datum 0).isLocalFrameOn (P.datum 0).field fun y => (g y)⁻¹)
    hn).symm.trans (gaugeField_inv_gaugeField (P.datum 0).field_ne_zero hg _)).symm.trans ?_
  exact (congrFun (congrFun h0 _) _).symm

variable {s s' : ℝ} {L : TimeLine s s'} {k : ℕ} {b : Fin k → ℝ → ℝ} {η : Fin k → Y → Fin 3 → ℝ}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (h : (P.datum 0).IsRigidLine (fun t => P.form (L.toFun t)) (L.bound + 21) b η x y z)
  {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → Y → Fin 3 → ℝ}
  {c : ℕ → (P.datum s).Change} {c' : ℕ → (P.datum s').Change} {hr : ∀ n, (c n).datum.IsRegular}
  {d : ∀ n, (c n).datum.OrientationData} {hr' : ∀ n, (c' n).datum.IsRegular}
  {d' : ∀ n, (c' n).datum.OrientationData}
  {W : ∀ n, (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n))}
  (hW : ∀ n, ((P.toLine L).change (c n) (c' n)).cylinders.IsShift (W n))
  {F : ℕ → (P.line L).Family Unit} (hF : ∀ n, (F n).IsCylindrical (W n))
  (hs : ∀ n, IsSmallChange P L Q (ε n) (θ n) (F n))
  (hθS : ∀ n t, L.bound + 21 ≤ |t| → θ n t = 0)
  {a : ∀ n, (c n).datum.CriticalClass} {a' : ∀ n, (c' n).datum.CriticalClass}
  (hac : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∀ r > 0, ∀ᶠ n in atTop, (∃ x', (a n).IsRepresentedBy x' ∧
      IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r x' x) ∧
        ∃ y', (a' n).IsRepresentedBy y' ∧
          IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r y' y)
include h hε hW hF hs hθS hac

/-- The ends of solutions near `z` have the given classes. -/
theorem eventually_isRepresentedBy {x' y' : ℕ → MonopoleFloer.Field Y}
    {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz' : ∀ n, IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
      (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) (θ n) (L.bound + 21) (ε n)) (x' n)
        (y' n) (z' n))
    (hzz : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin (P.datum 0).isLocalFrameOn (P.datum 0).field
      (fun _ _ => r) (z' n) z) :
    ∀ᶠ n in atTop, (a n).IsRepresentedBy (x' n) ∧ (a' n).IsRepresentedBy (y' n) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hu0 := (P.datum 0).field_ne_zero
  have hs' (n : ℕ) := isSmoothField_slice (hz' n).smooth
  have hx' (n : ℕ) := (hz' n).tendsto_atBot.isSmoothField (P.isLocalFrameOn 0) (hs' n)
  choose g hg hgy using fun n => (hz' n).exists_tendsto_atTop
  have hy' (n : ℕ) := (hgy n).isSmoothField (P.isLocalFrameOn 0) (hs' n)
  have h1 := eventually_isRepresentedBy_end hP Q h.isNondegenerate_left hε.fst_nhds hr
    (fun n y hy => ?_) (fun r hr => (hac r hr).mono fun n h => h.1)
    (fun r hr => SliceDatum.eventually_isNearPair h.isMovingLine.smooth
      h.isNondegenerate_left.1.smooth h.isMovingLine.tendsto_atBot (fun n => (hz' n).smooth) hx'
        (fun n => (hz' n).tendsto_atBot) hzz hr) (σ := -1) (T := L.bound + 21 + 1) (by norm_num)
      (fun n => (hz' n).smooth) (fun n t ht => ?_) fun n => by
        simpa only [neg_one_mul] using (hz' n).tendsto_atBot.comp tendsto_neg_atTop_atBot
  · have h2 := eventually_isRepresentedBy_end hP Q h.isNondegenerate_right hε.snd_nhds hr'
      (fun n y hy => ?_) (fun r hr => (hac r hr).mono fun n h => h.2)
      (fun r hr => SliceDatum.eventually_isNearPair h.isMovingLine.smooth
        h.isNondegenerate_right.1.smooth h.tendsto_atTop (fun n => (hz' n).smooth) hy' hgy hzz hr)
        (σ := 1) (T := L.bound + 21 + 1) (by norm_num) (fun n => (hz' n).smooth) (fun n t ht => ?_)
          fun n => by simpa only [one_mul] using hgy n
    · filter_upwards [h1, h2] with n h1 h2
      refine ⟨h1, (SliceDatum.CriticalClass.IsRepresentedBy.iff h2).2
        ⟨_, inv_mem_gaugeGroup (hg n), ?_⟩⟩
      exact (gaugeField_inv_gaugeField hu0 (hg n) _).symm.trans
        (congrFun (congrFun (gaugeField_datum hP s').symm _) _)
    · obtain ⟨R, hR⟩ := (hs n).exists_perturbation_eq (hW n) (hF n)
      obtain ⟨t, h3, h4⟩ := ((eventually_gt_atTop R).and
        (eventually_ge_atTop (L.bound + 21 + 1))).exists
      exact ((hR y hy).2 t h3).trans (congrFun (h.smallChange_eq_right Q (hθS n) h4) y)
    · rw [← h.smallChange_eq_right Q (hθS n) (t := t) (by linarith)]
      exact (hz' n).flow t
  · obtain ⟨R, hR⟩ := (hs n).exists_perturbation_eq (hW n) (hF n)
    obtain ⟨t, h3, h4⟩ := ((eventually_lt_atBot (-R)).and
      (eventually_le_atBot (-(L.bound + 21 + 1)))).exists
    exact ((hR y hy).1 t h3).trans (congrFun (h.smallChange_eq_left Q (hθS n) h4) y)
  · rw [← h.smallChange_eq_left Q (hθS n) (t := t) (by linarith)]
    exact (hz' n).flow t

end DataPath

end FurtherProofs.MonopoleKnot
