/-
Closed sets of classes near hills exist.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Rates
import Canon.Lemmas.MonopoleFloer.Push.ClosedRanges
import Canon.Lemmas.MonopoleFloer.Push.InnerSlope
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.LiftRates
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryEnds
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryLimits

/-!
# Closed sets of classes near hills

Trajectories near a small hill follow broken trajectories of the datum, and the rates grow along
them at most by a constant.  So the classes on and beyond the hill whose rates are small lie in a
finite set which trajectories do not leave, if the hill is deep enough.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_isClosedRange`: **closed sets exist**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

section Frame

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : ℝ)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hu hu0 hq hc

/-- The bounds for the rate spread, for any frame. -/
private theorem exists_rate_le_of_frame : ∃ M, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y),
    TendsToPerturbation Q k q ε δ q' →
    ∀ L, ∀ᶠ n in atTop, ∀ (γ : ℝ → BlownUp Y) (a b s t : ℝ),
      IsTrajectoryOn he u (fun _ => q' n) (Icc a b) γ →
      ∫ τ in a..b, fieldNorm e 0 (gradient he u (q' n) (γ τ).blowDown) ^ 2 ≤ A →
      a + 4 ≤ s → s ≤ t → t + 4 ≤ b → rate he u q (γ s) ≤ L →
        rate he u q (γ t) ≤ L + M := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  exact exists_rate_le hu hu0 hq E A hc

end Frame

/-- A perturbation without a derivative along the spinor keeps the rate on the boundary. -/
private theorem MonopoleFloer.rate_add_of_fieldDerivative_eq_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) {q p : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsSmoothMap q) (hp : IsSmoothMap p) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hr : c.radius = 0)
    (h : fieldDerivative p ![((0, c.spinor) : MonopoleFloer.Field Y)] c.blowDown = 0) :
    rate he u (q + p) c = rate he u q c := by
  have h1 (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) : blownPerturbation q c =
      (fieldDerivative q ![((0, c.spinor) : MonopoleFloer.Field Y)] c.blowDown).2 := by
    funext y
    rw [blownPerturbation, if_neg (not_not.2 hr)]
    simp [fieldDerivative, BlownUp.blowDown, hr]
  have h2 : blownPerturbation (q + p) c = blownPerturbation q c := by
    rw [h1, h1]
    refine congrArg Prod.snd ((fieldDerivative_fun_add hq hp (isSmoothField_blowDown hc)
      (⟨contMDiff_const, hc.2⟩ : IsSmoothField (0, c.spinor))).trans ?_)
    rw [h, add_zero]
  simp only [rate, spinorGradient, h2]

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

section Hill

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}

/-- Trajectories from off the boundary do not end in front of a hill that is deeper than their
rates. -/
theorem Push.le_radius_of_isTrajectory {C K : ℝ} (hk : IsHillProfile k C K) {n : ℕ}
    {x y : (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ x y γ)
    {c d : BlownUp D.Slice} (hc : x.IsRepresentedBy _ _ _ c) (h0 : 0 < c.radius)
    (hd : y.IsRepresentedBy _ _ _ d)
    (hΛ : rate D.isLocalFrameOn D.field D.perturbation d < C) : P.radius n / 2 ≤ d.radius := by
  by_contra! h
  have hδ := P.isPush.pos n
  have hd' : IsConfiguration D.frame d := hd.1.1
  have h1 : d.radius ^ 2 / P.radius n ^ 2 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hd'.2.1]
  have h2 := hk.strictMonoOn (h1.le.trans (by norm_num)) (by norm_num) h1
  rw [hk.apply_quarter] at h2
  have h3 : rate D.isLocalFrameOn D.field (P.hill n) d =
      rate D.isLocalFrameOn D.field D.perturbation d + k (d.radius ^ 2 / P.radius n ^ 2) := by
    rw [P.isPush.eq_add]
    exact (blownGradient_add_radialTerm D.contMDiff_field D.field_ne_zero D.isTame
      (κ := fun x => k (x / P.radius n ^ 2)) (hk.contDiff.comp (contDiff_id.div_const _)) hd').1
  have h4 := (P.isCriticalPoint_iff n d).1 hd.1
  have h5 : rate D.isLocalFrameOn D.field (P.hill n) d * d.radius = 0 :=
    congrArg (fun v : Tangent D.Slice => v.2.1) h4.2
  have h6 : d.radius = 0 := (mul_eq_zero.1 h5).resolve_left (by linarith : _ < (0 : ℝ)).ne
  have h7 : rate D.isLocalFrameOn D.field (P.hill n + P.family.map (P.small n)) d =
      rate D.isLocalFrameOn D.field (P.hill n) d :=
    rate_add_of_fieldDerivative_eq_zero _ _ (P.isPush.isTame D.contMDiff_field D.field_ne_zero
      D.isTame hk n).smooth (P.family.isTame _).smooth hd'.1 h6
        (P.fieldDerivative_family h4 ⟨contMDiff_const, hd'.1.2⟩)
  have h8 := radius_eq_zero_of_isTrajectory (D := P.datum n) hγ
    (.inr ⟨d, hd, h6, h7.trans_lt (by linarith)⟩)
  obtain ⟨c', hc', hlim⟩ := hγ.2.2.2.1
  have h9 := hlim.2.1
  simp only [h8] at h9
  have h10 := (hc.rate_eq D.contMDiff_field D.field_ne_zero (P.isTame n) hc').1
  exact h0.ne (tendsto_nhds_unique tendsto_const_nhds (h10 ▸ h9))

/-- The rates of the representatives of a class near the hill. -/
theorem Push.rate_eq {n : ℕ} {x : (P.datum n).BlownUpClass} {c c' : BlownUp D.Slice}
    (hc : x.IsRepresentedBy _ _ _ c) (hc' : x.IsRepresentedBy _ _ _ c') :
    rate D.isLocalFrameOn D.field D.perturbation c' =
      rate D.isLocalFrameOn D.field D.perturbation c := by
  obtain ⟨g, hg, rfl⟩ := hc.areGaugeEquivalent D.field_ne_zero hc'
  exact rate_gauge D.contMDiff_field D.field_ne_zero D.isTame hg hc.1.1.1

/-- Lifts have representatives on and beyond the inner slope, and their rates lie in each open set
which contains that of the class. -/
theorem Push.IsLiftIn.eventually_exists_rate_mem {I : Set ℝ} {x : ∀ n, (P.datum n).BlownUpClass}
    {a : D.BlownUpClass} (h : P.IsLiftIn I x a) (hI : I ⊆ Ioi (1 / 4)) {U : Set ℝ} (hU : IsOpen U)
    (ha : ∀ c, a.IsRepresentedBy _ _ _ c → rate D.isLocalFrameOn D.field D.perturbation c ∈ U) :
    ∀ᶠ n in atTop, ∃ c, (x n).IsRepresentedBy _ _ _ c ∧ P.radius n / 2 ≤ c.radius ∧
      rate D.isLocalFrameOn D.field D.perturbation c ∈ U := by
  obtain ⟨c, c₀, h₀, hc, hx⟩ := h
  filter_upwards [hx, (hc.tendsto_rate D.contMDiff_field D.field_ne_zero D.isTame
    (hx.mono fun n hn => hn.1.1.1) h₀.1.1).eventually_mem (hU.mem_nhds (ha c₀ h₀))] with n hn h1
  refine ⟨c n, hn.1, ?_, h1⟩
  have h2 := P.isPush.pos n
  have h3 := hI hn.2
  rw [mem_Ioi, lt_div_iff₀ (by positivity)] at h3
  exact le_of_sq_le_sq (by linarith) hn.1.1.1.2.1

end Hill

variable (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hf ha

/-- **Rates along trajectories** near small hills grow at most by a constant. -/
theorem exists_rate_le_add_of_isTrajectory : ∃ M, ∀ {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    {k : ℝ → ℝ} {C K : ℝ}, IsHillProfile k C K → ∀ (P : D.Push p σ k) (L : ℝ), ∀ᶠ n in atTop,
      ∀ {x y : (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice} {c d : BlownUp D.Slice},
        IsTrajectory _ _ _ x y γ → x.IsRepresentedBy _ _ _ c → y.IsRepresentedBy _ _ _ d →
          rate D.isLocalFrameOn D.field D.perturbation c < L →
            rate D.isLocalFrameOn D.field D.perturbation d ≤ L + M := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨A, hA⟩ := exists_integral_gradient_le hu hu0 (E := lp (fun _ : ℕ => ℝ) 1) hq hf
  obtain ⟨M, hM⟩ := exists_rate_le_of_frame (he := D.isLocalFrameOn) hu hu0 hq
    (lp (fun _ : ℕ => ℝ) 1) A ha.1
  refine ⟨M, fun hk P L => ?_⟩
  have h := P.tendsToPerturbation hk
  filter_upwards [hA _ _ _ _ _ h, hM _ _ _ _ _ h L] with n hA hM x y γ c d hγ hc hd hL
  obtain ⟨c', hc', h₀⟩ := hγ.2.2.2.1
  obtain ⟨d', hd', h₁⟩ := hγ.2.2.2.2
  rw [← Push.rate_eq hc hc'] at hL
  rw [← Push.rate_eq hd hd']
  obtain ⟨s, hs⟩ := ((tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 hc'.1.1
    h₀).eventually_lt_const hL).exists
  refine le_of_tendsto (tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 hd'.1.1 h₁)
    ((eventually_ge_atTop s).mono fun t hst => ?_)
  exact hM γ (s - 4) (t + 4) s t ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩ (hA x y γ hγ _ _)
    (by linarith) hst le_rfl hs.le

/-- **Trajectories between lifts** exist only if there are broken ones between the classes. -/
theorem Push.IsLiftIn.eventually_reaches {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}
    (hk : D.IsHillFor 0 k) {P : D.Push p σ k} {I J : Set ℝ}
    {x y : ∀ n, (P.datum n).BlownUpClass} {a b : D.BlownUpClass} (hx : P.IsLiftIn I x a)
    (hy : P.IsLiftIn J y b) :
    ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ → Reaches univ a b := by
  by_contra h
  simp only [not_eventually, not_forall] at h
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
  choose γ hγ hab using h
  obtain ⟨-, -, a', b', γ₀, h1, h2, h3, h4, -⟩ := (Push.exists_subseq hf ha hk
    (hx.mono (subset_univ _)) (hy.mono (subset_univ _)) hφ hγ (.inl rfl)).1
  refine hab 0 (h3.trans (Relation.ReflTransGen.trans ?_ h4))
  by_cases hc : IsConstantModuloGauge D.isLocalFrameOn D.field γ₀
  · rw [(exists_eq_const h1 hc).1]
  · exact .single ⟨γ₀, h1, hc, h2⟩

/-- **Closed sets of classes** on and beyond the hill exist if it is deep enough. -/
theorem Push.exists_isClosedRange_of_isHillProfile (R₀ : ℝ) : ∃ R, 0 ≤ R ∧ ∀ {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {C K : ℝ}, IsHillProfile k C K → R ≤ C →
      D.IsHillFor 0 k → ∀ P : D.Push p σ k, ∀ᶠ n in atTop, ∃ A : Set (P.datum n).BlownUpClass,
        P.IsClosedRange R₀ R A := by
  obtain ⟨L, hL⟩ := exists_rate_le_of_reaches hf ha (R₀ + 1)
  obtain ⟨M, hM⟩ := exists_rate_le_add_of_isTrajectory hf ha
  refine ⟨max (max (L + 1) (L + M + 3)) 0, le_max_right _ _, fun {p σ k C K} hk' hC hk0 P => ?_⟩
  obtain ⟨Q, i, j, hQ, -, hlift⟩ := P.exists_isLiftFamily ha hk0
  -- the lifts of both kinds
  let x (s : Bool × D.BlownUpClass) (n : ℕ) : (P.datum n).BlownUpClass :=
    cond s.1 (i n s.2) (j n s.2)
  let T : Set (Bool × D.BlownUpClass) :=
    {s | s.2 ∈ Q ∧ (s.1 = false → s.2 ∈ unstableClasses _ _ _)}
  have hT : T.Finite := (finite_univ.prod hQ.finite).subset fun s hs => ⟨mem_univ _, hs.1⟩
  have hx (s) (hs : s ∈ T) : P.IsLiftIn (Ioi (1 / 4)) (x s) s.2 := by
    obtain ⟨_ | _, a⟩ := s
    · exact (hQ.isSecondLift ⟨hs.1, hs.2 rfl⟩).2.mono fun _ h => h.1
    · refine (hQ.isFirstLift hs.1).mono ?_
      split_ifs
      exacts [fun _ h => h.1, Ioi_subset_Ioi (by norm_num)]
  let r (a : D.BlownUpClass) : BlownUp D.Slice := (Quot.out a).1
  have hr (a : D.BlownUpClass) : a.IsRepresentedBy _ _ _ (r a) := ⟨(Quot.out a).2, Quot.out_eq a⟩
  have hΛ (a : D.BlownUpClass) (c) (hc : a.IsRepresentedBy _ _ _ c) :
      rate D.isLocalFrameOn D.field D.perturbation c ∈
        Ioo (rate D.isLocalFrameOn D.field D.perturbation (r a) - 1)
          (rate D.isLocalFrameOn D.field D.perturbation (r a) + 1) := by
    rw [(hc.rate_eq D.contMDiff_field D.field_ne_zero D.isTame (hr a)).2]
    exact ⟨sub_one_lt _, lt_add_one _⟩
  filter_upwards [hlift, (eventually_all_finite hT).2 fun s hs =>
      (hx s hs).eventually_exists_rate_mem subset_rfl isOpen_Ioo (hΛ s.2),
    (eventually_all_finite hT).2 fun s hs => (eventually_all_finite hT).2 fun t ht =>
      Push.IsLiftIn.eventually_reaches hf ha hk0 (hx s hs) (hx t ht),
    hM hk' P (L + 2)] with n hlift h1 h2 hM
  have h3 (z : (P.datum n).BlownUpClass) (hz : ∃ c, z.IsRepresentedBy _ _ _ c ∧
      P.radius n / 2 ≤ c.radius) : ∃ s ∈ T, x s n = z := by
    obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hlift z hz
    exacts [⟨(true, a), ⟨ha, nofun⟩, rfl⟩, ⟨(false, a), ⟨ha.1, fun _ => ha.2⟩, rfl⟩]
  let S : Set (Bool × D.BlownUpClass) := {s | s ∈ T ∧ ∃ a c, a.IsRepresentedBy _ _ _ c ∧
    rate D.isLocalFrameOn D.field D.perturbation c ≤ R₀ + 1 ∧ Reaches univ a s.2}
  have hS {s} (hs : s ∈ S) {c : BlownUp D.Slice} (hc : (x s n).IsRepresentedBy _ _ _ c) :
      rate D.isLocalFrameOn D.field D.perturbation c < L + 1 := by
    obtain ⟨hs, a, c₁, hc₁, hR, h⟩ := hs
    obtain ⟨c', hc', -, h4⟩ := h1 s hs
    rw [Push.rate_eq hc' hc]
    linarith [h4.2, hL univ a s.2 c₁ (r s.2) h hc₁ (hr _) hR]
  refine ⟨(x · n) '' S, (hT.subset fun s hs => hs.1).image _, fun z => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨c, hc, hδ, hR⟩
    obtain ⟨s, hs, rfl⟩ := h3 z ⟨c, hc, hδ⟩
    obtain ⟨c', hc', -, h4⟩ := h1 s hs
    rw [Push.rate_eq hc hc'] at h4
    exact ⟨s, ⟨hs, s.2, r s.2, hr _, by linarith [h4.1], .refl⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨c, hc, hδ, -⟩ := h1 s hs.1
    exact ⟨c, hc, hδ⟩
  · rintro _ c ⟨s, hs, rfl⟩ hc
    exact (hS hs hc).le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · rintro _ y γ ⟨s, hs, rfl⟩ hγ
    obtain ⟨c, hc, hδ, -⟩ := h1 s hs.1
    have hd : y.IsRepresentedBy _ _ _ (Quot.out y).1 := ⟨(Quot.out y).2, Quot.out_eq y⟩
    have h4 := hM hγ hc hd ((hS hs hc).trans (by linarith))
    have h5 : L + M + 3 ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans hC
    obtain ⟨t, ht, rfl⟩ := h3 y ⟨_, hd, Push.le_radius_of_isTrajectory hk' hγ hc
      ((half_pos (P.isPush.pos n)).trans_le hδ) hd (by linarith)⟩
    obtain ⟨hs, a, c₁, hc₁, hR, h⟩ := hs
    exact ⟨t, ⟨ht, a, c₁, hc₁, hR, h.trans (h2 s hs t ht γ hγ)⟩, rfl⟩

/-- **Closed sets of classes** on and beyond the hill exist. -/
theorem Push.exists_isClosedRange (R₀ : ℝ) : ∃ R, ∀ {p : D.Slice} {σ : BlownUp D.Slice → ℂ} k,
    D.IsHillFor R k → ∀ P : D.Push p σ k, ∀ᶠ n in atTop, ∃ A : Set (P.datum n).BlownUpClass,
      P.IsClosedRange R₀ R A := by
  obtain ⟨R, hR, h⟩ := Push.exists_isClosedRange_of_isHillProfile hf ha R₀
  refine ⟨R, fun k hk P => ?_⟩
  obtain ⟨C, K, hC, -, hk'⟩ := hk.exists_isHillProfile
  exact h hk' hC (hk.mono hR) P

end FurtherProofs.MonopoleKnot.SliceDatum
