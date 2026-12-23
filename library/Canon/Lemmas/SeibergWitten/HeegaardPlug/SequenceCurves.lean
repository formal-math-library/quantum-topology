/-
The zeros of a sequence of solutions near a point.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.ThickCurve.BallLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.LocalThick
import Canon.Lemmas.SeibergWitten.LargeField.MovedPath
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions

/-!
# The zeros of a sequence of solutions are thick curves

Near the points where the fields of a sequence of solutions become steady, the zeros of the spinors
are thick curves of smaller and smaller widths, with one constant. So they tend to a holomorphic
curve, for a subsequence, and one subsequence suits all points of an open set.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.exists_isThickCurve`: the zeros are thick curves.
* `SeibergWitten.HeegaardPlug.PathSequence.exists_tendstoAt`: the convergence near a point.
* `SeibergWitten.HeegaardPlug.PathSequence.exists_forall_tendstoAt`: one subsequence for all points.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.VortexSurface SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

namespace PathSequence

variable {P : PathSequence o} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ × S → ℝ × M}
  {N : ℂ → S → ℕ∞} {q : ℂ × S} {κ : OpenPartialHomeomorph S ℂ} {D : ℝ}

/-- Near a steady point the structure is that of one unit field, with coordinates. -/
theorem IsSteadyAt.exists_unit_box (h : P.IsSteadyAt D (Φ q).2) (hΦ : P.IsBoxAt Φ q)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source) {U : Set M}
    (hU : U ∈ 𝓝 (Φ q).2) : ∃ N O v V, P.IsSteadyOn D N O ∧ (Φ q).2 ∈ O ∧ O ⊆ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧ (∀ y, v y ⬝ᵥ v y = 1) ∧
      (∀ y ∈ O, v y = (P.field N).field y) ∧ IsOpen V ∧ (q.1, κ q.2) ∈ V ∧ V ⊆ univ ×ˢ κ.target ∧
      MapsTo (fun x => Φ (x.1, κ.symm x.2)) V (ball (Φ q).1 1 ×ˢ O) ∧
      IsBox (leftMul (P.field N).isFrame v) V (fun x => Φ (x.1, κ.symm x.2))
        fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  obtain ⟨N, O, v, hO, hqO, hOU, hv, hv1, hvO⟩ := h.exists_unit_field hU
  obtain ⟨V, hV, hqV, hVκ, hB⟩ := hΦ.exists_isBox hκ hq
  obtain ⟨n, hn, hNn⟩ := (hB.and (eventually_ge_atTop N)).exists
  have hV' : IsOpen (V ∩ (fun x => Φ (x.1, κ.symm x.2)) ⁻¹' (ball (Φ q).1 1 ×ˢ O)) :=
    hn.contMDiffOn.continuousOn.isOpen_inter_preimage hV (isOpen_ball.prod hO.isOpen)
  refine ⟨N, O, v, _, hO, hqO, hOU, hv, hv1, hvO, hV', ⟨hqV, ?_⟩, inter_subset_left.trans hVκ,
    fun x hx => hx.2, ?_⟩
  · change Φ (q.1, κ.symm (κ q.2)) ∈ ball (Φ q).1 1 ×ˢ O
    rw [κ.left_inv hq]
    exact ⟨mem_ball_self one_pos, hqO⟩
  · exact {
      contMDiffOn := hn.contMDiffOn.mono inter_subset_left
      injOn := hn.injOn.mono inter_subset_left
      injective_boxDeriv := fun p hp => hn.injective_boxDeriv p hp.1
      contDiffOn := contDiffOn_const
      boxDeriv_apply := fun p hp u => by
        have h2 := (hO.isSameOn hvO hNn).frame_eq _ hp.2.2
        have h3 := (hO.isSameOn hvO hNn).field_eq _ hp.2.2
        rw [← Flat.leftMul_congr (he' := (P.field n).isFrame) (he := (P.field N).isFrame) h2 h3]
        exact hn.boxDeriv_apply p hp.1 u }

/-- The two-forms of late paths over an open set where the structure does not change. -/
theorem IsSteadyOn.eventually_exists_isWindingForm {N : ℕ} {O : Set M} (hO : P.IsSteadyOn D N O)
    {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hvO : ∀ y ∈ O, v y = (P.field N).field y) {x : M} (hx : x ∈ O) : ∀ᶠ n in atTop, ∃ τ,
      IsWindingForm (P.field N).isFrame (fun x => (P.field N).vector (P.direction x) x) v (P.path n)
        τ ∧ ∀ p : ℝ × M, p.2 ∈ O → τ p = P.form n p := by
  filter_upwards [hO.isPathOn 1, eventually_ge_atTop N] with n hn hN
  obtain ⟨τ, hτ⟩ := exists_isWindingForm (P.contMDiff_direction_field N) (P.direction_field_self N)
    hv (hn.isPathAt 0 (by simp) x hx).smooth
  exact ⟨τ, hτ, fun p hp => (hO.isSameOn hvO hN).symm.eq_of_isWindingForm
    (P.contMDiff_direction_field N) (P.direction_field_self N) hv hv1 hτ (P.isWindingForm n) hp⟩

/-- **The zeros are thick curves** in a ball of coordinates, with one constant. -/
theorem exists_isThickCurve_ball (hΦ : P.IsBoxAt Φ q) (h : P.IsSteadyAt D (Φ q).2)
    (hb : P.IsBoundedAt (Φ q).2) (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hq : q.2 ∈ κ.source) : ∃ ρ > 0, ∃ C, ∀ᶠ n in atTop,
      IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) C (1 / √(P.strength n))
        (ball (q.1, κ q.2) ρ) ((fun x => Φ (x.1, κ.symm x.2)) ⁻¹' P.smallSet n)
        (boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n)) ∧
      ∫ p in ball (q.1, κ q.2) ρ, ‖boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n) p‖ ≤ C ∧
      ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball (q.1, κ q.2) ρ) →
        (∀ z, ‖z‖ = 1 → D z ∉ (fun x => Φ (x.1, κ.symm x.2)) ⁻¹' P.smallSet n) →
          ∃ m : ℤ, ∫ z in ball 0 1, boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n) (D z)
            ![fderiv ℝ D z 1, fderiv ℝ D z I] = m := by
  set t := (Φ q).1 with ht
  obtain ⟨U, hU, C₀, hC₀⟩ := hb (|t| + 1)
  obtain ⟨N, O, v, V, hO, hqO, hOU, hv, hv1, hvO, hV, hqV, -, hVO, hB⟩ :=
    h.exists_unit_box hΦ hκ hq hU
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hqV)
  have hcl : closure (ball (q.1, κ q.2) ρ) = closedBall (q.1, κ q.2) ρ := closure_ball _ hρ.ne'
  have hρO (x : ℂ × ℂ) (hx : x ∈ ball (q.1, κ q.2) ρ) : (Φ (x.1, κ.symm x.2)).2 ∈ O :=
    (hVO (hρV (ball_subset_closedBall hx))).2
  obtain ⟨C, hC, h1⟩ := exists_isThickCurve_of_isPathOn (he := (P.field N).isFrame)
    (P.contMDiff_direction_field N) (P.direction_field_self N) hv hv1
    (contMDiff_const (c := (0 : Fin 3 → ℝ))) hO.isOpen hV (hB.raise (-t)) (W := ball (q.1, κ q.2) ρ)
    (fun x hx => by
      have h2 : |(Φ (x.1, κ.symm x.2)).1 - t| < 1 := (hVO hx).1
      exact ⟨abs_lt.1 h2, (hVO hx).2⟩) isOpen_ball (hcl ▸ isCompact_closedBall _ _)
    (hcl ▸ hρV) (max 0 (max D C₀)) (isNearlyStandard_smul_id (le_max_left _ _) _)
  refine ⟨ρ, hρ, C, ?_⟩
  filter_upwards [P.tendsto_strength.eventually_ge_atTop C, hC₀, hO.isPathOn (|t| + 1),
    eventually_ge_atTop N, hO.eventually_exists_isWindingForm hv hv1 hvO hqO,
    hO.eventually_mass_le hqO] with n hn hn0 hnO hN ⟨τ, hτ, hτO⟩ hm
  have hr : 0 ≤ P.strength n := hC.le.trans hn
  have hs := hO.isSameOn hvO hN
  have hzO := hs.isPathOn subset_rfl hnO
  have hz := (hzO.isPathAt 0 (by simp; positivity) _ hqO).smooth
  have h2 : LargeField.mass (P.field N).isFrame (fun x => (P.field N).vector (P.direction x) x) v
      (P.strength n) (fun s => P.path n (s + t)) 1 O ≤ max 0 (max D C₀) := by
    refine (mass_comp_add_const_le (P.contMDiff_direction_field N) hv hz hr le_rfl
      zero_le_one).trans ?_
    rw [← hs.mass_eq subset_rfl]
    exact ((hm _ _ _ _ hOU le_rfl (by positivity)).trans hn0).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨h3, h4, -⟩ := h1 (P.strength n) hn _ _
    ((hzO.comp_add_const (a := t) hr le_rfl one_pos).mono hr ((le_max_left _ _).trans
      (le_max_right _ _)) subset_rfl le_rfl one_pos) (hτ.comp_raise t) h2
  have h5 : boxForm (raise (-t) ∘ fun x => Φ (x.1, κ.symm x.2)) (fun p => τ (raise t p)) =
      boxForm (fun x => Φ (x.1, κ.symm x.2)) τ :=
    (boxForm_raise _ _ _).trans (by simp [raise])
  have h6 : EqOn (boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n))
      (boxForm (fun x => Φ (x.1, κ.symm x.2)) τ) (ball (q.1, κ q.2) ρ) := fun x hx => by
    rw [boxForm, boxForm, hτO _ (hρO x hx)]
  rw [h5] at h3 h4
  refine ⟨h3.congr isOpen_ball (by positivity) (fun x hx => ?_) h6, ?_, fun D hD hDρ hDZ => ?_⟩
  · have h7 := hs.alphaPath_eq (z := P.path n) (hρO x hx) (Φ (x.1, κ.symm x.2)).1
    change ‖alphaPath _ _ _ _ _ _‖ ^ 2 < 3 / 4 ↔ ‖alphaPath _ _ _ _ ((Φ (x.1, κ.symm x.2)).1 + -t)
      (Φ (x.1, κ.symm x.2)).2‖ ^ 2 < 3 / 4
    rw [h7, alphaPath, alphaPath, neg_add_cancel_right]
  · rwa [setIntegral_congr_fun measurableSet_ball fun x hx => congrArg norm (h6 hx)]
  · obtain ⟨m, hm⟩ := hτ.exists_integral_disc_eq (P.contMDiff_direction_field N)
      (P.direction_field_self N) hv hv1 hz isOpen_ball
      (hB.contMDiffOn.mono (ball_subset_closedBall.trans hρV)) hD hDρ fun w hw => by
        have h7 := hs.alphaPath_eq (z := P.path n)
          (hρO _ (hDρ (mem_closedBall_zero_iff.2 hw.le))) (Φ ((D w).1, κ.symm (D w).2)).1
        have h8 := hDZ w hw
        change ¬‖alphaPath _ _ _ _ _ _‖ ^ 2 < 3 / 4 at h8 ⊢
        rwa [← h7]
    refine ⟨m, hm ▸ setIntegral_congr_fun measurableSet_ball fun z hz => ?_⟩
    exact congrArg (fun T => T ![fderiv ℝ D z 1, fderiv ℝ D z I])
      (h6 (hDρ (ball_subset_closedBall hz)))

/-- **The zeros are thick curves** near a point, with one constant. -/
theorem exists_isThickCurve (hΦ : P.IsBoxAt Φ q) (h : P.IsSteadyAt D (Φ q).2)
    (hb : P.IsBoundedAt (Φ q).2) (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hq : q.2 ∈ κ.source) : ∃ W, IsOpen W ∧ (q.1, κ q.2) ∈ W ∧ ∃ C, ∀ᶠ n in atTop,
      IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) C (1 / √(P.strength n)) W
        ((fun x => Φ (x.1, κ.symm x.2)) ⁻¹' P.smallSet n)
        (boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n)) ∧
      ∫ p in W, ‖boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n) p‖ ≤ C := by
  obtain ⟨ρ, hρ, C, h⟩ := exists_isThickCurve_ball hΦ h hb hκ hq
  exact ⟨_, isOpen_ball, mem_ball_self hρ, C, h.mono fun n hn => ⟨hn.1, hn.2.1⟩⟩

/-- **The zeros tend to a holomorphic curve** near a point, for a subsequence. -/
theorem exists_tendstoAt (hΦ : P.IsBoxAt Φ q) (h : P.IsSteadyAt D (Φ q).2)
    (hb : P.IsBoundedAt (Φ q).2) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞), (P.comp hφ).TendstoAt Φ N q := by
  have ⟨κ, hκ, hq, _⟩ := hΦ
  obtain ⟨ρ, hρ, C, h1⟩ := exists_isThickCurve_ball hΦ h hb hκ hq
  have h2 : Tendsto (fun n => √(P.strength n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp P.tendsto_strength
  obtain ⟨ψ, hψ, δ, hδ, f, hf⟩ := exists_tendstoZeros_ball hρ
    ((h2.eventually_gt_atTop 0).mono fun n hn => one_div_pos.2 hn)
    (tendsto_const_nhds.div_atTop h2) (h1.mono fun n hn => hn.1) (h1.mono fun n hn => hn.2.1)
    (h1.mono fun n hn => hn.2.2)
  exact ⟨ψ, hψ, fun ζ p => analyticOrderAt (fun w => f (ζ, w)) (κ p), κ, hκ, hq,
    ball (q.1, κ q.2) δ ∩ univ ×ˢ κ.target, f, isOpen_ball.inter (isOpen_univ.prod κ.open_target),
    ⟨mem_ball_self hδ, mem_univ _, κ.map_source hq⟩, inter_subset_right, hf.mono inter_subset_left,
    fun x hx => congrArg (analyticOrderAt fun w => f (x.1, w)) (κ.right_inv hx.2.2)⟩

/-- **One subsequence for all points.** -/
theorem exists_forall_tendstoAt [SecondCountableTopology S] {Ω : Set (ℂ × S)} (hΩ : IsOpen Ω)
    (hΦ : ∀ q ∈ Ω, P.IsBoxAt Φ q) (h : ∀ q ∈ Ω, P.IsSteadyAt D (Φ q).2)
    (hb : ∀ q ∈ Ω, P.IsBoundedAt (Φ q).2) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞),
      ∀ q ∈ Ω, (P.comp hφ).TendstoAt Φ N q := by
  let Q : (ℕ → ℕ) → ℂ × S → Prop := fun φ q => ∃ (χ : ℕ → ℕ) (hχ : StrictMono χ)
    (N : ℂ → S → ℕ∞), φ =ᶠ[atTop] χ ∧ (P.comp hχ).TendstoAt Φ N q
  have h1 (φ ψ χ : ℕ → ℕ) (q : ℂ × S) (hq : Q φ q) (hχ : StrictMono χ)
      (hψ : ψ =ᶠ[atTop] φ ∘ χ) : Q ψ q := by
    obtain ⟨φ', hφ', N, he, hN⟩ := hq
    exact ⟨φ' ∘ χ, hφ'.comp hχ, N, hψ.trans (he.comp_tendsto hχ.tendsto_atTop),
      hN.comp _ hχ .rfl⟩
  obtain ⟨φ, hφ, h2⟩ := exists_strictMono_forall (Ω := Ω) h1 fun φ hφ q hq => by
    obtain ⟨χ, hχ, N, hN⟩ := exists_tendstoAt ((hΦ q hq).comp hφ) ((h q hq).comp hφ)
      ((hb q hq).comp hφ)
    exact ⟨χ, hχ, hN.eventually.mono fun x hx => ⟨φ ∘ χ, hφ.comp hχ, N, .rfl, hx⟩⟩
  have h3 (q : ℂ × S) (hq : q ∈ Ω) : ∃ N : ℂ → S → ℕ∞, (P.comp hφ).TendstoAt Φ N q := by
    obtain ⟨χ, hχ, N, he, hN⟩ := h2 q hq
    exact ⟨N, hN.comp hφ strictMono_id he⟩
  choose! N hN using h3
  refine ⟨φ, hφ, fun ζ p => N (ζ, p) ζ p, fun q hq => (hN q hq).congr ?_⟩
  filter_upwards [(hN q hq).eventually, hΩ.mem_nhds hq] with x hx hxΩ
  exact (hx.eventually_eq (hN x hxΩ)).self_of_nhds

end PathSequence

end SeibergWitten.HeegaardPlug
