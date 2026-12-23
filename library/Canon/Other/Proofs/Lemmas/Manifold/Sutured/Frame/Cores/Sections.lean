import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.ChartFamily
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Levelling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandCoordinates
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Sectioning the cores

A sheet that misses the cores above half the height of their bands is changed within its class,
its edge values and its homeomorphism type kept, and the cores are moved within the bands, so that
afterwards the sheet meets each core only in cross-sections of its finger.

Route: a point of the mouth is chosen whose vertical line in the band the sheet crosses
transversally. A flow along the mouths, at full rate below half the height and at rate zero at the
top, squeezes the finger into a thin tube about the line, inside the old core; in the tube the
sheet consists of graphs over the mouth, which a flow along the verticals makes levels.

## Main results

* `Canon.Sutured.Frame.exists_sections`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a function on the manifold in the coordinates of a smooth chart. -/
private theorem mfderiv_apply_coordinates {E : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hE : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E)
    (hE' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ E.symm E.target) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {p : ℂ × ℝ} (hp : p ∈ E.source)
    (w : TangentSpace (𝓡 3) (E p)) :
    mvfderiv (𝓡 3) g (E p) w = fderiv ℝ (g ∘ E) p
      (mvfderiv (𝓡 3) E.symm (E p) w) := by
  have ht := E.map_source hp
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) E.symm (E p) :=
    (hE'.contMDiffAt (E.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hgE : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (g ∘ E) (E.symm (E p)) :=
    (hg.comp hE).mdifferentiableAt (by simp)
  have heq : g =ᶠ[𝓝 (E p)] (g ∘ E) ∘ E.symm :=
    eventually_of_mem (E.open_target.mem_nhds ht) fun y hy => by simp [E.right_inv hy]
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (E p) w = _
  rw [heq.mfderiv_eq, mfderiv_comp (E p) hgE h1, E.left_inv hp, mfderiv_eq_fderiv]
  rfl

/-- A squeeze in the band about a point of the mouth: at full rate up to half the height, and only
below the height. -/
private theorem exists_bandFieldFlow {V : Set ℂ} {W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W)
    {η : ℝ} (hη : 0 < η) (hKV : closedBall (0 : ℂ) 1 ⊆ V) (hIW : Icc 0 η ⊆ W) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C : Set (ℂ × ℝ)) (g : ℝ → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))) (T : ℝ), IsCompact C ∧
      C ⊆ V ×ˢ (W ∩ Iio η) ∧ Continuous (fun q : ℝ × (ℂ × ℝ) => g q.1 q.2) ∧
      (∀ p, g 0 p = p) ∧ (∀ s, ∀ p ∉ C, g s p = p) ∧ (∀ s p, (g s p).2 = p.2) ∧
      (∀ s p, g (-s) (g s p) = p) ∧
      ∀ p, ‖(g (-T) p).1‖ ≤ 1 → ‖p.1‖ ≤ 1 ∧ (p.2 ∈ Icc 0 (η / 2) → ‖p.1 - z₀‖ ≤ ρ) := by
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (isCompact_closedBall (0 : ℂ) 1) hV hKV
  obtain ⟨μ, hμ, hμ1, hμc, hμs⟩ := exists_contDiff_bump (isCompact_Icc (a := (0 : ℝ)) (b := η / 2))
    (hW.inter isOpen_Iio)
    (fun t ht => ⟨hIW (show t ∈ Icc 0 η from ⟨ht.1, ht.2.trans (by linarith)⟩),
      show t < η from ht.2.trans_lt (by linarith)⟩)
  let Y : ℂ × ℝ → ℂ × ℝ := fun p => ((μ p.2 ^ 2 * χ p.1) • (z₀ - p.1), 0)
  have hY : ContDiff ℝ ∞ Y := ((((hμ.comp contDiff_snd).pow 2).mul (hχ.comp contDiff_fst)).smul
    (contDiff_const.sub contDiff_fst)).prodMk contDiff_const
  set C := tsupport χ ×ˢ tsupport μ
  have hC : IsCompact C := hχc.isCompact.prod hμc.isCompact
  have hYC : ∀ p, Y p ≠ 0 → p ∈ C := fun p hp => by
    refine ⟨?_, ?_⟩ <;> by_contra h <;> refine hp (Prod.ext ?_ rfl)
    · simp [Y, image_eq_zero_of_notMem_tsupport h]
    · simp [Y, image_eq_zero_of_notMem_tsupport h]
  have hts : tsupport Y ⊆ C := closure_minimal hYC hC.isClosed
  obtain ⟨g, hgsm, hg0, hgadd, hgd, hgfix, hguniq⟩ :=
    exists_fieldFlow hY (HasCompactSupport.of_support_subset_isCompact hC hYC)
  obtain ⟨T, hT, hT0⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (2 : ℝ)).eventually
    (eventually_lt_nhds (by rwa [zero_mul] : (0 : ℝ) * 2 < ρ))).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hsnd : ∀ s p, (g s p).2 = p.2 := fun s p => by
    have hd : ∀ u, HasDerivAt (fun u => (g u p).2) 0 u := fun u =>
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := g u p)).comp_hasDerivAt u (hgd p u)).congr_deriv rfl
    simpa [hg0] using is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) s 0
  refine ⟨C, g, T, hC, fun p hp => ⟨hχs hp.1, hμs hp.2⟩, hgsm.continuous, hg0,
    fun s p hp => hgfix s p fun h => hp (hts h), hsnd,
    fun s p => by rw [← hgadd, neg_add_cancel, hg0], fun p hp => ?_⟩
  set z := (g (-T) p).1 with hz
  set a : ℝ := μ p.2 ^ 2 with ha_def
  have hmove := hguniq (fun s => (z₀ + Real.exp (-(a * s)) • (z - z₀), p.2)) T hT0 fun s hs => by
    have hmem : z₀ + Real.exp (-(a * s)) • (z - z₀) ∈ closedBall (0 : ℂ) 1 :=
      (convex_closedBall _ _).add_smul_sub_mem hz₀ (mem_closedBall_zero_iff.2 hp)
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg _) hs.1))⟩
    refine ((((((hasDerivAt_id' s).const_mul a).fun_neg).exp).smul_const (z - z₀)).const_add z₀
      |>.prodMk (hasDerivAt_const s p.2)).congr_deriv (Prod.ext ?_ rfl)
    simp only [Y, hχ1.self_of_nhdsSet _ hmem, ← ha_def]
    module
  have hgp : g T (g (-T) p) = p := by rw [← hgadd, add_neg_cancel, hg0]
  rw [show (z₀ + Real.exp (-(a * 0)) • (z - z₀), p.2) = g (-T) p from
    Prod.ext (by simp [hz]) (by simp [hsnd]), hgp] at hmove
  have he : Real.exp (-(a * T)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg _) hT0))⟩
  rw [hmove]
  refine ⟨mem_closedBall_zero_iff.1 ((convex_closedBall _ _).add_smul_sub_mem hz₀
    (mem_closedBall_zero_iff.2 hp) he), fun ht => ?_⟩
  change ‖z₀ + Real.exp (-(a * T)) • (z - z₀) - z₀‖ ≤ ρ
  have ha : a = 1 := by simp [ha_def, hμ1.self_of_nhdsSet p.2 ht]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.abs_exp, ha, one_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans hT.le
  exact (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 hz₀])

namespace Frame

variable {O : Set N} {φ : N → ℂ}

/-- What the change at one core does: the finger is moved within the band and the sheet by a
motion in the open piece near the core, after which the sheet meets the core in levels. -/
private structure IsSectioning (P : Piece N) (k : N → ℝ) (φ : N → ℂ) (η : ℝ)
    (G e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : Finset ℝ) : Prop where
  height_eq : ∀ x, P.height (G x) = P.height x
  sign_iff : ∀ x, P.height x = 0 →
    (0 ≤ P.sign (G x) ↔ 0 ≤ P.sign x) ∧ (P.sign (G x) ≤ 0 ↔ P.sign x ≤ 0)
  filled_iff : ∀ x, G x ∈ P.filled ↔ x ∈ P.filled
  above : ∀ x, η ≤ P.height x → G x = x
  side_iff : ∀ x, 0 ≤ P.height (e x) ↔ 0 ≤ P.height x
  fixed : ∃ C, IsClosed C ∧ C ⊆ {x | 0 < P.height x} ∧ ∀ x ∉ C, e x = x
  angle : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
    ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ (e x)
  levels_subset : (T : Set ℝ) ⊆ Ioo 0 η
  sheet_iff : ∀ x, 0 ≤ P.height x → 0 ≤ k (G x) → (φ (e x) = 1 ↔ P.height x ∈ T)
  climb : ∀ x, 0 ≤ P.height x → 0 ≤ k (G x) → φ (e x) = 1 → ∃ a : ℝ, a ≠ 0 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ (e y)).im) x = a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x

/-- **The sectioning at one core**, within a given neighbourhood of its band. -/
private theorem exists_sectioning_at (F : Frame O P) (i : Fin F.card) {η : ℝ} (hη : 0 < η)
    (hprod : ∀ x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x))
    (hreg : ∀ x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0)
    (hφ : P.IsSheet φ) (hoff : ∀ x, η / 2 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
    {U : Set N} (hU : IsOpen U) (hband : {x | P.height x ∈ Icc 0 η ∧ 0 ≤ F.core i x} ⊆ U) :
    ∃ (K : Set N) (G e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : Finset ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, G x = x ∧ e x = x) ∧ IsSectioning P (F.core i) φ η G e T := by
  have hh := P.isCompactSide.contMDiff
  have hk := (F.isStage i).isCompactSide.contMDiff
  set h := P.height
  set k := F.core i
  have hCb : IsCompact {x | h x ∈ Icc 0 η ∧ 0 ≤ k x} := P.isCompact_side.of_isClosed_subset
    ((isClosed_Icc.preimage hh.continuous).inter (isClosed_le continuous_const hk.continuous))
    fun x hx => hx.1.1
  obtain ⟨m⟩ := F.mouth i
  obtain ⟨E, hKE, hEs, hEs', hEnear, hEsurj, -⟩ := exists_bandCoordinates hh hk
    (q := fun _ => 0) contMDiff_const hη hCb (Z := ∅) isClosed_empty P.isCompactSide.regular
    (F.core_transverse i) hreg hprod (fun x hx => absurd hx (notMem_empty x))
    (fun x hx => absurd hx (notMem_empty x)) (fun x hx => absurd hx (notMem_empty x)) m
  have hEc := hEs.continuous
  set f : ℂ × ℝ → ℝ := fun p => (φ (E p)).im
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 (hφ.contMDiff_im.comp hEs)
  set D := closedBall (0 : ℂ) 1
  -- a box about the band in which the coordinates are good
  obtain ⟨V, W, hV, hW, hDV, hIW, hbox⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_Icc (a := (0 : ℝ)) (b := η))
    (n := interior {r | r ∈ E.source ∧ E r ∈ U ∧ h (E r) = r.2 ∧
      (0 ≤ k (E r) ↔ ‖r.1‖ ≤ 1) ∧ (r.2 ≠ 0 ∨ P.sign (E r) ≠ 0)}) isOpen_interior (fun p hp => by
      refine mem_interior_iff_mem_nhds.2 ?_
      obtain ⟨h1, h2, -⟩ := (hEnear p hp).self_of_nhds
      have hkp : 0 ≤ k (E p) := h2.2 (mem_closedBall_zero_iff.1 hp.1)
      filter_upwards [E.open_source.mem_nhds (hKE hp), (hEc.tendsto p).eventually
        (hU.mem_nhds (hband ⟨by rw [h1]; exact hp.2, hkp⟩)), hEnear p hp,
        ((isOpen_ne_fun continuous_snd continuous_const).union (isOpen_ne_fun
          (P.contMDiff_sign.continuous.comp hEc) continuous_const)).mem_nhds
          (show p ∈ {r : ℂ × ℝ | r.2 ≠ 0} ∪ {r | P.sign (E r) ≠ 0} from
            (eq_or_ne p.2 0).symm.imp id fun h0 =>
              F.mouth_off_sutures i _ (h1.trans h0) hkp)] with r ha hb hc hd
      exact ⟨ha, hb, hc.1, hc.2.1, hd⟩)
  have hgood : ∀ r ∈ V ×ˢ W, r ∈ E.source ∧ E r ∈ U ∧ h (E r) = r.2 ∧
      (0 ≤ k (E r) ↔ ‖r.1‖ ≤ 1) ∧ (r.2 ≠ 0 ∨ P.sign (E r) ≠ 0) :=
    fun r hr => by
      have h' := interior_subset (hbox hr)
      exact h'
  have hev : ∀ r ∈ V ×ˢ W, h ∘ E =ᶠ[𝓝 r] Prod.snd := fun r hr =>
    eventually_of_mem ((hV.prod hW).mem_nhds hr) fun r' hr' => (hgood r' hr').2.2.1
  have hdh : ∀ r ∈ V ×ˢ W, ∀ w,
      mvfderiv (𝓡 3) h (E r) w = (mvfderiv (𝓡 3) E.symm (E r) w).2 := fun r hr w => by
    rw [mfderiv_apply_coordinates hEs hEs' hh (hgood r hr).1, (hev r hr).fderiv_eq, fderiv_snd]
    rfl
  -- a transversal line over a point of the mouth off the sheet
  set S := {r : ℂ × ℝ | φ (E r) = 1}
  have hS : IsClosed S := isClosed_eq (hφ.contMDiff.continuous.comp hEc) continuous_const
  have hne : (ball (0 : ℂ) 1 ∩ {z | ((z, 0) : ℂ × ℝ) ∉ S}).Nonempty := by
    by_contra! hall
    have h0 : ∀ z ∈ ball (0 : ℂ) 1, φ (E (z, 0)) = 1 := fun z hz => by
      by_contra h1
      exact (eq_empty_iff_forall_notMem.1 hall) z ⟨hz, h1⟩
    have hp : ((0 : ℂ), (0 : ℝ)) ∈ V ×ˢ W :=
      ⟨hDV (mem_closedBall_self zero_le_one), hIW (left_mem_Icc.2 hη.le)⟩
    obtain ⟨h1, -, h2, -, -⟩ := hgood _ hp
    have hhor : ∀ v : ℂ, fderiv ℝ f (0, 0) (v, 0) = 0 := fun v => by
      have heq : (fun z : ℂ => f (z, 0)) =ᶠ[𝓝 0] fun _ => 0 :=
        eventually_of_mem (ball_mem_nhds _ one_pos) fun z hz => by simp [f, h0 z hz]
      have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp (0 : ℂ)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℂ) (0 : ℝ))).congr_of_eventuallyEq heq.symm
      exact congrArg (· v) (hd.unique (hasFDerivAt_const (0 : ℝ) (0 : ℂ)))
    obtain ⟨w, hw⟩ := hφ.transverse _ h2 (h0 0 (mem_ball_self one_pos)) ((0 : ℝ), (1 : ℝ))
    obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hh.mdifferentiableAt (by simp))
      (hφ.contMDiff_im.mdifferentiableAt (by simp)) w).symm.trans hw)
    set u : ℂ × ℝ := mvfderiv (𝓡 3) E.symm (E ((0 : ℂ), (0 : ℝ))) w
    have hu : u.2 = 0 := (hdh _ hp w).symm.trans hw1
    have hu2 : fderiv ℝ f (0, 0) u = 1 :=
      (mfderiv_apply_coordinates hEs hEs' hφ.contMDiff_im h1 w).symm.trans hw2
    rw [show u = (u.1, 0) from Prod.ext rfl hu, hhor] at hu2
    exact zero_ne_one hu2
  have hfreg : ∀ r ∈ D ×ˢ Icc 0 η, r ∈ S → fderiv ℝ f r ≠ 0 := fun r hr hrS h0 => by
    obtain ⟨h1, -, h2, -, -⟩ := hgood r ⟨hDV hr.1, hIW hr.2⟩
    refine hφ.regular _ (hr.2.1.trans_eq h2.symm) hrS (ContinuousLinearMap.ext fun w => ?_)
    exact (mfderiv_apply_coordinates hEs hEs' hφ.contMDiff_im h1 w).trans
      (by rw [show fderiv ℝ ((fun y => (φ y).im) ∘ E) r = 0 from h0]; rfl)
  obtain ⟨z₀, hz₀, hline⟩ := exists_transversal_line hf
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right hS)
    (fun r hr => by simp [f, show φ (E r) = 1 from hr.2]) (fun r hr => hfreg r hr.1 hr.2)
    (isOpen_ball.inter (hS.isOpen_compl.preimage (Continuous.prodMk_left (0 : ℝ)))) hne
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 isOpen_ball z₀ hz₀.1
  have hz₀D : z₀ ∈ D := ball_subset_closedBall hz₀.1
  obtain ⟨T, ρ, C₂, g₂, hT, hρ, hρr, hC₂, hC₂sub, hg₂c, hg₂0, hg₂fix, hg₂fst, hlevel⟩ :=
    exists_levelling hf hS (z₀ := z₀) (η := η) (b := η / 2) (by linarith) hr₀ fun t ht htS => by
      have hr : (z₀, t) ∈ V ×ˢ W := ⟨hDV hz₀D, hIW ht⟩
      obtain ⟨-, -, h2, h3, -⟩ := hgood _ hr
      have ht0 : 0 < t := ht.1.lt_of_ne (fun h' => hz₀.2 (h' ▸ htS))
      have htb : t < η / 2 := not_le.1 fun h' =>
        hoff _ (by rw [show h (E (z₀, t)) = t from h2]; exact h')
          (h3.2 (mem_closedBall_zero_iff.1 hz₀D)) htS
      refine ⟨⟨ht0, htb⟩, ?_, hline t ⟨⟨hz₀D, ht⟩, htS⟩⟩
      filter_upwards [(hV.prod hW).mem_nhds hr,
        (continuous_snd.tendsto _).eventually_const_lt ht0,
        ((Complex.continuous_re.comp (hφ.contMDiff.continuous.comp hEc)).tendsto
          (z₀, t)).eventually_const_lt
          (show (0 : ℝ) < (φ (E (z₀, t))).re by rw [show φ (E (z₀, t)) = 1 from htS]; simp)]
        with q hq hq2 hqre
      exact ⟨fun hqS => by simp [f, show φ (E q) = 1 from hqS], fun hf0 =>
        hφ.eq_one_of_im_eq_zero (hq2.le.trans_eq (hgood q hq).2.2.1.symm) hf0 hqre.le⟩
  have hρD : closedBall z₀ ρ ⊆ D := (closedBall_subset_closedBall hρr).trans <| by
    rw [← closure_ball z₀ hr₀.ne']
    exact (closure_mono hball).trans closure_ball_subset_closedBall
  obtain ⟨C₁, g₁, τ, hC₁, hC₁sub, hg₁c, hg₁0, hg₁fix, hg₁snd, hg₁inv, hg₁in⟩ :=
    exists_bandFieldFlow hV hW hη hDV hIW hz₀D (half_pos hρ)
  have hC₂VW : C₂ ⊆ V ×ˢ W := fun p hp => ⟨hDV (ball_subset_closedBall (hball (hC₂sub hp).1)),
    hIW ⟨(hC₂sub hp).2.1.le, by linarith [(hC₂sub hp).2.2]⟩⟩
  have hC₁VW : C₁ ⊆ V ×ˢ W := fun p hp => ⟨(hC₁sub hp).1, (hC₁sub hp).2.1⟩
  obtain ⟨G₁, hG₁c, hG₁0, hG₁E, hG₁fix⟩ := Chartwise.exists_family_supported E
    hEs.contMDiffOn hEs' g₁ hg₁c hg₁0 hC₁ (fun p hp => (hgood p (hC₁VW hp)).1) hg₁fix
  have hg₁mem : ∀ s, ∀ p ∈ C₁, g₁ s p ∈ C₁ := fun s p hp => by
    by_contra h
    exact h (((g₁ s).injective (hg₁fix s _ h)).symm ▸ hp)
  obtain ⟨G₂, hG₂c, hG₂0, hG₂E, hG₂fix⟩ := Chartwise.exists_family_supported E
    hEs.contMDiffOn hEs' g₂ hg₂c hg₂0 hC₂ (fun p hp => (hgood p (hC₂VW hp)).1) hg₂fix
  have hg₂mem : ∀ s, ∀ p ∈ C₂, g₂ s p ∈ C₂ := fun s p hp => by
    by_contra h
    exact h (((g₂ s).injective (hg₂fix s _ h)).symm ▸ hp)
  have hheight : ∀ s x, h (G₁ s x) = h x := fun s x => by
    by_cases hx : x ∈ E '' C₁
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hG₁E s p (hgood p (hC₁VW hp)).1, (hgood _ (hC₁VW (hg₁mem s p hp))).2.2.1,
        (hgood p (hC₁VW hp)).2.2.1, hg₁snd]
    · rw [hG₁fix s x hx]
  have hsut : ∀ p ∈ C₁, h (E p) = 0 → P.sign (E p) ≠ 0 := fun p hp hp0 => by
    obtain ⟨-, -, h2, -, h4⟩ := hgood p (hC₁VW hp)
    exact h4.resolve_left (not_not_intro (h2.symm.trans hp0))
  -- the new core lies in the old one, and in the tube up to half the height
  have hcore : ∀ x, h x ∈ Icc 0 η → 0 ≤ k (G₁ (-τ) x) → ∃ z ∈ D, x = E (z, h x) ∧
      0 ≤ k x ∧ (h x ≤ η / 2 → z ∈ closedBall z₀ (ρ / 2)) := fun x hx hxk => by
    obtain ⟨z', hz', hzE⟩ := hEsurj (G₁ (-τ) x) ((hheight _ x).symm ▸ hx) hxk
    rw [hheight] at hzE
    set q : ℂ × ℝ := g₁ τ (z', h x)
    have hq2 : q.2 = h x := hg₁snd τ _
    have hback : g₁ (-τ) q = (z', h x) → ‖(g₁ (-τ) q).1‖ ≤ 1 := fun h' => by
      rw [h']; exact mem_closedBall_zero_iff.1 hz'
    have hqq : g₁ (-τ) q = (z', h x) ∧ x = E q := by
      have hsrc : q ∈ E.source := by
        by_cases hc : (z', h x) ∈ C₁
        · exact (hgood _ (hC₁VW (hg₁mem τ _ hc))).1
        · rw [show q = (z', h x) from hg₁fix τ _ hc]
          exact hKE ⟨hz', hx⟩
      have hinv : g₁ (-τ) q = (z', h x) := hg₁inv τ (z', h x)
      exact ⟨hinv, (G₁ (-τ)).injective (show G₁ (-τ) x = G₁ (-τ) (E q) by
        rw [hG₁E _ q hsrc, hinv, hzE])⟩
    obtain ⟨hn, hn'⟩ := hg₁in q (hback hqq.1)
    refine ⟨q.1, mem_closedBall_zero_iff.2 hn, ?_, ?_, fun hle => ?_⟩
    · rw [← hq2]; exact hqq.2
    · rw [hqq.2]
      exact ((hgood q ⟨hDV (mem_closedBall_zero_iff.2 hn), hIW (hq2.symm ▸ hx)⟩).2.2.2.1).2 hn
    · exact mem_closedBall_iff_norm.2 (hn' (hq2.symm ▸ ⟨hx.1, hle⟩))
  have habove : ∀ x, η ≤ h x → G₁ (-τ) x = x := fun x hx => hG₁fix _ x fun ⟨p, hp, hpx⟩ => by
    rw [← hpx, (hgood p (hC₁VW hp)).2.2.1] at hx
    exact hx.not_gt (hC₁sub hp).2.2
  have hpos : ∀ x ∈ E '' C₂, 0 < h x ∧ h x < η / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(hgood p (hC₂VW hp)).2.2.1]
    exact (hC₂sub hp).2
  have hside : ∀ s x, 0 ≤ h (G₂ s x) ↔ 0 ≤ h x := fun s x => by
    by_cases hx : x ∈ E '' C₂
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hG₂E s p (hgood p (hC₂VW hp)).1]
      exact iff_of_true (hpos _ (mem_image_of_mem _ (hg₂mem s p hp))).1.le
        (hpos _ (mem_image_of_mem _ hp)).1.le
    · rw [hG₂fix s x hx]
  have htube : ∀ x, 0 ≤ h x → h x < η / 2 → 0 ≤ k (G₁ (-τ) x) →
      ∃ z ∈ ball z₀ ρ, x = E (z, h x) := fun x hx0 hxη hxk => by
    obtain ⟨z, -, hzx, -, hzt⟩ := hcore x ⟨hx0, by linarith⟩ hxk
    exact ⟨z, mem_ball.2 ((mem_closedBall.1 (hzt hxη.le)).trans_lt (half_lt_self hρ)), hzx⟩
  have hsheet : ∀ x, 0 ≤ h x → 0 ≤ k (G₁ (-τ) x) → (φ (G₂ 1 x) = 1 ↔ h x ∈ T) := by
    intro x hx0 hxk
    rcases lt_or_ge (h x) (η / 2) with hlt | hge
    · obtain ⟨z, hz, hzx⟩ := htube x hx0 hlt hxk
      have hzD : z ∈ D := hρD (ball_subset_closedBall hz)
      rw [hzx, hG₂E 1 _ (hKE ⟨hzD, hx0, by linarith⟩), ← hzx]
      exact hlevel z (ball_subset_closedBall hz) (h x) ⟨hx0, by linarith⟩
    · rw [hG₂fix 1 x fun hx => (hpos x hx).2.not_ge hge]
      refine iff_of_false (hoff x hge ?_) fun hxT => (hT hxT).2.not_ge hge
      rcases le_or_gt (h x) η with hle | hgt
      · obtain ⟨-, -, -, hk0, -⟩ := hcore x ⟨hx0, hle⟩ hxk
        exact hk0
      · rwa [habove x hgt.le] at hxk
  refine ⟨E '' C₁ ∪ E '' C₂, G₁ (-τ), G₂ 1, T, (hC₁.image hEc).union (hC₂.image hEc),
    union_subset (image_subset_iff.2 fun p hp => (hgood p (hC₁VW hp)).2.1)
      (image_subset_iff.2 fun p hp => (hgood p (hC₂VW hp)).2.1),
    fun x hx => ⟨hG₁fix _ x fun h' => hx (.inl h'), hG₂fix 1 x fun h' => hx (.inr h')⟩,
    { height_eq := hheight _, sign_iff := ?_, filled_iff := ?_, above := habove,
      side_iff := hside 1
      fixed := ⟨_, (hC₂.image hEc).isClosed, fun x hx => (hpos x hx).1, hG₂fix 1⟩
      angle := ?_,
      levels_subset := hT.trans (Ioo_subset_Ioo le_rfl (by linarith)), sheet_iff := hsheet,
      climb := ?_ }⟩
  · intro x hx0
    by_cases hx : x ∈ E '' C₁
    · obtain ⟨p, hp, rfl⟩ := hx
      have hne' : ∀ s, P.sign (G₁ s (E p)) ≠ 0 := fun s => by
        have h0 := hheight s (E p)
        rw [hG₁E s p (hgood p (hC₁VW hp)).1] at h0 ⊢
        exact hsut _ (hg₁mem s p hp) (h0.trans hx0)
      have hc : Continuous fun s => P.sign (G₁ s (E p)) :=
        P.contMDiff_sign.continuous.comp (hG₁c.comp (continuous_id.prodMk continuous_const))
      have hsame : ∀ a b, 0 < P.sign (G₁ a (E p)) → 0 < P.sign (G₁ b (E p)) := fun a b ha => by
        by_contra hb
        obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, not_lt.1 hb⟩ ⟨a, ha.le⟩
        exact hne' s hs
      have h0 := hne' 0
      rw [hG₁0] at h0
      have h1 := hsame (-τ) 0
      have h2 := hsame 0 (-τ)
      rw [hG₁0] at h1 h2
      have h3 : 0 < P.sign (G₁ (-τ) (E p)) ↔ 0 < P.sign (E p) := ⟨h1, h2⟩
      exact ⟨⟨fun h' => (h3.1 (h'.lt_of_ne' (hne' _))).le,
        fun h' => (h3.2 (h'.lt_of_ne' h0)).le⟩, by rw [← not_lt, ← not_lt, h3]⟩
    · rw [hG₁fix _ x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x
    have hfil : ∀ p ∈ C₁, E p ∉ P.filled := fun p hp h' =>
      hsut p hp (P.filled_subset h').1 (P.filled_subset h').2
    by_cases hx : x ∈ E '' C₁
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hG₁E _ p (hgood p (hC₁VW hp)).1]
      exact iff_of_false (hfil _ (hg₁mem _ p hp)) (hfil p hp)
    · rw [hG₁fix _ x hx]
  · classical
    let H : ℝ × N → Circle := fun q =>
      if hq : ‖φ (G₂ q.1 q.2) / φ q.2‖ = 1 then ⟨_, mem_sphere_zero_iff_norm.2 hq⟩ else 1
    have hH : ∀ q : ℝ × N, q.2 ∈ P.side → (H q : ℂ) = φ (G₂ q.1 q.2) / φ q.2 := fun q hq => by
      have hn : ‖φ (G₂ q.1 q.2) / φ q.2‖ = 1 := by
        rw [norm_div, hφ.norm_eq_one _ ((hside q.1 q.2).2 hq), hφ.norm_eq_one _ hq, div_one]
      rw [show H q = _ from dif_pos hn]
    obtain ⟨θ, hθ, hθe⟩ := hasLiftOn_of_homotopy (H := H) (S := P.side)
      (continuousOn_iff_continuous_domRestrict.2 (Topology.IsInducing.subtypeVal.continuous_iff.2
        (by
          refine Continuous.congr ?_ fun q => (hH q.1 q.2.2).symm
          exact ((hφ.contMDiff.continuous.comp hG₂c).comp continuous_subtype_val).div
            (hφ.contMDiff.continuous.comp (continuous_snd.comp continuous_subtype_val))
            fun q h0 => by simpa [show φ q.1.2 = 0 from h0] using hφ.norm_eq_one _ q.2.2)))
      ⟨fun _ => 0, continuousOn_const, fun x hx => Circle.ext (by
        rw [hH (0, x) hx, hG₂0, Circle.exp_zero, Circle.coe_one, div_self fun h0 => by
          simpa [h0] using hφ.norm_eq_one _ hx])⟩
    refine ⟨θ, hθ, fun x hx => ?_⟩
    have hx1 := congrArg (fun c : Circle => (c : ℂ)) (hθe x hx)
    rw [Circle.coe_exp, hH (1, x) hx] at hx1
    rw [hx1, div_mul_cancel₀ _ fun h0 => by simpa [h0] using hφ.norm_eq_one _ hx]
  · intro x hx0 hxk hx1
    have hxT := (hsheet x hx0 hxk).1 hx1
    have hlt : h x < η / 2 := (hT hxT).2
    obtain ⟨z, hz, hzx⟩ := htube x hx0 hlt hxk
    have hzD : z ∈ D := hρD (ball_subset_closedBall hz)
    have hp : (z, h x) ∈ V ×ˢ W := ⟨hDV hzD, hIW ⟨hx0, by linarith⟩⟩
    set p : ℂ × ℝ := (z, h x)
    have hφe : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ (G₂ 1 y)).im :=
      hφ.contMDiff_im.comp (G₂ 1).contMDiff
    set f' := (fun y => (φ (G₂ 1 y)).im) ∘ E
    have hf' : ContDiff ℝ ∞ f' := contMDiff_iff_contDiff.1 (hφe.comp hEs)
    have hhor : ∀ v : ℂ, fderiv ℝ f' p (v, 0) = 0 := fun v => by
      have heq : (fun u : ℂ => f' (u, h x)) =ᶠ[𝓝 z] fun _ => 0 := by
        refine eventually_of_mem (isOpen_ball.mem_nhds hz) fun u hu => ?_
        have huD : u ∈ D := hρD (ball_subset_closedBall hu)
        have := (hlevel u (ball_subset_closedBall hu) (h x) ⟨hx0, by linarith⟩).2 hxT
        show (φ (G₂ 1 (E (u, h x)))).im = 0
        rw [hG₂E 1 _ (hKE ⟨huD, hx0, by linarith⟩), show φ (E (g₂ 1 (u, h x))) = 1 from this,
          Complex.one_im]
      have hd := ((hf'.differentiable (by simp) p).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (h x))).congr_of_eventuallyEq heq.symm
      exact congrArg (· v) (hd.unique (hasFDerivAt_const (0 : ℝ) z))
    refine ⟨fderiv ℝ f' p ((0 : ℂ), (1 : ℝ)), fun ha => ?_, ContinuousLinearMap.ext fun w => ?_⟩
    · refine hφ.regular _ ((hside 1 x).2 hx0) hx1 (ContinuousLinearMap.ext fun u => ?_)
      obtain ⟨w, rfl⟩ := ((G₂ 1).mfderivToContinuousLinearEquiv (by simp) x).surjective u
      have hchain := mfderiv_comp x (hφ.contMDiff_im.mdifferentiableAt (by simp))
        ((G₂ 1).contMDiff.mdifferentiableAt (by simp))
      refine ((congrArg (· w) hchain).symm.trans ?_)
      rw [show (fun y => (φ y).im) ∘ G₂ 1 = fun y => (φ (G₂ 1 y)).im from rfl, hzx]
      refine (mfderiv_apply_coordinates hEs hEs' hφe (hgood p hp).1 w).trans ?_
      set v : ℂ × ℝ := mvfderiv (𝓡 3) E.symm (E p) w
      rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) from Prod.ext (by simp) (by simp)]
      change fderiv ℝ f' p _ = 0
      rw [map_add, map_smul, hhor, ha, smul_zero, add_zero]
    · rw [hzx]
      refine (mfderiv_apply_coordinates hEs hEs' hφe (hgood p hp).1 w).trans ?_
      change fderiv ℝ f' p _ = fderiv ℝ f' p (0, 1) * mvfderiv (𝓡 3) h (E p) w
      rw [hdh p hp w]
      set v : ℂ × ℝ := mvfderiv (𝓡 3) E.symm (E p) w
      rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) from Prod.ext (by simp) (by simp)]
      simp only [map_add, map_smul, hhor, zero_add, smul_eq_mul, Prod.snd_add, Prod.smul_snd,
        mul_one]
      ring

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Diffeomorphisms fixed off disjoint sets go together. -/
private theorem exists_glued {n : ℕ} (K : Fin n → Set N)
    (hK : Pairwise fun i j => Disjoint (K i) (K j)) (Γ : Fin n → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N))
    (hΓ : ∀ i, ∀ x ∉ K i, Γ i x = x) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ i x, (∀ j, j ≠ i → x ∉ K j) → G x = Γ i x) ∧
      ∀ x, (∀ i, x ∉ K i) → G x = x := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      (∀ i ∈ s, ∀ x, (∀ j ∈ s, j ≠ i → x ∉ K j) → G x = Γ i x) ∧
      ∀ x, (∀ i ∈ s, x ∉ K i) → G x = x by
    obtain ⟨G, h1, h2⟩ := h Finset.univ
    exact ⟨G, fun i x hx => h1 i (Finset.mem_univ i) x fun j _ => hx j,
      fun x hx => h2 x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun x _ => rfl⟩
  | @insert b s hb ih =>
    obtain ⟨G, h1, h2⟩ := ih
    refine ⟨G.trans (Γ b), fun i hi x hx => ?_, fun x hx => ?_⟩
    · change Γ b (G x) = Γ i x
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [h2 x fun j hj => hx j (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hb)]
      · rw [h1 i hi' x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
        refine hΓ b _ fun hmem => ?_
        have hne : b ≠ i := fun h' => hb (h' ▸ hi')
        by_cases hxi : x ∈ K i
        · have : Γ i x ∈ K i := by
            by_contra h'
            exact h' (((Γ i).injective (hΓ i _ h')).symm ▸ hxi)
          exact disjoint_left.1 (hK hne) hmem this
        · rw [hΓ i x hxi] at hmem
          exact hx b (Finset.mem_insert_self b s) hne hmem
    · change Γ b (G x) = x
      rw [h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hΓ b x (hx b (Finset.mem_insert_self b s))]

/-- **Sectioning.** A sheet that misses the cores above half the height of product bands is
replaced by one with the same class, edge values and homeomorphism type, and the frame by one of
the same measure with the same cores above the bands, so that the new sheet meets each core only
in cross-sections below the height. -/
theorem exists_sections (F : Frame O P) {η : ℝ} (hη : 0 < η)
    (hprod : ∀ i x, P.height x ∈ Icc 0 η → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x))
    (hreg : ∀ i x, P.height x ∈ Icc 0 η → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0)
    (hφ : P.IsSheet φ)
    (hoff : ∀ i x, η / 2 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1) :
    ∃ φ', P.IsSheet φ' ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (P.MeetsEdge φ → P.MeetsEdge φ') ∧ Nonempty (P.sheet φ ≃ₜ P.sheet φ') ∧
      ∃ F' : Frame O P, F'.measure = F.measure ∧ ∃ h : F'.card = F.card, ∀ i,
        {x | 0 ≤ P.height x ∧ 0 ≤ F'.core i x ∧ η ≤ P.height x} =
          {x | 0 ≤ P.height x ∧ 0 ≤ F.core (Fin.cast h i) x ∧ η ≤ P.height x} ∧
        (∀ x, P.height x ∈ Icc 0 η → F'.core i x = 0 →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F'.core i y)) x)) ∧
        (∀ x, P.height x ∈ Icc 0 η → 0 ≤ F'.core i x →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0) ∧
        ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 η ∧
          (∀ x, 0 ≤ P.height x → 0 ≤ F'.core i x → (φ' x = 1 ↔ P.height x ∈ T)) ∧
          ∀ x, 0 ≤ P.height x → 0 ≤ F'.core i x → φ' x = 1 → ∃ a : ℝ, a ≠ 0 ∧
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ' y).im) x =
              a • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x := by
  classical
  have hh := P.isCompactSide.contMDiff
  -- disjoint neighbourhoods of the bands, each missing the other cores
  obtain ⟨B, hB, hBd⟩ := exists_pairwise_disjoint_open
    (K := fun i => {x | P.height x ∈ Icc 0 η ∧ 0 ≤ F.core i x})
    (fun i => P.isCompact_side.of_isClosed_subset ((isClosed_Icc.preimage hh.continuous).inter
      (isClosed_le continuous_const (F.continuous_core i))) fun x hx => hx.1.1)
    fun i j hij => disjoint_left.2 fun x hx hx' => (F.disjoint hij).le_bot ⟨hx.2, hx'.2⟩
  let U : Fin F.card → Set N := fun i => B i ∩ ⋂ j, {x | j ≠ i → F.core j x < 0}
  have hU : ∀ i, IsOpen (U i) := fun i => (hB i).1.inter (isOpen_iInter_of_finite fun j => by
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using isOpen_lt (F.continuous_core j) continuous_const)
  have hband : ∀ i, {x | P.height x ∈ Icc 0 η ∧ 0 ≤ F.core i x} ⊆ U i := fun i x hx =>
    ⟨(hB i).2 hx, mem_iInter.2 fun j hj => not_le.1 fun h' => (F.disjoint hj).le_bot ⟨h', hx.2⟩⟩
  choose K G e T hK hKU hfix hsec using fun i =>
    exists_sectioning_at F i hη (hprod i) (hreg i) hφ (hoff i) (hU i) (hband i)
  have hKd : Pairwise fun i j => Disjoint (K i) (K j) := fun i j hij =>
    (hBd hij).mono ((hKU i).trans inter_subset_left) ((hKU j).trans inter_subset_left)
  obtain ⟨Γ, hΓ, hΓ0⟩ := exists_glued K hKd G fun i x hx => (hfix i x hx).1
  obtain ⟨ε, hε, hε0⟩ := exists_glued K hKd e fun i x hx => (hfix i x hx).2
  have hcase : ∀ x, (∀ i, x ∉ K i) ∨ ∃ i, ∀ j, j ≠ i → x ∉ K j := fun x =>
    (em (∃ i, x ∈ K i)).elim (fun ⟨i, hi⟩ => .inr ⟨i, fun j hj hxj =>
      disjoint_left.1 (hKd hj) hxj hi⟩) fun h => .inl (not_exists.1 h)
  have hheight : ∀ x, P.height (Γ x) = P.height x := fun x => by
    obtain h | ⟨i, hi⟩ := hcase x
    · rw [hΓ0 x h]
    · rw [hΓ i x hi, (hsec i).height_eq]
  have hsign : ∀ x, P.height x = 0 →
      (0 ≤ P.sign (Γ x) ↔ 0 ≤ P.sign x) ∧ (P.sign (Γ x) ≤ 0 ↔ P.sign x ≤ 0) := fun x hx => by
    obtain h | ⟨i, hi⟩ := hcase x
    · rw [hΓ0 x h]; exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hΓ i x hi]; exact (hsec i).sign_iff x hx
  have hsame : P.HasSameSets (P.comap Γ) := by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · show 0 ≤ P.height (Γ x) ↔ 0 ≤ P.height x
      rw [hheight]
    · show P.height (Γ x) = 0 ∧ 0 ≤ P.sign (Γ x) ↔ P.height x = 0 ∧ 0 ≤ P.sign x
      rw [hheight]; exact and_congr_right fun hx => (hsign x hx).1
    · show P.height (Γ x) = 0 ∧ P.sign (Γ x) ≤ 0 ↔ P.height x = 0 ∧ P.sign x ≤ 0
      rw [hheight]; exact and_congr_right fun hx => (hsign x hx).2
    · show Γ x ∈ P.filled ↔ x ∈ P.filled
      obtain h | ⟨i, hi⟩ := hcase x
      · rw [hΓ0 x h]
      · rw [hΓ i x hi]; exact (hsec i).filled_iff x
  have hside : ∀ x, 0 ≤ P.height (ε x) ↔ 0 ≤ P.height x := fun x => by
    obtain h | ⟨i, hi⟩ := hcase x
    · rw [hε0 x h]
    · rw [hε i x hi]; exact (hsec i).side_iff x
  choose C hC hCpos hCfix using fun i => (hsec i).fixed
  have hεfix : ∀ x ∈ (⋃ i, C i)ᶜ, ε x = x := fun x hx => by
    obtain h | ⟨i, hi⟩ := hcase x
    · exact hε0 x h
    · rw [hε i x hi, hCfix i x fun h => hx (mem_iUnion.2 ⟨i, h⟩)]
  have hedge : ∀ x ∈ P.edge, ε x = x := fun x hx => hεfix x fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hCpos i hi).ne' hx
  refine ⟨φ ∘ ε, ?_, fun x hx => congrArg φ (hedge x hx), ?_, ?_, ?_, ?_⟩
  · have hsymm : ∀ x ∈ (⋃ i, C i)ᶜ, ε.symm x = x := fun x hx =>
      (congrArg ε.symm (hεfix x hx).symm).trans (ε.symm_apply_apply x)
    exact hφ.comp_symm ε.symm (isClosed_iUnion_of_finite hC).isOpen_compl
      (fun x hx h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact (show P.height x ≤ 0 from hx).not_gt (hCpos i hi)) hsymm
  · choose θ hθ hθe using fun i => (hsec i).angle
    refine ⟨fun x => ∑ i, if x ∈ P.side then θ i x else 0, ?_, fun x hx => ?_⟩
    · exact continuousOn_finsetSum _ fun i _ => (hθ i).congr fun x hx => if_pos hx
    have hn : φ x ≠ 0 := fun h0 => by simpa [h0] using hφ.norm_eq_one x hx
    have hprod' : Complex.exp ((↑(∑ i, if x ∈ P.side then θ i x else 0) : ℂ) * Complex.I) =
        ∏ i, φ (e i x) / φ x := by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by
        rw [if_pos hx, ← hθe i x hx, mul_div_cancel_right₀ _ hn]
    show _ * φ x = φ (ε x)
    rw [hprod']
    obtain h | ⟨i, hi⟩ := hcase x
    · rw [hε0 x h, Finset.prod_eq_one fun j _ => by rw [(hfix j x (h j)).2, div_self hn], one_mul]
    · rw [hε i x hi, Finset.prod_eq_single i (fun j _ hj => by
        rw [(hfix j x (hi j hj)).2, div_self hn]) (fun h' => absurd (Finset.mem_univ i) h'),
        div_mul_cancel₀ _ hn]
  · intro hm x hx
    have himg : ε.toHomeomorph '' P.sheet (φ ∘ ε) = P.sheet φ := Set.ext fun y =>
      ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨(hside w).2 hw.1, hw.2⟩, fun hy =>
        ⟨ε.symm y, ⟨(hside _).1 (by simpa using hy.1), by simpa using hy.2⟩,
          ε.apply_symm_apply y⟩⟩
    obtain ⟨z, hz, hz0⟩ := hm (ε x) ⟨(hside x).2 hx.1, hx.2⟩
    have hc : ε.toHomeomorph '' connectedComponentIn (P.sheet (φ ∘ ε)) x =
        connectedComponentIn (P.sheet φ) (ε x) := by
      rw [ε.toHomeomorph.image_connectedComponentIn hx, himg]
      rfl
    rw [← hc] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hw, (ε.injective (hedge _ hz0)).symm ▸ hz0⟩
  · refine ⟨(ε.toHomeomorph.subtype fun x => ?_).symm⟩
    exact and_congr_left' (hside x).symm
  obtain ⟨F', hc, hcore, -, -, hm⟩ := F.exists_moved hsame
  refine ⟨F', hm, hc, fun i => ?_⟩
  set j := Fin.cast hc i
  have hkx : ∀ x, F'.core i x = F.core j (Γ x) := fun x => by rw [hcore]; rfl
  -- on the moved core only the motions at the core act
  have hoth : ∀ x, 0 ≤ F.core j (Γ x) → ∀ l, l ≠ j → x ∉ K l := fun x hx l hl hxl => by
    have h1 : Γ x = G l x := hΓ l x fun j' hj' hx' => disjoint_left.1 (hKd hj') hx' hxl
    have h2 : G l x ∈ K l := by
      by_contra h'
      exact h' (((G l).injective (hfix l _ h').1).symm ▸ hxl)
    exact ((mem_iInter.1 (hKU l h2).2 j) hl.symm).not_ge (h1 ▸ hx)
  have hoth' : ∀ x, 0 ≤ F.core j (Γ x) → ∀ᶠ y in 𝓝 x, ε y = e j y := fun x hx => by
    have hev : ∀ᶠ y in 𝓝 x, ∀ l, l ≠ j → y ∉ K l := eventually_all.2 fun l => by
      by_cases hl : l = j
      · exact Eventually.of_forall fun y h => absurd hl h
      · filter_upwards [(hK l).isClosed.isOpen_compl.mem_nhds (hoth x hx l hl)] with y hy _
        exact hy
    exact hev.mono fun y hy => hε j y hy
  have hback : ∀ x, P.height x ∈ Icc 0 η → P.height (Γ x) ∈ Icc 0 η := fun x hx => by
    rwa [hheight]
  refine ⟨Set.ext fun x => ?_, fun x hx hx0 => ?_, fun x hx hx0 => ?_, T j,
    (hsec j).levels_subset, fun x hx hx0 => ?_, fun x hx hx0 hx1 => ?_⟩
  · refine and_congr_right fun _ => and_congr_left fun hxη => ?_
    obtain h | ⟨l, hl⟩ := hcase x
    · rw [hkx, hΓ0 x h]
    · rw [hkx, hΓ l x hl, (hsec l).above x hxη]
  · rw [hkx] at hx0
    rw [show (fun y => (P.height y, F'.core i y)) = (fun y => (P.height y, F.core j y)) ∘ Γ from
      funext fun y => Prod.ext (hheight y).symm (hkx y)]
    exact surjective_mfderiv_comp_diffeo (hh.prodMk_space (F.isStage j).isCompactSide.contMDiff) Γ
      (hprod j (Γ x) (hback x hx) hx0)
  · rw [hkx] at hx0
    intro h0
    refine hreg j (Γ x) (hback x hx) hx0 (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨w, rfl⟩ := (Γ.mfderivToContinuousLinearEquiv (by simp) x).surjective u
    have hchain := mfderiv_comp x (hh.mdifferentiableAt (by simp))
      (Γ.contMDiff.mdifferentiableAt (by simp))
    rw [show P.height ∘ Γ = P.height from funext hheight, h0] at hchain
    exact (congrArg (· w) hchain).symm
  · rw [hkx] at hx0
    show φ (ε x) = 1 ↔ _
    rw [(hoth' x hx0).self_of_nhds]
    exact (hsec j).sheet_iff x hx (by rwa [← hΓ j x (hoth x hx0)])
  · rw [hkx] at hx0
    have hev := hoth' x hx0
    obtain ⟨a, ha, hda⟩ := (hsec j).climb x hx (by rwa [← hΓ j x (hoth x hx0)])
      (by rw [← hev.self_of_nhds]; exact hx1)
    refine ⟨a, ha, ?_⟩
    have heq : (fun y => ((φ ∘ ε) y).im) =ᶠ[𝓝 x] fun y => (φ (e j y)).im :=
      hev.mono fun y hy => by simp [hy]
    rw [heq.mfderiv_eq]
    exact hda

end Frame

end Canon.Sutured

end
