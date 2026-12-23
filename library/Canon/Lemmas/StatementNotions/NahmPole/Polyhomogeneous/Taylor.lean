/-
The Taylor expansion at the boundary of functions smooth up to it.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Taylor expansion at the boundary

A function smooth up to the boundary `y = 0` is the sum of its Taylor polynomial in `y` of degree
less than `N` and a function conormal of order `N`.

## Main definitions

* `KapustinWitten.IsFlatToOrder W N f`: the normal derivatives below `N` vanish at the boundary.
* `KapustinWitten.normalTaylor W N f`: the Taylor polynomial.

## Main results

* `KapustinWitten.IsFlatToOrder.isConormal`: flatness of order `N` gives conormality of order `N`.
* `KapustinWitten.isFlatToOrder_sub_normalTaylor`: the remainder is flat.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set Coord} {f g : Coord → E}

/-- The closed half space of coordinates. -/
def closedUpperPart : Set Coord := {z | 0 ≤ z 3}

/-- A derivative along a coordinate up to the boundary of the half space. -/
def halfDeriv (W : Set Coord) (μ : Fin 4) (f : Coord → E) (z : Coord) : E :=
  fderivWithin ℝ f (W ∩ closedUpperPart) z (Pi.single μ 1)

/-- The closed half space is closed. -/
theorem isClosed_closedUpperPart : IsClosed closedUpperPart :=
  isClosed_le continuous_const (continuous_apply 3)

/-- The open half space lies in the closed one. -/
theorem upperPart_subset : upperPart ⊆ closedUpperPart :=
  fun z (hz : 0 < z 3) => show 0 ≤ z 3 from hz.le

/-- An open set cut by the half space has unique derivatives. -/
theorem uniqueDiffOn_inter_closedUpperPart (hW : IsOpen W) :
    UniqueDiffOn ℝ (W ∩ closedUpperPart) := by
  rw [inter_comm]
  refine UniqueDiffOn.inter (uniqueDiffOn_convex ?_ ?_) hW
  · exact convex_halfSpace_ge (f := fun z : Coord => z 3)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0
  · exact ⟨Pi.single 3 1, interior_maximal upperPart_subset isOpen_upperPart
      (show (0 : ℝ) < (Pi.single 3 1 : Coord) 3 by simp)⟩

/-- Derivatives up to the boundary of a smooth function are smooth up to it. -/
theorem contDiffOn_halfDeriv (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart))
    (μ : Fin 4) : ContDiffOn ℝ ∞ (halfDeriv W μ f) (W ∩ closedUpperPart) :=
  (hf.fderivWithin (uniqueDiffOn_inter_closedUpperPart hW) le_rfl).clm_apply contDiffOn_const

/-- In the interior the derivative up to the boundary is the derivative. -/
theorem halfDeriv_eq (hW : IsOpen W) {z : Coord} (hz : z ∈ W ∩ upperPart) (μ : Fin 4) :
    halfDeriv W μ f z = fderiv ℝ f z (Pi.single μ 1) := by
  rw [halfDeriv, fderivWithin_of_mem_nhds (mem_of_superset
    ((hW.inter isOpen_upperPart).mem_nhds hz) (inter_subset_inter_right W upperPart_subset))]

/-- A function smooth up to the boundary is smooth in the interior. -/
theorem contDiffAt_of_contDiffOn_closedUpperPart (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)) {z : Coord} (hz : z ∈ W ∩ upperPart) :
    ContDiffAt ℝ ∞ f z :=
  hf.contDiffAt (mem_of_superset ((hW.inter isOpen_upperPart).mem_nhds hz)
    (inter_subset_inter_right W upperPart_subset))

/-- **Conormality.**  A function smooth up to the boundary is conormal of order zero. -/
theorem isConormal_of_contDiffOn (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)) :
    IsConormal 0 W f := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun z hz => contDiffAt_of_contDiffOn_closedUpperPart hW hf hz,
      fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨C, hC⟩ := (hK.inter_right isClosed_closedUpperPart).exists_bound_of_continuousOn
      (hf.continuousOn.mono fun z hz => ⟨hKW hz.1, hz.2⟩)
    exact ⟨C, fun z hz => by simpa [conormalDeriv] using hC z ⟨hz.1, upperPart_subset hz.2⟩⟩
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨(ih hf).of_le (Nat.zero_le _), fun μ => ?_⟩
    refine (ih (f := fun z => (if μ = 3 then z 3 else 1) • halfDeriv W μ f z) ?_).congr hW
      fun z hz => by simp [conormalDeriv, halfDeriv_eq hW hz]
    refine ContDiffOn.smul ?_ (contDiffOn_halfDeriv hW hf μ)
    split_ifs
    exacts [(contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn, contDiffOn_const]

/-- The normal derivatives below `N` of a function smooth up to the boundary vanish on it. -/
def IsFlatToOrder (W : Set Coord) : ℕ → (Coord → E) → Prop
  | 0, f => ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)
  | N + 1, f => ContDiffOn ℝ ∞ f (W ∩ closedUpperPart) ∧ (∀ z ∈ W, z 3 = 0 → f z = 0) ∧
      IsFlatToOrder W N (halfDeriv W 3 f)

/-- Flatness depends on the values up to the boundary. -/
theorem IsFlatToOrder.congr : ∀ {N} {f g : Coord → E},
    IsFlatToOrder W N f → EqOn f g (W ∩ closedUpperPart) → IsFlatToOrder W N g
  | 0, _, _, h, he => ContDiffOn.congr h fun z hz => (he hz).symm
  | N + 1, f, g, h, he =>
    ⟨h.1.congr fun z hz => (he hz).symm,
      fun z hz h0 => (he ⟨hz, h0.ge⟩).symm.trans (h.2.1 z hz h0),
      IsFlatToOrder.congr h.2.2 fun z hz => by
        simp only [halfDeriv, fderivWithin_congr (fun w hw => (he hw).symm) (he hz).symm]⟩

/-- One step: a function vanishing on the boundary whose normal derivative is conormal of order
`b ≥ 0` is conormal of order `b + 1`. -/
theorem isConormalUpTo_add_one_of_halfDeriv (hW : IsOpen W) {b : ℝ} (hb : 0 ≤ b) :
    ∀ {n : ℕ} {f : Coord → E}, ContDiffOn ℝ ∞ f (W ∩ closedUpperPart) →
      (∀ z ∈ W, z 3 = 0 → f z = 0) → IsConormal b W (halfDeriv W 3 f) →
        IsConormalUpTo n (b + 1) W f := by
  intro n
  induction n with
  | zero =>
    intro f hf h0 hg
    refine ⟨fun z hz => contDiffAt_of_contDiffOn_closedUpperPart hW hf hz,
      fun l hl K hK hKW => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
    obtain ⟨C, hC⟩ := (hg 0).2 [] le_rfl _ hK.cthickening hrW
    obtain ⟨B, hB⟩ := (hK.inter_right isClosed_closedUpperPart).exists_bound_of_continuousOn
      (hf.continuousOn.mono fun z hz => ⟨hKW hz.1, hz.2⟩)
    refine ⟨max (max C 0) (max B 0 / r ^ (b + 1)), fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    simp only [conormalDeriv]
    rcases lt_or_ge r (z 3) with hry | hry
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
      exact mul_le_mul ((hB z ⟨hz.1, hy.le⟩).trans (le_max_left _ _))
        (Real.rpow_le_rpow hr.le hry.le (by linarith)) (Real.rpow_nonneg hr.le _)
        (le_max_right _ _)
    set γ : ℝ → Coord := fun s => Function.update z 3 s
    have hγc : Continuous γ := continuous_const.update 3 continuous_id
    have hγ : ∀ s, dist (γ s) z = |s - z 3| := fun s => by
      refine le_antisymm ((dist_pi_le_iff (abs_nonneg _)).2 fun μ => ?_) ?_
      · rcases eq_or_ne μ 3 with rfl | hμ
        · simp [γ, Real.dist_eq]
        · simp [γ, hμ]
      · simpa [γ, Real.dist_eq] using dist_le_pi_dist (γ s) z 3
    have hmem : ∀ s ∈ Icc 0 (z 3), γ s ∈ Metric.cthickening r K := fun s hs =>
      Metric.mem_cthickening_of_dist_le _ z _ _ hz.1 (by
        rw [hγ, abs_le]; constructor <;> linarith [hs.1, hs.2])
    have hc : ContinuousOn (f ∘ γ) (Icc 0 (z 3)) :=
      hf.continuousOn.comp hγc.continuousOn fun s hs =>
        ⟨hrW (hmem s hs), by simpa [closedUpperPart, γ] using hs.1⟩
    have hd : ∀ s ∈ Ico 0 (z 3), HasDerivWithinAt (f ∘ γ) (halfDeriv W 3 f (γ s)) (Ici s) s := by
      intro s hs
      have hmem' : γ s ∈ W ∩ closedUpperPart :=
        ⟨hrW (hmem s (Ico_subset_Icc_self hs)), by simpa [closedUpperPart, γ] using hs.1⟩
      refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := Ici s ∩ γ ⁻¹' (W ∩ closedUpperPart))
        ((hf.differentiableOn (by simp) _ hmem').hasFDerivWithinAt.comp_hasDerivWithinAt s
          (hasDerivAt_update z 3 s).hasDerivWithinAt fun r hr => hr.2) ?_
      refine inter_mem self_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hγc.isOpen_preimage W hW).mem_nhds hmem'.1)]
        with r hr hrW'
      exact ⟨hrW', by simpa [closedUpperPart, γ] using hs.1.trans hr⟩
    have hbound : ∀ s ∈ Ico 0 (z 3), ‖halfDeriv W 3 f (γ s)‖ ≤ max C 0 * z 3 ^ b := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have hg0 := contDiffOn_halfDeriv hW hf 3
        have hlim : Tendsto (fun s => ‖halfDeriv W 3 f (γ s)‖) (𝓝[Ioo 0 (z 3)] 0)
            (𝓝 ‖halfDeriv W 3 f (γ 0)‖) := by
          refine (hg0.continuousOn.norm.comp hγc.continuousOn
            (fun s hs => ?_) 0 (left_mem_Icc.2 hy.le)).mono_left
              (nhdsWithin_mono _ Ioo_subset_Icc_self)
          exact ⟨hrW (hmem s hs), by simpa [closedUpperPart, γ] using hs.1⟩
        have hne : (𝓝[Ioo 0 (z 3)] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hy
        refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => ?_)
        refine (hC (γ s) ⟨hmem s (Ioo_subset_Icc_self hs),
          by simpa [upperPart, γ] using hs.1⟩).trans ?_
        simp only [γ, Function.update_self]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2.le hb) (le_max_right _ _))
      · refine (hC (γ s) ⟨hmem s (Ico_subset_Icc_self hs),
          by simpa [upperPart, γ] using hs0⟩).trans ?_
        simp only [γ, Function.update_self]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs0.le _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hs.2.le hb) (le_max_right _ _))
    have key := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd hbound (z 3)
      (right_mem_Icc.2 hy.le)
    have e0 : f (γ 0) = 0 := h0 _ (hrW (hmem 0 (left_mem_Icc.2 hy.le))) (by simp [γ])
    rw [Function.comp_apply, Function.comp_apply, e0, sub_zero, sub_zero,
      show γ (z 3) = z by simp [γ]] at key
    refine key.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _)))
    rw [Real.rpow_add_one hy.ne', mul_assoc]
  | succ n ih =>
    intro f hf h0 hg
    refine isConormalUpTo_succ.2 ⟨(ih hf h0 hg).of_le (Nat.zero_le _), fun μ => ?_⟩
    by_cases hμ : μ = 3
    · subst hμ
      refine ((IsConormalUpTo.bilinear hW (ContinuousLinearMap.lsmul ℝ ℝ)
        (isConormal_rpow hW 1 n) (hg n)).congr hW fun z hz => ?_).mono (le_of_eq (add_comm b 1))
      simp [conormalDeriv, halfDeriv_eq hW hz]
    refine (ih (f := halfDeriv W μ f) (contDiffOn_halfDeriv hW hf μ) (fun z hz hz0 => ?_)
      ((hg.deriv μ).congr hW fun z hz => ?_)).congr hW fun z hz => ?_
    · -- Along a line in the boundary the function is zero.
      have hline : ∀ s : ℝ, (z + s • (Pi.single μ 1 : Coord)) 3 = 0 := fun s => by
        simp [hz0, Ne.symm hμ]
      have hd : HasDerivWithinAt (fun s : ℝ => f (z + s • (Pi.single μ 1 : Coord)))
          (halfDeriv W μ f z) ((fun s : ℝ => z + s • (Pi.single μ 1 : Coord)) ⁻¹' W) 0 :=
        (hf.differentiableOn (by simp) z ⟨hz, hz0.ge⟩).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq
          0 (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord)).const_add z
            |>.congr_deriv (one_smul _ _)).hasDerivWithinAt (fun s hs => ⟨hs, (hline s).ge⟩)
          (by simp)
      have hopen : (fun s : ℝ => z + s • (Pi.single μ 1 : Coord)) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
        ((hW.preimage (continuous_const.add (continuous_id.smul continuous_const)))).mem_nhds
          (by simpa using hz)
      have hzero : HasDerivWithinAt (fun s : ℝ => f (z + s • (Pi.single μ 1 : Coord))) 0
          ((fun s : ℝ => z + s • (Pi.single μ 1 : Coord)) ⁻¹' W) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) _ (0 : E)).congr (fun s hs => h0 _ hs (hline s))
          (h0 _ (by simpa using hz) (hline 0))
      exact ((hd.hasDerivAt hopen).unique (hzero.hasDerivAt hopen))
    · -- The derivatives commute in the interior.
      have hsm := contDiffAt_of_contDiffOn_closedUpperPart hW hf hz
      have hev : ∀ ν, halfDeriv W ν f =ᶠ[𝓝 z] fun w => fderiv ℝ f w (Pi.single ν 1) := fun ν => by
        filter_upwards [(hW.inter isOpen_upperPart).mem_nhds hz] with w hw
        exact halfDeriv_eq hW hw ν
      have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
        (hsm.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
      simp only [conormalDeriv, hμ, if_false, one_smul, halfDeriv_eq hW hz,
        (hev 3).fderiv_eq, (hev μ).fderiv_eq]
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simpa using (hsm.isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq
          (Pi.single μ 1) (Pi.single 3 1)
    · simp [conormalDeriv, hμ, halfDeriv_eq hW hz]

/-- Flatness of order `N` gives conormality of order `N`. -/
theorem IsFlatToOrder.isConormal (hW : IsOpen W) : ∀ {N : ℕ} {f : Coord → E},
    IsFlatToOrder W N f → IsConormal (N : ℝ) W f
  | 0, _, h => by simpa using isConormal_of_contDiffOn hW h
  | N + 1, _, h => fun n => by
    simpa using isConormalUpTo_add_one_of_halfDeriv hW N.cast_nonneg h.1 h.2.1
      (IsFlatToOrder.isConormal hW h.2.2)

/-- The coefficient of `y ^ k` in the expansion at the boundary. -/
def normalCoeff (W : Set Coord) : ℕ → (Coord → E) → (Fin 3 → ℝ) → E
  | 0, f => fun x => f (Fin.snoc x 0)
  | k + 1, f => fun x => ((k : ℝ) + 1)⁻¹ • normalCoeff W k (halfDeriv W 3 f) x

/-- The Taylor polynomial in `y` at the boundary of degree less than `N`. -/
def normalTaylor (W : Set Coord) (N : ℕ) (f : Coord → E) (z : Coord) : E :=
  ∑ k ∈ Finset.range N, z 3 ^ k • normalCoeff W k f (Fin.init z)

/-- The coefficients are smooth on the boundary part of `W`. -/
theorem contDiffOn_normalCoeff (hW : IsOpen W) :
    ∀ {k : ℕ} {f : Coord → E}, ContDiffOn ℝ ∞ f (W ∩ closedUpperPart) →
      ContDiffOn ℝ ∞ (normalCoeff W k f) {x | (Fin.snoc x 0 : Coord) ∈ W}
  | 0, _, hf => by
    refine hf.comp (ContDiff.contDiffOn (contDiff_pi.2 fun μ => ?_))
      fun x hx => ⟨hx, le_of_eq (Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 0 x).symm⟩
    induction μ using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]; exact contDiff_const
    | cast a =>
      simp only [Fin.snoc_castSucc]; exact contDiff_apply ℝ ℝ a
  | k + 1, _, hf =>
    (contDiffOn_normalCoeff (k := k) hW (contDiffOn_halfDeriv hW hf 3)).const_smul _

/-- The Taylor remainder is flat, on a set that contains the projection to the boundary of each of
its points. -/
theorem isFlatToOrder_sub_normalTaylor (hW : IsOpen W)
    (hbase : ∀ z ∈ W, (Fin.snoc (Fin.init z) 0 : Coord) ∈ W) :
    ∀ {N : ℕ} {f : Coord → E}, ContDiffOn ℝ ∞ f (W ∩ closedUpperPart) →
      IsFlatToOrder W N fun z => f z - normalTaylor W N f z := by
  have hT : ∀ {k : ℕ} {h : Coord → E}, ContDiffOn ℝ ∞ h (W ∩ closedUpperPart) →
      ContDiffOn ℝ ∞ (fun z : Coord => normalCoeff W k h (Fin.init z))
        (W ∩ closedUpperPart) := fun hh =>
    (contDiffOn_normalCoeff hW hh).comp
      (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ (Fin.castSucc a)).contDiffOn
      fun z hz => hbase z hz.1
  intro N
  induction N with
  | zero => exact fun {f} hf => ContDiffOn.congr hf fun z _ => by simp [normalTaylor]
  | succ N ih =>
    intro f hf
    have hsm : ∀ k, ContDiffOn ℝ ∞ (fun z : Coord => z 3 ^ k • normalCoeff W k f (Fin.init z))
        (W ∩ closedUpperPart) := fun k =>
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow k).contDiffOn.smul (hT hf)
    refine ⟨hf.sub (ContDiffOn.sum fun k _ => hsm k), fun z hz hz0 => ?_,
      (ih (contDiffOn_halfDeriv hW hf 3)).congr fun z hz => ?_⟩
    · have hzz : Fin.snoc (Fin.init z) 0 = z := by
        rw [← hz0, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_init_self]
      simp [normalTaylor, Finset.sum_range_succ', hz0, normalCoeff, hzz]
    · have hu : UniqueDiffWithinAt ℝ (W ∩ closedUpperPart) z :=
        uniqueDiffOn_inter_closedUpperPart hW z hz
      have hdk : ∀ k, fderivWithin ℝ (fun w : Coord => w 3 ^ k • normalCoeff W k f (Fin.init w))
          (W ∩ closedUpperPart) z (Pi.single 3 1) =
            ((k : ℝ) * z 3 ^ (k - 1)) • normalCoeff W k f (Fin.init z) := fun k => by
        let J : Coord →L[ℝ] (Fin 3 → ℝ) :=
          ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc
        have hc : DifferentiableWithinAt ℝ (normalCoeff W k f)
            {x | (Fin.snoc x 0 : Coord) ∈ W} (Fin.init z) :=
          (contDiffOn_normalCoeff hW hf).differentiableOn (by simp) _ (hbase z hz.1)
        have h2 : HasFDerivWithinAt (fun w : Coord => normalCoeff W k f (Fin.init w))
            ((fderivWithin ℝ (normalCoeff W k f) {x | (Fin.snoc x 0 : Coord) ∈ W}
              (Fin.init z)).comp J) (W ∩ closedUpperPart) z :=
          hc.hasFDerivWithinAt.comp z J.hasFDerivAt.hasFDerivWithinAt fun w hw => hbase w hw.1
        have h3 : HasFDerivWithinAt (fun w : Coord => w 3 ^ k)
            (((k : ℝ) * z 3 ^ (k - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
            (W ∩ closedUpperPart) z := by
          simpa using ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ)
            (3 : Fin 4) z).pow k).hasFDerivWithinAt
        rw [(show HasFDerivWithinAt (fun w : Coord => w 3 ^ k • normalCoeff W k f (Fin.init w)) _
          (W ∩ closedUpperPart) z from h3.smul h2).fderivWithin hu]
        have hJ : J (Pi.single 3 1) = 0 := funext fun a =>
          Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ)
            (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne) _
        simp [hJ]
      have hd : ∀ k, DifferentiableWithinAt ℝ
          (fun w : Coord => w 3 ^ k • normalCoeff W k f (Fin.init w)) (W ∩ closedUpperPart) z :=
        fun k => (hsm k).differentiableOn (by simp) z hz
      simp only [halfDeriv, normalTaylor]
      rw [fderivWithin_fun_sub hu (hf.differentiableOn (by simp) z hz)
        (DifferentiableWithinAt.fun_sum fun k _ => hd k),
        fderivWithin_fun_sum hu fun k _ => hd k]
      simp only [sub_apply, _root_.sum_apply, hdk]
      refine congrArg _ ?_
      simp only [Finset.sum_range_succ', normalCoeff, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      field_simp

end KapustinWitten
