import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy

/-!
# A letter and its inverse as a parallel pair

If the collar is affine across a band near its core, a letter of a layered link followed by its
inverse becomes a parallel pair after an isotopy: the upper component moves down beside the lower
one, and both framings make their turn in the middle of the period.

## Main results

* `LayerCollar.exists_parallelPair`.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.LayerCollar

open SpatialFramedLink (FitsAt replace)
open LayerCancel (far ParallelPair)
open LayerCrossing (turnFactor phase)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- A thickened band of the inverse letter one level higher. -/
theorem thickBand_inverse_succ (b : SignedBand F) (z : ℝ) :
    c.thickBand b.inverse (z + 1) = fun p => c.thickBand b z (p + ((0, 0), 1)) := funext fun p => by
  show c.toFun (b.band p.1, z + 1 + p.2) = c.toFun (b.band (p.1 + 0), z + (p.2 + 1))
  rw [add_zero, add_comm p.2, add_assoc]

/-- A line of a thickened band parallel to the core, framed across the band with a turning angle,
fits in a place where it misses the other components. -/
theorem fitsAt_thickBand_line (b : SignedBand F) (z a y : ℝ) {L : SpatialFramedLink}
    {i : Fin L.numComponents} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : ε ≠ 0)
    (hne : ∀ k, k ≠ i → ∀ s t, c.thickBand b z ((s, a), y) ≠ L.curve k t) :
    FitsAt L i (fun t => c.thickBand b z ((t, a), y)) fun t =>
      fderiv ℝ (c.thickBand b z) ((t, a), y) ((0, κ * cos (φ t)), ε * (κ * sin (φ t))) := by
  have hline : ContDiff ℝ ∞ fun t : ℝ => ((t, a), y) :=
    (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have hd : ∀ t, HasDerivAt (fun t => c.thickBand b z ((t, a), y))
      (fderiv ℝ (c.thickBand b z) ((t, a), y) ((1, 0), 0)) t := fun t => by
    have hl : HasFDerivAt (c.thickBand b z) (fderiv ℝ (c.thickBand b z) ((t, a), y)) ((t, a), y) :=
      ((c.contDiff_thickBand b z).differentiable (by simp) _).hasFDerivAt
    have hf : HasDerivAt (fun x : ℝ => ((x, a), y)) ((1, 0), 0) t :=
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a)).prodMk (hasDerivAt_const t y)
    exact hl.comp_hasDerivAt t hf
  have hadd : ∀ t, fderiv ℝ (c.thickBand b z) ((t + 1, a), y) =
      fderiv ℝ (c.thickBand b z) ((t, a), y) := fun t => by
    simpa using c.fderiv_thickBand_add_int b z ((t, a), y) 1
  refine ⟨(c.contDiff_thickBand b z).comp hline, fun t => ?_, fun t h => ?_, fun s t h => ?_, hne,
    ⟨?_, fun t => ?_, fun t r h => ?_⟩⟩
  · simpa using c.thickBand_add_int b z ((t, a), y) 1
  · have := c.injective_fderiv_thickBand b z _ (((hd t).deriv.symm.trans h).trans (map_zero _).symm)
    simp at this
  · exact (b.isAnnularBand.injective_mod _ _ (Prod.ext_iff.1 (c.injective h)).1).2
  · exact (((c.contDiff_thickBand b z).fderiv_right le_rfl).comp hline).clm_apply
      ((contDiff_const.prodMk (contDiff_const.mul hφ.cos)).prodMk
        (contDiff_const.mul (contDiff_const.mul hφ.sin)))
  · simp only [hadd, hφp t, cos_add_two_pi, sin_add_two_pi]
  · rw [(hd t).deriv, ← map_smul] at h
    have h' := Prod.ext_iff.1 (c.injective_fderiv_thickBand b z _ h)
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero, mul_eq_zero, hκ.ne', hε,
      false_or] at h'
    have := sin_sq_add_cos_sq (φ t)
    rw [h'.1.2, h'.2] at this
    norm_num at this

/-- The angle between one even turn and a turn in the middle of the period. -/
private def angle (u t : ℝ) : ℝ := 2 * π * ((1 - u) * t + u * phase t)

private theorem contDiff_angle : ContDiff ℝ ∞ (uncurry angle) :=
  contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (LayerCrossing.contDiff_phase.comp contDiff_snd)))

private theorem angle_add_one (u t : ℝ) : angle u (t + 1) = angle u t + 2 * π := by
  have h := LayerCrossing.phase_add_int t 1
  rw [Int.cast_one] at h
  simp only [angle, h]
  ring

/-- The scale between one and `δ`. -/
private def scale (δ u : ℝ) : ℝ := 1 - u + u * δ

private theorem scale_pos {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < scale δ u := by
  rcases hu.1.eq_or_lt with rfl | h
  · simp [scale]
  · simp only [scale]
    nlinarith [hu.2]

/-- If the collar is affine across the band `b` at level `k`, a link in which that band and its
inverse are the layers `k` and `k + 1` is isotopic, component by component, to one in which they
are a parallel pair, all other components unchanged. -/
theorem exists_parallelPair (b : SignedBand F) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hlin : ∀ x s y, |s| ≤ r → |y| ≤ r → c.thickBand b k ((x, s), y) =
      c.thickBand b k ((x, 0), 0) + fderiv ℝ (c.thickBand b k) ((x, 0), 0) ((0, s), y))
    (w : List (SignedBand F)) (hk : k + 1 < w.length) (hb : w[k] = b)
    (hb' : w[k + 1] = b.inverse) :
    ∃ (A : SpatialFramedLink) (e : Fin (c.layeredLink w).numComponents ≃ Fin A.numComponents),
      (c.layeredLink w).IsIsotopicVia A e ∧
      Nonempty (ParallelPair A (e ⟨k + 1, hk⟩) (e ⟨k, (Nat.lt_succ_self k).trans hk⟩)) ∧
      ∀ m, m ≠ ⟨k + 1, hk⟩ → m ≠ ⟨k, (Nat.lt_succ_self k).trans hk⟩ →
        A.curve (e m) = (c.layeredLink w).curve m ∧
          A.framing (e m) = (c.layeredLink w).framing m := by
  set L := c.layeredLink w
  set P := c.thickBand b k with hPd
  let i : Fin L.numComponents := ⟨k + 1, hk⟩
  let j : Fin L.numComponents := ⟨k, (Nat.lt_succ_self k).trans hk⟩
  have hij : j ≠ i := fun h => by simpa [i, j] using congrArg Fin.val h
  set S := Real.smoothTransition
  have hS : ∀ u, S u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set ε : ℝ := ((b.sign : ℤ) : ℝ) with hεd
  have hε : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or b.sign with h | h <;> simp [hεd, h]
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have habs : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  set δ : ℝ := min r 1 / 16 with hδd
  have hδ : 0 < δ := div_pos (lt_min hr one_pos) (by norm_num)
  have hδr : 8 * δ ≤ r ∧ 8 * δ ≤ 1 / 2 := by
    constructor <;> rw [hδd] <;> linarith [min_le_left r 1, min_le_right r 1]
  have hPs : ContDiff ℝ ∞ P := c.contDiff_thickBand b k
  -- what other components are met at given levels
  have hlevel : ∀ (m : Fin L.numComponents) s a y t, P ((s, a), y) = L.curve m t →
      ((m : ℕ) : ℝ) = k + y ∧ b.band (s, a) = w[(m : ℕ)].band (t, 0) := fun m s a y t h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (c.injective h)
    simp only [add_zero] at h1 h2
    exact ⟨h2.symm, h1⟩
  -- the lower component
  have hcj : L.curve j = fun t => P ((t, 0), 0) := funext fun t => by
    show c.thickBand w[k] (k : ℕ) ((t, 0), 0) = _
    rw [hb]
  have hwj : L.framing j = fun t => fderiv ℝ P ((t, 0), 0)
      ((0, scale δ 0 * cos (angle 0 t)), -ε * (scale δ 0 * sin (angle 0 t))) := funext fun t => by
    show fderiv ℝ (c.thickBand w[k] (k : ℕ)) ((t, 0), 0) (turn (w[k]).sign t) = _
    rw [hb]
    simp [turn, scale, angle, hεd, P]
  have hfj : ∀ u, FitsAt L j (fun t => P ((t, 0), 0)) fun t => fderiv ℝ P ((t, 0), 0)
      ((0, scale δ (S u) * cos (angle (S u) t)), -ε * (scale δ (S u) * sin (angle (S u) t))) :=
    fun u => c.fitsAt_thickBand_line b k 0 0 (contDiff_angle.comp (contDiff_prodMk_right (S u)))
      (angle_add_one (S u)) (scale_pos hδ (hS u)) (neg_ne_zero.2 hε0) fun m hm s t h =>
        (SpatialFramedLink.fitsAt_self L j).ne_curve m hm s t (by rw [hcj]; exact h)
  set L₁ := replace (hfj 1)
  have hiso₁ : L.IsIsotopicVia L₁ (Equiv.refl _) := by
    refine L.isIsotopicVia_replace_family (C := fun _ t => P ((t, 0), 0))
      (W := fun u t => fderiv ℝ P ((t, 0), 0)
        ((0, scale δ (S u) * cos (angle (S u) t)), -ε * (scale δ (S u) * sin (angle (S u) t))))
      (hPs.comp ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const)) ?_ hfj hcj.symm ?_
    · have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hsc : ContDiff ℝ ∞ fun q : ℝ × ℝ => scale δ (S q.1) :=
        (contDiff_const.sub hu).add (hu.mul contDiff_const)
      have hang : ContDiff ℝ ∞ fun q : ℝ × ℝ => angle (S q.1) q.2 :=
        contDiff_angle.comp (hu.prodMk contDiff_snd)
      exact ((hPs.fderiv_right le_rfl).comp
        ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const)).clm_apply
          ((contDiff_const.prodMk (hsc.mul hang.cos)).prodMk
            (contDiff_const.mul (hsc.mul hang.sin)))
    · rw [hwj]
      simp [S, Real.smoothTransition.zero]
  -- the upper component
  have hci : L.curve i = fun t => P ((t, 0), 1) := funext fun t => by
    show c.thickBand w[k + 1] ((k + 1 : ℕ) : ℝ) ((t, 0), 0) = _
    rw [hb', Nat.cast_add, Nat.cast_one, c.thickBand_inverse_succ]
    simp [P]
  have hwi : L.framing i = fun t => fderiv ℝ P ((t, 0), 1)
      ((0, scale δ 0 * cos (angle 0 t)), ε * (scale δ 0 * sin (angle 0 t))) := funext fun t => by
    show fderiv ℝ (c.thickBand w[k + 1] ((k + 1 : ℕ) : ℝ)) ((t, 0), 0) (turn (w[k + 1]).sign t) = _
    rw [hb', Nat.cast_add, Nat.cast_one, c.thickBand_inverse_succ, fderiv_comp_add_right]
    simp [turn, scale, angle, hεd, P, SignedBand.inverse]
  set height : ℝ → ℝ := fun u => 1 - S u + S u * (-(2 * ε * δ)) with hheight
  have hfi : ∀ u, FitsAt L₁ i (fun t => P ((t, S u * δ), height u)) fun t =>
      fderiv ℝ P ((t, S u * δ), height u)
        ((0, scale δ (S u) * cos (angle (S u) t)), ε * (scale δ (S u) * sin (angle (S u) t))) :=
    fun u => c.fitsAt_thickBand_line b k (S u * δ) (height u)
      (contDiff_angle.comp (contDiff_prodMk_right (S u)))
      (angle_add_one (S u)) (scale_pos hδ (hS u)) hε0 fun m hm s t h => by
        have hcm : L₁.curve m = L.curve m := by
          rcases eq_or_ne m j with rfl | hmj
          · exact (SpatialFramedLink.replace_curve_self (hfj 1)).trans hcj.symm
          · exact SpatialFramedLink.replace_curve_of_ne (hfj 1) hmj
        rw [hcm] at h
        obtain ⟨hl, hp⟩ := hlevel m _ _ _ _ h
        have hy : -1 < height u ∧ height u ≤ 1 := by
          obtain ⟨h0, h1⟩ := hS u
          have h2 : |2 * ε * δ| ≤ 1 / 4 := by
            rw [abs_mul, abs_mul, habs, abs_two, abs_of_pos hδ]
            linarith [hδr.2]
          obtain ⟨h3, h4⟩ := abs_le.1 h2
          simp only [hheight]
          constructor <;> nlinarith
        have hmi : (m : ℕ) ≠ k + 1 := fun e => hm (Fin.ext e)
        have hmk : (m : ℕ) = k := by
          have h1 : (k : ℝ) - 1 < (m : ℕ) := by linarith
          have h2 : ((m : ℕ) : ℝ) ≤ k + 1 := by linarith
          have h3 : (m : ℕ) ≤ k + 1 := by exact_mod_cast h2
          have h4 : k ≤ (m : ℕ) := by
            by_contra hlt
            have : ((m : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (not_le.1 hlt)
            linarith
          omega
        simp only [hmk] at hp hl
        rw [hb] at hp
        have h0 := (b.isAnnularBand.injective_mod _ _ hp).1
        have hS0 : S u = 0 := (mul_eq_zero.1 (show S u * δ = 0 from h0)).resolve_right hδ.ne'
        simp [hheight, hS0] at hl
  have hne : ∀ m, m ≠ j → L₁.curve m = L.curve m ∧ L₁.framing m = L.framing m := fun m hm =>
    ⟨SpatialFramedLink.replace_curve_of_ne (hfj 1) hm,
      SpatialFramedLink.replace_framing_of_ne (hfj 1) hm⟩
  set A := replace (hfi 1)
  have hiso₂ : L₁.IsIsotopicVia A (Equiv.refl _) := by
    refine L₁.isIsotopicVia_replace_family (C := fun u t => P ((t, S u * δ), height u))
      (W := fun u t => fderiv ℝ P ((t, S u * δ), height u)
        ((0, scale δ (S u) * cos (angle (S u) t)), ε * (scale δ (S u) * sin (angle (S u) t))))
      ?_ ?_ hfi ?_ ?_
    · have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact hPs.comp ((contDiff_snd.prodMk (hu.mul contDiff_const)).prodMk
        ((contDiff_const.sub hu).add (hu.mul contDiff_const)))
    · have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hsc : ContDiff ℝ ∞ fun q : ℝ × ℝ => scale δ (S q.1) :=
        (contDiff_const.sub hu).add (hu.mul contDiff_const)
      have hang : ContDiff ℝ ∞ fun q : ℝ × ℝ => angle (S q.1) q.2 :=
        contDiff_angle.comp (hu.prodMk contDiff_snd)
      exact ((hPs.fderiv_right le_rfl).comp
        ((contDiff_snd.prodMk (hu.mul contDiff_const)).prodMk
          ((contDiff_const.sub hu).add (hu.mul contDiff_const)))).clm_apply
            ((contDiff_const.prodMk (hsc.mul hang.cos)).prodMk
              (contDiff_const.mul (hsc.mul hang.sin)))
    · rw [(hne i hij.symm).1, hci]
      simp [hheight, S, Real.smoothTransition.zero]
    · rw [(hne i hij.symm).2, hwi]
      simp [hheight, S, Real.smoothTransition.zero]
  refine ⟨A, Equiv.refl _, hiso₁.trans hiso₂, ?_, fun m hmi hmj => ?_⟩
  swap
  · exact ⟨(SpatialFramedLink.replace_curve_of_ne (hfi 1) hmi).trans (hne m hmj).1,
      (SpatialFramedLink.replace_framing_of_ne (hfi 1) hmi).trans (hne m hmj).2⟩
  -- the coordinates round the lower component
  let M : ℝ × ℂ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (δ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        ((-(ε * δ)) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hMapply : ∀ t z, M (t, z) = ((t, δ * z.re), -(ε * δ) * z.im) := fun _ _ => rfl
  set G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x => P (M x)
  have hGd : ∀ x v, fderiv ℝ G x v = fderiv ℝ P (M x) (M v) := fun x v =>
    DFunLike.congr_fun ((hPs.differentiable (by simp) _).hasFDerivAt.comp x M.hasFDerivAt).fderiv v
  have hsmall : ∀ {z : ℂ}, ‖z‖ ≤ 8 → |δ * z.re| ≤ 8 * δ ∧ |-(ε * δ) * z.im| ≤ 8 * δ :=
    fun {z} hz => by
      have h1 := (Complex.abs_re_le_norm z).trans hz
      have h2 := (Complex.abs_im_le_norm z).trans hz
      rw [abs_mul, abs_mul, abs_neg, abs_mul, habs, abs_of_pos hδ, one_mul]
      exact ⟨by nlinarith, by nlinarith⟩
  have hang1 : ∀ t, turnFactor t = ⟨cos (angle 1 t), sin (angle 1 t)⟩ := fun t => by
    refine Complex.ext ?_ ?_ <;> rw [LayerCrossing.turnFactor]
    · rw [Complex.exp_ofReal_mul_I_re]; simp [angle]
    · rw [Complex.exp_ofReal_mul_I_im]; simp [angle]
  have hS1 : S 1 = 1 := Real.smoothTransition.one
  have hsame : ∀ m, m ≠ i → A.curve m = L₁.curve m ∧ A.framing m = L₁.framing m := fun m hm =>
    ⟨SpatialFramedLink.replace_curve_of_ne (hfi 1) hm,
      SpatialFramedLink.replace_framing_of_ne (hfi 1) hm⟩
  refine ⟨{
    chart := G
    ne := hij.symm
    contDiff_chart := hPs.comp M.contDiff
    periodic_chart := fun t z => ?_
    injective_mod := fun x y h => ?_
    injective_fderiv := fun x v v' h => ?_
    affine := fun t z hz => ?_
    curve_upper := fun t => ?_
    framing_upper := fun t => ?_
    curve_lower := fun t => ?_
    framing_lower := fun t => ?_
    others := fun m hmi hmj t x hx h => ?_ }⟩
  · simp only [G, hMapply]
    simpa using c.thickBand_add_int b k ((t, δ * z.re), -(ε * δ) * z.im) 1
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (c.injective h)
    obtain ⟨hs, n, hn⟩ := b.isAnnularBand.injective_mod _ _ e1
    refine ⟨Complex.ext ?_ ?_, n, ?_⟩
    · exact mul_left_cancel₀ hδ.ne' (show δ * x.2.re = δ * y.2.re from hs)
    · exact mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero hε0 hδ.ne'))
        (show -(ε * δ) * x.2.im = -(ε * δ) * y.2.im from add_left_cancel e2)
    · exact hn
  · rw [hGd, hGd] at h
    have h' := c.injective_fderiv_thickBand b k _ h
    obtain ⟨t, z⟩ := v
    obtain ⟨t', z'⟩ := v'
    rw [hMapply, hMapply] at h'
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1.1 (Complex.ext (mul_left_cancel₀ hδ.ne' h'.1.2)
      (mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero hε0 hδ.ne')) h'.2))
  · obtain ⟨h1, h2⟩ := hsmall hz
    rw [hGd]
    simp only [G, hMapply, Complex.zero_re, Complex.zero_im, mul_zero]
    exact hlin t _ _ (h1.trans hδr.1) (h2.trans hδr.1)
  · refine (congrFun (SpatialFramedLink.replace_curve_self (hfi 1)) t).trans ?_
    simp only [G, hMapply, hheight, hS1, far]
    refine congrArg P (Prod.ext (Prod.ext rfl ?_) ?_) <;> ring
  · refine (congrFun (SpatialFramedLink.replace_framing_self (hfi 1)) t).trans ?_
    rw [hGd]
    simp only [hMapply, hheight, hS1, far, hang1, Complex.conj_re, Complex.conj_im, scale]
    refine congrArg₂ (fun x v => fderiv ℝ P x v) (Prod.ext (Prod.ext rfl ?_) ?_)
      (Prod.ext (Prod.ext rfl ?_) ?_) <;> ring
  · refine (congrFun ((hsame j hij).1.trans (SpatialFramedLink.replace_curve_self (hfj 1))) t).trans
      ?_
    simp [G, hMapply]
  · refine (congrFun ((hsame j hij).2.trans
      (SpatialFramedLink.replace_framing_self (hfj 1))) t).trans ?_
    rw [hGd]
    simp only [hMapply, hS1, hang1, scale, Complex.zero_re, Complex.zero_im, mul_zero]
    refine congrArg (fderiv ℝ P ((t, 0), 0)) (Prod.ext (Prod.ext rfl ?_) ?_) <;> ring
  · rw [(hsame m hmi).1, (hne m hmj).1] at h
    obtain ⟨t', z⟩ := x
    simp only [G, hMapply] at h
    obtain ⟨hl, -⟩ := hlevel m _ _ _ _ h.symm
    obtain ⟨-, h2⟩ := hsmall hx
    have hy := abs_le.1 (h2.trans hδr.2)
    refine hmj (Fin.ext ?_)
    show (m : ℕ) = k
    have h3 : (m : ℕ) ≤ k := by
      by_contra hlt
      have : (k : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast (not_le.1 hlt)
      linarith [hy.2]
    have h4 : k ≤ (m : ℕ) := by
      by_contra hlt
      have : ((m : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (not_le.1 hlt)
      linarith [hy.1]
    omega

end Canon.LayerCollar
