import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# Positive bands with one core

Two positive bands round one curve, with the same sign, give the same framed link up to isotopy:
their directions across the curve differ by a field along it which crosses it in the same sense.

## Main results

* `LayerCollar.equivalent_exchange`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Where two positive bands meet, the change of parameters has positive determinant. -/
theorem SignedBand.IsPositive.det_pos {o : ManifoldOrientation (𝓡 2) F} {b b' : SignedBand F}
    (hb : b.IsPositive o) (hb' : b'.IsPositive o) {p p' : ℝ × ℝ} (h : b.band p = b'.band p')
    {u v : ℝ × ℝ}
    (h₁ : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p (1, 0) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band p' u)
    (h₂ : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p (0, 1) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band p' v) : 0 < u.1 * v.2 - v.1 * u.2 := by
  set B := (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band p').toLinearMap
  have hB : Bijective B := b'.isAnnularBand.bijective_mfderiv p'
  set A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective B hB).symm.toLinearMap ∘ₗ
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p).toLinearMap
  have hA : ∀ x y, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p x = B y → A x = y := fun x y hxy =>
    (LinearEquiv.symm_apply_eq _).2 hxy
  have hpos : 0 < LinearMap.det A := by
    refine (preservesOrientation_self_iff_det_pos A
      (prodOrientation realOrientation realOrientation)).1 ((hb p).comp ?_)
    rw [h]
    exact (hb' p').symm fun y => (LinearEquiv.ofBijective B hB).apply_symm_apply y
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at hpos
  simpa [LinearMap.toMatrix_apply, hA _ _ h₁, hA _ _ h₂] using hpos

namespace LayerCollar

variable (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The differential of the collar depends only on the point. -/
private theorem mfderiv_toFun_congr {p q : F × ℝ} (x : EuclideanSpace ℝ (Fin 2) × ℝ) (h : p = q) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun p x = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun q x := by
  subst h; rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Thickened bands agree on the vertical direction where their points agree. -/
private theorem fderiv_thickBand_up {b b' : SignedBand F} (z : ℝ) {p q : ℝ × ℝ}
    (h : b.band p = b'.band q) :
    fderiv ℝ (c.thickBand b z) (p, 0) ((0, 0), 1) =
      fderiv ℝ (c.thickBand b' z) (q, 0) ((0, 0), 1) := by
  rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply]
  refine (c.mfderiv_toFun_congr _ (show (b.band p, z + 0) = (b'.band q, z + 0) by rw [h])).trans ?_
  exact congrArg (fun x => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun (b'.band q, z + 0) (x, (1 : ℝ)))
    ((map_zero (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band p)).trans
      (map_zero (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band q)).symm)

/-- Two positive bands with one core cross it in the same sense, reckoned with the directions of
their cores. -/
private theorem exists_across {o : ManifoldOrientation (𝓡 2) F} {b b' : SignedBand F}
    (hb : b.IsPositive o) (hb' : b'.IsPositive o) (z : ℝ) {σ : ℝ} (hσ1 : σ * σ = 1)
    {g : CircleReparam}
    (hg : ∀ t, c.thickBand b z ((σ * t, 0), 0) = c.thickBand b' z ((g.toFun t, 0), 0)) (t : ℝ) :
    ∃ w : ℝ × ℝ, fderiv ℝ (c.thickBand b z) ((σ * t, 0), 0) ((0, 1), 0) =
      fderiv ℝ (c.thickBand b' z) ((g.toFun t, 0), 0) (w, 0) ∧ 0 < σ * w.2 := by
  have hband : b.band (σ * t, 0) = b'.band (g.toFun t, 0) := (Prod.ext_iff.1 (c.injective (hg t))).1
  have hpair : (b.band (σ * t, 0), z + 0) = (b'.band (g.toFun t, 0), z + 0) := by rw [hband]
  have h₁ : HasDerivAt (fun x => c.thickBand b z ((σ * x, 0), 0))
      (σ • fderiv ℝ (c.thickBand b z) ((σ * t, 0), 0) ((1, 0), 0)) t :=
    (c.hasDerivAt_thickBand b z (σ * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul σ)
  have h₂ : HasDerivAt (fun x => c.thickBand b' z ((g.toFun x, 0), 0))
      (deriv g.toFun t • fderiv ℝ (c.thickBand b' z) ((g.toFun t, 0), 0) ((1, 0), 0)) t :=
    (c.hasDerivAt_thickBand b' z (g.toFun t)).scomp t (g.differentiable t).hasDerivAt
  simp only [hg] at h₁
  have hv : σ • σ • fderiv ℝ (c.thickBand b z) ((σ * t, 0), 0) ((1, 0), 0) =
      σ • deriv g.toFun t • fderiv ℝ (c.thickBand b' z) ((g.toFun t, 0), 0) ((1, 0), 0) := by
    rw [h₁.unique h₂]
  rw [smul_smul, hσ1, one_smul, smul_smul, ← map_smul,
    show (σ * deriv g.toFun t) • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) = ((σ * deriv g.toFun t, 0), 0) by
      simp,
    c.fderiv_thickBand_apply, c.fderiv_thickBand_apply, c.mfderiv_toFun_congr _ hpair] at hv
  have hvel : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (σ * t, 0) (1, 0) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band (g.toFun t, 0) (σ * deriv g.toFun t, 0) :=
    (Prod.ext_iff.1 ((bijective_differential (c.isLocalDiffeomorph _) (by simp)).1 hv)).1
  obtain ⟨w, hw⟩ := (b'.isAnnularBand.bijective_mfderiv (g.toFun t, 0)).2
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (σ * t, 0) (0, 1))
  refine ⟨w, ?_, ?_⟩
  · rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply, c.mfderiv_toFun_congr _ hpair]
    exact congrArg (fun x => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun
      (b'.band (g.toFun t, 0), z + 0) (x, (0 : ℝ))) hw.symm
  · have h := hb.det_pos hb' hband hvel hw.symm
    simp only [mul_zero, sub_zero] at h
    rw [mul_assoc, mul_left_comm] at h
    exact pos_of_mul_pos_right h (g.deriv_pos t).le

/-- The turns along two positive bands with one core and one sign are homotopic framings. -/
private theorem areFramingsHomotopic_turn {o : ManifoldOrientation (𝓡 2) F} {b b' : SignedBand F}
    (hb : b.IsPositive o) (hb' : b'.IsPositive o) (hs : b.sign = b'.sign) (z : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {g : CircleReparam}
    (hg : ∀ t, c.thickBand b z ((σ * t, 0), 0) = c.thickBand b' z ((g.toFun t, 0), 0)) :
    AreFramingsHomotopic (fun t => c.thickBand b' z ((g.toFun t, 0), 0))
      (fun t => fderiv ℝ (c.thickBand b z) ((σ * t, 0), 0) (turn b.sign (σ * t)))
      (fun t => fderiv ℝ (c.thickBand b' z) ((g.toFun t, 0), 0) (turn b'.sign (g.toFun t))) := by
  have hband : ∀ t, b.band (σ * t, 0) = b'.band (g.toFun t, 0) := fun t =>
    (Prod.ext_iff.1 (c.injective (hg t))).1
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set D : ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun t =>
    fderiv ℝ (c.thickBand b' z) ((g.toFun t, 0), 0) with hD
  set X : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    fderiv ℝ (c.thickBand b z) ((σ * t, 0), 0) ((0, 1), 0) with hXd
  have hX := fun t => c.exists_across hb hb' z hσ1 hg t
  have hZ := fun t => c.fderiv_thickBand_up z (hband t)
  set a : ℝ := (1 - σ) / 4 with ha
  set S := smoothTransition with hS
  set ε : ℝ := ((b.sign : ℤ) : ℝ) with hεd
  have hε : ε ≠ 0 := by simp [hεd]
  set V : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun w t =>
    ((1 - S w) * σ * cos (2 * π * ((1 - S w) * (t + a) + S w * g.toFun t))) • X t +
    (S w * cos (2 * π * ((1 - S w) * (t + a) + S w * g.toFun t))) • D t ((0, 1), 0) +
      (-ε * sin (2 * π * ((1 - S w) * (t + a) + S w * g.toFun t))) • D t ((0, 0), 1) with hV
  have hVs : ContDiff ℝ ∞ (uncurry V) := by
    have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.1 := smoothTransition.contDiff.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        2 * π * ((1 - S p.1) * (p.2 + a) + S p.1 * g.toFun p.2) :=
      contDiff_const.mul (((contDiff_const.sub hS).mul (contDiff_snd.add contDiff_const)).add
        (hS.mul (g.smooth.comp contDiff_snd)))
    have hDs : ∀ x, ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.2 x := fun x =>
      (((c.contDiff_thickBand b' z).fderiv_right le_rfl).comp
        (((g.smooth.comp contDiff_snd).prodMk contDiff_const).prodMk contDiff_const)).clm_apply
        contDiff_const
    have hXs : ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.2 :=
      (((c.contDiff_thickBand b z).fderiv_right le_rfl).comp
        (((contDiff_const.mul contDiff_snd).prodMk contDiff_const).prodMk contDiff_const)).clm_apply
        contDiff_const
    exact (((((contDiff_const.sub hS).mul contDiff_const).mul hφ.cos).smul hXs).add
      ((hS.mul hφ.cos).smul (hDs _))).add ((contDiff_const.mul hφ.sin).smul (hDs _))
  clear_value V D X
  have hVw : ∀ w, ContDiff ℝ ∞ (V w) := fun w => hVs.comp
    ((contDiff_const (c := w)).prodMk contDiff_id)
  refine ⟨V, hVs, fun w => ⟨hVw w, fun t => ?_,
    fun t k h => ?_⟩, funext fun t => ?_, funext fun t => ?_⟩
  · have hD1 : D (t + 1) = D t := by
      simpa [hD, g.map_add_one] using c.fderiv_thickBand_add_int b' z ((g.toFun t, 0), 0) 1
    have hX1 : X (t + 1) = X t := by
      rcases hσ with rfl | rfl
      · simpa [hXd] using congrArg (· ((0, 1), 0)) (c.fderiv_thickBand_add_int b z ((t, 0), 0) 1)
      · simpa [hXd, mul_add, sub_eq_add_neg, add_comm] using
          congrArg (· ((0, 1), 0)) (c.fderiv_thickBand_add_int b z ((-t, 0), 0) (-1))
    have hφ : (1 - S w) * (t + 1 + a) + S w * g.toFun (t + 1) =
        (1 - S w) * (t + a) + S w * g.toFun t + 1 := by rw [g.map_add_one]; ring
    have h2 : ∀ x : ℝ, 2 * π * (x + 1) = 2 * π * x + 2 * π := fun x => by ring
    simp only [hV]
    rw [hφ, hX1, hD1, h2, cos_add_two_pi, sin_add_two_pi]
  · obtain ⟨x, hx, hpos⟩ := hX t
    have hd : deriv (fun s => c.thickBand b' z ((g.toFun s, 0), 0)) t =
        deriv g.toFun t • D t ((1, 0), 0) := by
      rw [hD]
      exact ((c.hasDerivAt_thickBand b' z (g.toFun t)).scomp t
        (g.differentiable t).hasDerivAt).deriv
    simp only [hV, hd] at h
    simp only [hXd, hD, hx, ← map_smul, ← map_add] at h
    have e := c.injective_fderiv_thickBand _ _ _ h
    set φ := (1 - S w) * (t + a) + S w * g.toFun t
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, mul_one, add_zero,
      zero_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at e
    have hsin : sin (2 * π * φ) = 0 := by simpa [hε] using e.2
    have hc : ((1 - S w) * (σ * x.2) + S w) * cos (2 * π * φ) = 0 := by linarith [e.1.2]
    have : 0 < (1 - S w) * (σ * x.2) + S w := by
      rcases (smoothTransition.le_one w).lt_or_eq with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (by rw [hS]; linarith) hpos)
          (smoothTransition.nonneg w)
      · rw [hS, h1]; norm_num
    have h' := sin_sq_add_cos_sq (2 * π * φ)
    rw [hsin, (mul_eq_zero.1 hc).resolve_left this.ne'] at h'
    norm_num at h'
  · have key : cos (2 * π * (t + a)) = σ * cos (2 * π * t) ∧
        sin (2 * π * (t + a)) = σ * sin (2 * π * t) ∧ cos (2 * π * (σ * t)) = cos (2 * π * t) ∧
        sin (2 * π * (σ * t)) = σ * sin (2 * π * t) := by
      rcases hσ with rfl | rfl
      · simp [ha]
      · rw [ha, show (1 - (-1 : ℝ)) / 4 = 1 / 2 by norm_num,
          show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring]
        simp [cos_add_pi, sin_add_pi]
    have hv : turn b.sign (σ * t) = cos (2 * π * t) • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
        (-(σ * ε) * sin (2 * π * t)) • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
      simp [turn, key.2.2.1, key.2.2.2, hεd]; ring
    rw [hv, map_add, map_smul, map_smul, hZ]
    simp only [hV, hS, smoothTransition.zero, sub_zero, one_mul, zero_mul, zero_smul, add_zero,
      key.1, key.2.1, ← mul_assoc, hσ1]
    simp only [hXd, hD, show -ε * σ = -(σ * ε) by ring]
  · have hv : turn b'.sign (g.toFun t) = cos (2 * π * g.toFun t) • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
        (-ε * sin (2 * π * g.toFun t)) • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
      simp [turn, hεd, hs]
    rw [hv, map_add, map_smul, map_smul]
    simp only [hV, hS, smoothTransition.one, sub_self, zero_mul, zero_smul, zero_add, one_mul, hD]

/-- Two positive bands with one core and one sign may be exchanged. -/
theorem equivalent_exchange (u v : List (SignedBand F)) {o : ManifoldOrientation (𝓡 2) F}
    {b b' : SignedBand F} (hb : b.IsPositive o) (hb' : b'.IsPositive o)
    (hcore : b.core.range = b'.core.range) (hs : b.sign = b'.sign) :
    c.Equivalent (u ++ b :: v) (u ++ b' :: v) := by
  set z : ℝ := (u.length : ℝ) with hzd
  have hrange : range (fun t => c.thickBand b z ((t, 0), 0)) ⊆
      range (fun t => c.thickBand b' z ((t, 0), 0)) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ : b.band (t, 0) ∈ b'.core.range :=
      hcore ▸ mem_range_self (f := b.core.toFun) t
    exact ⟨t', congrArg (fun x => c.toFun (x, z + 0)) ht'⟩
  have hinj : ∀ (a : SignedBand F) (s t : ℝ),
      c.thickBand a z ((s, 0), 0) = c.thickBand a z ((t, 0), 0) → ∃ k : ℤ, t = s + k :=
    fun a s t h => (a.isAnnularBand.injective_mod _ _ (Prod.ext_iff.1 (c.injective h)).1).2
  obtain ⟨r, g, hg⟩ := exists_circleReparam
    ((c.contDiff_thickBand b z).comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))
    ((c.contDiff_thickBand b' z).comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))
    (c.periodic_thickBand b z) (c.periodic_thickBand b' z) (c.deriv_thickBand_ne_zero b z)
    (c.deriv_thickBand_ne_zero b' z) (hinj b) (hinj b') hrange
  set σ : ℝ := if r then -1 else 1 with hσd
  have hσ : ∀ t, (if r then -t else t) = σ * t := fun t => by cases r <;> simp [hσd]
  replace hg : ∀ t, c.thickBand b z ((σ * t, 0), 0) = c.thickBand b' z ((g.toFun t, 0), 0) :=
    fun t => hσ t ▸ hg t
  have hW := c.areFramingsHomotopic_turn hb hb' hs z
    (σ := σ) (by cases r <;> simp [hσd]) hg
  have hget : ∀ i (h₁ : i < (u ++ b :: v).length) (h₂ : i < (u ++ b' :: v).length), i ≠ u.length →
      (u ++ b :: v)[i] = (u ++ b' :: v)[i] := fun i _ _ hi => by
    rcases lt_or_gt_of_ne hi with hi | hi
    · simp [List.getElem_append_left hi]
    · simp [List.getElem_append_right hi.le, List.getElem_cons,
        show i - u.length ≠ 0 by omega]
  set e : Fin (u ++ b :: v).length ≃ Fin (u ++ b' :: v).length := finCongr (by simp) with he
  refine .rel _ _ (.inl ⟨fun i => decide (i.val = u.length) && r, e, .refl,
    fun i => if i.val = u.length then g else .id, ?_, ?_⟩)
  · show ∀ (i : Fin (u ++ b :: v).length) (t : ℝ),
      (if (decide (i.val = u.length) && r) then (c.layeredLink (u ++ b :: v)).curve i (-t)
        else (c.layeredLink (u ++ b :: v)).curve i t) =
      (c.layeredLink (u ++ b' :: v)).curve (e i) ((if i.val = u.length then g else .id).toFun t)
    intro i t
    by_cases hi : i.val = u.length
    · simp only [hi, decide_true, Bool.true_and, if_true, ← apply_ite, hσ]
      simpa [layeredLink, he, hi, hzd] using hg t
    · simp [layeredLink, he, hi, hget i.val i.isLt (e i).isLt hi, CircleReparam.id]
      rfl
  · show ∀ i : Fin (u ++ b :: v).length, AreFramingsHomotopic
      (fun t => (c.layeredLink (u ++ b' :: v)).curve (e i)
        ((if i.val = u.length then g else .id).toFun t))
      (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1)
        (if (decide (i.val = u.length) && r) then (c.layeredLink (u ++ b :: v)).curve i (-t)
          else (c.layeredLink (u ++ b :: v)).curve i t)
        (if (decide (i.val = u.length) && r) then (c.layeredLink (u ++ b :: v)).framing i (-t)
          else (c.layeredLink (u ++ b :: v)).framing i t))
      (fun t => (c.layeredLink (u ++ b' :: v)).framing (e i)
        ((if i.val = u.length then g else .id).toFun t))
    intro i
    simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    by_cases hi : i.val = u.length
    · simp only [hi, decide_true, Bool.true_and, if_true, ← apply_ite, hσ]
      simpa [layeredLink, he, hi, hzd] using hW
    · simp [layeredLink, he, hi, hget i.val i.isLt (e i).isLt hi, CircleReparam.id]
      exact (c.isFraming_turn _ _).homotopic_refl

end LayerCollar

end Canon
