/-
Germs of arcs turned round their puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.ChartBall
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs

/-!
# Turned germs

An arc that leaves a puncture along a radius of a chart is changed inside the disc of the germ:
near the puncture it is the radius turned by the angle `β`, and from the parameter `δ` on it is
the old arc.

## Main definitions and statements

* `Skein.RogerYang.Poisson.turnAngle δ β`, `turnGerm χ d δ β k`.
* `Skein.RogerYang.Poisson.exists_turned`: turning a germ free of crossings is an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] {χ : OpenPartialHomeomorph Sbar ℂ} {d : ℂ}
  {δ β : ℝ} {k : ℝ → Sbar}

/-- The angle of the turn at the parameter `t`: `β` up to `δ / 2` and `0` from `δ` on. -/
def turnAngle (δ β t : ℝ) : ℝ :=
  β * (1 - Real.smoothTransition ((2 * t - δ) / δ))

/-- The arc `k`, which starts as the radius `t ↦ t d` of the chart, with its germ turned by `β`. -/
def turnGerm (χ : OpenPartialHomeomorph Sbar ℂ) (d : ℂ) (δ β : ℝ) (k : ℝ → Sbar) (t : ℝ) :
    Sbar :=
  if t < δ then χ.symm ((t : ℂ) * (Complex.exp ((turnAngle δ β t : ℂ) * Complex.I) * d)) else k t

theorem turnAngle_of_le_half (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ / 2) : turnAngle δ β t = β := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

theorem turnAngle_of_ge (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : turnAngle δ β t = 0 := by
  rw [turnAngle, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
  ring

theorem contDiff_turnAngle (δ β : ℝ) : ContDiff ℝ ∞ (turnAngle δ β) :=
  contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)))

theorem turnGerm_of_le_half (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ / 2) :
    turnGerm χ d δ β k t = χ.symm ((t : ℂ) * (Complex.exp ((β : ℂ) * Complex.I) * d)) := by
  rw [turnGerm, if_pos (by linarith), turnAngle_of_le_half hδ ht]

theorem turnGerm_of_ge {t : ℝ} (ht : δ ≤ t) : turnGerm χ d δ β k t = k t :=
  if_neg ht.not_gt

/-- A turn by `0` changes nothing. -/
theorem turnGerm_zero (hk : ∀ t ∈ Icc (0 : ℝ) δ, k t = χ.symm ((t : ℂ) * d)) {t : ℝ}
    (ht : 0 ≤ t) : turnGerm χ d δ 0 k t = k t := by
  rcases lt_or_ge t δ with h | h
  · simp [turnGerm, h, turnAngle, hk t ⟨ht, h.le⟩]
  · exact turnGerm_of_ge h

/-- The angle depends smoothly on the turn and the parameter. -/
theorem contDiff_turnAngle_mul (δ β : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => turnAngle δ (β * p.1) p.2 :=
  (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const δ)))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] {V : Set Sbar} {v : Sbar}

section Germ

variable (hχ : IsEndChart V χ v) (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Icc 0 1)) (hδ : 0 < δ)
  (hδ1 : δ ≤ 1 / 2) (hball : ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ → z ∈ χ.target)
  (hgerm : ∀ t ∈ Icc (0 : ℝ) δ, k t = χ.symm ((t : ℂ) * d))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A turned radius has the norm of the radius. -/
theorem norm_turned {θ t : ℝ} (ht : 0 ≤ t) (d : ℂ) :
    ‖(t : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * d)‖ = t * ‖d‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht]

include hgerm hδ in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Up to `δ` the turned germ is the turned radius. -/
theorem turnGerm_of_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    turnGerm χ d δ β k t =
      χ.symm ((t : ℂ) * (Complex.exp ((turnAngle δ β t : ℂ) * Complex.I) * d)) := by
  rcases ht.2.eq_or_lt with rfl | h
  · rw [turnGerm_of_ge le_rfl, turnAngle_of_ge hδ le_rfl, hgerm _ ht]
    simp
  · exact if_pos h

include hball hgerm in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- On the germ the chart reads the radius. -/
theorem chart_apply_germ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    k t ∈ χ.source ∧ χ (k t) = (t : ℂ) * d := by
  have h1 : (t : ℂ) * d ∈ χ.target := hball _ (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d))
  rw [hgerm t ht]
  exact ⟨χ.map_target h1, χ.right_inv h1⟩

include hgerm hball hδ in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Where the chart reads the arc, the turned germ is the turned reading. -/
theorem turnGerm_eq_symm {t : ℝ} (ht : 0 ≤ t) (hts : k t ∈ χ.source) :
    turnGerm χ d δ β k t =
      χ.symm (χ (k t) * Complex.exp ((turnAngle δ β t : ℂ) * Complex.I)) := by
  rcases le_or_gt t δ with h | h
  · rw [turnGerm_of_le hδ hgerm ⟨ht, h⟩, (chart_apply_germ hball hgerm ⟨ht, h⟩).2]
    ring_nf
  · rw [turnGerm_of_ge h.le, turnAngle_of_ge hδ h.le]
    simp [χ.left_inv hts]

include hχ hk hδ hball hgerm in
/-- The turn depends smoothly on its angle. -/
theorem contMDiffOn_turnGerm (β : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => turnGerm χ d δ (β * p.1) k p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨u, t⟩ ⟨-, ht⟩
  have hkk : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => k p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (u, t) :=
    (hk t ht).comp (u, t) contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun p hp => hp.2
  rcases lt_or_ge δ t with h | h
  · refine hkk.congr_of_eventuallyEq ?_ (turnGerm_of_ge h.le)
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const continuous_snd).mem_nhds h)] with p hp
    exact turnGerm_of_ge (le_of_lt hp)
  obtain ⟨hsrc, hval⟩ := chart_apply_germ hball hgerm ⟨ht.1, h⟩
  set w : ℝ × ℝ → ℂ := fun p =>
    χ (k p.2) * Complex.exp ((turnAngle δ (β * p.1) p.2 : ℂ) * Complex.I) with hw
  have hev : ∀ᶠ p in 𝓝[univ ×ˢ Icc (0 : ℝ) 1] ((u, t) : ℝ × ℝ), k p.2 ∈ χ.source :=
    hkk.continuousWithinAt (χ.open_source.mem_nhds hsrc)
  have hwd : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ w (univ ×ˢ Icc (0 : ℝ) 1) (u, t) := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℝ => χ (k p.2))
        (univ ×ˢ Icc (0 : ℝ) 1) (u, t) :=
      (hχ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hsrc)).comp_contMDiffWithinAt (u, t) hkk
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        Complex.exp ((turnAngle δ (β * p.1) p.2 : ℂ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_turnAngle_mul δ β)).mul contDiff_const).cexp
    exact (h1.contDiffWithinAt.mul h2.contDiffWithinAt).contMDiffWithinAt
  have hwt : w (u, t) ∈ χ.target := by
    refine hball _ ?_
    simp only [hw, hval]
    rw [mul_assoc, mul_comm d, norm_turned ht.1]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg d)
  refine ((hχ.contMDiffOn_symm.contMDiffAt (χ.open_target.mem_nhds hwt)).comp_contMDiffWithinAt
    (u, t) hwd).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev, self_mem_nhdsWithin] with p hp hp'
    exact turnGerm_eq_symm hδ hball hgerm hp'.2.1 hp
  · exact turnGerm_eq_symm hδ hball hgerm ht.1 hsrc

include hχ hk hδ hδ1 hball hgerm in
/-- The turned germ is immersed where it is turned. -/
theorem injective_mfderivWithin_turnGerm (hd : d ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (turnGerm χ d δ β k) (Icc (0 : ℝ) 1) t) := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hsrc, hval⟩ := chart_apply_germ hball hgerm ht
  set E : ℝ → ℂ := fun x => Complex.exp ((turnAngle δ β x : ℂ) * Complex.I) with hE
  have hev : turnGerm χ d δ β k =ᶠ[𝓝[Icc (0 : ℝ) 1] t] χ.symm ∘ fun x => χ (k x) * E x := by
    filter_upwards [(hk t ht1).continuousWithinAt (χ.open_source.mem_nhds hsrc),
      self_mem_nhdsWithin] with x hx hx'
    exact turnGerm_eq_symm hδ hball hgerm hx'.1 hx
  have het := turnGerm_eq_symm (β := β) hδ hball hgerm ht.1 hsrc
  rw [hev.mfderivWithin_eq het]
  have hread : DifferentiableWithinAt ℝ (fun x => χ (k x)) (Icc 0 1) t :=
    (((hχ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hsrc)).comp_contMDiffWithinAt t
      (hk t ht1)).contDiffWithinAt).differentiableWithinAt (by simp)
  have hD : derivWithin (fun x => χ (k x)) (Icc 0 1) t = d := by
    have h1 := hread.hasDerivWithinAt.mono
      (Icc_subset_Icc le_rfl (by linarith : δ ≤ (1 : ℝ)))
    have h2 : HasDerivWithinAt (fun x : ℝ => (x : ℂ) * d) d (Icc 0 δ) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt).mul_const d).hasDerivWithinAt
        (s := Icc (0 : ℝ) δ) (x := t))
    exact (uniqueDiffOn_Icc hδ t ht).eq_deriv _ h1 (h2.congr
      (fun x hx => (chart_apply_germ hball hgerm hx).2) hval)
  have hθ : HasDerivAt (fun x => turnAngle δ β x) (deriv (turnAngle δ β) t) t :=
    ((contDiff_turnAngle δ β).differentiable (by simp) t).hasDerivAt
  have hlin : HasDerivAt (fun x => (turnAngle δ β x : ℂ) * Complex.I)
      (((deriv (turnAngle δ β) t : ℝ) : ℂ) * Complex.I) t :=
    HasDerivAt.mul_const hθ.ofReal_comp Complex.I
  have hE' : HasDerivAt E (E t * (((deriv (turnAngle δ β) t : ℝ) : ℂ) * Complex.I)) t :=
    HasDerivAt.cexp (f := fun x => (turnAngle δ β x : ℂ) * Complex.I) hlin
  have hz : HasDerivWithinAt (fun x => χ (k x) * E x)
      (derivWithin (fun x => χ (k x)) (Icc 0 1) t * E t +
        χ (k t) * (E t * (((deriv (turnAngle δ β) t : ℝ) : ℂ) * Complex.I))) (Icc 0 1) t :=
    hread.hasDerivWithinAt.fun_mul hE'.hasDerivWithinAt
  refine injective_mfderivWithin_symm_comp (z := fun x => χ (k x) * E x) hχ
    (uniqueDiffOn_Icc zero_lt_one t ht1) hz ?_ ?_
  · rw [hD, hval,
      show d * E t + (t : ℂ) * d * (E t * (((deriv (turnAngle δ β) t : ℝ) : ℂ) * Complex.I))
          = d * E t * (1 + ((t * deriv (turnAngle δ β) t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    refine mul_ne_zero (mul_ne_zero hd (Complex.exp_ne_zero _)) fun h => ?_
    simpa using congrArg Complex.re h
  · refine hball _ ?_
    rw [hval, mul_assoc, mul_comm d, norm_turned ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)

end Germ

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- **A germ turned round its puncture.**  If the disc of a germ meets the other branches only
outside the height intervals of the germ, the turned arcs carry the same heights and their link
is isotopic to the old one. -/
theorem exists_turned [T2Space Sbar] {m : ℕ} {k : Fin m → ℝ → Sbar} {G : Fin m → ℝ × ℝ → ℝ}
    {j : Fin m} (hk : IsArcSystem V k) (hG : IsHeights k G) (hχ : IsEndChart V χ v) (hd : d ≠ 0)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hball : ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ → z ∈ χ.target)
    (hgerm : ∀ t ∈ Icc (0 : ℝ) δ, k j t = χ.symm ((t : ℂ) * d))
    (hsep : ∀ j', ∀ t' ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ δ * ‖d‖ → k j' t' = χ.symm z →
      (j', t') ≠ (j, ‖z‖ / ‖d‖) →
        G j (‖z‖ / ‖d‖, 1) < G j' (t', -1) ∨ G j' (t', 1) < G j (‖z‖ / ‖d‖, -1))
    (β : ℝ) :
    let k' := Function.update k j (turnGerm χ d δ β (k j))
    IsArcSystem V k' ∧ IsHeights k' G ∧ ∀ L L' : Link V,
      L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun i => heightBand (k i) (G i)) →
      L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun i => heightBand (k' i) (G i)) → LinkClass.mk L = LinkClass.mk L' := by
  set K : ℝ → Fin m → ℝ → Sbar := fun u =>
    Function.update k j (turnGerm χ d δ (β * u) (k j)) with hK
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => K q.1 i q.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · simp only [hK, Function.update_self]
      exact contMDiffOn_turnGerm hχ (hk.contMDiffOn i) hδ hball hgerm β
    · simp only [hK, Function.update_of_ne hi]
      exact (hk.contMDiffOn i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  -- a branch of the turned system is a turned radius or an old branch
  have hbr : ∀ (u : ℝ) (i : Fin m), ∀ t ∈ Icc (0 : ℝ) 1,
      ((i = j ∧ t < δ) ∧ ∃ z : ℂ, z ∈ χ.target ∧ ‖z‖ = t * ‖d‖ ∧ K u i t = χ.symm z) ∨
        (¬(i = j ∧ t < δ) ∧ K u i t = k i t) := by
    intro u i t ht
    by_cases h : i = j ∧ t < δ
    · obtain ⟨rfl, h2⟩ := h
      refine Or.inl ⟨⟨rfl, h2⟩, (t : ℂ) *
        (Complex.exp ((turnAngle δ (β * u) t : ℂ) * Complex.I) * d), hball _ ?_,
        norm_turned ht.1 d, ?_⟩
      · rw [norm_turned ht.1]
        exact mul_le_mul_of_nonneg_right h2.le (norm_nonneg d)
      · simp only [hK, Function.update_self]
        exact if_pos h2
    · refine Or.inr ⟨h, ?_⟩
      rcases eq_or_ne i j with rfl | hi
      · simp only [hK, Function.update_self]
        exact turnGerm_of_ge (not_lt.1 fun h2 => h ⟨rfl, h2⟩)
      · simp only [hK, Function.update_of_ne hi]
  have hsys : ∀ u, IsArcSystem V (K u) ∧ IsHeights (K u) G := fun u => by
    refine ⟨⟨fun i => (hsm i).comp (f := fun t : ℝ => ((u, t) : ℝ × ℝ))
        (ContDiff.contMDiff (contDiff_prodMk_right u)).contMDiffOn
        fun t ht => ⟨trivial, ht⟩, fun i t ht => ?_, fun i t ht => ?_⟩,
      ⟨hG.contDiffOn, hG.deriv_pos, fun i i' t ht t' ht' e hne => ?_⟩⟩
    · rcases eq_or_ne i j with rfl | hi
      · rw [show K u i = turnGerm χ d δ (β * u) (k i) from Function.update_self ..]
        rcases le_or_gt t δ with h | h
        · exact injective_mfderivWithin_turnGerm hχ (hk.contMDiffOn i) hδ hδ1 hball hgerm hd
            ⟨ht.1, h⟩
        · have hev : turnGerm χ d δ (β * u) (k i) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] k i := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with x hx
            exact turnGerm_of_ge (le_of_lt hx)
          rw [hev.mfderivWithin_eq (turnGerm_of_ge h.le)]
          exact hk.injective_deriv i t ht
      · rw [show K u i = k i from Function.update_of_ne hi ..]
        exact hk.injective_deriv i t ht
    · rcases hbr u i t ht with ⟨⟨-, h⟩, z, hzt, hz, he⟩ | ⟨-, he⟩
      · rw [he]
        constructor
        · intro hV
          have h3 := χ.right_inv hzt
          rw [mem_singleton_iff.1 (hχ.inter_subset ⟨χ.map_target hzt, hV⟩), hχ.map_self] at h3
          rw [← h3, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, or_iff_left hd] at hz
          exact Or.inl hz
        · rintro (rfl | rfl)
          · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
            have hz0 : z = 0 := norm_eq_zero.1 (by rw [hz, zero_mul])
            have hk0 := hgerm 0 ⟨le_rfl, hδ.le⟩
            rw [hz0, show χ.symm 0 = k j 0 by rw [hk0]; simp]
            exact (hk.mem_iff j 0 h0).2 (Or.inl rfl)
          · linarith
      · rw [he]
        exact hk.mem_iff i t ht
    · rcases hbr u i t ht with ⟨⟨rfl, h1⟩, z, hzt, hz, he⟩ | ⟨h1, he⟩ <;>
        rcases hbr u i' t' ht' with ⟨⟨hj, h2⟩, z', hzt', hz', he'⟩ | ⟨h2, he'⟩ <;>
        rw [he, he'] at e
      · rw [χ.symm.injOn hzt hzt' e, hz'] at hz
        exact absurd (Prod.ext hj.symm (mul_right_cancel₀ (norm_ne_zero_iff.2 hd) hz.symm)) hne
      · have hdiv : ‖z‖ / ‖d‖ = t := by
          rw [hz, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hd)]
        have := hsep i' t' ht' z (hz ▸ mul_le_mul_of_nonneg_right h1.le (norm_nonneg d)) e.symm
          (fun hh => h2 ⟨(Prod.ext_iff.1 hh).1, ((Prod.ext_iff.1 hh).2.trans hdiv).trans_lt h1⟩)
        rwa [hdiv] at this
      · subst hj
        have hdiv : ‖z'‖ / ‖d‖ = t' := by
          rw [hz', mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hd)]
        have := hsep i t ht z' (hz' ▸ mul_le_mul_of_nonneg_right h2.le (norm_nonneg d)) e
          (fun hh => h1 ⟨(Prod.ext_iff.1 hh).1, ((Prod.ext_iff.1 hh).2.trans hdiv).trans_lt h2⟩)
        rw [hdiv] at this
        exact this.symm
      · exact hG.separated i i' t ht t' ht' e hne
  have h1 : K 1 = Function.update k j (turnGerm χ d δ β (k j)) := by simp [hK]
  refine ⟨h1 ▸ (hsys 1).1, h1 ▸ (hsys 1).2, fun L L' hL hL' => ?_⟩
  refine mk_eq_of_family (K := K) (A := fun _ => G) hsm
    (fun i => (hG.contDiffOn i).comp contDiff_snd.contDiffOn fun p hp => hp.2) (fun u _ => hsys u)
    (hL.trans ?_) (hL'.trans (by rw [h1]))
  simp only [bandSystemSet, arcBandSet]
  congr 1
  refine iUnion_congr fun i => image_congr fun q hq => Prod.ext ?_ rfl
  rcases eq_or_ne i j with rfl | hi
  · simp only [heightBand, hK, Function.update_self, mul_zero]
    exact (turnGerm_zero hgerm hq.1.1).symm
  · simp only [heightBand, hK, Function.update_of_ne hi]

end Skein.RogerYang.Poisson
