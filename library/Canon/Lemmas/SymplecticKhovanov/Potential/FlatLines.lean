/-
Transport for the potential of a Hermitian vector space.
-/
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Levels
import Canon.Lemmas.Symplectic.LiouvilleForm
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Transport for the flat potential

For the potential `‖y‖² / 4` of a Hermitian vector space transport lines, Liouville lines and
rescaled transport of a smooth family of complex submanifolds are those of the Hermitian metric.

## Main results

* `EmbeddedKahler.IsSmoothFamilyAt.smul_mem_tangent`: the members have complex tangent spaces.
* `KahlerPotential.isRescaledTransport_flat_iff`.
-/

open EmbeddedKahler Set Filter
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → Set E} {I : Set ℝ}

/-- The tangent spaces of the members of a family with independent equations. -/
theorem EmbeddedKahler.IsEquationAt.mem_tangent_iff [CompleteSpace E] {s : ℝ} {y w : E} {k : ℕ}
    {g : ℝ × E → Fin k → ℂ} (hg : IsEquationAt F I s y g)
    (hsurj : Function.Surjective (fderiv ℂ (fun x => g (s, x)) y)) (hs : s ∈ I) (hy : y ∈ F s) :
    w ∈ tangent (F s) y ↔ fderiv ℂ (fun x => g (s, x)) y w = 0 := by
  have h0 := hg.self_of_nhds
  have h1 : HasStrictFDerivAt (fun x => g (s, x))
      ((fderiv ℂ (fun x => g (s, x)) y).restrictScalars ℝ) y := by
    have h2 : ContDiffAt ℝ ∞ (fun x => g (s, x)) y := h0.1.comp y (by fun_prop)
    have h3 := ContDiffAt.hasStrictFDerivAt h2 (by simp)
    rwa [h0.2.1.fderiv_restrictScalars ℝ] at h3
  have h2 : ∀ᶠ x in 𝓝 y, x ∈ F s ↔ g (s, x) = g (s, y) := by
    rw [(h0.2.2 hs).1 hy]
    exact (((Continuous.prodMk_right s).tendsto y).eventually hg).mono fun x hx => hx.2.2 hs
  exact FurtherNotions.VanishingCycle.mem_tangent_iff h1 hsurj h2

/-- The members of a smooth family have complex tangent spaces. -/
theorem EmbeddedKahler.IsSmoothFamilyAt.smul_mem_tangent [CompleteSpace E] {s : ℝ} {y v : E}
    (h : IsSmoothFamilyAt F I s y) (hs : s ∈ I) (hy : y ∈ F s) (hv : v ∈ tangent (F s) y) (c : ℂ) :
    c • v ∈ tangent (F s) y := by
  obtain ⟨k, g, hg, hsurj⟩ := h
  rw [hg.mem_tangent_iff hsurj hs hy] at hv ⊢
  rw [map_smul, hv, smul_zero]

namespace KahlerPotential

theorem fderiv_flat (y v : E) : fderiv ℝ (fun y : E => ‖y‖ ^ 2 / 4) y v = (⟪y, v⟫_ℂ).re / 2 := by
  have h := (liouvilleForm_eq_neg_dc (ψ := fun y : E => ‖y‖ ^ 2 / 4) (fun _ => rfl) y
    (-(Complex.I • v)) v).1
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, eq_neg_iff_add_eq_zero] at h
  rw [← sub_eq_zero, ← h, EmbeddedKahler.liouvilleForm, symplecticForm, inner_neg_right,
    inner_smul_right]
  simp
  ring

/-- A vector orthogonal, for the symplectic form, to a complex subspace is orthogonal for the
Hermitian inner product. -/
theorem forall_symplecticForm_iff {T : Submodule ℝ E} (hT : ∀ v ∈ T, Complex.I • v ∈ T) {V : E} :
    (∀ w ∈ T, symplecticForm V w = 0) ↔ ∀ w ∈ T, ⟪V, w⟫_ℂ = 0 := by
  refine ⟨fun h w hw => Complex.ext ?_ (h w hw), fun h w hw => by simp [symplecticForm, h w hw]⟩
  have h1 := h _ (hT w hw)
  rw [symplecticForm, inner_smul_right] at h1
  simpa using h1

theorem kahlerForm_add_mul_flat (σ : ℝ) (y V w : E) :
    kahlerForm (fun y => ‖y‖ ^ 2 / 4) y V w + σ * liouvilleForm (fun y => ‖y‖ ^ 2 / 4) y w =
      symplecticForm (V + ((σ / 2 : ℝ) : ℂ) • y) w := by
  rw [kahlerForm_flat, liouvilleForm_flat, EmbeddedKahler.liouvilleForm]
  simp only [symplecticForm]
  rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul]
  ring

variable [CompleteSpace E] {σ : ℝ} {u : ℝ → E}

/-- On a smooth family the transport lines for the flat potential are the flat ones. -/
theorem isTransportLine_flat_iff
    (h : ∀ s ∈ I, ∀ y ∈ F s, ∃ J, s ∈ J ∧ IsSmoothFamilyAt F J s y) :
    IsTransportLine (fun y => ‖y‖ ^ 2 / 4) F σ u I ↔ EmbeddedKahler.IsTransportLine F σ u I := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => ?_
  obtain ⟨J, hJ, h⟩ := h s hs _ hu
  simp only [kahlerForm_add_mul_flat]
  exact forall_symplecticForm_iff fun v hv => h.smul_mem_tangent hJ hu hv _

omit [CompleteSpace E] in
/-- On a complex submanifold the Liouville lines for the flat potential are the flat ones. -/
theorem isLiouvilleLine_flat_iff {Y : Set E}
    (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) :
    IsLiouvilleLine (fun y => ‖y‖ ^ 2 / 4) Y u I ↔ EmbeddedKahler.IsLiouvilleLine Y u I := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← forall_symplecticForm_iff (h _ hu)]
  refine forall₂_congr fun w _ => ?_
  rw [← sub_eq_zero, kahlerForm_flat, liouvilleForm_flat, EmbeddedKahler.liouvilleForm]
  simp only [symplecticForm]
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_im, Complex.im_ofReal_mul]
  ring_nf

/-- On a smooth family the conditions at a level agree. -/
theorem isInwardAtLevel_flat_iff {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y) :
    IsInwardAtLevel (fun y => ‖y‖ ^ 2 / 4) F c σ ↔ EmbeddedKahler.IsInwardAtLevel F c σ := by
  refine forall₂_congr fun u hu => forall₂_congr fun s hs => imp_congr_right fun _ =>
    forall₂_congr fun V _ => imp_congr ?_ ?_
  · simp only [kahlerForm_add_mul_flat]
    exact forall_symplecticForm_iff fun v hv =>
      (h s hs _ (hu s hs)).smul_mem_tangent hs (hu s hs) hv _
  · rw [fderiv_flat, RCLike.re_eq_complex_re]
    constructor <;> intro <;> linarith

/-- **Rescaled transport for the flat potential** is that of the Hermitian metric. -/
theorem isRescaledTransport_flat_iff {c : ℝ} {U : E → ℝ → E} :
    IsRescaledTransport (fun y => ‖y‖ ^ 2 / 4) F c σ U ↔
      EmbeddedKahler.IsRescaledTransport F c σ U := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hl (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y) (y : E) :
      IsTransportLine (fun y => ‖y‖ ^ 2 / 4) F σ (U y) (Icc 0 1) ↔
        EmbeddedKahler.IsTransportLine F σ (U y) (Icc 0 1) :=
    isTransportLine_flat_iff fun s hs y hy => ⟨_, hs, h s hs y hy⟩
  have hL (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y) (y : E) :
      IsLiouvilleLine (fun y => ‖y‖ ^ 2 / 4) (F 1) (U y) (Icc 1 (1 + σ)) ↔
        EmbeddedKahler.IsLiouvilleLine (F 1) (U y) (Icc 1 (1 + σ)) :=
    isLiouvilleLine_flat_iff fun y hy v hv => (h 1 h1 y hy).smul_mem_tangent h1 hy hv _
  have hc (y : E) (s : ℝ) : (∀ w ∈ tangent (F s) y, fderiv ℝ (fun y : E => ‖y‖ ^ 2 / 4) y w = 0) ↔
      ∀ w ∈ tangent (F s) y, RCLike.re ⟪y, w⟫_ℂ = 0 :=
    forall₂_congr fun w _ => by simp [fderiv_flat]
  constructor <;> intro h
  · exact ⟨h.isSmoothFamilyAt, h.isCompact_sublevel, h.level_pos,
      fun s hs y hy hw => h.critical_lt s hs y hy ((hc y s).2 hw), h.rescaling_pos,
      (isInwardAtLevel_flat_iff h.isSmoothFamilyAt).1 h.isInwardAtLevel, h.start,
      fun y hy hyc => (hl h.isSmoothFamilyAt y).1 (h.isTransportLine y hy hyc),
      fun y hy hyc => (hL h.isSmoothFamilyAt y).1 (h.isLiouvilleLine y hy hyc)⟩
  · exact ⟨isKahlerPotential_flat, h.isSmoothFamilyAt, h.isCompact_sublevel, h.level_pos,
      fun s hs y hy hw => h.critical_lt s hs y hy ((hc y s).1 hw), h.rescaling_pos,
      (isInwardAtLevel_flat_iff h.isSmoothFamilyAt).2 h.isInwardAtLevel, h.start,
      fun y hy hyc => (hl h.isSmoothFamilyAt y).2 (h.isTransportLine y hy hyc),
      fun y hy hyc => (hL h.isSmoothFamilyAt y).2 (h.isLiouvilleLine y hy hyc)⟩

end KahlerPotential
