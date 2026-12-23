/-
Solutions of a diagonal evolution equation on two sides of a time, glued by bounded maps.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingScale
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Glued solutions

Two paths of smooth vectors solve `p' = T p + g` on the two sides of a time, and bounded maps to
the completion, one for each side, make the coefficients in an eigenbasis of `T` of their values
continuous across it.  Where the map is the inclusion, the energy bound in the order `n` bounds
`T ^ (n + 1) p` in square mean up to the time, as soon as the coefficients in that order are
dominated.  In the order zero isometric maps with bounded defects make the derivative bounded
there, with an image under `T` bounded in square mean.

## Main results

* `FarTopology.InstantonClosed.IsGluedSolution.exists_pow_bound`: one order.
* `FarTopology.InstantonClosed.IsGluedSolution.exists_deriv_bound`: the derivative.
* `FarTopology.InstantonClosed.intervalIntegrable_of_bounded_inner`: integrability up to the
  ends from bounds inside.
-/

open Set MeasureTheory Filter Function Module UniformSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A function continuous inside an interval and not negative, with bounded integrals over the
intervals inside, is integrable on it. -/
theorem intervalIntegrable_of_bounded_inner {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x)
    (hC : ∀ s t, a < s → s ≤ t → t < b → ∫ x in s..t, f x ≤ C) :
    IntervalIntegrable f volume a b := by
  set d : ℕ → ℝ := fun n => (b - a) / (n + 2)
  have hd : ∀ n, 0 < d n ∧ 2 * d n ≤ b - a := fun n => by
    refine ⟨div_pos (by linarith) (by positivity), ?_⟩
    rw [show 2 * d n = 2 * (b - a) / (n + 2) from (mul_div_assoc _ _ _).symm,
      div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (b - a) from mul_nonneg n.cast_nonneg (by linarith)]
  have hI : ∀ n, Icc (a + d n) (b - d n) ⊆ Ioo a b := fun n x hx =>
    ⟨by linarith [hx.1, (hd n).1], by linarith [hx.2, (hd n).1]⟩
  have hlim : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := C) (l := atTop)
    (a := fun n => a + d n) (b := fun n => b - d n) (fun n => ?_)
    (by simpa using hlim.const_add a) (by simpa using hlim.const_sub b) (Eventually.of_forall ?_)
  · exact ((hf.mono (hI n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · intro n
    have hle : a + d n ≤ b - d n := by linarith [(hd n).2]
    refine le_of_eq_of_le ?_ (hC _ _ (by linarith [(hd n).1]) hle (by linarith [(hd n).1]))
    rw [← intervalIntegral.integral_of_le hle]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    exact abs_of_nonneg (h0 x (hI n hx))

variable {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {T : End ℝ S} {b : HilbertBasis ι ℝ (Completion S)} {ek : ι → S} {lam : ι → ℝ}

/-- The coefficients of a power of a symmetric operator. -/
theorem inner_pow_coe (hsymm : T.IsSymmetric) (hek : ∀ k, (ek k : Completion S) = b k)
    (heig : ∀ k, T (ek k) = lam k • ek k) (n : ℕ) (k : ι) (z : S) :
    ⟪b k, ((T ^ n) z : Completion S)⟫ = lam k ^ n * ⟪b k, (z : Completion S)⟫ := by
  rw [← hek, Completion.inner_coe, Completion.inner_coe]
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ← hsymm (ek k) z, heig, real_inner_smul_left, pow_succ]
    ring

/-- The map of the side of a time. -/
def sideMap (G₁ G₂ : S →L[ℝ] Completion S) (t₀ t : ℝ) : S →L[ℝ] Completion S :=
  if t < t₀ then G₁ else G₂

/-- The map of a side is constant on it. -/
theorem eventually_sideMap_eq (G₁ G₂ : S →L[ℝ] Completion S) {t₀ t : ℝ} (ht : t ≠ t₀) :
    ∀ᶠ s in 𝓝 t, sideMap G₁ G₂ t₀ s = sideMap G₁ G₂ t₀ t := by
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [Iio_mem_nhds h] with s hs
    simp [sideMap, h, show s < t₀ from hs]
  · filter_upwards [Ioi_mem_nhds h] with s hs
    simp [sideMap, h.not_gt, (show t₀ < s from hs).not_gt]

/-- The defect of commutation of a map, in a coefficient. -/
def crossingDefect (b : HilbertBasis ι ℝ (Completion S)) (lam : ι → ℝ) (T : End ℝ S)
    (G : S →L[ℝ] Completion S) (k : ι) (z : S) : ℝ :=
  lam k * ⟪b k, G z⟫ - ⟪b k, G (T z)⟫

/-- The coefficient of the glued right hand side. -/
def crossingForce (b : HilbertBasis ι ℝ (Completion S)) (lam : ι → ℝ) (T : End ℝ S)
    (G₁ G₂ : S →L[ℝ] Completion S) (p g : ℝ → S) (t₀ : ℝ) (k : ι) (t : ℝ) : ℝ :=
  ⟪b k, sideMap G₁ G₂ t₀ t (g t)⟫ - crossingDefect b lam T (sideMap G₁ G₂ t₀ t) k (p t)

/-- Paths on the two sides of a time that solve `p' = T p + g`, with glued coefficients continuous
across it. -/
structure IsGluedSolution (b : HilbertBasis ι ℝ (Completion S)) (T : End ℝ S)
    (G₁ G₂ : S →L[ℝ] Completion S) (p g : ℝ → S) (a c t₀ : ℝ) : Prop where
  /-- The path is continuous off the time. -/
  continuousOn : ContinuousOn p (Ioo a c \ {t₀})
  /-- So is its image under the operator. -/
  continuousOn_apply : ContinuousOn (fun t => T (p t)) (Ioo a c \ {t₀})
  /-- So is the right hand side. -/
  continuousOn_rhs : ContinuousOn g (Ioo a c \ {t₀})
  /-- The equation. -/
  hasDerivAt : ∀ t ∈ Ioo a c, t ≠ t₀ → HasDerivAt p (T (p t) + g t) t
  /-- The glued coefficients have one limit at the time. -/
  exists_limit : ∀ k, ∃ l, Tendsto (fun t => ⟪b k, sideMap G₁ G₂ t₀ t (p t)⟫) (𝓝[≠] t₀) (𝓝 l)

namespace IsGluedSolution

variable {G₁ G₂ : S →L[ℝ] Completion S} {p g : ℝ → S} {a c t₀ : ℝ}
  (hs : IsGluedSolution b T G₁ G₂ p g a c t₀)

/-- A glued path off the time. -/
theorem continuousOn_side {q : ℝ → S} (hq : ContinuousOn q (Ioo a c \ {t₀})) :
    ContinuousOn (fun t => sideMap G₁ G₂ t₀ t (q t)) (Ioo a c \ {t₀}) := fun t ht =>
  ((sideMap G₁ G₂ t₀ t).continuous.continuousAt.comp_continuousWithinAt (hq t ht)).congr_of_eventuallyEq
    (((eventually_sideMap_eq G₁ G₂ (t := t) ht.2).filter_mono nhdsWithin_le_nhds).mono
      fun s h => by simp only [h, Function.comp_apply]) rfl

include hs

/-- The glued coefficients solve the diagonal equation. -/
theorem hasDerivAt_coeff (lam : ι → ℝ) (k : ι) {t : ℝ} (ht : t ∈ Ioo a c) (hne : t ≠ t₀) :
    HasDerivAt (fun s => ⟪b k, sideMap G₁ G₂ t₀ s (p s)⟫)
      (lam k * ⟪b k, sideMap G₁ G₂ t₀ t (p t)⟫ + crossingForce b lam T G₁ G₂ p g t₀ k t) t := by
  refine (((innerSL ℝ (b k)).comp (sideMap G₁ G₂ t₀ t)).hasFDerivAt.comp_hasDerivAt t
    (hs.hasDerivAt t ht hne)).congr_of_eventuallyEq
      ((eventually_sideMap_eq G₁ G₂ hne).mono fun s h => by simp [h]) |>.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, map_add,
    crossingForce, crossingDefect]
  ring

/-- The glued force is continuous off the time. -/
theorem continuousOn_force (lam : ι → ℝ) (k : ι) :
    ContinuousOn (crossingForce b lam T G₁ G₂ p g t₀ k) (Ioo a c \ {t₀}) := by
  have h : ∀ {q : ℝ → S}, ContinuousOn q (Ioo a c \ {t₀}) →
      ContinuousOn (fun t => ⟪b k, sideMap G₁ G₂ t₀ t (q t)⟫) (Ioo a c \ {t₀}) := fun hq =>
    (innerSL ℝ (b k)).continuous.comp_continuousOn (continuousOn_side hq)
  exact (h hs.continuousOn_rhs).sub
    ((continuousOn_const.mul (h hs.continuousOn)).sub (h hs.continuousOn_apply))

variable (hsymm : T.IsSymmetric) (hek : ∀ k, (ek k : Completion S) = b k)
  (heig : ∀ k, T (ek k) = lam k • ek k)

include hsymm hek heig

/-- **One order**: where the map is the inclusion, `T ^ (n + 1) p` is square integrable up to the
time. -/
theorem exists_pow_bound [Countable ι] (n : ℕ) {U V : ℝ → ℝ} {a₀ a₁ b₁ b₀ : ℝ} (haa : a < a₀)
    (ha : a₀ < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < b₀) (hbc : b₀ < c)
    (hU : IntervalIntegrable U volume a₀ b₀) (hV : IntervalIntegrable V volume a₀ b₀)
    (hUc : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, (lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (p t)⟫) ^ 2 ≤ U t)
    (hVg : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, (lam k ^ n * crossingForce b lam T G₁ G₂ p g t₀ k t) ^ 2 ≤ V t) :
    ∃ C, ∀ s t, a₁ ≤ s → s ≤ t → t ≤ b₁ → (∀ x ∈ Icc s t, x ≠ t₀) →
      (∀ x ∈ Icc s t, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion S)) →
      ContinuousOn (fun x => ‖(T ^ (n + 1)) (p x)‖ ^ 2) (Icc s t) →
        ∫ x in s..t, ‖(T ^ (n + 1)) (p x)‖ ^ 2 ≤ C := by
  choose l hl using hs.exists_limit
  set cc : ι → ℝ → ℝ := fun k =>
    update (fun t => lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (p t)⟫) t₀ (lam k ^ n * l k)
  have hI : Icc a₀ b₀ ⊆ Ioo a c := fun x hx => ⟨haa.trans_le hx.1, hx.2.trans_lt hbc⟩
  have hcne : ∀ k t, t ≠ t₀ → cc k t = lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (p t)⟫ :=
    fun k t ht => update_of_ne ht _ _
  have hcc : ∀ k, ContinuousOn (cc k) (Icc a₀ b₀) := fun k => by
    rw [continuousOn_update_iff]
    refine ⟨?_, fun _ => ((hl k).const_mul _).mono_left (nhdsWithin_mono _ fun x hx => hx.2)⟩
    exact (continuousOn_const.mul ((innerSL ℝ (b k)).continuous.comp_continuousOn
      (continuousOn_side hs.continuousOn))).mono fun x hx => ⟨hI hx.1, hx.2⟩
  obtain ⟨C, hC⟩ := exists_energy_bound_of_dominated lam (c := cc)
    (g := fun k t => lam k ^ n * crossingForce b lam T G₁ G₂ p g t₀ k t) (t₀ := t₀) ha h₁ hb hcc
    (fun k t ht hne => by
      rw [hcne k t hne]
      refine (((hs.hasDerivAt_coeff lam k (hI (Ioo_subset_Icc_self ht)) hne).const_mul
        (lam k ^ n)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [isOpen_ne.mem_nhds hne] with x hx
      exact hcne k x hx)
    (fun k => (continuousOn_const.mul (hs.continuousOn_force lam k)).mono fun x hx =>
      ⟨hI (Ioo_subset_Icc_self hx.1), hx.2⟩)
    hU hV (fun F t ht hne => by simpa only [hcne _ t hne] using hUc F t ht hne) hVg
  refine ⟨C, fun s t hs' hst ht hne hid hcont => ?_⟩
  have hI' : Icc s t ⊆ Icc a₁ b₁ := Icc_subset_Icc hs' ht
  have heq : ∀ x ∈ Icc s t, ∀ k, lam k * cc k x =
      ⟪b k, ((T ^ (n + 1)) (p x) : Completion S)⟫ := fun x hx k => by
    rw [inner_pow_coe hsymm hek heig, hcne k x (hne x hx), hid x hx, pow_succ]
    ring
  have hm : ∀ k, AEStronglyMeasurable
      (fun x => ⟪b k, ((T ^ (n + 1)) (p x) : Completion S)⟫) (volume.restrict (Ioc s t)) := fun k =>
    (((continuousOn_const (c := lam k)).mul (hcc k)).mono
      ((Ioc_subset_Icc_self.trans hI').trans (Icc_subset_Icc ha.le hb.le))).congr
      (fun x hx => (heq x (Ioc_subset_Icc_self hx) k).symm) |>.aestronglyMeasurable measurableSet_Ioc
  have hφ : IntervalIntegrable (fun x => ‖((T ^ (n + 1)) (p x) : Completion S)‖ ^ 2) volume s t := by
    simp only [Completion.norm_coe]
    exact hcont.intervalIntegrable_of_Icc hst
  have h := intervalIntegral_norm_sq_le (b := b) (M := C) hst hm hφ fun F => ?_
  · simpa only [Completion.norm_coe] using h
  · have hi : ∀ k, IntervalIntegrable (fun x => (lam k * cc k x + lam k ^ n *
        crossingForce b lam T G₁ G₂ p g t₀ k x) ^ 2 + (lam k * cc k x) ^ 2) volume a₁ b₁ :=
      (hC F).1
    calc ∫ x in s..t, ∑ k ∈ F, ⟪b k, ((T ^ (n + 1)) (p x) : Completion S)⟫ ^ 2
        = ∫ x in s..t, ∑ k ∈ F, (lam k * cc k x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hst] at hx
          exact Finset.sum_congr rfl fun k _ => by rw [heq x hx k]
      _ ≤ ∫ x in s..t, ∑ k ∈ F, ((lam k * cc k x + lam k ^ n *
            crossingForce b lam T G₁ G₂ p g t₀ k x) ^ 2 + (lam k * cc k x) ^ 2) := by
          refine intervalIntegral.integral_mono_on hst
            ((continuousOn_finsetSum F fun k _ => (((continuousOn_const (c := lam k)).mul
              (hcc k)).pow 2).mono (hI'.trans (Icc_subset_Icc ha.le hb.le))).intervalIntegrable_of_Icc
                hst) ?_ fun x _ => Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (sq_nonneg _)
          refine ((IntervalIntegrable.sum F fun k _ => (hi k).mono_set ?_).congr fun x _ => by simp)
          rw [uIcc_of_le hst, uIcc_of_le h₁]
          exact hI'
      _ ≤ _ := by
          refine le_trans ?_ (hC F).2
          exact intervalIntegral.integral_mono_interval hs' hst ht
            (ae_of_all _ fun x => Finset.sum_nonneg fun k _ => by positivity)
            ((IntervalIntegrable.sum F fun k _ => hi k).congr fun x _ => by simp)

/-- **The derivative**: isometric maps with bounded defects, a bounded path and a bounded right
hand side that is Lipschitz in the time and the path on each side, with glued coefficients
continuous across the time, make the derivative bounded where the map is the inclusion, and its
image under the operator square integrable up to the time. -/
theorem exists_deriv_bound [Countable ι] {K₁ K₂ : S →L[ℝ] Completion S}
    (hK₁ : ∀ k z, ⟪b k, K₁ z⟫ = crossingDefect b lam T G₁ k z)
    (hK₂ : ∀ k z, ⟪b k, K₂ z⟫ = crossingDefect b lam T G₂ k z)
    (hG₁ : ∀ z, ‖G₁ z‖ = ‖z‖) (hG₂ : ∀ z, ‖G₂ z‖ = ‖z‖) {B L : ℝ}
    (hp : ∀ t ∈ Ioo a c, t ≠ t₀ → ‖p t‖ ≤ B) (hg : ∀ t ∈ Ioo a c, t ≠ t₀ → ‖g t‖ ≤ B)
    (hside : ∀ s ∈ Ioo a c, ∀ t ∈ Ioo a c, 0 < (s - t₀) * (t - t₀) →
      ‖g t - g s‖ ≤ L * (|t - s| + ‖p t - p s‖))
    (hforce : ∀ k, ∃ l, Tendsto (crossingForce b lam T G₁ G₂ p g t₀ k) (𝓝[≠] t₀) (𝓝 l))
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < c) :
    ∃ C, (∀ x ∈ Ioo a' b', x ≠ t₀ → (∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion S)) →
        ‖T (p x) + g x‖ ≤ C) ∧
      ∀ s t, a' < s → s ≤ t → t < b' → (∀ x ∈ Icc s t, x ≠ t₀) →
        (∀ x ∈ Icc s t, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion S)) →
        ContinuousOn (fun x => ‖T (T (p x) + g x)‖ ^ 2) (Icc s t) →
          ∫ x in s..t, ‖T (T (p x) + g x)‖ ^ 2 ≤ C := by
  have hac : a < c := by linarith
  choose l hl using hs.exists_limit
  set Gs := sideMap G₁ G₂ t₀
  set Ks : ℝ → S →L[ℝ] Completion S := fun t => if t < t₀ then K₁ else K₂
  have hGiso : ∀ t z, ‖Gs t z‖ = ‖z‖ := fun t z => by
    simp only [Gs, sideMap]; split_ifs <;> [exact hG₁ z; exact hG₂ z]
  have hKs : ∀ k t z, ⟪b k, Ks t z⟫ = crossingDefect b lam T (Gs t) k z := fun k t z => by
    simp only [Ks, Gs, sideMap]; split_ifs <;> [exact hK₁ k z; exact hK₂ k z]
  have hKeq : ∀ t, t ≠ t₀ → ∀ᶠ s in 𝓝 t, Ks s = Ks t := fun t ht => eventually_sideMap_eq K₁ K₂ ht
  -- the value at the time
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp _ ⟨ha, by linarith⟩ hat.ne)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Completion S, ∀ k, ⟪b k, u₀⟫ = l k := by
    refine ⟨b.repr.symm ⟨l, memℓp_gen' (C := B ^ 2) fun F => ?_⟩, fun k => ?_⟩
    · have hne : (𝓝[≠] t₀).NeBot := inferInstance
      have hle : ∑ k ∈ F, l k ^ 2 ≤ B ^ 2 := by
        refine le_of_tendsto (tendsto_finsetSum F fun k _ => (hl k).pow 2) ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (ha.trans hat) (htb.trans hb)),
          self_mem_nhdsWithin] with t ht hne
        refine (sum_sq_coeff_le (b := b) F _).trans ?_
        rw [hGiso]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp t ht hne) 2
      simpa [Real.norm_eq_abs, sq_abs] using hle
    · rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  set u : ℝ → Completion S := update (fun t => Gs t (p t)) t₀ u₀
  set G : ℝ → Completion S := fun t => Gs t (g t) - Ks t (p t)
  have hu : ∀ t, t ≠ t₀ → u t = Gs t (p t) := fun t ht => update_of_ne ht _ _
  have hGk : ∀ k t, ⟪b k, G t⟫ = crossingForce b lam T G₁ G₂ p g t₀ k t := fun k t => by
    simp only [G, inner_sub_right, hKs, crossingForce, Gs]
  set Λ := ‖K₁‖ + ‖K₂‖
  have hKle : ∀ t z, ‖Ks t z‖ ≤ Λ * ‖z‖ := fun t z => by
    refine ((Ks t).le_opNorm z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    simp only [Ks, Λ]
    split_ifs <;> [exact le_add_of_nonneg_right K₂.opNorm_nonneg;
      exact le_add_of_nonneg_left K₁.opNorm_nonneg]
  have hGc : ContinuousOn G (Ioo a c \ {t₀}) := (continuousOn_side hs.continuousOn_rhs).sub
    fun t ht => ((Ks t).continuous.continuousAt.comp_continuousWithinAt
      (hs.continuousOn t ht)).congr_of_eventuallyEq
        (((hKeq t ht.2).filter_mono nhdsWithin_le_nhds).mono fun s h => by
          simp only [h, Function.comp_apply]) rfl
  have hbdd : ∀ {φ : ℝ → Completion S} {N : ℝ}, ContinuousOn φ (Ioo a c \ {t₀}) →
      (∀ t ∈ Ioo a c, t ≠ t₀ → ‖φ t‖ ≤ N) →
      IntervalIntegrable (fun t => ‖φ t‖ ^ 2) volume a c := fun {φ N} hφ hN => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le, IntegrableOn,
      ← Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton t₀))]
    refine IntegrableOn.of_bound ((measure_mono sdiff_subset).trans_lt (by simp))
      ((hφ.norm.pow 2).aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton _)))
      (N ^ 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (measurableSet_singleton t₀))]
      with t ht
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hN t ht.1 ht.2) 2
  have hcs : IsCrossingSolution b lam u G a c t₀ := by
    refine ⟨?_, hGc, fun k => ?_, fun k t ht hne => ?_, ?_, ?_⟩
    · exact (continuousOn_side hs.continuousOn).congr fun t ht => hu t ht.2
    · rw [show (fun t => ⟪b k, u t⟫) = update (fun t => ⟪b k, Gs t (p t)⟫) t₀ (l k) from
        funext fun t => by
          rcases eq_or_ne t t₀ with rfl | ht
          · simp [u, hu₀]
          · rw [update_of_ne ht, hu t ht], continuousOn_update_iff]
      exact ⟨(innerSL ℝ (b k)).continuous.comp_continuousOn (continuousOn_side hs.continuousOn),
        fun _ => (hl k).mono_left (nhdsWithin_mono _ fun x hx => hx.2)⟩
    · rw [hGk, hu t hne]
      refine (hs.hasDerivAt_coeff lam k ht hne).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with x hx
      rw [hu x hx]
    · refine hbdd ((continuousOn_side hs.continuousOn).congr fun t ht => hu t ht.2)
        (N := B) fun t ht hne => ?_
      rw [hu t hne, hGiso]
      exact hp t ht hne
    · refine hbdd hGc (N := B + Λ * B) fun t ht hne => (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [hGiso]; exact hg t ht hne
      · exact (hKle t _).trans (mul_le_mul_of_nonneg_left (hp t ht hne) (by positivity))
  set a₁ := (a + a') / 2 with ha₁
  set b₁ := (b' + c) / 2 with hb₁
  set a₂ := (a₁ + a') / 2 with ha₂
  set b₂ := (b' + b₁) / 2 with hb₂
  have hinc := hcs.exists_increment_rhs_bound (a₁ := a₁) (b₁ := b₁) (L := |L| + Λ) (by linarith)
    (by linarith) (by linarith) (by linarith) (fun s hs' t ht hpos => ?_) fun k => by
      obtain ⟨m, hm⟩ := hforce k
      exact ⟨m, hm.congr fun t => (hGk k t).symm⟩
  · obtain ⟨w, C, -, hhol, hw, hwT⟩ := hcs.exists_hasDerivAt (a₁ := a₁) (a' := a₂) (b' := b₂)
      (b₁ := b₁) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hinc
    have hI : Ioo a' b' ⊆ Icc a₂ b₂ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have heq : ∀ x ∈ Ioo a' b', x ≠ t₀ → (∀ z, Gs x z = (z : Completion S)) →
        w x = ((T (p x) + g x : S) : Completion S) := fun x hx hne hid => by
      refine b.repr.injective (lp.ext (funext fun k => ?_))
      rw [b.repr_apply_apply, b.repr_apply_apply, hw k x (hI hx) hne, hGk, hu x hne]
      simp only [crossingForce, crossingDefect, hid, Gs, Completion.coe_add, inner_add_right]
      ring
    have hwc : ContinuousOn w (Icc a₂ b₂) := fun t ht => by
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
        (eventually_of_mem self_mem_nhdsWithin fun s hs' => ?_)
        (g := fun s => Real.sqrt (C * |s - t|)) ?_
      · exact Real.le_sqrt_of_sq_le (hhol t ht s hs')
      · have h : Continuous fun s => Real.sqrt (C * |s - t|) := by fun_prop
        simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
    obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
    refine ⟨|W| + |C|, fun x hx hne hid => ?_, fun s t hs' hst ht hne hid hcont => ?_⟩
    · rw [← Completion.norm_coe, ← heq x hx hne hid]
      linarith [(hW x (hI hx)).trans (le_abs_self W), abs_nonneg C]
    · have hI2 : Icc s t ⊆ Ioo a' b' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hk : ∀ x ∈ Icc s t, ∀ k, lam k * ⟪b k, w x⟫ =
          ⟪b k, (T (T (p x) + g x) : Completion S)⟫ := fun x hx k => by
        have h := inner_pow_coe hsymm hek heig 1 k (T (p x) + g x)
        rw [pow_one, pow_one] at h
        rw [h, heq x (hI2 hx) (hne x hx) (hid x hx)]
      have hc2 : ∀ k, ContinuousOn (fun x => lam k * ⟪b k, w x⟫) (Icc a₂ b₂) := fun k =>
        continuousOn_const.mul ((innerSL ℝ (b k)).continuous.comp_continuousOn hwc)
      have h := intervalIntegral_norm_sq_le (b := b) (M := C)
        (φ := fun x => (T (T (p x) + g x) : Completion S)) hst (fun k =>
          (((hc2 k).mono ((Ioc_subset_Icc_self.trans hI2).trans hI)).congr fun x hx =>
            (hk x (Ioc_subset_Icc_self hx) k).symm).aestronglyMeasurable measurableSet_Ioc)
        (by simp only [Completion.norm_coe]; exact hcont.intervalIntegrable_of_Icc hst)
        fun F => ?_
      · simp only [Completion.norm_coe] at h
        linarith [le_abs_self C, abs_nonneg W]
      · refine le_trans (le_of_eq ?_) ((intervalIntegral.integral_mono_interval
          (c := a₂) (d := b₂) (by linarith) hst (by linarith)
          (ae_of_all _ fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
          ((continuousOn_finsetSum F fun k _ => (hc2 k).pow 2).intervalIntegrable_of_Icc
            (by linarith))).trans (hwT F))
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hst] at hx
        exact Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (hk x hx k).symm
  · have hsne : s ≠ t₀ := fun h => by simp [h] at hpos
    have htne : t ≠ t₀ := fun h => by simp [h] at hpos
    have hiff : s < t₀ ↔ t < t₀ := by
      constructor <;> intro h <;> nlinarith
    have hGe : Gs s = Gs t := by simp only [Gs, sideMap, hiff]
    have hKe : Ks s = Ks t := by simp only [Ks, hiff]
    have hud : ‖u t - u s‖ = ‖p t - p s‖ := by
      rw [hu t htne, hu s hsne, hGe, ← map_sub, hGiso]
    rw [show G t - G s = Gs t (g t - g s) - Ks t (p t - p s) by
      simp only [G, hGe, hKe, map_sub]; abel, hud]
    refine (norm_sub_le _ _).trans ?_
    rw [hGiso]
    refine (add_le_add ((hside s hs' t ht hpos).trans (mul_le_mul_of_nonneg_right (le_abs_self L)
      (by positivity))) (hKle t (p t - p s))).trans ?_
    have hΛ : 0 ≤ Λ := by positivity
    nlinarith [mul_nonneg hΛ (abs_nonneg (t - s))]

end IsGluedSolution

end FarTopology.InstantonClosed
