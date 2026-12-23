/-
Smooth extension of a map with bounded directional derivatives on a dense subspace.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MultilinearExtension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth extension from a dense subspace

Let a map on a dense subspace of a normed space have values in a Banach space, and let it have
derivatives of all orders along lines which are multilinear in the directions and bounded by the
product of their norms, uniformly on bounded sets.  Then it extends to a smooth map on the whole
space whose derivatives are bounded on bounded sets.

## Main results

* `FarTopology.InstantonClosed.exists_contDiff_extension`: the extension.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {V : Submodule ℝ X}

/-- The map along a line has the directional derivative at every time. -/
theorem hasDerivAt_line {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {φ : V → Z}
    {φ' : V → Z} {a b : V} (h : ∀ a', HasDerivAt (fun s : ℝ => φ (a' + s • b)) (φ' a') 0)
    (t : ℝ) : HasDerivAt (fun s : ℝ => φ (a + s • b)) (φ' (a + t • b)) t := by
  have h' := (h (a + t • b)).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [one_smul] at h'
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, id_eq]
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- **Smooth extension.**  Derivatives along lines of all orders which are multilinear and bounded
on bounded sets give a smooth extension with bounded derivatives on bounded sets. -/
theorem exists_contDiff_extension [CompleteSpace Y] (hV : Dense (V : Set X)) (f : V → Y)
    (d : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) Y)
    (h0 : ∀ a m, d 0 a m = f a)
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0)
    (hb : ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ a : V, ‖a‖ ≤ R → ∀ m, ‖d n a m‖ ≤ C * ∏ i, ‖m i‖) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ (∀ a : V, g a = f a) ∧
      (∀ n (a : V) (m : Fin n → V), iteratedFDeriv ℝ n g a (fun i => (m i : X)) = d n a m) ∧
      ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
  choose C₀ hC₀ using hb
  set C : ℕ → ℝ → ℝ := fun n R => max (C₀ n R) 0
  have hC : ∀ n R, 0 ≤ C n R := fun n R => le_max_right _ _
  have hCb : ∀ n R (a : V), ‖a‖ ≤ R → ∀ m, ‖d n a m‖ ≤ C n R * ∏ i, ‖m i‖ := fun n R a ha m =>
    (hC₀ n R a ha m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  choose P hP using fun n (a : V) =>
    exists_multilinear_extension hV (hC n ‖a‖) (d n a) (hCb n _ a le_rfl)
  have hPnorm : ∀ n R (a : V), ‖a‖ ≤ R → ‖P n a‖ ≤ C n R := fun n R a ha =>
    norm_multilinear_le_of_dense hV _ (hC n R) fun m => (hP n a m).symm ▸ hCb n R a ha m
  have hprod : ∀ n (b : V) (m : Fin n → V),
      ∏ i, ‖Fin.cons (α := fun _ => V) b m i‖ = ‖b‖ * ∏ i, ‖m i‖ := fun n b m => by
    simp [Fin.prod_univ_succ]
  have hseg : ∀ (R : ℝ) (a b : V), ‖a‖ ≤ R → ‖a + b‖ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖a + s • b‖ ≤ R := by
    intro R a b ha hab s hs
    have he : a + s • b = (1 - s) • a + s • (a + b) := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1]
    nlinarith [hs.1, hs.2]
  have hstep : ∀ n R (a b : V), ‖a‖ ≤ R → ‖a + b‖ ≤ R → ∀ m,
      ‖d n (a + b) m - d n a m‖ ≤ C (n + 1) R * ‖b‖ * ∏ i, ‖m i‖ := by
    intro n R a b ha hab m
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => d n (a + s • b) m) (C := C (n + 1) R * ‖b‖ * ∏ i, ‖m i‖)
      (fun s _ => (hasDerivAt_line (φ := fun a => d n a m)
        (φ' := fun a => d (n + 1) a (Fin.cons b m)) (fun a' => hd n a' b m) s).hasDerivWithinAt)
      fun s hs => (hCb (n + 1) R _ (hseg R a b ha hab s (Ico_subset_Icc_self hs)) _).trans_eq
        (by rw [hprod, mul_assoc])
    simpa using h
  have hlip : ∀ n R (a a' : V), ‖a‖ ≤ R → ‖a'‖ ≤ R →
      ‖P n a - P n a'‖ ≤ C (n + 1) R * ‖(a : X) - a'‖ := fun n R a a' ha ha' =>
    norm_multilinear_le_of_dense hV _ (mul_nonneg (hC _ _) (norm_nonneg _)) fun m => by
      rw [sub_apply, hP, hP]
      have h := hstep n R a' (a - a') ha' (by rw [add_sub_cancel]; exact ha) m
      rwa [add_sub_cancel] at h
  have hrem : ∀ n R (a b : V), ‖a‖ ≤ R → ‖a + b‖ ≤ R →
      ‖P n (a + b) - P n a - (P (n + 1) a).curryLeft (b : X)‖ ≤
        C (n + 2) R * ‖(b : X)‖ * ‖(b : X)‖ := fun n R a b ha hab =>
    norm_multilinear_le_of_dense hV _ (by positivity [hC (n + 2) R]) fun m => by
      have hcur : (P (n + 1) a).curryLeft (b : X) (fun i => (m i : X)) =
          d (n + 1) a (Fin.cons b m) := by
        rw [ContinuousMultilinearMap.curryLeft_apply, ← hP (n + 1) a (Fin.cons b m)]
        congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [sub_apply, sub_apply, hP, hP, hcur]
      have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (f := fun s : ℝ => d n (a + s • b) m - s • d (n + 1) a (Fin.cons b m))
        (C := C (n + 2) R * ‖b‖ * ‖b‖ * ∏ i, ‖m i‖)
        (fun s _ => ((hasDerivAt_line (φ := fun a => d n a m)
          (φ' := fun a => d (n + 1) a (Fin.cons b m)) (fun a' => hd n a' b m) s).sub
          ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
        fun s hs => by
          rw [one_smul]
          have hs' := hseg R a b ha hab s (Ico_subset_Icc_self hs)
          refine (hstep (n + 1) R a (s • b) ha hs' _).trans ?_
          rw [hprod]
          have hsb : ‖s • b‖ ≤ ‖b‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsb (hC _ _))
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).trans_eq ?_
          ring
      simpa [sub_right_comm] using h
  -- the extensions
  have di : IsDenseInducing (Subtype.val : V → X) := hV.isDenseInducing_val
  have hlim : ∀ n (x : X), ∃ c, Tendsto (P n) (comap Subtype.val (𝓝 x)) (𝓝 c) := by
    intro n x
    have : (comap (Subtype.val : V → X) (𝓝 x)).NeBot := di.comap_nhds_neBot x
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    set K := C (n + 1) (‖x‖ + 1)
    have hK : 0 ≤ K := hC _ _
    set δ := min 1 (ε / (2 * (K + 1)))
    have hδ : 0 < δ := by positivity
    refine ⟨_, image_mem_map (preimage_mem_comap (Metric.ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    rw [mem_preimage, mem_ball_iff_norm] at ha ha'
    have hR : ∀ u : V, ‖(u : X) - x‖ < δ → ‖u‖ ≤ ‖x‖ + 1 := fun u hu => by
      have h1 := norm_le_insert' (u : X) x
      have h2 : δ ≤ 1 := min_le_left _ _
      calc ‖u‖ = ‖(u : X)‖ := rfl
        _ ≤ ‖x‖ + 1 := by linarith
    rw [dist_eq_norm]
    refine (hlip n _ a a' (hR a ha) (hR a' ha')).trans_lt ?_
    have h3 : ‖(a : X) - a'‖ < 2 * δ := by
      calc ‖(a : X) - a'‖ ≤ ‖(a : X) - x‖ + ‖(a' : X) - x‖ := by
            rw [norm_sub_rev (a' : X) x]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 * δ := by linarith
    have h4 : δ * (2 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [norm_nonneg ((a : X) - a')]
  set G : ∀ n, X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Y := fun n => di.extend (P n)
  have hGc : ∀ n, Continuous (G n) := fun n => di.continuous_extend (hlim n)
  have hG : ∀ n (a : V), G n a = P n a := fun n a => by
    refine di.extend_eq_at ?_
    obtain ⟨c, hc⟩ := hlim n a
    rw [← di.nhds_eq_comap] at hc
    exact continuousAt_of_tendsto_nhds hc
  have hGnorm : ∀ n R x, ‖x‖ ≤ R → ‖G n x‖ ≤ C n (R + 1) := by
    intro n R x hx
    have := di.comap_nhds_neBot x
    refine le_of_tendsto (x := comap (Subtype.val : V → X) (𝓝 x))
      ((hGc n).continuousAt.tendsto.comp tendsto_comap).norm ?_
    filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds x one_pos)] with a ha
    rw [mem_preimage, mem_ball_iff_norm] at ha
    show ‖G n (a : X)‖ ≤ _
    rw [hG]
    refine hPnorm n _ a ?_
    have h1 := norm_le_insert' (a : X) x
    calc ‖a‖ = ‖(a : X)‖ := rfl
      _ ≤ R + 1 := by linarith
  have hderiv : ∀ n x, HasFDerivAt (G n) (G (n + 1) x).curryLeft x := by
    intro n x
    set R := ‖x‖ + 2
    set K := C (n + 2) R
    have hineq : ∀ h : X, ‖h‖ < 1 →
        ‖G n (x + h) - G n x - (G (n + 1) x).curryLeft h‖ ≤ K * ‖h‖ * ‖h‖ := by
      intro h hh
      have hne : (comap (Prod.map ((↑) : V → X) ((↑) : V → X)) (𝓝 (x, h))).NeBot :=
        (di.prodMap di).comap_nhds_neBot (x, h)
      have hcl : Continuous fun z : X × X =>
          ‖G n (z.1 + z.2) - G n z.1 - (G (n + 1) z.1).curryLeft z.2‖ - K * ‖z.2‖ * ‖z.2‖ :=
        ((((hGc n).comp (continuous_fst.add continuous_snd)).sub
          ((hGc n).comp continuous_fst)).sub
          ((((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Y).continuous.comp
            (hGc (n + 1))).comp continuous_fst).clm_apply continuous_snd)).norm.sub
          ((continuous_const.mul continuous_snd.norm).mul continuous_snd.norm)
      rw [← sub_nonpos]
      refine le_of_tendsto (x := comap (Prod.map ((↑) : V → X) ((↑) : V → X)) (𝓝 (x, h)))
        ((hcl.tendsto (x, h)).comp tendsto_comap) ?_
      filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds (x, h) (by norm_num : (0:ℝ) < 1/2))]
        with z hz
      rw [mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm,
        dist_eq_norm] at hz
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sub_nonpos]
      rw [show (z.1 : X) + (z.2 : X) = ((z.1 + z.2 : V) : X) from rfl, hG, hG, hG]
      have h1 := norm_le_insert' (z.1 : X) x
      have h2 := norm_le_insert' (z.2 : X) h
      have hz1 : ‖(z.1 : X) - x‖ < 1 / 2 := hz.1
      have hz2 : ‖(z.2 : X) - h‖ < 1 / 2 := hz.2
      refine hrem n R z.1 z.2 (show ‖(z.1 : X)‖ ≤ R by linarith) ?_
      calc ‖z.1 + z.2‖ ≤ ‖(z.1 : X)‖ + ‖(z.2 : X)‖ := norm_add_le _ _
        _ ≤ R := by linarith
    refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    have hK : 0 ≤ K := hC _ _
    filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < min 1 (c / (K + 1)) by positivity)]
      with y hy
    rw [mem_ball_iff_norm, lt_min_iff] at hy
    have h := hineq (y - x) hy.1
    rw [add_sub_cancel] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := (lt_div_iff₀ (by positivity)).1 hy.2
    nlinarith [norm_nonneg (y - x)]
  -- the map
  let g : X → Y := fun x => (G 0 x).curry0
  have hT : HasFTaylorSeriesUpTo ∞ g fun x n => G n x :=
    ⟨fun x => rfl, fun n _ x => hderiv n x, fun n _ => hGc n⟩
  have hit : ∀ n x, iteratedFDeriv ℝ n g x = G n x := fun n x =>
    (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  refine ⟨g, hT.contDiff, fun a => ?_, fun n a m => by rw [hit, hG, hP], fun n R =>
    ⟨C n (R + 1), fun x hx => (hit n x).symm ▸ hGnorm n R x hx⟩⟩
  show (G 0 a).curry0 = f a
  rw [hG, ← h0 a Fin.elim0, ← hP 0 a Fin.elim0]
  exact congrArg (P 0 a) (funext fun i => i.elim0)

end FarTopology.InstantonClosed
