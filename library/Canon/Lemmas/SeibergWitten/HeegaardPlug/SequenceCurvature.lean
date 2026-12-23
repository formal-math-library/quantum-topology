/-
The curvature of sequences of solutions in the mean.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.LocalMass

/-!
# The curvature of sequences in the mean

Where the masses of a sequence of solutions are bounded, the integrals of the curvature along the
field are bounded, too, with a common bound for all weights of absolute value at most one.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.IsTame`: solutions whose parts `β` are small.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.exists_isTame`: they are, over sets of steady points.
* `SeibergWitten.HeegaardPlug.PathSequence.exists_forall_abs_integral_le`: the curvature.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D S κ : ℝ} {x : M}

/-- The parts `β` of the spinors are small over the set `K`, for large `n`. -/
def IsTame (P : PathSequence o) (S κ : ℝ) (K : Set M) : Prop :=
  ∀ᶠ n in atTop, ∀ t, |t| < S → ∀ y ∈ K,
    P.strength n * ‖betaPath (P.field n).isFrame (fun x => (P.field n).vector (P.direction x) x)
      (P.field n).field (P.path n) t y‖ ^ 2 ≤ κ * (1 - ‖alphaPath (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.path n) t y‖ ^ 2 +
          κ / P.strength n)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem IsTame.mono {K : Set M} (h : P.IsTame S κ K) {κ' : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ κ') :
    P.IsTame S κ' K := by
  filter_upwards [h, P.tendsto_strength.eventually_gt_atTop 0] with n hn hr t ht y hy
  have h1 := hn t ht y hy
  refine h1.trans ?_
  have h2 : 0 ≤ κ * _ := (by positivity : (0 : ℝ) ≤ _).trans h1
  have h3 := nonneg_of_mul_nonneg_right h2 hκ
  have h4 : κ / P.strength n ≤ κ' / P.strength n := by gcongr
  exact mul_le_mul hκ' (add_le_add_right h4 _) h3 (hκ.le.trans hκ')

/-- Near a steady point the parts `β` are small. -/
private theorem IsSteadyAt.exists_isTame (h : P.IsSteadyAt D x) (hS : 0 < S) :
    ∃ U ∈ 𝓝 x, ∃ κ, 0 < κ ∧ P.IsTame S κ U := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N, O, v, hO, hx, -, hv, hv1, hvN⟩ := h.exists_unit_field univ_mem
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO.isOpen hx
  obtain ⟨κ, hκ, H⟩ := exists_isTamePathOn (P.contMDiff_direction_field N)
    (P.direction_field_self N) hv hv1 (b := 0) contMDiff_const hO.isOpen
    (hK.isClosed.closure_eq.trans_subset hKO) (lt_add_one S) (by linarith)
  refine ⟨K, mem_interior_iff_mem_nhds.1 hxK, κ, by linarith, ?_⟩
  filter_upwards [hO.isPathOn (S + 1), eventually_ge_atTop N,
    P.tendsto_strength.eventually_ge_atTop κ] with n hn hnN hr t ht y hy
  have hs := hO.isSameOn hvN hnN
  have h1 := (H _ hr D _ (hs.isPathOn subset_rfl hn)).norm_sq_betaPath_le t ht y hy
  rwa [betaPath, ← hs.direction_eq y (hKO hy), ← hs.field_eq y (hKO hy),
    ← hs.alphaPath_eq (hKO hy)] at h1

/-- Over a compact set of steady points the parts `β` are small. -/
theorem exists_isTame {K : Set M} (hK : IsCompact K) (h : ∀ x ∈ K, P.IsSteadyAt D x)
    (hS : 0 < S) : ∃ κ, 0 < κ ∧ P.IsTame S κ K := by
  refine hK.induction_on (p := fun K => ∃ κ, 0 < κ ∧ P.IsTame S κ K)
    ⟨1, one_pos, Eventually.of_forall fun n t _ y hy => hy.elim⟩
    (fun K K' hKK ⟨κ, hκ, h⟩ => ⟨κ, hκ, Eventually.mono h fun n hn t ht y hy =>
      hn t ht y (hKK hy)⟩)
    (fun K K' ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩ => ⟨max κ κ', lt_max_of_lt_left hκ, ?_⟩) fun x hx => ?_
  · filter_upwards [h.mono hκ (le_max_left κ κ'), h'.mono hκ' (le_max_right κ κ')]
      with n h1 h2 t ht y hy using hy.elim (h1 t ht y) (h2 t ht y)
  · obtain ⟨U, hU, h1⟩ := (h x hx).exists_isTame hS
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h1⟩

/-- **The curvature in the mean** is bounded where the masses are bounded: its integrals with
weights of absolute value at most one have a common bound. -/
theorem exists_forall_abs_integral_le {K K' : Set M} (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') (h : ∀ x ∈ K', P.IsSteadyAt D x) (hb : ∀ x ∈ K', P.IsBoundedAt x)
    (R : ℝ) : ∃ C, ∀ᶠ n in atTop, ∀ w : ℝ → M → ℝ, IsSmoothFunctionFamily w →
      (∀ t y, |w t y| ≤ 1) → (∀ t y, w t y ≠ 0 → t ∈ Icc (-R) R ∧ y ∈ K) →
        |∫ t, ∫ y, w t y * ((P.field n).field y ⬝ᵥ starCurvature (P.field n).isFrame
          (fun x => (P.field n).vector (P.direction x) x) (P.path n t).1 y)
            ∂frameVolume (P.field n).frame| ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · refine ⟨0, .of_forall fun n w _ _ hw => ?_⟩
    have h0 (t : ℝ) (y : M) : w t y = 0 := by_contra fun h => (hw t y h).2
    simp [h0]
  obtain ⟨D', N, O, hO, hKO⟩ := exists_isSteadyOn hK' h
  obtain ⟨S, hRS, hS⟩ : ∃ S, R < S ∧ 0 < S := ⟨|R| + 1, by linarith [le_abs_self R], by positivity⟩
  obtain ⟨κ, hκ, ht⟩ := exists_isTame hK' h hS
  have hUO : interior K' ⊆ O := interior_subset.trans hKO
  have hUm := (isOpen_interior (s := K')).measurableSet
  have hv := (P.field N).contMDiff
  -- a cutoff
  have hη := exists_cutoff (isOpen_Ioo.prod isOpen_interior)
    ((isCompact_Icc (a := -R) (b := R)).prod hK) (prod_mono (Icc_subset_Ioo (neg_lt_neg hRS) hRS)
      hKK')
  obtain ⟨η, hη, hη01, hη1, L, hL, hLS, hη0⟩ := hη
  have hηt : tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hη0 p h)) hL.isClosed
  obtain ⟨K₀, hK₀⟩ := exists_isCutOff (he := (P.field N).isFrame) hη (fun t y => (hη01 t y).1)
    (hL.of_isClosed_subset (isClosed_tsupport _) hηt) (hηt.trans hLS)
  obtain ⟨C, hC, H⟩ := exists_abs_integral_dotProduct_add_le (he := (P.field N).isFrame) (b := 0)
    (P.contMDiff_direction_field N) (P.direction_field_self N) hv
    (fun y hy => hO.dotProduct_self y (hUO hy)) contMDiff_const hS isOpen_interior
    (fun y _ => (P.field N).codifferential_eq_zero y) (fun y _ => by
      simp [FrameHodge.codifferential, frameDeriv_fun_const]) hκ K₀ D' 1
  obtain ⟨C₁, hC₁⟩ := P.exists_mass_le hK' hb ((hO.isPathOn 1).mono fun n hn =>
    (hn.isPathAt 0 (by simp) y₀ (hUO (hKK' hy₀))).smooth) hS.le
  refine ⟨C * √(1 + C₁) + C₁, ?_⟩
  filter_upwards [ht, hC₁, hO.isPathOn S, eventually_ge_atTop N,
    P.tendsto_strength.eventually_ge_atTop C] with n ht hm hn hnN hr w hw hw1 hw0
  have hr0 : 0 < P.strength n := hC.trans_le hr
  have hs := hO.isSameOn (fun _ _ => rfl) hnN
  have hz : IsTamePathOn (P.field N).isFrame (fun x => (P.field N).vector (P.direction x) x)
      (P.field N).field 0 κ (P.strength n) D' S (interior K') (P.path n) :=
    { hs.isPathOn hUO (hn.mono hr0.le le_rfl hUO le_rfl hS) with
      norm_sq_betaPath_le := fun t ht' y hy => by
        have h1 := ht t ht' y (interior_subset hy)
        rwa [betaPath, hs.direction_eq y (hUO hy), hs.field_eq y (hUO hy),
          hs.alphaPath_eq (hUO hy)] at h1 }
  have hP := (hn.isPathAt 0 (by simpa using hS) y₀ (hUO (hKK' hy₀))).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := (P.field N).isFrame)
    (P.contMDiff_direction_field N) hv hP
  let m : C(ℝ × M, ℝ) := ⟨fun p => P.strength n * |1 - ‖alphaPath (P.field N).isFrame
    (fun x => (P.field N).vector (P.direction x) x) (P.field N).field (P.path n) p.1 p.2‖ ^ 2|,
      continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs⟩
  let l (t : ℝ) (y : M) : Fin 3 → ℝ := w t y • (P.field N).field y
  have hl : IsSmoothFunctionFamily l := hw.smul (hv.comp contMDiff_snd)
  let f : C(ℝ × M, ℝ) := ⟨fun p => l p.1 p.2 ⬝ᵥ starCurvature (P.field N).isFrame
    (fun x => (P.field N).vector (P.direction x) x) (P.path n p.1).1 p.2,
      hl.continuous.dotProduct (continuous_pi fun k => (isSmoothFunctionFamily_starCurvature
        (he := (P.field N).isFrame) (a := fun t => (P.path n t).1)
          (P.contMDiff_direction_field N) hP.1 k).continuous)⟩
  let g : C(ℝ × M, ℝ) := ⟨fun p => l p.1 p.2 ⬝ᵥ (P.field N).field p.2,
    hl.continuous.dotProduct (hv.continuous.comp continuous_snd)⟩
  let e : C(ℝ × M, ℝ) := ⟨fun p => η p.1 p.2 ^ 2, hη.continuous.pow 2⟩
  let I := slabIntegral (P.field N).isFrame (interior K') (-S) S
  have hSS : -S ≤ S := by linarith
  have hm0 (p : ℝ × M) : 0 ≤ m p := mul_nonneg hr0.le (abs_nonneg _)
  have h1 : |I (f + g * m)| ≤ C * √(1 + I (e * m)) := H η hK₀ _ hr _ hz l hl fun t y => by
    by_cases h0 : w t y = 0
    · simpa [l, h0, show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM] using (hη01 t y).1
    · obtain ⟨h2, h3⟩ := hw0 t y h0
      rw [hη1 (t, y) ⟨h2, h3⟩, one_mul, show imQ (l t y) = w t y • imQ ((P.field N).field y) from
        map_smul imQCLM _ _, norm_smul, norm_imQ (hO.dotProduct_self y (hUO (hKK' h3))), mul_one]
      exact hw1 t y
  have h2 : I m ≤ C₁ := by
    refine le_trans ?_ ((hs.mass_eq hKO).symm.trans_le hm)
    exact mass_mono (P.contMDiff_direction_field N) hv hP hr0.le interior_subset le_rfl hS.le
  have h3 : I (e * m) ≤ I m := slabIntegral_mono hUm hSS fun t _ y _ =>
    mul_le_of_le_one_left (hm0 _) (pow_le_one₀ (hη01 t y).1 (hη01 t y).2)
  have h4 : |I (g * m)| ≤ I m := abs_slabIntegral_le hUm hSS fun t _ y hy => by
    have h4 : g (t, y) = w t y := by
      change (w t y • (P.field N).field y) ⬝ᵥ (P.field N).field y = _
      rw [smul_dotProduct, hO.dotProduct_self y (hUO hy), smul_eq_mul, mul_one]
    rw [ContinuousMap.mul_apply, h4, abs_mul, abs_of_nonneg (hm0 _)]
    exact mul_le_of_le_one_left (hm0 _) (hw1 t y)
  have h5 : ∫ t, ∫ y, w t y * ((P.field n).field y ⬝ᵥ starCurvature (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.path n t).1 y)
        ∂frameVolume (P.field n).frame = I f := by
    have h5 (t : ℝ) (y : M) (h : y ∉ interior K' ∨ t ∉ Ioc (-S) S) : w t y = 0 := by
      by_contra h0
      obtain ⟨h6, h7⟩ := hw0 t y h0
      exact h.elim (fun h => h (hKK' h7)) fun h => h ⟨by linarith [h6.1], by linarith [h6.2]⟩
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm.trans
      (intervalIntegral.integral_congr fun t _ => ?_)
    · by_contra h6
      exact ht (by simp [h5 t _ (.inr h6)])
    · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := interior K') fun y hy => by
        rw [h5 t y (.inl hy), zero_mul]).symm.trans ?_
      rw [hs.restrict_eq hUO]
      refine setIntegral_congr_fun hUm fun y hy => ?_
      change _ = (w t y • (P.field N).field y) ⬝ᵥ _
      rw [smul_dotProduct, hs.field_eq y (hUO hy), smul_eq_mul]
      exact congrArg (fun x => w t y * ((P.field N).field y ⬝ᵥ x))
        (funext fun k => hs.starCurvature_eq (hUO hy) _ k)
  rw [h5]
  rw [map_add] at h1
  have h6 : C * √(1 + I (e * m)) ≤ C * √(1 + C₁) := by gcongr; exact h3.trans h2
  have h7 := abs_le.1 h1
  have h8 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SeibergWitten.HeegaardPlug.PathSequence
