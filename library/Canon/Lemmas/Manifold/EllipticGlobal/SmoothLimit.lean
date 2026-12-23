/-
Smooth sections as limits in all the local Sobolev sizes.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Atlas

/-!
# Smooth limits in the sizes of an atlas

The coefficients of the pieces converge in every order when a sequence is Cauchy in every size.
Rapidly decreasing limit coefficients sum to smooth functions on the patches, supported in the
supports of the weights, and these make up a smooth section with these coefficients.

## Main results

* `EllipticTorus.tendsto_fourierSeries`: pointwise convergence from convergence of order `card ι`.
* `EllipticPatch.Atlas.exists_pieceCoeffs_eq`: a rapidly decreasing limit of the coefficients of
  smooth sections is the family of coefficients of a smooth section.
* `EllipticPatch.Atlas.tendsto_size_zero_of_cauchy`: limits in two sizes agree.
* `EllipticPatch.Atlas.exists_tendsto_size`: sequences that are Cauchy in every size and have one
  limit in the size of order zero tend to a smooth section in every size.
-/

open Bundle Set Function EllipticTorus Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V]

/-- Convergence in the norm of order `card ι` gives pointwise convergence of the series. -/
theorem tendsto_fourierSeries {β : Type*} {l : Filter β} {c : β → (ι → ℤ) → V}
    {d : (ι → ℤ) → V} (hd : sobNorm (Fintype.card ι) d ≠ ⊤)
    (h : Tendsto (fun j => sobNorm (Fintype.card ι) (c j - d)) l (𝓝 0)) (x : ι → ℝ) :
    Tendsto (fun j => fourierSeries (c j) x) l (𝓝 (fourierSeries d x)) := by
  obtain ⟨C, hC, hker⟩ := exists_kerNorm_le_sobNorm (ι := ι) V 0
  simp only [Nat.cast_zero, zero_add] at hker
  have hd0 : kerNorm 0 d ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hd) (hker d)
  have hlim : Tendsto (fun j => C * sobNorm (Fintype.card ι) (c j - d)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hC)
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h 1 one_pos] with j hj
  have hj0 : kerNorm 0 (c j - d) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hC (ne_top_of_le_ne_top ENNReal.one_ne_top hj)) (hker _)
  have hsplit : fourierSeries (c j) x = fourierSeries (c j - d) x + fourierSeries d x := by
    rw [fourierSeries, fourierSeries, fourierSeries,
      ← (summable_character_smul hj0 x).tsum_add (summable_character_smul hd0 x)]
    simp [← smul_add]
  rw [edist_eq_enorm_sub, hsplit, add_sub_cancel_right]
  exact (enorm_fourierSeries_le _ x).trans (hker _)

end EllipticTorus

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The periodised reading of a supported smooth section is the sum of its series. -/
theorem Patch.periodize_cread {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
    {P : Patch n M} (he : P.chart.source ⊆ e.baseSet) {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ fun x => TotalSpace.mk' F x (s x))
    (hsupp : P.SupportedIn s) :
    periodize (P.cread 𝕜 e s) = fourierSeries (P.coeffs 𝕜 e s) := by
  obtain ⟨hd, -, hc⟩ := P.contDiff_cread (𝕜 := 𝕜) he hs hsupp
  have hfin : kerNorm 0 (coeff (periodize (P.cread 𝕜 e s))) ≠ ⊤ := by
    rw [coeff_periodize hc]
    exact kerNorm_ne_top_of_sobNorm (P.sobNorm_coeffs_ne_top he hs hsupp _)
  exact (eq_fourierSeries (isPeriodic_periodize _) (contDiff_periodize hc hd).continuous
    hfin).trans (congrArg _ (coeff_periodize hc))

variable [CompactSpace M] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {A : Atlas n M} (hA : A.Fits F V)
include hA

/-- The norm of a difference of the coefficients of a piece is at most the size of the
difference. -/
theorem Atlas.sobNorm_pieceCoeffs_sub_le (k : ℤ) (i : Fin A.card)
    (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobNorm k (A.pieceCoeffs i s - A.pieceCoeffs i t) ≤ A.size k (s - t) := by
  rw [← Atlas.pieceCoeffs_sub hA]
  exact Finset.single_le_sum (f := fun i => sobNorm k (A.pieceCoeffs i (s - t)))
    (fun _ _ => bot_le) (Finset.mem_univ i)

/-- A rapidly decreasing limit of the coefficients of smooth sections in order `n` is the family
of coefficients of a smooth section. -/
theorem Atlas.exists_pieceCoeffs_eq {w : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    {d : Fin A.card → (Fin n → ℤ) → CoordSpace 𝕜 F} (hd : ∀ i r, sobNorm r (d i) ≠ ⊤)
    (hw : ∀ i, Tendsto (fun j => sobNorm (n : ℤ) (A.pieceCoeffs i (w j) - d i)) atTop (𝓝 0)) :
    ∃ s : contMDiffSections (𝓡 n) 𝕜 F V, ∀ i, A.pieceCoeffs i s = d i := by
  classical
  set e : Fin A.card → Trivialization F (π F V) := fun i => trivializationAt F V (A.center i)
  have hsupp : ∀ i (t : contMDiffSections (𝓡 n) 𝕜 F V), (A.patch i).SupportedIn (A.piece i t).1 :=
    fun i t => supportedIn_smulFun _ _ (A.tsupport_subset i) t
  have hpc : ∀ i j, periodize ((A.patch i).cread 𝕜 (e i) (A.piece i (w j)).1) =
      fourierSeries (A.pieceCoeffs i (w j)) := fun i j =>
    Patch.periodize_cread (hA i) (A.piece i (w j)).2 (hsupp i _)
  have hper : ∀ i z, Tendsto (fun j => periodize ((A.patch i).cread 𝕜 (e i) (A.piece i (w j)).1) z)
      atTop (𝓝 (fourierSeries (d i) z)) := fun i z => by
    simp only [hpc]
    exact tendsto_fourierSeries (hd i _) (by simpa using hw i) z
  set v : Fin A.card → (Fin n → ℝ) → F := fun i => (A.patch i).chart.target.indicator
    fun y => uncplx 𝕜 F (fourierSeries (d i) y)
  have hread : ∀ i, ∀ y ∈ (A.patch i).chart.target,
      Tendsto (fun j => (A.patch i).read (e i) (A.piece i (w j)).1 y) atTop (𝓝 (v i y)) := by
    intro i y hy
    have h := ((uncplx 𝕜 F).continuous.tendsto _).comp (hper i y)
    simpa [v, indicator_of_mem hy, Function.comp_def, Patch.cread,
      periodize_of_mem_openCube _ ((A.patch i).target_subset hy)] using h
  have hK : ∀ i, IsCompact ((A.patch i).chart '' tsupport (A.weight i)) := fun i =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((A.patch i).chart.continuousOn.mono (A.tsupport_subset i))
  have hsub : ∀ i, tsupport (v i) ⊆ (A.patch i).chart '' tsupport (A.weight i) := fun i => by
    refine closure_minimal (fun y hy => ?_) (hK i).isClosed
    have hyt : y ∈ (A.patch i).chart.target := by_contra fun h => hy (indicator_of_notMem h _)
    by_contra hyK
    refine hy (tendsto_nhds_unique (hread i y hyt) (tendsto_const_nhds.congr fun j => ?_))
    have hx : (A.patch i).chart.symm y ∉ tsupport (A.weight i) := fun h =>
      hyK ⟨_, h, (A.patch i).chart.right_inv hyt⟩
    have h0 : (A.piece i (w j)).1 ((A.patch i).chart.symm y) = 0 := by
      simp [Atlas.piece, image_eq_zero_of_notMem_tsupport hx]
    rw [(A.patch i).read_of_mem _ hyt, h0]
    exact (((e i).linear ℝ (hA i ((A.patch i).chart.map_target hyt))).map_zero).symm
  have hsm : ∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      fun x => TotalSpace.mk' F x ((A.patch i).unread (e i) (v i) x) := fun i =>
    (A.patch i).contMDiff_unread (hA i)
      (((uncplx 𝕜 F).contDiff.comp (contDiff_infty_fourierSeries_of_sobNorm
        (hd i))).contDiffOn.congr fun y hy => indicator_of_mem hy _)
      ((hK i).of_isClosed_subset (isClosed_tsupport _) (hsub i))
      ((hsub i).trans (by
        rintro _ ⟨x, hx, rfl⟩
        exact (A.patch i).chart.map_source (A.tsupport_subset i hx)))
  refine ⟨∑ i, ⟨(A.patch i).unread (e i) (v i), hsm i⟩, fun i => ?_⟩
  set s : contMDiffSections (𝓡 n) 𝕜 F V := ∑ i, ⟨(A.patch i).unread (e i) (v i), hsm i⟩
  -- in every trivialisation the values of the sequence tend to those of the section
  have hval : ∀ i, ∀ x ∈ (e i).baseSet,
      Tendsto (fun j => (e i).continuousLinearMapAt 𝕜 x ((w j).1 x)) atTop
        (𝓝 ((e i).continuousLinearMapAt 𝕜 x (s.1 x))) := by
    intro i x hx
    have hs : s.1 x = ∑ l, (A.patch l).unread (e l) (v l) x := by
      simp [s, Finset.sum_apply]
    have hw' : ∀ j, (w j).1 x = ∑ l, (A.piece l (w j)).1 x := fun j => by
      conv_lhs => rw [← A.sum_piece (w j)]
      simp [Finset.sum_apply]
    simp only [hs, hw', map_sum]
    refine tendsto_finsetSum _ fun l _ => ?_
    by_cases hxl : x ∈ (A.patch l).chart.source
    · have h := (((e i).continuousLinearMapAt 𝕜 x).comp ((e l).symmL 𝕜 x)).continuous.tendsto
        (v l ((A.patch l).chart x))
      have h' := h.comp (hread l _ ((A.patch l).chart.map_source hxl))
      have hur : ∀ j, (A.patch l).unread (e l) ((A.patch l).read (e l) (A.piece l (w j)).1) x =
          (A.piece l (w j)).1 x := fun j => Patch.unread_read (hA l) _ hxl
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        (e l).symmL_apply (R := 𝕜) (hA l hxl), ← Patch.unread_of_mem _ hxl, hur] using h'
    · have h0 : ∀ j, (A.piece l (w j)).1 x = 0 := fun j => by
        simp [Atlas.piece, image_eq_zero_of_notMem_tsupport fun h => hxl (A.tsupport_subset l h)]
      simp only [h0, (A.patch l).unread_of_notMem _ hxl, map_zero]
      exact tendsto_const_nhds
  have hcread : ∀ y, Tendsto (fun j => (A.patch i).cread 𝕜 (e i) (A.piece i (w j)).1 y) atTop
      (𝓝 ((A.patch i).cread 𝕜 (e i) (A.piece i s).1 y)) := by
    intro y
    by_cases hy : y ∈ (A.patch i).chart.target
    · set x := (A.patch i).chart.symm y with hxy
      have hx : x ∈ (e i).baseSet := hA i ((A.patch i).chart.map_target hy)
      have heq : ∀ t : contMDiffSections (𝓡 n) 𝕜 F V, (A.patch i).cread 𝕜 (e i) (A.piece i t).1 y =
          cplx 𝕜 F ((A.weight i x : 𝕜) • (e i).continuousLinearMapAt 𝕜 x (t.1 x)) := fun t => by
        rw [Patch.cread, (A.patch i).read_of_mem _ hy, ← hxy, ← map_smul,
          Trivialization.continuousLinearMapAt_apply, (e i).coe_linearMapAt_of_mem hx]
        rfl
      simp only [heq]
      exact ((cplx 𝕜 F).continuous.tendsto _).comp ((hval i x hx).const_smul _)
    · simp only [Patch.cread, Patch.read, indicator_of_notMem hy]
      exact tendsto_const_nhds
  have hlim : periodize ((A.patch i).cread 𝕜 (e i) (A.piece i s).1) = fourierSeries (d i) :=
    funext fun z => tendsto_nhds_unique (hcread _) (hper i z)
  calc A.pieceCoeffs i s
      = coeff (periodize ((A.patch i).cread 𝕜 (e i) (A.piece i s).1)) :=
        (coeff_periodize ((A.patch i).contDiff_cread (hA i) (A.piece i s).2 (hsupp i s)).2.2).symm
    _ = d i := by rw [hlim, coeff_fourierSeries (kerNorm_ne_top_of_sobNorm (hd i _))]

/-- Sequences that are Cauchy, one in each size, and have the same limit in the size of order zero
tend to one smooth section, each in its size. -/
theorem Atlas.exists_tendsto_size {w : ℕ → ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hw : ∀ (k : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (w k a - w k b) ≤ ε)
    (h0 : ∀ k, Tendsto (fun j => A.size 0 (w k j - w 0 j)) atTop (𝓝 0)) :
    ∃ s, ∀ k : ℕ, Tendsto (fun j => A.size k (w k j - s)) atTop (𝓝 0) := by
  have hex : ∀ (i : Fin A.card) (k : ℕ), ∃ d : (Fin n → ℤ) → CoordSpace 𝕜 F,
      sobNorm k d ≠ ⊤ ∧
      (∀ m, Tendsto (fun j => A.pieceCoeffs i (w k j) m) atTop (𝓝 (d m))) ∧
      Tendsto (fun j => sobNorm (k : ℤ) (A.pieceCoeffs i (w k j) - d)) atTop (𝓝 0) := fun i k => by
    refine exists_tendsto_of_cauchy (k : ℤ)
      (fun j => (A.patch i).sobNorm_coeffs_ne_top (hA i) (A.piece i (w k j)).2
        (supportedIn_smulFun _ _ (A.tsupport_subset i) _) k) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hw k ε hε
    exact ⟨N, fun a ha b hb =>
      (Atlas.sobNorm_pieceCoeffs_sub_le hA k i _ _).trans (hN a ha b hb)⟩
  choose d hd hdt hdlim using hex
  have heq : ∀ i k, d i k = d i 0 := fun i k => funext fun m => by
    refine edist_eq_zero.1 (tendsto_nhds_unique ((hdt i k m).edist (hdt i 0 m)) ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 k)
      (fun _ => bot_le) fun j => ?_
    rw [edist_eq_enorm_sub]
    simpa using (enorm_mul_le_sobNorm 0 (A.pieceCoeffs i (w k j) - A.pieceCoeffs i (w 0 j))
      m).trans (Atlas.sobNorm_pieceCoeffs_sub_le hA 0 i _ _)
  simp only [heq] at hd hdlim
  obtain ⟨s, hs⟩ := Atlas.exists_pieceCoeffs_eq hA (w := w n) (d := fun i => d i 0)
    (fun i r => ne_top_of_le_ne_top (hd i r.toNat) (sobNorm_mono r.self_le_toNat _))
    fun i => hdlim i n
  refine ⟨s, fun k => ?_⟩
  have h := tendsto_finsetSum Finset.univ fun i _ => hdlim i k
  simpa [Atlas.size, Atlas.pieceCoeffs_sub hA, hs] using h

/-- A sequence that is Cauchy in one size and tends to zero in another tends to zero in the
first. -/
theorem Atlas.tendsto_size_zero_of_cauchy {k l : ℤ} {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size l (s a - s b) ≤ ε)
    (h0 : Tendsto (fun j => A.size k (s j)) atTop (𝓝 0)) :
    Tendsto (fun j => A.size l (s j)) atTop (𝓝 0) := by
  suffices key : ∀ i, Tendsto (fun j => sobNorm l (A.pieceCoeffs i (s j))) atTop (𝓝 0) by
    simpa [Atlas.size] using tendsto_finsetSum Finset.univ fun i _ => key i
  intro i
  obtain ⟨d, -, hdt, hdlim⟩ := exists_tendsto_of_cauchy (V := CoordSpace 𝕜 F) l
    (c := fun j => A.pieceCoeffs i (s j))
    (fun j => (A.patch i).sobNorm_coeffs_ne_top (hA i) (A.piece i (s j)).2
      (supportedIn_smulFun _ _ (A.tsupport_subset i) _) l) fun ε hε => by
      obtain ⟨N, hN⟩ := hs ε hε
      exact ⟨N, fun a ha b hb =>
        (Atlas.sobNorm_pieceCoeffs_sub_le hA l i _ _).trans (hN a ha b hb)⟩
  have hd : d = 0 := funext fun m => by
    have hw : ENNReal.ofReal (EllipticTorus.weight m ^ k) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (zpow_pos (EllipticTorus.weight_pos m) k)).ne'
    have h : Tendsto (fun j => ‖A.pieceCoeffs i (s j) m‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun j => (ENNReal.ofReal (EllipticTorus.weight m ^ k))⁻¹ * A.size k (s j))
          atTop (𝓝 0) by
          simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.inv_ne_top.2 hw)))
        (fun _ => bot_le) fun j => ?_
      rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hw)
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact (enorm_mul_le_sobNorm k (A.pieceCoeffs i (s j)) m).trans
        (Finset.single_le_sum (f := fun i => sobNorm k (A.pieceCoeffs i (s j)))
          (fun _ _ => bot_le) (Finset.mem_univ i))
    exact enorm_eq_zero.1 (tendsto_nhds_unique ((continuous_enorm.tendsto _).comp (hdt m)) h)
  simpa [hd] using hdlim

end EllipticPatch
