/-
The thinnest strips.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexPieces
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# The thinnest strips

The disjoint union of half-annuli, each of them an incoming and an outgoing collar at once, is a
family of surfaces, which does not depend on the parameter.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isStrip`
-/

open ChainFactorization Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

theorem planeI_planeI (v : Plane) : planeI (planeI v) = -v := by
  ext i
  fin_cases i <;> simp [planeI]

/-- Multiplication by `i` is a complex structure on a surface with one chart, such as the half-plane
and the half-annulus. -/
theorem isComplexFamily_planeI (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (h : ∀ x y : M, chartAt (EuclideanHalfSpace 2) x = chartAt (EuclideanHalfSpace 2) y) :
    IsComplexFamily fun (_ : ExtendedSimplex n) (x : M) =>
      (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) := by
  refine ⟨fun _ _ v => planeI_planeI v, fun ⟨b, x⟩ => ?_⟩
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, (contMDiffAt_const (c := planeI)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => ?_)⟩
  have hx : p.2 ∈ (chartAt (EuclideanHalfSpace 2) x).source := h p.2 x ▸ mem_chart_source _ p.2
  refine (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (N := M) id id
    (fun _ => planeI) hx hx).trans (ContinuousLinearMap.ext fun v => ?_)
  have h1 : achart (EuclideanHalfSpace 2) x = achart (EuclideanHalfSpace 2) p.2 :=
    Subtype.ext (h x p.2)
  have h2 := (tangentBundleCore (𝓡∂ 2) M).coordChange_self (achart _ p.2) p.2
    (mem_chart_source _ p.2)
  simp only [id_eq, h1, ContinuousLinearMap.comp_apply]
  exact (h2 _).trans (congrArg planeI (h2 v))

theorem one_lt_radius (z : halfAnnulus) : 1 < radius z := z.2.1

theorem radius_lt_eight (z : halfAnnulus) : radius z < 8 := z.2.2

theorem continuous_radius : Continuous radius :=
  (continuous_subtype_val.comp continuous_subtype_val).norm

/-- The points of the half-annulus run out of it as their absolute values tend to `1`. -/
theorem tendsto_cocompact_one :
    Tendsto (fun z : halfAnnulus => z) (comap radius (𝓝[>] 1)) (cocompact halfAnnulus) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn hne continuous_radius.continuousOn
    have h : Iio (radius z) ∈ 𝓝[>] (1 : ℝ) := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (one_lt_radius z))
    filter_upwards [preimage_mem_comap h] with w hw hK
    exact (show radius w < radius z from hw).not_ge (hm hK)

/-- The points of the half-annulus run out of it as their absolute values tend to `8`. -/
theorem tendsto_cocompact_eight :
    Tendsto (fun z : halfAnnulus => z) (comap radius (𝓝[<] 8)) (cocompact halfAnnulus) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn hne continuous_radius.continuousOn
    have h : Ioi (radius z) ∈ 𝓝[<] (8 : ℝ) := mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (radius_lt_eight z))
    filter_upwards [preimage_mem_comap h] with w hw hK
    exact (show radius z < radius w from hw).not_ge (hm hK)

/-- The part of the half-annulus between two radii is compact. -/
theorem isCompact_radius_mem_Icc {r s : ℝ} (hr : 1 < r) (hs : s < 8) :
    IsCompact {z | radius z ∈ Icc r s} := by
  have h : IsCompact {x : EuclideanHalfSpace 2 | ‖x.1‖ ∈ Icc r s} := by
    have hc : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → Plane) :=
      IsClosed.isClosedEmbedding_subtypeVal
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    refine hc.isCompact_preimage (K := {x | ‖x‖ ∈ Icc r s}) ?_
    exact (isCompact_closedBall (0 : Plane) s).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun x hx => by simpa using hx.2
  rw [Subtype.isCompact_iff]
  convert h using 1
  ext x
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
    fun hx => ⟨⟨x, hr.trans_le hx.1, hx.2.trans_lt hs⟩, hx, rfl⟩⟩

/-- The half-annulus is connected. -/
instance : PreconnectedSpace halfAnnulus := by
  let f : Ioo (1 : ℝ) 8 × Icc (0 : ℝ) Real.pi → halfAnnulus := fun p =>
    ⟨⟨!₂[p.1.1 * Real.sin p.2.1, p.1.1 * Real.cos p.2.1],
      mul_nonneg (zero_lt_one.trans p.1.2.1).le (Real.sin_nonneg_of_mem_Icc p.2.2)⟩, by
        have h : ‖!₂[p.1.1 * Real.sin p.2.1, p.1.1 * Real.cos p.2.1]‖ = p.1.1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Real.sqrt_eq_iff_mul_self_eq (by positivity) (zero_lt_one.trans p.1.2.1).le]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination p.1.1 ^ 2 * Real.sin_sq_add_cos_sq p.2.1
        show 1 < ‖_‖ ∧ ‖_‖ < 8
        rw [h]
        exact p.1.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _) _
    fin_cases i
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_snd))
  have hs : Surjective f := fun z => by
    have h0 : 0 < ‖z.1.1‖ := zero_lt_one.trans z.2.1
    have h1 : ‖z.1.1‖ ^ 2 = z.1.1 0 ^ 2 + z.1.1 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp
    have h2 : |z.1.1 1| ≤ ‖z.1.1‖ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z.1.1 0)]) h0.le
    have h3 := abs_le.1 h2
    have hc : Real.cos (Real.arccos (z.1.1 1 / ‖z.1.1‖)) = z.1.1 1 / ‖z.1.1‖ :=
      Real.cos_arccos (by rw [le_div_iff₀ h0]; linarith) (by rw [div_le_one h0]; exact h3.2)
    refine ⟨⟨⟨‖z.1.1‖, z.2⟩, Real.arccos (z.1.1 1 / ‖z.1.1‖), Real.arccos_nonneg _,
      Real.arccos_le_pi _⟩, Subtype.ext (Subtype.ext ?_)⟩
    ext i
    fin_cases i
    · show ‖z.1.1‖ * Real.sin (Real.arccos (z.1.1 1 / ‖z.1.1‖)) = z.1.1 0
      have h4 : ‖z.1.1‖ ^ 2 * (1 - (z.1.1 1 / ‖z.1.1‖) ^ 2) = z.1.1 0 ^ 2 := by
        field_simp
        linarith
      rw [Real.sin_arccos, ← Real.sqrt_sq h0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le,
        h4, Real.sqrt_sq z.1.2]
    · show ‖z.1.1‖ * Real.cos (Real.arccos (z.1.1 1 / ‖z.1.1‖)) = z.1.1 1
      rw [hc, mul_div_cancel₀ _ h0.ne']
  have : PreconnectedSpace (Ioo (1 : ℝ) 8) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have : PreconnectedSpace (Icc (0 : ℝ) Real.pi) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact hs.denseRange.preconnectedSpace hf

theorem mem_boundary_halfAnnulus {z : halfAnnulus} :
    z ∈ (𝓡∂ 2).boundary halfAnnulus ↔ z.1.1 0 = 0 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- A half-annulus with an incoming and an outgoing collar is a strip, and there are families with
one such strip for every open boundary. -/
theorem exists_strips {n : ℕ} (e : BoundaryIso α β) (hα : α.numClosed = 0)
    {I : ExtendedSimplex n → ∀ x : halfAnnulus, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hI : IsComplexFamily I) {c d : ExtendedSimplex n → halfAnnulus → halfAnnulus}
    (hc : IsCollar I c {z | radius z < 2}) (hd : IsCollar I d {z | 4 < radius z})
    (hc' : ∀ b z, radius z < 2 → c b z = z) (hd' : ∀ b z, 4 < radius z → d b z = z)
    (hcs : ∀ b z, (c b z).1.1 1 < 0 ↔ z.1.1 1 < 0) (hds : ∀ b z, (d b z).1.1 1 < 0 ↔ z.1.1 1 < 0)
    (hcd : ∀ b z w, c b z = d b w → radius w ≤ radius z) :
    ∃ (X : SurfaceFamily α β n) (a : Fin α.numOpen × halfAnnulus → X.carrier), Bijective a ∧
      (∀ k b z, X.incoming k b z = a (k, c b z)) ∧
        ∀ k b z, X.outgoing (e.intervals k) b z = a (k, d b z) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Σ _ : Fin α.numOpen, halfAnnulus) :=
    FieldTheoryResults.RTDefect.sigmaChartedSpace _
  have : IsManifold (𝓡∂ 2) ∞ (Σ _ : Fin α.numOpen, halfAnnulus) :=
    FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace _ _
  let i : ∀ k : Fin α.numOpen, ExtendedSimplex n → halfAnnulus → Σ _ : Fin α.numOpen, halfAnnulus :=
    fun k _ z => ⟨k, z⟩
  have hinj : ∀ k b, Injective (i k b) := fun k b z z' h => eq_of_heq (Sigma.mk.inj h).2
  have hi : ∀ k, IsEmbeddingFamily (i k) := fun k => ⟨hinj k, fun q =>
    ((Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph q.1).prodMap
      (FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk (fun _ : Fin α.numOpen => halfAnnulus) (𝓡∂ 2)
        (n := ∞) k q.2)⟩
  obtain ⟨J, hJ, h⟩ := exists_isComplexFamily hi (fun _ => hI)
    (fun b w => ⟨w.1, w.2, rfl⟩) fun b k k' z z' hz v v' hv => by
      obtain ⟨rfl, hz'⟩ := Sigma.mk.inj hz
      obtain rfl := eq_of_heq hz'
      rw [((hi k).isLocalDiffeomorph_apply b z |>.mfderivToContinuousLinearEquiv
        (by simp)).injective hv]
  have hcol : ∀ {c E} (k : Fin α.numOpen), IsCollar I c E →
      IsCollar J (fun b z => i k b (c b z)) E := fun {c E} k hc =>
    ⟨(hi k).comp hc.isEmbeddingFamily, fun b z v => by
      have h1 := mfderiv_comp z ((hi k).mdifferentiableAt b (c b z))
        (hc.isEmbeddingFamily.mdifferentiableAt b z)
      exact (DFunLike.congr_fun h1 _).trans (((congrArg _ (hc.holomorphic b z v)).trans
        (h k b _ _)).trans (congrArg _ (DFunLike.congr_fun h1 v).symm)),
      fun b b' z hz => congrArg (Sigma.mk k) (hc.eq_of_mem b b' hz)⟩
  have hemb : ∀ k : Fin α.numOpen, IsClosedEmbedding
      fun z : halfAnnulus => (⟨k, z⟩ : Σ _ : Fin α.numOpen, halfAnnulus) := fun k =>
    IsClosedEmbedding.sigmaMk (σ := fun _ : Fin α.numOpen => halfAnnulus)
  have h2 : ∀ᶠ z in comap radius (𝓝[>] 1), radius z < 2 :=
    preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_lt_two))
  have h4 : ∀ᶠ z in comap radius (𝓝[<] 8), 4 < radius z :=
    preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num)))
  let X : SurfaceFamily α β n :=
    { numClosed_in := hα
      numClosed_out := by
        rw [← hα]
        exact (Fin.equiv_iff_eq.1 ⟨e.closed⟩).symm
      carrier := Σ _ : Fin α.numOpen, halfAnnulus
      J := J
      isComplexFamily := hJ
      incoming := fun k b z => i k b (c b z)
      isCollar_incoming := fun k => hcol k hc
      tendsto_incoming := fun k b => (hemb k).tendsto_cocompact.comp
        (tendsto_cocompact_one.congr' (h2.mono fun z hz => (hc' b z hz).symm))
      incoming_ne := fun k k' hk b z z' h => hk (Sigma.mk.inj h).1
      outgoing := fun k b z => i (e.intervals.symm k) b (d b z)
      isCollar_outgoing := fun k => hcol _ hd
      tendsto_outgoing := fun k b => (hemb _).tendsto_cocompact.comp
        (tendsto_cocompact_eight.congr' (h4.mono fun z hz => (hd' b z hz).symm))
      outgoing_ne := fun k k' hk b z z' h => hk (e.intervals.symm.injective (Sigma.mk.inj h).1)
      radius_le_radius := fun k k' b z w h => hcd b z w (eq_of_heq (Sigma.mk.inj h).2)
      isCompact_core := fun b => by
        convert isCompact_iUnion fun k : Fin α.numOpen => (isCompact_radius_mem_Icc one_lt_two
          (by norm_num : (4 : ℝ) < 8)).image (hemb k).continuous using 1
        ext ⟨k, z⟩
        have h : ∀ {S : Set halfAnnulus} {m : ℕ} {f : Fin m → Fin α.numOpen}
            {c : halfAnnulus → halfAnnulus}, Surjective f → (∀ z ∈ S, c z = z) →
            ((⟨k, z⟩ : Σ _ : Fin α.numOpen, halfAnnulus) ∈
              ⋃ k', (fun z => i (f k') b (c z)) '' S ↔ z ∈ S) := fun {S m f c} hf hc => by
          simp only [mem_iUnion, mem_image]
          constructor
          · rintro ⟨k', z', hz, h⟩
            rwa [← eq_of_heq (Sigma.mk.inj h).2, hc z' hz]
          · intro hz
            obtain ⟨k', rfl⟩ := hf k
            exact ⟨k', z, hz, congrArg (Sigma.mk _) (hc z hz)⟩
        rw [mem_compl_iff, mem_union, not_or]
        exact (and_congr ((h surjective_id (hc' b)).not.trans (not_lt (a := radius z) (b := 2)))
          ((h e.intervals.symm.surjective (hd' b)).not.trans
            (not_lt (a := 4) (b := radius z)))).trans
              (h (S := {z | radius z ∈ Icc 2 4}) (c := id) surjective_id fun _ _ => rfl).symm
      nonempty_freeBoundary := fun ⟨k, z⟩ => by
        have hz : (⟨⟨!₂[0, 3], le_rfl⟩, by
            have h : ‖(!₂[0, 3] : Plane)‖ = 3 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
                Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
              norm_num
            show 1 < ‖(!₂[0, 3] : Plane)‖ ∧ ‖(!₂[0, 3] : Plane)‖ < 8
            rw [h]
            norm_num⟩ : halfAnnulus) ∈ (𝓡∂ 2).boundary halfAnnulus :=
          mem_boundary_halfAnnulus.2 rfl
        exact ⟨_, ((isPreconnected_univ (α := halfAnnulus)).image _
          (hemb k).continuous.continuousOn).subset_connectedComponent ⟨z, trivial, rfl⟩
            ⟨_, trivial, rfl⟩, ((hi k).mem_boundary_iff
              ((ExtendedSimplex.chart n).symm 0)).2 hz⟩
      label := fun x => if x.1.2.1.1 1 < 0 then α.src x.1.1 else α.tgt x.1.1
      isLocallyConstant_label := by
        refine (IsLocallyConstant.iff_exists_open _).2 fun ⟨⟨k, z⟩, hx⟩ => ?_
        have h1 : Continuous fun w : halfAnnulus => w.1.1 1 := (EuclideanSpace.proj (𝕜 := ℝ)
          (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        have h0 : z.1.1 1 ≠ 0 := fun h0 => by
          have h2 := mem_boundary_halfAnnulus.1 (((hi k).mem_boundary_iff
            ((ExtendedSimplex.chart n).symm 0)).1 hx)
          have h3 := one_lt_radius z
          rw [radius, EuclideanSpace.norm_eq, Fin.sum_univ_two, h2, h0] at h3
          norm_num at h3
        have hU : ∀ {V : Set halfAnnulus}, IsOpen V → IsOpen
            {y : (𝓡∂ 2).boundary (Σ _ : Fin α.numOpen, halfAnnulus) | y.1 ∈ Sigma.mk k '' V} :=
          fun hV => (isOpenMap_sigmaMk (σ := fun _ : Fin α.numOpen => halfAnnulus) (i := k) _
            hV).preimage continuous_subtype_val
        rcases lt_or_gt_of_ne h0 with h0 | h0
        · refine ⟨_, hU (isOpen_lt h1 continuous_const), ⟨z, h0, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
          exact (if_pos hw).trans (if_pos h0).symm
        · refine ⟨_, hU (isOpen_lt continuous_const h1), ⟨z, h0, rfl⟩, ?_⟩
          rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
          exact (if_neg (not_lt.2 (le_of_lt hw))).trans (if_neg (not_lt.2 h0.le)).symm
      label_incoming := by
        rintro k b z ⟨_, hx⟩ rfl
        exact if_congr (hcs b z) rfl rfl
      label_outgoing := by
        rintro k b z ⟨_, hx⟩ rfl
        refine (if_congr (hds b z) rfl rfl).trans ?_
        rw [← e.src_eq, ← e.tgt_eq, e.intervals.apply_symm_apply] }
  refine ⟨X, fun p => ⟨p.1, p.2⟩, ⟨fun p q h => ?_, fun x => ⟨(x.1, x.2), rfl⟩⟩, fun _ _ _ => rfl,
    fun k b z => ?_⟩
  · exact Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)
  · show i (e.intervals.symm (e.intervals k)) b (d b z) = i k b (d b z)
    rw [e.intervals.symm_apply_apply]

/-- The thinnest strips exist. -/
theorem exists_isStrip (n : ℕ) (e : BoundaryIso α β) (hα : α.numClosed = 0) :
    ∃ X : SurfaceFamily α β n, IsStrip e X := by
  have h : ∀ E, IsCollar (fun (_ : ExtendedSimplex n) (x : halfAnnulus) =>
      (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)) (fun _ z => z) E := fun E =>
    ⟨.refl _, fun b z v => by
      rw [show (fun z : halfAnnulus => z) = id from rfl, mfderiv_id]
      rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨X, a, ha, hin, hout⟩ := exists_strips e hα (isComplexFamily_planeI n fun _ _ => rfl)
    (h _) (h _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => .rfl) (fun _ _ => .rfl)
    fun _ _ _ h => by rw [h]
  refine ⟨X, fun k b z => by rw [hin, hout], fun b x => ?_⟩
  obtain ⟨⟨k, z⟩, rfl⟩ := ha.surjective x
  exact ⟨k, z, hin k b z⟩

end SurfaceFamily

end StatementNotions.OpenModuli

end
