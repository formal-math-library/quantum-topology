/-
Restricting families of bands and coordinate balls to an open subset of a manifold.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Bands and coordinate balls inside an open subset

A family of bands `b i : ℝ × ℝ → M` is controlled only on the strips `ℝ × [-1, 1]`, and an
oriented coordinate ball `φ : ℝ³ → M` only on the standard ball.  When the bands, or the image of
the standard ball, lie in an open subset `U` of `M`, the maps can be changed away from the strips,
or from the standard ball, so that all their values lie in `U`; they are then bands and
coordinate balls of the manifold `U`.

## Main definitions and results

* `Skein.widthClamp δ`: a smooth function of the line, the identity on `[-1 - δ/2, 1 + δ/2]`,
  with values in `(-1 - δ, 1 + δ)`.
* `Skein.IsBandFamily.comp_widthClamp`: clamping the transverse variable keeps a family of bands.
* `Skein.exists_pos_forall_mem_of_isOpen`: bands in an open set stay in it when made slightly
  wider, uniformly along a family.
* `Skein.IsBandFamily.exists_opens`, `Skein.exists_bands_opens_of_family`: families of bands in
  `U`, and smooth one-parameter families of them, come from the manifold `U`.
* `Skein.IsOrientedBall.exists_opens`: an oriented coordinate ball whose standard ball lies in
  `U` agrees on the standard ball with an oriented coordinate ball of `U`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

/-- A smooth function of the line that is the identity on `[-1 - δ/2, 1 + δ/2]` and takes all
its values in the open interval `(-1 - δ, 1 + δ)`. -/
noncomputable def widthClamp (δ t : ℝ) : ℝ :=
  t * Real.smoothTransition (((1 + δ) ^ 2 - t ^ 2) / ((1 + δ) ^ 2 - (1 + δ / 2) ^ 2))

/-- The clamp is smooth. -/
theorem contDiff_widthClamp (δ : ℝ) : ContDiff ℝ ∞ (widthClamp δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The clamp is the identity on `[-1 - δ/2, 1 + δ/2]`. -/
theorem widthClamp_of_abs_le {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : |t| ≤ 1 + δ / 2) :
    widthClamp δ t = t := by
  have hD : 0 < (1 + δ) ^ 2 - (1 + δ / 2) ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ (1 + δ / 2) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  rw [widthClamp, Real.smoothTransition.one_of_one_le ((one_le_div hD).2 (by linarith)), mul_one]

/-- The clamp takes its values in `(-1 - δ, 1 + δ)`. -/
theorem abs_widthClamp_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |widthClamp δ t| < 1 + δ := by
  have hD : 0 < (1 + δ) ^ 2 - (1 + δ / 2) ^ 2 := by nlinarith
  rw [widthClamp, abs_mul]
  by_cases h : |t| < 1 + δ
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)) h
  · have ht2 : (1 + δ) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (by linarith) (not_lt.1 h) 2
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le),
      abs_zero, mul_zero]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `(s, t) ↦ (s, widthClamp δ t)` of the plane is smooth. -/
theorem contMDiff_prodMk_widthClamp (δ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.1, widthClamp δ p.2) :=
  contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((contDiff_widthClamp δ).comp contDiff_snd))

/-- Clamping the transverse variable of a family of bands outside `[-1, 1]` gives a family of
bands. -/
theorem IsBandFamily.comp_widthClamp {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {δ : ℝ} (hδ : 0 < δ) : IsBandFamily I fun i p => b i (p.1, widthClamp δ p.2) := by
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp δ t = t := fun t ht =>
    widthClamp_of_abs_le hδ (by linarith)
  refine ⟨fun i => (hb.1 i).comp (contMDiff_prodMk_widthClamp δ), fun i s t => hb.2.1 i s _,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · have hev : (fun p : ℝ × ℝ => b i (p.1, widthClamp δ p.2)) =ᶠ[nhds (s, t)] b i := by
      have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 1 + δ / 2} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds (show |t| < 1 + δ / 2 by linarith)] with p hp
      rw [widthClamp_of_abs_le hδ (le_of_lt hp)]
    rw [hev.mfderiv_eq]
    exact hb.2.2.1 i s t ht
  · simp only [hid t ht, hid t' ht'] at h
    exact hb.2.2.2.1 i j s t s' t' ht ht' h
  · simp only [hid t ht]
    exact hb.2.2.2.2 i s t ht

/-- Let `F u`, `u ∈ [0, 1]`, be a continuous one-parameter family of families of bands whose
bands lie in the open set `U`.  Then slightly wider bands still lie in `U`, uniformly in `u`. -/
theorem exists_pos_forall_mem_of_isOpen {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) {U : Set M} (hU : IsOpen U)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → F u i (s, t) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| < 1 + δ → F u i (s, t) ∈ U := by
  have hV : IsOpen (⋂ i, (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ⁻¹' U) :=
    isOpen_iInter_of_finite fun i => hU.preimage (hF i)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKV : Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
      ⋂ i, (fun q : ℝ × ℝ × ℝ => F q.1 i q.2) ⁻¹' U := by
    rintro ⟨u, s, t⟩ ⟨hu, -, ht⟩
    exact mem_iInter.2 fun i => h u hu i s t (abs_le.2 ht)
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨δ, hδ, fun u hu i s t ht => ?_⟩
  have hmem : (u, Int.fract s, t) ∈ Metric.thickening δ
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(u, Int.fract s, max (-1) (min 1 t)), ⟨hu, ⟨Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
    have hd : |t - max (-1) (min 1 t)| < δ := by
      rw [abs_lt] at ht
      rcases le_total t 1 with h1 | h1
      · rcases le_total (-1) t with h2 | h2
        · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]
          exact hδ
        · rw [min_eq_right h1, max_eq_left h2, abs_lt]
          exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left h1, max_eq_right (by norm_num), abs_lt]
        exact ⟨by linarith, by linarith⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
    exact max_lt hδ (max_lt hδ hd)
  have h1 := mem_iInter.1 (hδV hmem) i
  have h2 := (hband u hu).apply_add_int i (Int.fract s) t ⌊s⌋
  rw [Int.fract_add_floor] at h2
  rw [h2]
  exact h1

/-- A smooth one-parameter family of families of bands of `M` whose bands lie in the open subset
`U` for all times in `[0, 1]` can be replaced by a smooth one-parameter family of families of
bands of `U`, with the same bands at the times `0` and `1`. -/
theorem exists_bands_opens_of_family {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) {U : TopologicalSpace.Opens M}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → F u i (s, t) ∈ U) :
    ∃ G : ℝ → Fin n → ℝ × ℝ → U,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∧
      (∀ u, IsBandFamily I (G u)) ∧
      (∀ i s t, |t| ≤ 1 → (G 0 i (s, t) : M) = F 0 i (s, t)) ∧
      ∀ i s t, |t| ≤ 1 → (G 1 i (s, t) : M) = F 1 i (s, t) := by
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen (fun i => (hF i).continuous) hband
    U.isOpen h
  have hst : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmem : ∀ (u : ℝ) (i : Fin n) (p : ℝ × ℝ),
      F (Real.smoothTransition u) i (p.1, widthClamp δ p.2) ∈ U := fun u i p =>
    hδU _ (hst u) i p.1 _ (abs_widthClamp_lt hδ p.2)
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp δ t = t := fun t ht =>
    widthClamp_of_abs_le hδ (by linarith)
  refine ⟨fun u i p => ⟨F (Real.smoothTransition u) i (p.1, widthClamp δ p.2), hmem u i p⟩,
    fun i => ?_, fun u => ?_, fun i s t ht => ?_, fun i s t ht => ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff U _).1 ?_
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
        (Real.smoothTransition q.1, q.2.1, widthClamp δ q.2.2) :=
      contMDiff_iff_contDiff.2 ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          ((contDiff_widthClamp δ).comp (contDiff_snd.comp contDiff_snd))))
    exact (hF i).comp hg
  · exact IsBandFamily.of_subtype_val (U := U) ((hband _ (hst u)).comp_widthClamp hδ)
  · simp only [Real.smoothTransition.zero, hid t ht]
  · simp only [Real.smoothTransition.one, hid t ht]

/-- A family of bands of `M` whose bands lie in the open subset `U` can be replaced by a family
of bands of `U` with the same bands. -/
theorem IsBandFamily.exists_opens {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {U : TopologicalSpace.Opens M} (h : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ U) :
    ∃ b' : Fin n → ℝ × ℝ → U, IsBandFamily I b' ∧
      ∀ i s t, |t| ≤ 1 → (b' i (s, t) : M) = b i (s, t) := by
  obtain ⟨G, -, hG, hG0, -⟩ := exists_bands_opens_of_family (F := fun _ => b) (U := U)
    (fun i => (hb.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) (fun _ _ => hb)
    (fun _ _ => h)
  exact ⟨G 0, hG 0, hG0⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A family of maps into a subset whose bands are those of a family `b` sweeps out a set whose
image is the set swept out by `b`. -/
theorem image_val_bandSet {U : Set M} {n : ℕ} {b' : Fin n → ℝ × ℝ → U} {b : Fin n → ℝ × ℝ → M}
    (h : ∀ i s t, |t| ≤ 1 → (b' i (s, t) : M) = b i (s, t)) :
    Subtype.val '' bandSet b' = bandSet b := by
  ext x
  simp only [bandSet, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, (h i s t ht).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b' i (s, t), ⟨i, s, t, ht, rfl⟩, h i s t ht⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- If a map into a subset has the values of `φ` on a set `B`, the image in the ambient space of
its image of a part of `B` is the image of that part under `φ`. -/
theorem image_val_image_of_eqOn {α : Type*} {U : Set M} {φ' : α → U} {φ : α → M} {B : Set α}
    (h : ∀ x ∈ B, (φ' x : M) = φ x) {S : Set α} (hS : S ⊆ B) :
    Subtype.val '' (φ' '' S) = φ '' S := by
  rw [image_image]
  exact image_congr fun x hx => h x (hS hx)

variable [IsManifold I ∞ M]

/-- A map into an open subset preserves orientation at a point, for the restricted orientation,
as soon as its composite with the inclusion does. -/
theorem preservesAt_restrictOpens_of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {o' : Manifold.Orientation I' M'} {o : Manifold.Orientation I M}
    {U : TopologicalSpace.Opens M} {f : M' → U} {x : M'} (hf : MDifferentiableAt I' I f x)
    (h : o'.PreservesAt o (fun y => (f y : M)) x) : o'.PreservesAt (o.restrictOpens U) f x := by
  have hd : mfderiv I' I (fun y => (f y : M)) x = mfderiv I' I f x := by
    have h1 : MDifferentiableAt I I (Subtype.val : U → M) (f x) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h2 := mfderiv_comp x h1 hf
    rw [Manifold.mfderiv_opens_subtype_val] at h2
    exact h2.trans (ContinuousLinearMap.id_comp _)
  rw [Manifold.Orientation.preservesAt_iff_carriesOrientation] at h ⊢
  rw [hd] at h
  exact h

/-- An oriented coordinate ball whose standard ball lies in an open subset can be replaced by an
oriented coordinate ball of the open subset with the same values on the standard ball. -/
theorem IsOrientedBall.exists_opens {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) {U : TopologicalSpace.Opens M}
    (hU : φ '' standardBall ⊆ U) :
    ∃ φ' : EuclideanSpace ℝ (Fin 3) → U, IsOrientedBall (o.restrictOpens U) φ' ∧
      ∀ x ∈ standardBall, (φ' x : M) = φ x := by
  obtain ⟨hφs, hφo, hφi⟩ := hφ
  have hT : IsOpen (φ ⁻¹' (U : Set M)) := U.isOpen.preimage hφs.continuous
  have hBT : standardBall ⊆ φ ⁻¹' (U : Set M) := fun x hx => hU ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hδT⟩ := exists_centredCube_subset hT hBT
  have hc : ∀ x, φ (ballCompress δ x) ∈ U := fun x =>
    hδT fun k => (abs_ballCompress_lt hδ x k).le
  have hcs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (ballCompress δ) := (contDiff_ballCompress δ).contMDiff
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      (fun x => (⟨φ (ballCompress δ x), hc x⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 (hφs.comp hcs)
  refine ⟨fun x => ⟨φ (ballCompress δ x), hc x⟩, ⟨hsm, fun x => ?_, fun x hx y hy hxy => ?_⟩,
    fun x hx => ?_⟩
  · refine preservesAt_restrictOpens_of_comp (hsm.mdifferentiableAt (by simp)) ?_
    exact (hφo (ballCompress δ x)).comp (preserves_ballCompress hδ x)
      (hφs.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  · have h1 := congrArg Subtype.val hxy
    simp only [ballCompress_of_mem_standardBall hδ hx, ballCompress_of_mem_standardBall hδ hy]
      at h1
    exact hφi hx hy h1
  · simp only [ballCompress_of_mem_standardBall hδ hx]

end Skein
