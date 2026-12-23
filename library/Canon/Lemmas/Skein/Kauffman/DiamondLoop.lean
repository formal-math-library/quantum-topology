/-
Removing a rounded square loop from a framed link.
-/
import Canon.Lemmas.Skein.Curl.Loop
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.Projections

/-!
# Removing a rounded square loop

Smoothing two crossings of a framed link can split off a small loop: a rounded square band in a
coordinate cube, with its corners on the coordinate axes.  This file shows that such a loop is a
trivial component.

## Main definitions and results

* `Skein.IsBandFamily.exists_diff_of_isOpen`, `Skein.FramedLink.exists_diff_of_isOpen`: a part of
  a framed link which is closed and is cut out of the link by an open set can be removed; the
  rest is a framed link, swept out by the bands which miss the part.
* `Skein.diamondLoop`: the rounded square band of scale `1/8` with its corners on the first two
  coordinate axes of `ℝ³`.
* `Skein.IsBandFamily.exists_diff_diamondLoop`: a family of bands which sweeps out a set off the
  image of the open unit cube under an oriented coordinate ball, together with the image of the
  rounded square: the bands of the set form a family of bands.
* `Skein.SkeinModule.mk_union_diamondLoop_opens`: in an open subset of `ℝ³`, a framed link `L`
  which misses the image of the open unit cube under an oriented coordinate ball, together with
  the image of the rounded square, has the class `-(A² + A⁻²) [L]`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **Removing an open and closed part of a family of bands.**  If the closed set `C` is the
part in the open set `W` of the set swept out by the family of bands `b`, then every band lies
in `C` or misses it, and the bands which miss `C`, listed by an injective map `σ`, form a family
of bands which sweeps out the rest. -/
theorem IsBandFamily.exists_diff_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {W C : Set M} (hW : IsOpen W) (hC : IsClosed C)
    (hWC : bandSet b ∩ W = C) :
    ∃ (m : ℕ) (σ : Fin m → Fin n), Function.Injective σ ∧ IsBandFamily I (fun k => b (σ k)) ∧
      bandSet (fun k => b (σ k)) = bandSet b \ C ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ C → ∃ k, σ k = i := by
  classical
  -- every band lies in `C` or misses it
  have hconn : ∀ j, IsPreconnected (band b j) := fun j =>
    (isPreconnected_univ.prod isPreconnected_Icc).image _ (hb.1 j).continuous.continuousOn
  have hsub : ∀ j, band b j ⊆ bandSet b := fun j => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion (band b) j
  have hdich : ∀ j, band b j ⊆ C ∨ band b j ⊆ Cᶜ := by
    intro j
    have h := isPreconnected_iff_subset_of_disjoint.1 (hconn j) W Cᶜ hW hC.isOpen_compl
      (fun x hx => by
        by_cases hxW : x ∈ W
        · exact Or.inl hxW
        · exact Or.inr fun hxC => hxW (hWC ▸ hxC : x ∈ bandSet b ∩ W).2)
      (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hxW, hxC⟩
        exact hxC (hWC ▸ (⟨hsub j hx, hxW⟩ : x ∈ bandSet b ∩ W)))
    rcases h with h | h
    · exact Or.inl fun x hx => hWC ▸ (⟨hsub j hx, h hx⟩ : x ∈ bandSet b ∩ W)
    · exact Or.inr h
  let e := Fintype.equivFin {j : Fin n // band b j ⊆ Cᶜ}
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ band b i := fun i s t ht =>
    ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
  refine ⟨Fintype.card {j : Fin n // band b j ⊆ Cᶜ}, fun k => (e.symm k).1,
    Subtype.val_injective.comp e.symm.injective,
    hb.reindex (σ := fun k => (e.symm k).1) (Subtype.val_injective.comp e.symm.injective), ?_,
    fun i s t ht hx => ?_⟩
  · ext x
    simp only [bandSet, mem_ofPred_eq, mem_sdiff]
    constructor
    · rintro ⟨k, s, t, ht, rfl⟩
      exact ⟨⟨_, s, t, ht, rfl⟩, (e.symm k).2 (hmem _ s t ht)⟩
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hxC⟩
      rcases hdich i with h | h
      · exact absurd (h (hmem i s t ht)) hxC
      · refine ⟨e ⟨i, h⟩, s, t, ht, ?_⟩
        show b (e.symm (e ⟨i, h⟩)).1 (s, t) = b i (s, t)
        rw [Equiv.symm_apply_apply]
  · rcases hdich i with h | h
    · exact absurd (h (hmem i s t ht)) hx
    · exact ⟨e ⟨i, h⟩, by
        show (e.symm (e ⟨i, h⟩)).1 = i
        rw [Equiv.symm_apply_apply]⟩

/-- An open and closed part of a framed link can be removed: if the closed set `C` is the part
of the framed link `L'` in the open set `W`, then the rest of `L'` is a framed link. -/
theorem FramedLink.exists_diff_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (L' : FramedLink I M)
    {W C : Set M}
    (hW : IsOpen W)
    (hC : IsClosed C) (hWC : (L' : Set M) ∩ W = C) :
    ∃ L : FramedLink I M, (L : Set M) = (L' : Set M) \ C := by
  obtain ⟨n, b, hb, hL⟩ := L'.exists_bands
  have hL' : (L' : Set M) = bandSet b := hL
  obtain ⟨m, σ, -, hbσ, hset, -⟩ := hb.exists_diff_of_isOpen hW hC (hL' ▸ hWC)
  exact ⟨⟨bandSet fun k => b (σ k), m, fun k => b (σ k), hbσ, rfl⟩, hset.trans (by rw [hL'])⟩

/-! ### The rounded square with its corners on the axes -/

/-- The rounded square band of scale `1/8` in the coordinates in which its four corners lie on
the axes: the points of the plane `z = 0` with `|corner (p 0) + corner (p 1) - 1| ≤ 1/16`. -/
def diamondLoop : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |corner (1 / 8) (p 0) + corner (1 / 8) (p 1) - 1| ≤ 1 / 16}

/-- The linear map `(x, y, z) ↦ (x - y, x + y, z)` of `ℝ³`: a quarter of a turn about the third
axis followed by the homothety of ratio `√2` in the horizontal planes. -/
def diamondTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 !![1, -1, 0; 1, 1, 0; 0, 0, (1 : ℝ)])

/-- The coordinates of the image of a point under `diamondTurn`. -/
theorem diamondTurn_apply (p : EuclideanSpace ℝ (Fin 3)) :
    diamondTurn p = !₂[p 0 - p 1, p 0 + p 1, p 2] := by
  ext k
  fin_cases k <;>
    simp [diamondTurn, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- The map `diamondTurn` is injective. -/
theorem injective_diamondTurn : Function.Injective diamondTurn := by
  intro p q h
  rw [diamondTurn_apply, diamondTurn_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  ext k
  fin_cases k
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
  · exact h2

/-- The map `diamondTurn` is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_diamondTurn :
    IsOrientedBall (Manifold.Orientation.euclidean 3) diamondTurn := by
  refine ⟨diamondTurn.contDiff.contMDiff, fun x => ?_, injective_diamondTurn.injOn⟩
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) ?_
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.det]
  have h : ((diamondTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 !![1, -1, 0; 1, 1, 0; 0, 0, (1 : ℝ)] := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  simp

/-- The map `p ↦ diamondTurn (p / 7)` sends the standard ball into the cube of half-side
`6/7`. -/
theorem abs_diamondTurn_smul_le {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (k : Fin 3) :
    |diamondTurn (0 + (1 / 7 : ℝ) • p) k| ≤ 6 / 7 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  rw [diamondTurn_apply, abs_le]
  fin_cases k <;> simp <;> constructor <;> linarith

/-- The rounded square with its corners on the axes is the image under `diamondTurn` of the
rounded square band of scale `1/8` about the origin. -/
theorem image_diamondTurn_loopBand : diamondTurn '' loopBand (1 / 8) 0 = diamondLoop := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp2, hp⟩, rfl⟩
    rw [diamondTurn_apply]
    refine ⟨by simpa using hp2, ?_⟩
    have hp' : |corner (1 / 8) (p 0 - p 1) + corner (1 / 8) (p 0 + p 1) - 1| ≤ 1 / 16 := by
      have h := hp
      simp only [PiLp.zero_apply, sub_zero] at h
      linarith
    simpa using hp'
  · rintro ⟨hq2, hq⟩
    refine ⟨!₂[(q 0 + q 1) / 2, (q 1 - q 0) / 2, q 2], ⟨by simpa using hq2, ?_⟩, ?_⟩
    · have e0 : (q 0 + q 1) / 2 - (q 1 - q 0) / 2 = q 0 := by ring
      have e1 : (q 0 + q 1) / 2 + (q 1 - q 0) / 2 = q 1 := by ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, sub_zero, e0, e1]
      linarith
    · rw [diamondTurn_apply]
      ext k
      fin_cases k
      · simp
        ring
      · simp
        ring
      · simp

/-- The bands from the rounded square band to the round band are bands of `ℝ³`. -/
theorem isBandFamily_loopBandParam {l κ u : ℝ} (hl : 0 < l) (hl' : l < 1 / 6) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 3) (hu : u ∈ Icc (0 : ℝ) 1) (c : EuclideanSpace ℝ (Fin 3)) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => loopBandParam l κ u c := by
  refine ⟨fun _ => (Curl.contDiff_loopBandParam_apply l κ u c).contMDiff,
    fun _ s t => Curl.loopBandParam_add_one l κ u c s t, fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h =>
      ⟨Subsingleton.elim i j, Curl.loopBandParam_eq_imp hl hl' hκ hκ' hu c ht ht' h⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  rw [mfderiv_eq_fderiv]
  exact Curl.injective_fderiv_loopBandParam hl hl' hκ hκ' hu c s ht

/-- The bands from the rounded square band to the round band, seen with their corners on the
axes, stay in the open unit cube. -/
theorem abs_diamondTurn_loopBandParam_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) (k : Fin 3) :
    |diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 (s, t)) k| < 1 := by
  obtain ⟨h1, h2⟩ := Curl.loopBandParam_mem_diamond (l := 1 / 8) (κ := 1 / 7) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hu 0 s ht
  simp only [PiLp.zero_apply, sub_zero] at h1 h2
  rw [diamondTurn_apply]
  fin_cases k
  · show |loopBandParam (1 / 8) (1 / 7) u 0 (s, t) 0 -
      loopBandParam (1 / 8) (1 / 7) u 0 (s, t) 1| < 1
    exact lt_of_le_of_lt (abs_sub _ _) h1
  · show |loopBandParam (1 / 8) (1 / 7) u 0 (s, t) 0 +
      loopBandParam (1 / 8) (1 / 7) u 0 (s, t) 1| < 1
    exact lt_of_le_of_lt (abs_add_le _ _) h1
  · show |loopBandParam (1 / 8) (1 / 7) u 0 (s, t) 2| < 1
    rw [h2, abs_zero]
    exact one_pos

/-- The rounded square with its corners on the axes is swept out by a band of `ℝ³`. -/
theorem diamondLoop_eq_bandSet :
    diamondLoop = bandSet fun _ : Fin 1 => fun p =>
      diamondTurn (loopBandParam (1 / 8) (1 / 7) 0 0 p) := by
  have e : (fun _ : Fin 1 => loopBandParam (1 / 8) (1 / 7) 0 0) =
      ![loopBandParam (1 / 8) (1 / 7) 0 0] := by
    funext i
    fin_cases i
    rfl
  rw [bandSet_comp (fun q => diamondTurn q) fun _ : Fin 1 => loopBandParam (1 / 8) (1 / 7) 0 0,
    e, bandSet_loopBandParam_zero (by norm_num) (by norm_num), image_diamondTurn_loopBand]

/-- The rounded square with its corners on the axes lies in the open unit cube. -/
theorem diamondLoop_subset_cube : diamondLoop ⊆ {p | ∀ k, |p k| < 1} := by
  rw [diamondLoop_eq_bandSet]
  rintro _ ⟨-, s, t, ht, rfl⟩ k
  exact abs_diamondTurn_loopBandParam_lt ⟨le_rfl, zero_le_one⟩ s ht k

/-- The rounded square with its corners on the axes is compact. -/
theorem isCompact_diamondLoop : IsCompact diamondLoop := by
  have h1 : IsBandFamily (𝓡 3) fun _ : Fin 1 => fun p =>
      diamondTurn (loopBandParam (1 / 8) (1 / 7) 0 0 p) :=
    (isBandFamily_loopBandParam (l := 1 / 8) (κ := 1 / 7) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ 0).comp_of_injOn
      diamondTurn.contDiff.contMDiff injective_diamondTurn.injOn
      (fun x _ => by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        exact injective_diamondTurn)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  rw [diamondLoop_eq_bandSet, bandSet_eq_iUnion]
  exact isCompact_iUnion fun i => h1.isCompact_band i

/-- **Removing a rounded square loop from a family of bands.**  Let `φ` be an oriented
coordinate ball of an open subset of `ℝ³`.  If the family of bands `b` sweeps out a set `S`
which misses the image of the open unit cube, together with the image of the rounded square
with its corners on the axes, then the bands lying in `S`, listed by a map `σ`, form a family of
bands which sweeps out `S`. -/
theorem IsBandFamily.exists_diff_diamondLoop
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {b : Fin n → ℝ × ℝ → U}
    (hb : IsBandFamily (𝓡 3) b) {φ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ) {S : Set U}
    (hset : bandSet b = S ∪ φ '' diamondLoop)
    (hdisj : Disjoint S (φ '' {p | ∀ k, |p k| < 1})) :
    ∃ (m : ℕ) (σ : Fin m → Fin n), IsBandFamily (𝓡 3) (fun k => b (σ k)) ∧
      bandSet (fun k => b (σ k)) = S ∧ ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ S → ∃ k, σ k = i := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ φ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hφ.1 y)
      ⟨injective_mfderiv_of_preservesAt (hφ.2.1 x), surjective_mfderiv_of_preservesAt (hφ.2.1 x)⟩
  have hcube : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
        continuous_const
  have hW : IsOpen (φ '' {p | ∀ k, |p k| < 1}) := hloc.isOpenMap _ hcube
  have hC : IsClosed (φ '' diamondLoop) :=
    (isCompact_diamondLoop.image hφ.1.continuous).isClosed
  have hCW : φ '' diamondLoop ⊆ φ '' {p | ∀ k, |p k| < 1} := image_mono diamondLoop_subset_cube
  have hSC : ∀ x ∈ S, x ∉ φ '' diamondLoop := fun x hx hxC =>
    disjoint_left.1 hdisj hx (hCW hxC)
  have hWC : bandSet b ∩ φ '' {p | ∀ k, |p k| < 1} = φ '' diamondLoop := by
    rw [hset]
    ext x
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · exact absurd hxW (disjoint_left.1 hdisj hx)
      · exact hx
    · exact fun hx => ⟨Or.inr hx, hCW hx⟩
  obtain ⟨m, σ, -, hbσ, hσ, hmem⟩ := hb.exists_diff_of_isOpen hW hC hWC
  refine ⟨m, σ, hbσ, ?_, fun i s t ht hx => hmem i s t ht (hSC _ hx)⟩
  rw [hσ, hset]
  ext x
  constructor
  · rintro ⟨hx | hx, hxC⟩
    · exact hx
    · exact absurd hx hxC
  · exact fun hx => ⟨Or.inl hx, hSC x hx⟩

/-- **Removing a rounded square loop.**  Let `φ` be an oriented coordinate ball of an open
subset of `ℝ³`.  If the framed link `L'` is the framed link `L` together with the image of the
rounded square with its corners on the axes, and `L` misses the image of the open unit cube,
then `[L'] = -(A² + A⁻²) [L]` in the skein module. -/
theorem SkeinModule.mk_union_diamondLoop_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*)
    [CommRing R] (A : Rˣ) {L L' : FramedLink (𝓡 3) U} {φ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hL' : (L' : Set U) = (L : Set U) ∪ φ '' diamondLoop)
    (hdisj : Disjoint (L : Set U) (φ '' {p | ∀ k, |p k| < 1})) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L) := by
  have hl : (0 : ℝ) < 1 / 8 := by norm_num
  have hl' : (1 / 8 : ℝ) < 1 / 6 := by norm_num
  have hκ : (0 : ℝ) < 1 / 7 := by norm_num
  have hκ' : (1 / 7 : ℝ) ≤ 1 / 3 := by norm_num
  -- the loops in the coordinates of the ball stay in the open unit cube
  have hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → ∀ k,
      |diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 (s, t)) k| < 1 :=
    fun u hu s t ht k => abs_diamondTurn_loopBandParam_lt hu s ht k
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x => by
    obtain ⟨B, hB, -⟩ := hφ.2.1 x
    have : ⇑(mfderiv (𝓡 3) (𝓡 3) φ x) = ⇑B := funext fun v => (hB v).symm
    rw [this]
    exact B.bijective
  -- the loops are bands of the open subset
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (𝓡 3) fun _ : Fin 1 => fun p =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 p)) := by
    intro u hu
    have h1 : IsBandFamily (𝓡 3) fun _ : Fin 1 => fun p =>
        diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 p) :=
      (isBandFamily_loopBandParam hl hl' hκ hκ' hu 0).comp_of_injOn
        diamondTurn.contDiff.contMDiff injective_diamondTurn.injOn
        (fun x _ => by
          rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
          exact injective_diamondTurn)
        fun _ _ => BoundarylessManifold.isInteriorPoint
    have hsub : bandSet (fun _ : Fin 1 => fun p =>
        diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 p)) ⊆ standardBall := by
      rintro x ⟨-, s, t, ht, rfl⟩ k
      exact ((hcube u hu s t ht k).trans (by norm_num)).le
    exact h1.comp_of_injOn hφ.1 (hφ.2.2.mono hsub) (fun x _ => (hbij x).1) fun x _ =>
      (hφ.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x).2
        BoundarylessManifold.isInteriorPoint
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℝ =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) q.1 0 q.2)) :=
    hφ.1.comp (diamondTurn.contDiff.comp (contDiff_loopBandParam (1 / 8) (1 / 7) 0)).contMDiff
  have hloop : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (fun _ : Fin 1 => fun p =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 p))) ⊆ φ '' {p | ∀ k, |p k| < 1} := by
    rintro u hu x ⟨-, s, t, ht, rfl⟩
    exact ⟨_, hcube u hu s t ht, rfl⟩
  -- the deformation of `L` with the loop
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set U) = bandSet b := hLb
  have hG : IsBandDeformation (𝓡 3) fun u => Fin.append b fun _ : Fin 1 => fun p =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) u 0 p)) :=
    IsBandDeformation.append (G := fun _ => b)
      ⟨fun i => contMDiff_const_family (hb.1 i), fun _ _ => hb⟩ ⟨fun _ => hsmooth, hband⟩
      fun u hu => (hLb' ▸ hdisj).mono_right (hloop u hu)
  -- the two ends of the deformation
  have h0 : (L' : Set U) = bandSet (Fin.append b fun _ : Fin 1 => fun p =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) 0 0 p))) := by
    have e : (fun _ : Fin 1 => loopBandParam (1 / 8) (1 / 7) 0 0) =
        ![loopBandParam (1 / 8) (1 / 7) 0 0] := by
      funext i
      fin_cases i
      rfl
    rw [bandSet_append, ← hLb', hL',
      bandSet_comp (fun q => φ (diamondTurn q)) fun _ : Fin 1 => loopBandParam (1 / 8) (1 / 7) 0 0,
      e, bandSet_loopBandParam_zero hl hl', ← image_diamondTurn_loopBand, image_image]
  have hχ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U)
      fun p => φ (diamondTurn (0 + (1 / 7 : ℝ) • p)) := by
    refine hφ.comp_euclidean
      (isOrientedBall_diamondTurn.comp_affine_of_injective injective_diamondTurn 0 hκ) ?_
    rintro _ ⟨p, hp, rfl⟩ k
    exact (abs_diamondTurn_smul_le hp k).trans (by norm_num)
  let L'' : FramedLink (𝓡 3) U :=
    ⟨_, n + 1, _, hG.2 1 ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h1 : (L'' : Set U) = (L : Set U) ∪
      (fun p => φ (diamondTurn (0 + (1 / 7 : ℝ) • p))) '' standardAnnulus := by
    show bandSet (Fin.append b fun _ : Fin 1 => fun p =>
      φ (diamondTurn (loopBandParam (1 / 8) (1 / 7) 1 0 p))) = _
    rw [bandSet_append, ← hLb', ← bandSet_tiltedBand_zero,
      ← bandSet_comp (fun p => φ (diamondTurn (0 + (1 / 7 : ℝ) • p)))
        fun _ : Fin 1 => tiltedBand 0]
    simp only [loopBandParam_one]
  have htriv : IsTrivialUnion ((Manifold.Orientation.euclidean 3).restrictOpens U) L L'' := by
    refine ⟨_, hχ, ?_, h1⟩
    refine (hdisj.mono_right ?_).symm
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, fun k => lt_of_le_of_lt (abs_diamondTurn_smul_le hp k) (by norm_num), rfl⟩
  rw [SkeinModule.mk_eq_of_isotopic _ R A (hG.bandIsotopic (K₁ := L'') h0 rfl).isotopic]
  exact SkeinModule.mk_trivialUnion _ R A htriv

end Skein
