/-
Making a band straight in a chart along a window of its core.
-/
import Canon.Lemmas.Skein.StripTurn
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.FlatChart

/-!
# Straight windows of bands

A band of a framed link whose core runs through a chart of a 3-manifold, transversally to the
planes of constant first coordinate, can be made straight there: the framed link is isotopic to
one with the same cores whose band is, along a window of the core, swept out by the segments
`(Y τ, P τ + s • (w, 0))`, `|s| ≤ 1`, of the planes of first coordinate `Y τ`, in the parameter
`τ` of the band.  The width `w` can be taken as small as wanted, the far parts of the new bands
lie in a prescribed neighbourhood of the far parts of the cores, and the tube of squares of half
side `12 w` about a piece of the core lies in a prescribed neighbourhood of that piece.  This is
the shape of band asked by the local relations in a chart (`Skein.IsCrossStrip`,
`Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn`).

## Main statements

* `Skein.exists_pos_forall_far_mem`: thin bands about far parts of cores stay in an open set
  containing these parts.
* `Skein.exists_pos_forall_tube_mem`: thin tubes about a piece of a curve in a chart stay in an
  open set containing the piece.
* `Skein.StripTurn.exists_injective_tube`: the tube about a strip as an injective
  orientation-preserving map of `ℝ³`.
* `Skein.exists_straight_window`: the straightening.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The compression of `ℝ³` into a cube is injective. -/
theorem ballCompress_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (ballCompress ε) := by
  have hmono : StrictMono (compressLine ε) :=
    strictMono_of_deriv_pos fun t => deriv_compressLine_pos hε t
  intro x y hxy
  ext k
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hxy
  simp only [ballCompress_apply] at h
  exact hmono.injective h

/-- **Thin bands about far parts of the cores.**  Let `h i` be continuous maps of the plane, of
period `1` in the first variable, and `O` an open set containing the points `h i (τ, 0)` for the
indices `i ≠ i₀` and, for `i = i₀`, for the parameters `τ` outside the interval `(α, β)` modulo
the period.  Then `O` contains the points `h i (τ, y)` at these parameters for all small `y`. -/
theorem exists_pos_forall_far_mem {n : ℕ} {h : Fin n → ℝ × ℝ → M} (hcont : ∀ i, Continuous (h i))
    (hper : ∀ i s t, h i (s + 1, t) = h i (s, t)) (i₀ : Fin n) (α β : ℝ) {O : Set M}
    (hO : IsOpen O)
    (hcore : ∀ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β) →
      h i (τ, 0) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin n) (τ y : ℝ), |y| ≤ δ →
      (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β) → h i (τ, y) ∈ O := by
  set P : Fin n → Set ℝ := fun i =>
    {τ | τ ∈ Icc (0 : ℝ) 1 ∧ (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo α β)} with hP
  have hPc : ∀ i, IsCompact (P i) := by
    intro i
    refine isCompact_Icc.of_isClosed_subset ?_ (fun τ hτ => hτ.1)
    by_cases hi : i = i₀
    · have e : P i = Icc (0 : ℝ) 1 ∩ ⋂ k : ℤ, (fun τ : ℝ => τ + (k : ℝ)) ⁻¹' (Ioo α β)ᶜ := by
        ext τ
        simp only [hP, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
        exact and_congr_right fun _ => ⟨fun h => h.resolve_left (not_not.2 hi), Or.inr⟩
      rw [e]
      exact isClosed_Icc.inter (isClosed_iInter fun k =>
        isOpen_Ioo.isClosed_compl.preimage (by fun_prop))
    · have e : P i = Icc (0 : ℝ) 1 := by
        ext τ
        simp [hP, hi]
      rw [e]
      exact isClosed_Icc
  have hδ : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ P i, ∀ y, |y| < δ → h i (τ, y) ∈ O := by
    intro i
    have hopen : IsOpen (h i ⁻¹' O) := hO.preimage (hcont i)
    have hsub : P i ×ˢ ({0} : Set ℝ) ⊆ h i ⁻¹' O := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      have hy0 : y = 0 := hy
      subst hy0
      exact hcore i τ hτ.2
    obtain ⟨δ, hδ, hth⟩ :=
      ((hPc i).prod isCompact_singleton).exists_thickening_subset_open hopen hsub
    refine ⟨δ, hδ, fun τ hτ y hy =>
      hth (Metric.mem_thickening_iff.2 ⟨(τ, 0), ⟨hτ, rfl⟩, ?_⟩)⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_lt hδ hy
  choose δ hδ0 hδV using hδ
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min δ
  refine ⟨δ i₁ / 2, half_pos (hδ0 i₁), fun i τ y hy hfar => ?_⟩
  have hτ' : Int.fract τ ∈ P i := by
    refine ⟨⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, hfar.imp id fun hk k => ?_⟩
    have h1 := hk (k - ⌊τ⌋)
    have e : τ + ((k - ⌊τ⌋ : ℤ) : ℝ) = Int.fract τ + k := by
      rw [Int.fract]
      push_cast
      ring
    rwa [e] at h1
  have e : h i (τ, y) = h i (Int.fract τ, y) := by
    have h1 := apply_add_int_of_periodic (hper i) ⌊τ⌋ (Int.fract τ) y
    rwa [Int.fract_add_floor] at h1
  rw [e]
  exact hδV i _ hτ' y (lt_of_le_of_lt hy (by linarith [hi₁ i, hδ0 i₁]))

/-- **Thin tubes about a piece of a curve in a chart.**  Let the curve `τ ↦ (Y τ, P τ)` be
continuous on an open set containing `[ς₁, ς₂]` and lie, for the parameters of `[ς₁, ς₂]`, in the
open set `Z` of `ℝ³`, on which the map `c` is continuous, and let its image under `c` lie in the
open set `O`.  Then for some `δ > 0` the points `(Y τ, P τ + z)` with both coordinates of `z` at
most `δ` in absolute value lie in `Z`, and their images in `O`. -/
theorem exists_pos_forall_tube_mem {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {c : EuclideanSpace ℝ (Fin 3) → M} (hc : ContinuousOn c Z) {J : Set ℝ} (hJ : IsOpen J)
    {ς₁ ς₂ : ℝ} (hJς : Icc ς₁ ς₂ ⊆ J) {Y : ℝ → ℝ} {P : ℝ → ℝ × ℝ} (hY : ContinuousOn Y J)
    (hP : ContinuousOn P J) {O : Set M} (hO : IsOpen O)
    (hZc : ∀ τ ∈ Icc ς₁ ς₂, !₂[Y τ, (P τ).1, (P τ).2] ∈ Z)
    (hOc : ∀ τ ∈ Icc ς₁ ς₂, c !₂[Y τ, (P τ).1, (P τ).2] ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc ς₁ ς₂, ∀ z₁ z₂ : ℝ, |z₁| ≤ δ → |z₂| ≤ δ →
      !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ Z ∧ c !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ O := by
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[Y q.1, (P q.1).1 + q.2.1, (P q.1).2 + q.2.2] with hG
  set D : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ J} with hD
  have hDo : IsOpen D := hJ.preimage continuous_fst
  have hfst : ContinuousOn (fun q : ℝ × ℝ × ℝ => q.1) D := continuous_fst.continuousOn
  have hGc : ContinuousOn G D := by
    have hY1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => Y q.1) D := hY.comp hfst fun q hq => hq
    have hP1 : ContinuousOn (fun q : ℝ × ℝ × ℝ => P q.1) D := hP.comp hfst fun q hq => hq
    have h21 : ContinuousOn (fun q : ℝ × ℝ × ℝ => q.2.1) D :=
      (continuous_fst.comp continuous_snd).continuousOn
    have h22 : ContinuousOn (fun q : ℝ × ℝ × ℝ => q.2.2) D :=
      (continuous_snd.comp continuous_snd).continuousOn
    have hpi : ContinuousOn (fun q : ℝ × ℝ × ℝ => (fun i : Fin 3 =>
        (![Y q.1, (P q.1).1 + q.2.1, (P q.1).2 + q.2.2] : Fin 3 → ℝ) i)) D := by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · simpa using hY1
      · have h := (continuous_fst.comp_continuousOn hP1).add h21
        exact h
      · have h := (continuous_snd.comp_continuousOn hP1).add h22
        exact h
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn hpi
  have hW1 : IsOpen (D ∩ G ⁻¹' Z) := hGc.isOpen_inter_preimage hDo hZ
  have hcG : ContinuousOn (fun q => c (G q)) (D ∩ G ⁻¹' Z) :=
    hc.comp (hGc.mono inter_subset_left) fun q hq => hq.2
  have hW : IsOpen ((D ∩ G ⁻¹' Z) ∩ (fun q => c (G q)) ⁻¹' O) :=
    hcG.isOpen_inter_preimage hW1 hO
  have hK : IsCompact (Icc ς₁ ς₂ ×ˢ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) :=
    isCompact_Icc.prod isCompact_singleton
  have hG0 : ∀ τ, G (τ, 0, 0) = !₂[Y τ, (P τ).1, (P τ).2] := by
    intro τ
    simp [hG]
  have hKW : Icc ς₁ ς₂ ×ˢ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ⊆
      (D ∩ G ⁻¹' Z) ∩ (fun q => c (G q)) ⁻¹' O := by
    rintro ⟨τ, z⟩ ⟨hτ, hz⟩
    have hz0 : z = (0, 0) := hz
    subst hz0
    refine ⟨⟨hJς hτ, ?_⟩, ?_⟩
    · show G (τ, 0, 0) ∈ Z
      rw [hG0]
      exact hZc τ hτ
    · show c (G (τ, 0, 0)) ∈ O
      rw [hG0]
      exact hOc τ hτ
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨δ / 2, half_pos hδ, fun τ hτ z₁ z₂ hz₁ hz₂ => ?_⟩
  have hmem : ((τ, z₁, z₂) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ
      (Icc ς₁ ς₂ ×ˢ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(τ, 0, 0), ⟨hτ, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt hδ (max_lt (by linarith) (by linarith))
  have h := hth hmem
  exact ⟨h.1.2, h.2⟩

variable [IsManifold I ∞ M]

namespace StripTurn

variable {Y : ℝ → ℝ} {P n : ℝ → ℝ × ℝ} {o : Manifold.Orientation I M}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3) → M} {J : Set ℝ}

/-- **The tube about a strip as an injective map.**  Let `c` be a chart of the oriented manifold
`M` on the open set `Z` of `ℝ³`, and let the tube about the strip `graphStrip Y P n`, the image of
the standard ball under the tube chart, lie in `Z`; `Y` increases and the half-width vectors do
not vanish.  Then the tube chart followed by `c` agrees on the standard ball with a smooth,
injective, orientation-preserving map of `ℝ³` into `M`. -/
theorem exists_injective_tube (o : Manifold.Orientation I M) (hZ : IsOpen Z)
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ c Z)
    (hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt o c p) (hci : InjOn c Z)
    (hJ : IsOpen J) (hJ3 : Icc (-3 : ℝ) 3 ⊆ J) (hY : ContDiffOn ℝ ∞ Y J)
    (hP : ContDiffOn ℝ ∞ P J) (hn : ContDiffOn ℝ ∞ n J) (hY' : ∀ t ∈ J, 0 < deriv Y t)
    (hn0 : ∀ t ∈ J, n t ≠ 0) (htube : tubeChart Y P n '' standardBall ⊆ Z) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ Function.Injective ψ ∧
      ∀ x ∈ standardBall, ψ x = c (tubeChart Y P n x) := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ J} :=
    hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hT := contDiffOn_tubeChart hY hP hn
  have hB0 : ∀ x ∈ standardBall, x 0 ∈ Icc (-3 : ℝ) 3 := fun x hx => abs_le.1 (hx 0)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 ∈ J} ∩ tubeChart Y P n ⁻¹' Z with hW
  have hWo : IsOpen W := hT.continuousOn.isOpen_inter_preimage hopen hZ
  have hBW : standardBall ⊆ W := fun x hx => ⟨hJ3 (hB0 x hx), htube ⟨x, hx, rfl⟩⟩
  obtain ⟨δ, hδ, hδW⟩ := exists_centredCube_subset hWo hBW
  have hmem : ∀ x, ballCompress δ x ∈ W := fun x =>
    hδW fun k => (abs_ballCompress_lt hδ x k).le
  have hcs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (ballCompress δ) := (contDiff_ballCompress δ).contMDiff
  have hψW : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (fun p => c (tubeChart Y P n p)) W :=
    hc.comp (hT.contMDiffOn.mono inter_subset_left) fun p hp => hp.2
  have hIcc : Icc (-(3 + δ)) (3 + δ) ⊆ J := by
    intro t ht
    have h1 : (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ W := by
      refine hδW fun k => ?_
      fin_cases k
      · simpa using abs_le.2 ht
      · simpa using (by linarith : (0 : ℝ) ≤ 3 + δ)
      · simpa using (by linarith : (0 : ℝ) ≤ 3 + δ)
    simpa using h1.1
  have hmono : StrictMonoOn Y (Icc (-(3 + δ)) (3 + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hY.continuousOn.mono hIcc)
      fun t ht => hY' t (hIcc (interior_subset ht))
  have hTi : InjOn (tubeChart Y P n) {p | p 0 ∈ Icc (-(3 + δ)) (3 + δ)} :=
    injOn_tubeChart hmono.injOn fun t ht => hn0 t (hIcc ht)
  have hbc0 : ∀ x, ballCompress δ x 0 ∈ Icc (-(3 + δ)) (3 + δ) := fun x =>
    abs_le.1 (abs_ballCompress_lt hδ x 0).le
  refine ⟨fun x => c (tubeChart Y P n (ballCompress δ x)), hψW.comp_contMDiff hcs hmem,
    fun x => ?_, fun x y hxy => ?_, fun x hx => ?_⟩
  · have hp := hmem x
    have hTd : DifferentiableAt ℝ (tubeChart Y P n) (ballCompress δ x) :=
      (hT.contDiffAt (hopen.mem_nhds hp.1)).differentiableAt (by simp)
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o
        (fun p => c (tubeChart Y P n p)) (ballCompress δ x) := by
      refine (hco _ hp.2).comp ?_
        ((hc.contMDiffAt (hZ.mem_nhds hp.2)).mdifferentiableAt (by simp)) hTd.mdifferentiableAt
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
        det_fderiv_tubeChart hJ hY hP hn hp.1]
      have h1 := hY' _ hp.1
      have h2 : 0 < (n (ballCompress δ x 0)).1 ^ 2 + (n (ballCompress δ x 0)).2 ^ 2 := by
        have h3 := hn0 _ hp.1
        rcases eq_or_ne (n (ballCompress δ x 0)).1 0 with h4 | h4
        · have h5 : (n (ballCompress δ x 0)).2 ≠ 0 := fun h5 => h3 (Prod.ext h4 h5)
          positivity
        · positivity
      positivity
    exact h1.comp (preserves_ballCompress hδ x)
      ((hψW.contMDiffAt (hWo.mem_nhds hp)).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))
  · have h1 : tubeChart Y P n (ballCompress δ x) = tubeChart Y P n (ballCompress δ y) :=
      hci (hmem x).2 (hmem y).2 hxy
    exact ballCompress_injective hδ (hTi (hbc0 x) (hbc0 y) h1)
  · simp only [ballCompress_of_mem_standardBall hδ hx]

end StripTurn

open StripTurn in
/-- **Straightening a band in a chart along a window of its core.**  Let `b` be a family of bands
sweeping out the framed link `L` of the oriented 3-manifold `M`, and `c` a chart of `M` on the
open set `Z` of `ℝ³`: smooth, injective, orientation-preserving.  Let the core of the band `b i₀`
run through the chart along the window `τ₁ ≤ τ ≤ τ₂`, shorter than a period, as the curve
`(Y τ, P τ)` whose first coordinate has derivative of constant sign `e`.  Then `L` is isotopic to
a framed link `L'` swept out by bands `b'` with the same cores such that, for some width
`0 < w ≤ ν`:

* along the inner window `σ₁ ≤ τ ≤ σ₂` the band `b' i₀` is straight in the chart: its
  cross-section at `τ` is the segment `(Y τ, P τ + s • (w, 0))`, `|s| ≤ 1`;
* the other parts of the bands `b'` lie in the open set `O₂`, given any `O₂` containing the cores
  of the other bands and the core of `b i₀` outside the inner window;
* the squares `(Y τ, P τ + z)`, with the coordinates of `z` at most `12 w` in absolute value, lie
  in `Z` along the window, and their images lie in the open set `O₁` along the piece
  `ς₁ ≤ τ ≤ ς₂` of the inner window, given any `O₁` containing the core of `b i₀` along this
  piece. -/
theorem exists_straight_window [T2Space M] (o : Manifold.Orientation I M) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (i₀ : Fin n) {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hZ : IsOpen Z) {c : EuclideanSpace ℝ (Fin 3) → M}
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ c Z)
    (hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt o c p) (hci : InjOn c Z)
    {J : Set ℝ} (hJ : IsOpen J) {τ₁ σ₁ σ₂ τ₂ : ℝ} (h1 : τ₁ < σ₁) (h2 : σ₁ ≤ σ₂) (h3 : σ₂ < τ₂)
    (hlt : τ₂ - τ₁ < 1) (hJτ : Icc τ₁ τ₂ ⊆ J) {Y : ℝ → ℝ} {P : ℝ → ℝ × ℝ}
    (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J) {e : ℝ} (he : |e| = 1)
    (hY' : ∀ τ ∈ Icc τ₁ τ₂, 0 < e * deriv Y τ)
    (hγ : ∀ τ ∈ Icc τ₁ τ₂, !₂[Y τ, (P τ).1, (P τ).2] ∈ Z)
    (hcore : ∀ τ ∈ Icc τ₁ τ₂, b i₀ (τ, 0) = c !₂[Y τ, (P τ).1, (P τ).2])
    {O₁ O₂ : Set M} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) {ς₁ ς₂ : ℝ}
    (hς : Icc ς₁ ς₂ ⊆ Icc σ₁ σ₂) (hcore₁ : ∀ τ ∈ Icc ς₁ ς₂, b i₀ (τ, 0) ∈ O₁)
    (hcore₂ : ∀ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo σ₁ σ₂) →
      b i (τ, 0) ∈ O₂)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ (L' : FramedLink I M) (b' : Fin n → ℝ × ℝ → M) (w : ℝ), 0 < w ∧ w ≤ ν ∧
      IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc σ₁ σ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₀ (τ, s) = c !₂[Y τ, (P τ).1 + s * w, (P τ).2]) ∧
      (∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 → (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo σ₁ σ₂) →
        b' i (τ, s) ∈ O₂) ∧
      (∀ τ ∈ Icc τ₁ τ₂, ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
        !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ Z) ∧
      ∀ τ ∈ Icc ς₁ ς₂, ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
        c !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ O₁ := by
  classical
  have hσ : Icc σ₁ σ₂ ⊆ Icc τ₁ τ₂ := Icc_subset_Icc h1.le h3.le
  -- the open set of parameters at which the curve is transverse and lies in the chart
  have hdc : ContinuousOn (fun τ => e * deriv Y τ) J :=
    continuousOn_const.mul (hY.continuousOn_deriv_of_isOpen hJ (by simp))
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => !₂[Y τ, (P τ).1, (P τ).2] with hγdef
  have hγc : ContinuousOn γ J := by
    have hpi : ContinuousOn (fun τ : ℝ => (fun i : Fin 3 =>
        (![Y τ, (P τ).1, (P τ).2] : Fin 3 → ℝ) i)) J := by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · simpa using hY.continuousOn
      · have h := continuous_fst.comp_continuousOn hP.continuousOn
        exact h
      · have h := continuous_snd.comp_continuousOn hP.continuousOn
        exact h
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn hpi
  set J' : Set ℝ := (J ∩ (fun τ => e * deriv Y τ) ⁻¹' Ioi 0) ∩ (J ∩ γ ⁻¹' Z) with hJ'
  have hJ'o : IsOpen J' :=
    (hdc.isOpen_inter_preimage hJ isOpen_Ioi).inter (hγc.isOpen_inter_preimage hJ hZ)
  have hJ'τ : Icc τ₁ τ₂ ⊆ J' := fun τ hτ => ⟨⟨hJτ hτ, hY' τ hτ⟩, ⟨hJτ hτ, hγ τ hτ⟩⟩
  have hJ'J : J' ⊆ J := fun τ hτ => hτ.1.1
  -- the widths
  obtain ⟨δZ, hδZ, hZ'⟩ := exists_pos_forall_tube_mem hZ hc.continuousOn hJ hJτ hY.continuousOn
    hP.continuousOn isOpen_univ hγ (fun _ _ => mem_univ _)
  obtain ⟨δ₁, hδ₁, hO₁'⟩ := exists_pos_forall_tube_mem hZ hc.continuousOn hJ
    ((hς.trans hσ).trans hJτ) hY.continuousOn hP.continuousOn hO₁
    (fun τ hτ => hγ τ (hσ (hς hτ)))
    (fun τ hτ => by rw [← hcore τ (hσ (hς hτ))]; exact hcore₁ τ hτ)
  set ν₀ : ℝ := min ν (min δZ δ₁ / 12) with hν₀def
  have hν₀ : 0 < ν₀ := lt_min hν (by positivity)
  have hν₀ν : ν₀ ≤ ν := min_le_left _ _
  have hν₀Z : 12 * ν₀ ≤ δZ := by
    have h := (min_le_right ν (min δZ δ₁ / 12)).trans
      (div_le_div_of_nonneg_right (min_le_left δZ δ₁) (by norm_num))
    linarith
  have hν₀1 : 12 * ν₀ ≤ δ₁ := by
    have h := (min_le_right ν (min δZ δ₁ / 12)).trans
      (div_le_div_of_nonneg_right (min_le_right δZ δ₁) (by norm_num))
    linarith
  -- the time of the tube
  set t₀ : ℝ := (τ₁ + τ₂) / 2 with ht₀
  set l : ℝ := (τ₂ - τ₁) / 6 with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have he0 : e ≠ 0 := by
    intro h
    rw [h, abs_zero] at he
    exact zero_ne_one he
  set c₀ : ℝ := e * l with hc₀def
  have hc₀ : c₀ ≠ 0 := mul_ne_zero he0 hl0.ne'
  have hc₀abs : |c₀| = l := by rw [hc₀def, abs_mul, he, one_mul, abs_of_pos hl0]
  set aff : ℝ → ℝ := fun t => t₀ + c₀ * t with haff
  have haffc : ContDiff ℝ ∞ aff := by fun_prop
  have haffIcc : ∀ t ∈ Icc (-3 : ℝ) 3, aff t ∈ Icc τ₁ τ₂ := by
    intro t ht
    have h : |c₀ * t| ≤ 3 * l := by
      rw [abs_mul, hc₀abs]
      have := abs_le.2 ht
      nlinarith
    obtain ⟨h4, h5⟩ := abs_le.1 h
    constructor
    · show τ₁ ≤ t₀ + c₀ * t
      rw [ht₀]
      rw [hl] at h4
      linarith
    · show t₀ + c₀ * t ≤ τ₂
      rw [ht₀]
      rw [hl] at h5
      linarith
  have hinv : ∀ τ : ℝ, aff ((τ - t₀) / c₀) = τ := by
    intro τ
    show t₀ + c₀ * ((τ - t₀) / c₀) = τ
    field_simp
    ring
  have hinvIcc : ∀ τ ∈ Icc τ₁ τ₂, (τ - t₀) / c₀ ∈ Icc (-3 : ℝ) 3 := by
    intro τ hτ
    refine abs_le.1 ?_
    rw [abs_div, hc₀abs, div_le_iff₀ hl0, abs_le]
    rw [ht₀, hl]
    constructor <;> linarith [hτ.1, hτ.2]
  set JJ : Set ℝ := aff ⁻¹' J' with hJJ
  have hJJo : IsOpen JJ := hJ'o.preimage haffc.continuous
  have hJJ3 : Icc (-3 : ℝ) 3 ⊆ JJ := fun t ht => hJ'τ (haffIcc t ht)
  have hYt : ContDiffOn ℝ ∞ (fun t => Y (aff t)) JJ :=
    hY.comp haffc.contDiffOn fun t ht => hJ'J ht
  have hPt : ContDiffOn ℝ ∞ (fun t => P (aff t)) JJ :=
    hP.comp haffc.contDiffOn fun t ht => hJ'J ht
  have hYt' : ∀ t ∈ JJ, 0 < deriv (fun t => Y (aff t)) t := by
    intro t ht
    have hYd : HasDerivAt Y (deriv Y (aff t)) (aff t) :=
      ((hY.contDiffAt (hJ.mem_nhds (hJ'J ht))).differentiableAt (by simp)).hasDerivAt
    have had : HasDerivAt aff (c₀ * 1) t := ((hasDerivAt_id t).const_mul c₀).const_add t₀
    have hcomp : HasDerivAt (fun t => Y (aff t)) (deriv Y (aff t) * (c₀ * 1)) t :=
      hYd.comp t had
    rw [hcomp.deriv]
    have hpos : 0 < e * deriv Y (aff t) := ht.1.2
    have e1 : deriv Y (aff t) * (c₀ * 1) = e * deriv Y (aff t) * l := by
      rw [hc₀def]
      ring
    rw [e1]
    positivity
  have hn0 : ∀ t ∈ JJ, ((ν₀, 0) : ℝ × ℝ) ≠ 0 := fun _ _ h => hν₀.ne' (congrArg Prod.fst h)
  have htubeEq : ∀ x : EuclideanSpace ℝ (Fin 3),
      StripTurn.tubeChart (fun t => Y (aff t)) (fun t => P (aff t)) (fun _ => ((ν₀, 0) : ℝ × ℝ)) x =
        !₂[Y (aff (x 0)), (P (aff (x 0))).1 + 4 * ν₀ * x 1, (P (aff (x 0))).2 + 4 * ν₀ * x 2] := by
    intro x
    ext i
    fin_cases i <;> simp [StripTurn.tubeChart] <;> ring
  have htube : StripTurn.tubeChart (fun t => Y (aff t)) (fun t => P (aff t))
      (fun _ => ((ν₀, 0) : ℝ × ℝ)) '' standardBall ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [htubeEq]
    have hb4 : ∀ k : Fin 3, |4 * ν₀ * x k| ≤ δZ := by
      intro k
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * ν₀)]
      have := hx k
      nlinarith
    exact (hZ' _ (haffIcc _ (abs_le.1 (hx 0))) _ _ (hb4 1) (hb4 2)).1
  obtain ⟨ψ, hψs, hψo, hψi, hψe⟩ := exists_injective_tube o hZ hc hco hci hJJo hJJ3 hYt hPt
    contDiffOn_const hYt' hn0 htube
  have hψloc := isLocalDiffeomorph_of_preserves hψs hψo
  -- the flat strip in the time of the band
  set F₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1, q.2 / 4, 0] with hF₀def
  have hF₀ : StripSurgery.IsStripOn 1 F₀ (fun j : Fin 0 => j.elim0) :=
    StripSurgery.isStripOn_flat _
  set S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => F₀ ((q.1 - t₀) / c₀, 1 * q.2) with hSdef
  have hS : ContDiff ℝ ∞ S :=
    hF₀.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 - t₀) / c₀, 1 * q.2))
  have hSinj : ∀ τ ∈ Icc τ₁ τ₂, Function.Injective (fderiv ℝ S (τ, 0)) := by
    intro τ hτ
    exact (StripSurgery.injective_fderiv_comp_affine (S := F₀) (a := t₀) (c := c₀) (e := 1)
      hc₀ one_ne_zero (p := (τ, 0)) (hF₀.contDiff.differentiable (by simp) _)
      (hF₀.injective_fderiv _ (hinvIcc τ hτ) _ (by simp))).2
  have hform : ∀ τ ∈ Icc τ₁ τ₂, ∀ x : ℝ, |x| ≤ 1 →
      ψ (S (τ, x)) = c !₂[Y τ, (P τ).1 + x * ν₀, (P τ).2] := by
    intro τ hτ x hx
    have hmem : S (τ, x) ∈ standardBall := by
      show (!₂[(τ - t₀) / c₀, 1 * x / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall
      exact StripSurgery.flat_mem_standardBall (abs_le.2 (hinvIcc τ hτ)) (by simpa using hx)
    rw [hψe _ hmem]
    have e1 : S (τ, x) = flatStrip ((τ - t₀) / c₀, 1 * x) := rfl
    rw [e1, StripTurn.tubeChart_flatStrip]
    congr 1
    ext i
    fin_cases i <;> simp [StripTurn.graphStrip, hinv]
  have hcoreψ : ∀ τ ∈ Icc τ₁ τ₂, ψ (S (τ, 0)) = b i₀ (τ, 0) := by
    intro τ hτ
    rw [hform τ hτ 0 (by simp), hcore τ hτ, zero_mul, add_zero]
  -- the window surgery
  obtain ⟨b₁, ε, L₁, hε, hε1, hb₁, hL₁, hiso₁, hcore₁', hwin₁, -⟩ :=
    exists_isBandFamily_window hb i₀ hψloc hψi h1 h2 h3 hlt hS hcoreψ hSinj hL
  obtain ⟨δ₂, hδ₂, hfar⟩ := exists_pos_forall_far_mem (fun i => (hb₁.1 i).continuous) hb₁.2.1 i₀
    σ₁ σ₂ hO₂ (fun i τ hf => by rw [hcore₁']; exact hcore₂ i τ hf)
  set w' : ℝ := min 1 δ₂ with hw'def
  have hw' : 0 < w' := lt_min one_pos hδ₂
  have hw'1 : w' ≤ 1 := min_le_left _ _
  have hw'δ : w' ≤ δ₂ := min_le_right _ _
  have hb' : IsBandFamily I (thinBand w' b₁) := hb₁.thinBand hw' hw'1
  set L' : FramedLink I M := ⟨bandSet (thinBand w' b₁), n, _, hb', rfl⟩ with hL'
  have hiso' : L₁.BandIsotopic L' := FramedLink.bandIsotopic_thinBand hb₁ hw' hw'1 hL₁ rfl
  have hwle : w' * ε * ν₀ ≤ ν₀ := by
    have h4 : w' * ε ≤ 1 := by nlinarith
    nlinarith
  have habs : ∀ s : ℝ, |s| ≤ 1 → |w' * s| ≤ w' := fun s hs => by
    rw [abs_mul, abs_of_pos hw']
    exact mul_le_of_le_one_right hw'.le hs
  refine ⟨L', thinBand w' b₁, w' * ε * ν₀, by positivity, hwle.trans hν₀ν, hb', rfl,
    Relation.EqvGen.trans _ _ _ hiso₁ hiso'.isotopic, fun i τ => ?_, fun τ hτ s hs => ?_,
    fun i τ s hs hf => ?_, fun τ hτ z₁ z₂ hz₁ hz₂ => ?_, fun τ hτ z₁ z₂ hz₁ hz₂ => ?_⟩
  · rw [thinBand_apply, mul_zero, hcore₁']
  · have hs' : |s| ≤ 1 := abs_le.2 hs
    have h5 : w' * s ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((habs s hs').trans hw'1)
    have h6 : |ε * (w' * s)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε]
      have := (habs s hs').trans hw'1
      have h7 := abs_nonneg (w' * s)
      nlinarith
    rw [thinBand_apply, hwin₁ τ hτ (w' * s) h5, hform τ (hσ hτ) _ h6]
    have e1 : ε * (w' * s) * ν₀ = s * (w' * ε * ν₀) := by ring
    rw [e1]
  · rw [thinBand_apply]
    exact hfar i τ (w' * s) ((habs s hs).trans hw'δ) hf
  · exact (hZ' τ hτ z₁ z₂ (by linarith) (by linarith)).1
  · exact (hO₁' τ hτ z₁ z₂ (by linarith) (by linarith)).2

end Skein
