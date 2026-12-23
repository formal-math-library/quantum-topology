/-
The meridian circle of a centre line of a family of bands.
-/
import Canon.Lemmas.Skein.LinkingSign.Local
import Canon.Lemmas.Skein.LinkingSign.TrivialUnion

/-!
# The meridian circle of a centre line

Let `b` be a family of bands in an oriented Hausdorff three-manifold `M`.  Around a point of the
`i`-th centre line there is an oriented coordinate ball in which that centre line is the vertical
axis; it is obtained from a tube along the centre line by turning the coordinates.  The image of
the standard flat annulus in this ball is a small framed circle around the `i`-th centre line, a
*meridian circle*, and the disc transport of the ball (`Skein.IsOrientedBall.discTransport`) is
a linking transport of it.

## Main definitions and results

* `Skein.axisTurn`: the cyclic turn `(x, y, z) ↦ (z, x, y)` of the coordinates of `ℝ³`.
* `Skein.IsLatticeCover.isOrientedBall_axisTurn`: the coordinate ball across the first axis of a
  tube.
* `Skein.IsBandFamily.exists_isOrientedBall_meridian_of_isClosed`: the coordinate ball around a
  point of a centre line, off a given closed set which misses that centre line, with the values
  of its disc transport on the centre lines, and the values on the circles around the axis of
  the transports off the centre lines of any family that has this centre line and whose other
  centre lines lie in the closed set.
* `Skein.IsBandFamily.exists_meridian_of_isClosed`: the meridian circle as a band with a linking
  transport, which forms a trivial union with the framed links away from it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The matrix of the cyclic turn `(x, y, z) ↦ (z, x, y)` of the coordinates of `ℝ³`. -/
def axisTurnMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The cyclic turn of the coordinates has determinant `1`. -/
theorem det_axisTurnMatrix : axisTurnMatrix.det = 1 := by
  simp [axisTurnMatrix, Matrix.det_fin_three]

/-- The cyclic turn of the coordinates of `ℝ³`, as a linear map: it sends `(x, y, z)` to
`(z, x, y)`. -/
def axisTurnLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 axisTurnMatrix

/-- The cyclic turn of the coordinates has determinant `1` as a linear map. -/
theorem det_axisTurnLin : LinearMap.det axisTurnLin = 1 := by
  unfold axisTurnLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_axisTurnMatrix]

/-- The cyclic turn sends `(x, y, z)` to `(z, x, y)`. -/
theorem axisTurnLin_apply (p : EuclideanSpace ℝ (Fin 3)) :
    axisTurnLin p = !₂[p 2, p 0, p 1] := by
  ext k
  fin_cases k <;>
    simp [axisTurnLin, axisTurnMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The cyclic turn `(x, y, z) ↦ (z, x, y)` of the coordinates of `ℝ³`, as a continuous linear
equivalence.  It carries the third axis to the first. -/
def axisTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearMap.equivOfDetNeZero axisTurnLin
    (by rw [det_axisTurnLin]; norm_num)).toContinuousLinearEquiv

/-- The cyclic turn sends `(x, y, z)` to `(z, x, y)`. -/
theorem axisTurn_apply (p : EuclideanSpace ℝ (Fin 3)) : axisTurn p = !₂[p 2, p 0, p 1] :=
  axisTurnLin_apply p

/-- The cyclic turn of the coordinates has determinant `1`. -/
theorem det_axisTurn :
    (axisTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  have h : ((axisTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = axisTurnLin := by
    ext p : 1
    rfl
  rw [ContinuousLinearMap.det, h, det_axisTurnLin]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The chart across the first axis of a tube.**  Let `π : ℝ³ → M` be a smooth
orientation-preserving map whose fibres are the cosets of the integer multiples of the first
basis vector.  For `0 < l < 1/6` the map `p ↦ π (c + l • (p_z, p_x, p_y))` parametrises an
oriented coordinate ball, in which the lines parallel to the first axis of the tube are the
vertical lines. -/
theorem IsLatticeCover.isOrientedBall_axisTurn {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l) (hl' : 6 * l < 1) :
    IsOrientedBall o fun p => π (c + l • axisTurn p) := by
  have haff : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c + l • axisTurn p :=
    contDiff_const.add (axisTurn.contDiff.const_smul l)
  refine ⟨hπ.1.comp haff.contMDiff, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · have hder : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => c + l • axisTurn p)
        (l • (axisTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x :=
      ((axisTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.const_smul l).const_add c
    have hdet : 0 <
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => c + l • axisTurn p) x).det := by
      rw [hder.fderiv]
      have h3 : (l • (axisTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))).det = l ^ 3 := by
        have h4 := det_axisTurn
        rw [ContinuousLinearMap.det] at h4 ⊢
        rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, h4, mul_one,
          finrank_euclideanSpace_fin]
      rw [h3]
      positivity
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) => c + l • axisTurn p) (g := π) (x := x)
      (ho (c + l • axisTurn x)) h1 (hπ.1.mdifferentiableAt (by simp))
      (haff.contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 hpq)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp [axisTurn_apply] at h0 h1 h2
    have hp2 := abs_le.1 (hp 2)
    have hq2 := abs_le.1 (hq 2)
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [h0, abs_lt]
        constructor <;> nlinarith
      have : |k| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    subst hk0
    rw [Int.cast_zero] at h0
    ext j
    fin_cases j
    · have e : l * (p 0 - q 0) = 0 := by linear_combination -h1
      have := (mul_eq_zero.1 e).resolve_left hl.ne'
      show p 0 = q 0
      linarith
    · have e : l * (p 1 - q 1) = 0 := by linear_combination -h2
      have := (mul_eq_zero.1 e).resolve_left hl.ne'
      show p 1 = q 1
      linarith
    · have e : l * (p 2 - q 2) = 0 := by linear_combination -h0
      have := (mul_eq_zero.1 e).resolve_left hl.ne'
      show p 2 = q 2
      linarith

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The image of the flat band under a map `φ` sweeps out the image of the standard flat
annulus. -/
theorem bandSet_comp_tiltedBand_zero (φ : EuclideanSpace ℝ (Fin 3) → M) :
    bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨_, tiltedBand_zero_mem_standardAnnulus s ht, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rw [← bandSet_tiltedBand_zero] at hp
    obtain ⟨i, s, t, ht, rfl⟩ := hp
    exact ⟨i, s, t, ht, rfl⟩

namespace IsBandFamily

variable {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **The meridian circle of a centre line.**  Let `b` be a family of bands in an oriented
Hausdorff three-manifold `M`, let `i` be an index, `U` an open set that meets the `i`-th centre
line and `K` a closed set that misses it.  There is an oriented coordinate ball `φ` with
`φ '' standardBall ⊆ U`, missing `K` and the other centre lines, in which the `i`-th centre line
is the vertical axis.  The image of the standard flat annulus is then a small framed meridian
circle of the `i`-th centre line, and

* the disc transport of `φ` has the value `-1` on the `i`-th centre line and `1` on the others;
* let `e` be a family of maps with closed union of centre lines, one of which, the `j`-th, is
  the `i`-th centre line of `b`, while the others lie in `K` or in the other centre lines of
  `b`.  A path transport with values in the signs on the complement of the centre lines of `e`
  has the value `-1` on the curves parallel to the centre line of that annulus exactly if it is
  not the restriction of a path transport on the complement of the centre lines of `e` other
  than the `j`-th. -/
theorem exists_isOrientedBall_meridian_of_isClosed [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (i : Fin n) {U : Set M}
    (hU : IsOpen U) {s₀ : ℝ} (hs₀ : b i (s₀, 0) ∈ U) {K : Set M} (hK : IsClosed K)
    (hKi : ∀ s, b i (s, 0) ∉ K) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (hφ : IsOrientedBall o φ),
      φ '' standardBall ⊆ U ∧ (∀ p, φ p ∉ K) ∧ (∀ p, φ p ∉ coreSetOff b i) ∧
      (∀ p, φ p ∈ coreSet b ↔ p 0 = 0 ∧ p 1 = 0) ∧
      (∀ (x : ↥(φ '' flatAnnulusCore)ᶜ) (γ : Path x x),
        (∀ s : unitInterval, (γ s : M) = b i (s, 0)) → hφ.discTransport.toFun γ = -1) ∧
      (∀ j, j ≠ i → ∀ (x : ↥(φ '' flatAnnulusCore)ᶜ) (γ : Path x x),
        (∀ s : unitInterval, (γ s : M) = b j (s, 0)) → hφ.discTransport.toFun γ = 1) ∧
      ∀ {n' : ℕ} (e : Fin n' → ℝ × ℝ → M) (j : Fin n'), IsClosed (coreSet e) →
        (range fun s : ℝ => e j (s, 0)) = (range fun s : ℝ => b i (s, 0)) →
        (∀ x ∈ coreSetOff e j, x ∈ K ∨ x ∈ coreSetOff b i) →
        ∀ (τ : PathTransport ↥(coreSet e)ᶜ ℤˣ) (t : ℝ) (x : ↥(coreSet e)ᶜ) (γ : Path x x),
          (∀ s : unitInterval, (γ s : M) = φ (tiltedBand 0 (s, t))) →
          (τ.toFun γ = -1 ↔
            ¬∃ ρ : PathTransport ↥(coreSetOff e j)ᶜ ℤˣ, ρ.comap (coreComplInclusion e j) = τ) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hoff : ∀ s, b i (s, 0) ∉ coreSetOff b i := by
    rintro s ⟨j, s', hj, h⟩
    exact hj (hb.2.2.2.1 j i s' 0 s 0 h0 h0 h).1
  -- a tube along the `i`-th centre line, off the other centre lines
  obtain ⟨π, hπ, ho, hπb, hπV⟩ := CoreTube.exists_isLatticeCover_tube o hE (hb.1 i) (hb.2.1 i)
    (fun s => hb.2.2.1 i s 0 h0) (fun s s' h => (hb.2.2.2.1 i i s 0 s' 0 h0 h0 h).2.2)
    (fun s => hb.2.2.2.2 i s 0 h0) (hK.isOpen_compl.inter (hb.isClosed_coreSetOff i).isOpen_compl)
    fun s => ⟨hKi s, hoff s⟩
  -- a point of the centre line inside `U` whose parameter lies strictly between `0` and `1`
  have hcont : Continuous fun s : ℝ => b i (s, 0) := (hb.1 i).continuous.comp (by fun_prop)
  have hper : Function.Periodic (fun s : ℝ => b i (s, 0)) 1 := fun s => hb.2.1 i s 0
  obtain ⟨s', hs'irr, hs'U⟩ := dense_irrational.exists_mem_open (hU.preimage hcont) ⟨s₀, hs₀⟩
  obtain ⟨s₁, hs₁0, hs₁1, hs₁U⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ b i (s₁, 0) ∈ U := by
    refine ⟨Int.fract s', Int.fract_pos.2 (hs'irr.ne_int _), Int.fract_lt_one s', ?_⟩
    have h := hper.sub_zsmul_eq (x := s') ⌊s'⌋
    rw [zsmul_eq_mul, mul_one] at h
    show b i (s' - ⌊s'⌋, 0) ∈ U
    rw [h]
    exact hs'U
  -- the scale of the chart
  set c : EuclideanSpace ℝ (Fin 3) := !₂[s₁, 0, 0] with hc
  have hcU : c ∈ π ⁻¹' U := by
    show π !₂[s₁, 0, 0] ∈ U
    rw [hπb]
    exact hs₁U
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hπ.1.continuous) c hcU
  obtain ⟨ε, hε, hεδ, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ 6 * ε ≤ δ ∧ 4 * ε ≤ s₁ ∧ 4 * ε ≤ 1 - s₁ := by
    refine ⟨min (δ / 6) (min (s₁ / 4) ((1 - s₁) / 4)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (lt_min (by positivity) (by linarith))
    · linarith [min_le_left (δ / 6) (min (s₁ / 4) ((1 - s₁) / 4))]
    · linarith [min_le_right (δ / 6) (min (s₁ / 4) ((1 - s₁) / 4)),
        min_le_left (s₁ / 4) ((1 - s₁) / 4)]
    · linarith [min_le_right (δ / 6) (min (s₁ / 4) ((1 - s₁) / 4)),
        min_le_right (s₁ / 4) ((1 - s₁) / 4)]
  have hφ : IsOrientedBall o fun p => π (c + ε • axisTurn p) :=
    hπ.isOrientedBall_axisTurn ho c hε (by linarith)
  set φ : EuclideanSpace ℝ (Fin 3) → M := fun p => π (c + ε • axisTurn p) with hφdef
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin 3),
      c + ε • axisTurn p = !₂[s₁ + ε * p 2, ε * p 0, ε * p 1] := by
    intro p
    ext j
    fin_cases j <;> simp [hc, axisTurn_apply]
  -- the vertical axis of the chart is the centre line
  have haxis : ∀ z : ℝ, φ !₂[0, 0, z] = b i (s₁ + ε * z, 0) := by
    intro z
    show π (c + ε • axisTurn !₂[0, 0, z]) = _
    rw [hcoord, ← hπb]
    simp
  have hfib : ∀ (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)), b i (s, 0) = φ q →
      q 0 = 0 ∧ q 1 = 0 ∧ ∃ k : ℤ, (k : ℝ) = s - (s₁ + ε * q 2) := by
    intro s q h
    rw [← hπb] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 h)
    rw [hcoord] at hk
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp at e0 e1 e2
    refine ⟨?_, ?_, k, e0⟩
    · rcases e1 with h | h
      · exact absurd h hε.ne'
      · exact h
    · rcases e2 with h | h
      · exact absurd h hε.ne'
      · exact h
  have hnotK : ∀ p, φ p ∉ K := fun p => (hπV (mem_range_self _)).1
  have hnotOff : ∀ p, φ p ∉ coreSetOff b i := fun p => (hπV (mem_range_self _)).2
  have hcore : ∀ p, φ p ∈ coreSet b ↔ p 0 = 0 ∧ p 1 = 0 := by
    intro p
    constructor
    · rintro ⟨j, s, h⟩
      have hj : j = i := by
        by_contra hne
        exact hnotOff p ⟨j, s, hne, h⟩
      subst hj
      exact ⟨(hfib s p h).1, (hfib s p h).2.1⟩
    · rintro ⟨h0', h1'⟩
      refine ⟨i, s₁ + ε * p 2, ?_⟩
      rw [← haxis]
      congr 1
      ext j
      fin_cases j
      · exact h0'.symm
      · exact h1'.symm
      · rfl
  refine ⟨φ, hφ, ?_, hnotK, hnotOff, hcore, ?_, ?_, ?_⟩
  · -- the ball lies in `U`
    rintro _ ⟨p, hp, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h0' := abs_le.1 (hp 0)
    have h1' := abs_le.1 (hp 1)
    have h2' := abs_le.1 (hp 2)
    have hsq : Real.sqrt (‖axisTurn p 0‖ ^ 2 + ‖axisTurn p 1‖ ^ 2 + ‖axisTurn p 2‖ ^ 2) < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      simp only [axisTurn_apply, Real.norm_eq_abs, sq_abs]
      simp
      nlinarith
    nlinarith
  · -- the disc transport on the `i`-th centre line
    intro x γ hγ
    have hI : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
    have key1 : ∀ s : unitInterval, 2 * ε ≤ |(s : ℝ) - s₁| → (γ s : M) ∉ φ '' flatAnnulusDisc := by
      rintro s hs ⟨q, hq, hqs⟩
      rw [hγ s] at hqs
      obtain ⟨-, -, k, hk⟩ := hfib s q hqs.symm
      rw [hq.1, mul_zero, add_zero] at hk
      have hk0 : k = 0 := by
        have hlt : |(k : ℝ)| < 1 := by
          rw [hk, abs_lt]
          constructor <;> linarith [(hI s).1, (hI s).2]
        have : |k| < 1 := by exact_mod_cast hlt
        exact Int.abs_lt_one_iff.1 this
      rw [hk0, Int.cast_zero] at hk
      rw [← hk, abs_zero] at hs
      linarith
    have key2 : ∀ s : unitInterval, |(s : ℝ) - s₁| ≤ 2 * ε → (γ s : M) ∈ φ '' discShell := by
      intro s hs
      have hz : |((s : ℝ) - s₁) / ε| ≤ 2 := by
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
        exact hs
      refine ⟨!₂[0, 0, ((s : ℝ) - s₁) / ε], ⟨fun k => ?_, fun _ => ?_⟩, ?_⟩
      · fin_cases k
        · simp
        · simp
        · show |((s : ℝ) - s₁) / ε| < 3
          linarith
      · simp
      · rw [haxis, hγ s]
        congr 2
        field_simp
        ring
    have h1le : (0 : ℝ) ≤ s₁ - 2 * ε ∧ s₁ - 2 * ε ≤ 1 := ⟨by linarith, by linarith⟩
    have h2le : (0 : ℝ) ≤ s₁ + 2 * ε ∧ s₁ + 2 * ε ≤ 1 := ⟨by linarith, by linarith⟩
    set t₁ : unitInterval := ⟨s₁ - 2 * ε, h1le⟩ with ht₁
    set t₂ : unitInterval := ⟨s₁ + 2 * ε, h2le⟩ with ht₂
    have h12 : t₁ ≤ t₂ := Subtype.mk_le_mk.2 (by linarith)
    have e1 : hφ.discTransport.toFun (γ.subpath 0 t₁) = 1 := by
      refine hφ.discTransport_toFun_of_forall_notMem _ fun u => ?_
      have hmem : γ.subpath 0 t₁ u ∈ range (γ.subpath 0 t₁) := mem_range_self u
      rw [Path.range_subpath_of_le γ _ _ (unitInterval.nonneg t₁)] at hmem
      obtain ⟨s, hs, hsu⟩ := hmem
      rw [← hsu]
      refine key1 s ?_
      have : (s : ℝ) ≤ s₁ - 2 * ε := hs.2
      rw [abs_of_nonpos (by linarith)]
      linarith
    have e3 : hφ.discTransport.toFun (γ.subpath t₂ 1) = 1 := by
      refine hφ.discTransport_toFun_of_forall_notMem _ fun u => ?_
      have hmem : γ.subpath t₂ 1 u ∈ range (γ.subpath t₂ 1) := mem_range_self u
      rw [Path.range_subpath_of_le γ _ _ (unitInterval.le_one t₂)] at hmem
      obtain ⟨s, hs, hsu⟩ := hmem
      rw [← hsu]
      refine key1 s ?_
      have : s₁ + 2 * ε ≤ (s : ℝ) := hs.1
      rw [abs_of_nonneg (by linarith)]
      linarith
    have e2 : hφ.discTransport.toFun (γ.subpath t₁ t₂) = -1 := by
      rw [hφ.discTransport_toFun_of_forall_mem _ fun u => (by
        have hmem : γ.subpath t₁ t₂ u ∈ range (γ.subpath t₁ t₂) := mem_range_self u
        rw [Path.range_subpath_of_le γ _ _ h12] at hmem
        obtain ⟨s, hs, hsu⟩ := hmem
        rw [← hsu]
        refine key2 s ?_
        have h1 : s₁ - 2 * ε ≤ (s : ℝ) := hs.1
        have h2 : (s : ℝ) ≤ s₁ + 2 * ε := hs.2
        rw [abs_le]
        constructor <;> linarith)]
      have hlow : lowerSign φ (γ t₁ : M) = -1 := by
        have e : (γ t₁ : M) = φ !₂[0, 0, -2] := by
          rw [hγ t₁, haxis]
          congr 2
          show s₁ - 2 * ε = s₁ + ε * (-2)
          ring
        rw [e, lowerSign_apply hφ.2.2 (by
          intro k
          fin_cases k <;> norm_num), if_pos (by simp)]
      have hup : lowerSign φ (γ t₂ : M) = 1 := by
        have e : (γ t₂ : M) = φ !₂[0, 0, 2] := by
          rw [hγ t₂, haxis]
          congr 2
          show s₁ + 2 * ε = s₁ + ε * 2
          ring
        rw [e, lowerSign_apply hφ.2.2 (by
          intro k
          fin_cases k <;> norm_num), if_neg (by simp)]
      rw [hlow, hup, mul_one]
    have hsplit := hφ.discTransport.map_subpath_mul γ 0 t₁ 1
    rw [← hφ.discTransport.map_subpath_mul γ t₁ t₂ 1, e1, e2, e3, Path.subpath_zero_one,
      PathTransport.map_cast] at hsplit
    rw [← hsplit]
    rfl
  · -- the disc transport on the other centre lines
    intro j hj x γ hγ
    refine hφ.discTransport_toFun_of_forall_notMem γ fun s hs => ?_
    obtain ⟨q, -, hq⟩ := hs
    exact hnotOff q ⟨j, s, hj, by rw [hq, hγ s]⟩
  · -- transports on the complement of the centre lines, on the meridian circle
    intro n' e j hcl hej hoffe τ t x γ hγ
    set ν : ℝ × ℂ → M := π ∘ tubePoint with hνdef
    have hν : FundamentalGroup.IsTubeMap ν := isTubeMap_comp_tubePoint hπ ho
    have hν0 : ∀ s : ℝ, ν (s, 0) = b i (s / (2 * Real.pi), 0) := by
      intro s
      show π (tubePoint (s, 0)) = _
      rw [← hπb]
      rfl
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hST : (coreSet e)ᶜ ⊆ (coreSetOff e j)ᶜ :=
      compl_subset_compl.2 (coreSetOff_subset_coreSet e j)
    have hrange : range ν ⊆ (coreSetOff e j)ᶜ := by
      rintro _ ⟨q, rfl⟩ hx
      have hq := hπV (mem_range_self (tubePoint q))
      rcases hoffe _ hx with h | h
      · exact hq.1 h
      · exact hq.2 h
    have hmemj : ∀ s : ℝ, b i (s, 0) ∈ coreSet e := by
      intro s
      have h1 : b i (s, 0) ∈ range fun s : ℝ => e j (s, 0) := by
        rw [hej]
        exact mem_range_self s
      obtain ⟨s', hs'⟩ := h1
      exact ⟨j, s', hs'⟩
    have hdiff : (coreSetOff e j)ᶜ \ (coreSet e)ᶜ = range fun s : ℝ => ν (s, 0) := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        obtain ⟨k, s, rfl⟩ : y ∈ coreSet e := not_not.1 hy'
        have hk : k = j := by
          by_contra hne
          exact hy ⟨k, s, hne, rfl⟩
        subst hk
        have h1 : e k (s, 0) ∈ range fun s : ℝ => b i (s, 0) := by
          rw [← hej]
          exact mem_range_self s
        obtain ⟨s', hs'⟩ := h1
        refine ⟨2 * Real.pi * s', ?_⟩
        show ν (2 * Real.pi * s', 0) = _
        rw [hν0, mul_div_cancel_left₀ _ hpi]
        exact hs'
      · rintro ⟨s, rfl⟩
        refine ⟨hrange (mem_range_self _), fun h => h ?_⟩
        show ν (s, 0) ∈ coreSet e
        rw [hν0]
        exact hmemj _
    have hmemS := PathTransport.mem_of_diff_eq_core hν hrange hdiff
    -- the radius of the circle is not zero
    have hr : 3 / 2 + t / 2 ≠ 0 := by
      intro hr
      have h1 : (γ 0 : M) ∈ coreSet e := by
        have h2 : tiltedBand 0 (((0 : unitInterval) : ℝ), t) = !₂[0, 0, 0] := by
          ext k
          fin_cases k <;> simp [tiltedBand, hr]
        rw [hγ 0, h2, haxis]
        exact hmemj _
      exact (γ 0).2 h1
    have hw : ((ε * (3 / 2 + t / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero hε.ne' hr)
    have heq : τ.toFun (PathTransport.meridianPath hν hmemS) = τ.toFun γ := by
      refine PathTransport.toFun_meridian_eq hν hmemS τ _ γ 0 (2 * Real.pi * s₁) one_ne_zero hw
        (fun u => by rw [PathTransport.coe_meridianPath, one_mul]) fun u => ?_
      rw [hγ u]
      show π (c + ε • axisTurn (tiltedBand 0 (u, t))) = π (tubePoint _)
      congr 1
      rw [hcoord]
      have hexp : Complex.exp (2 * Real.pi * u * Complex.I) =
          ((Real.cos (2 * Real.pi * u) : ℝ) : ℂ) +
            ((Real.sin (2 * Real.pi * u) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I]
        push_cast
        ring
      have hre : (((ε * (3 / 2 + t / 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * u * Complex.I)).re =
          ε * (3 / 2 + t / 2) * Real.cos (2 * Real.pi * u) := by
        rw [hexp, Complex.re_ofReal_mul]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have him : (((ε * (3 / 2 + t / 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * u * Complex.I)).im =
          ε * (3 / 2 + t / 2) * Real.sin (2 * Real.pi * u) := by
        rw [hexp, Complex.im_ofReal_mul]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      ext j
      fin_cases j
      · simp [tiltedBand, tubePoint]
      · show ε * tiltedBand 0 ((u : ℝ), t) 0 = (((ε * (3 / 2 + t / 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * u * Complex.I)).re
        rw [hre]
        simp [tiltedBand]
        ring
      · show ε * tiltedBand 0 ((u : ℝ), t) 1 = (((ε * (3 / 2 + t / 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * u * Complex.I)).im
        rw [him]
        simp [tiltedBand]
        ring
    rw [← heq]
    exact PathTransport.toFun_meridianPath_eq_neg_one_iff hν hcl.isOpen_compl hST hrange hdiff τ

/-- **The meridian circle of a centre line, as a framed knot with its disc transport**, off a
closed set.  Let `b` be a family of bands in an oriented Hausdorff three-manifold `M`, let `j`
be an index and `K` a closed set that misses the `j`-th centre line.  There are a band `m` off
`K` and off the centre lines of `b`, and a path transport `τ` with values in the signs on the
complement of the centre line of `m` such that

* every framed link inside `K` forms with the band `m` a trivial union;
* `τ` is a linking transport of `m` with push-off sign `1`, and the centre line of `m` is
  null-homologous modulo two;
* `τ` has the value `-1` on the `j`-th centre line of `b` and the value `1` on every loop
  inside `K`;
* let `e` be a family of maps with closed union of centre lines, one of which, the `j'`-th, is
  the `j`-th centre line of `b`, while the others lie in `K` or in the other centre lines of
  `b`.  A path transport `ρ` with values in the signs on the complement of the centre lines of
  `e` has the value `-1` on every level curve `s ↦ m (s, t)` of the band `m` exactly if it is
  not the restriction of a path transport on the complement of the centre lines of `e` other
  than the `j'`-th: the band `m` runs once around that centre line. -/
theorem exists_meridian_of_isClosed [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (j : Fin n) {K : Set M}
    (hK : IsClosed K) (hKj : ∀ s, b j (s, 0) ∉ K) :
    ∃ (m : ℝ × ℝ → M) (hm : IsBandFamily I fun _ : Fin 1 => m)
      (τ : PathTransport ↥(coreSet fun _ : Fin 1 => m)ᶜ ℤˣ),
      Disjoint (bandSet fun _ : Fin 1 => m) K ∧ Disjoint (bandSet fun _ : Fin 1 => m) (coreSet b) ∧
      (∀ L L₁ : FramedLink I M, (L : Set M) ⊆ K →
        (L₁ : Set M) = (L : Set M) ∪ bandSet (fun _ : Fin 1 => m) → IsTrivialUnion o L L₁) ∧
      IsLinkingTransport (fun _ : Fin 1 => m) τ ∧ hm.IsNull ∧ hm.pushOffSign τ = 1 ∧
      (∀ {y : ↥(coreSet fun _ : Fin 1 => m)ᶜ} (g : Path y y),
        (∀ s : unitInterval, (g s : M) = b j (s, 0)) → τ.toFun g = -1) ∧
      (∀ {y : ↥(coreSet fun _ : Fin 1 => m)ᶜ} (g : Path y y),
        (∀ s, (g s : M) ∈ K) → τ.toFun g = 1) ∧
      ∀ {n' : ℕ} (e : Fin n' → ℝ × ℝ → M) (j' : Fin n'), IsClosed (coreSet e) →
        (range fun s : ℝ => e j' (s, 0)) = (range fun s : ℝ => b j (s, 0)) →
        (∀ x ∈ coreSetOff e j', x ∈ K ∨ x ∈ coreSetOff b j) →
        ∀ (ρ : PathTransport ↥(coreSet e)ᶜ ℤˣ) (t : ℝ) {y : ↥(coreSet e)ᶜ} (g : Path y y),
          (∀ s : unitInterval, (g s : M) = m (s, t)) →
          (ρ.toFun g = -1 ↔
            ¬∃ ρ' : PathTransport ↥(coreSetOff e j')ᶜ ℤˣ,
              ρ'.comap (coreComplInclusion e j') = ρ) := by
  obtain ⟨φ, hφ, -, hφK, -, hφcore, hM2, -, hM1⟩ :=
    hb.exists_isOrientedBall_meridian_of_isClosed o hE j (U := univ) isOpen_univ
      (s₀ := 0) (mem_univ _) hK hKj
  have hm := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hT : (coreSet fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))ᶜ ⊆ (φ '' flatAnnulusCore)ᶜ :=
    compl_subset_compl.2 (coreSet_comp_tiltedBand φ).ge
  refine ⟨fun q => φ (tiltedBand 0 q), hm, hφ.flatCircleTransport, ?_, ?_, ?_,
    hφ.isLinkingTransport_flatCircleTransport, hφ.isNull_comp_tiltedBand hm,
    hφ.pushOffSign_flatCircleTransport hm, ?_, ?_, ?_⟩
  · -- the band misses `K`
    rw [Set.disjoint_left]
    rintro _ ⟨-, s, t, -, rfl⟩
    exact hφK _
  · -- the band misses the centre lines of `b`
    rw [Set.disjoint_left]
    rintro _ ⟨-, s, t, ht, rfl⟩
    intro hx
    obtain ⟨h0, h1⟩ := (hφcore _).1 hx
    have h2 := (tiltedBand_zero_mem_standardAnnulus s ht).2.1
    rw [h0, h1] at h2
    norm_num at h2
  · -- trivial unions with the links inside `K`
    intro L L₁ hL hL₁
    refine ⟨φ, hφ, ?_, by rw [hL₁, bandSet_comp_tiltedBand_zero]⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hx
    exact hφK p (hL hx)
  · -- the value on the `j`-th centre line
    intro y g hg
    exact hM2 _ (g.map (continuous_inclusion hT)) fun s => hg s
  · -- the value on the loops inside `K`
    intro y g hg
    refine hφ.discTransport_toFun_of_forall_notMem (g.map (continuous_inclusion hT)) fun s hs => ?_
    obtain ⟨q, -, hqs⟩ := hs
    exact hφK q (hqs ▸ hg s)
  · -- the band runs once around the centre line
    intro n' e j' hcl hej hoffe ρ t y g hg
    exact hM1 e j' hcl hej hoffe ρ t y g hg

end IsBandFamily

end Skein

