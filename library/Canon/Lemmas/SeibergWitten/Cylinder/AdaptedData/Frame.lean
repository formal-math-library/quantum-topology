/-
Global frames which are, near given tori, rotations of the coordinate frames of their collars.
-/
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.Manifold.SmoothGramSchmidt
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.AxisRotation
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Collar
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame

/-!
# Frames adapted to collars of tori

The coordinate frame of a collar of a torus does not in general extend to the manifold: on a
separating torus it induces the spin structure which does not bound.  It does after a rotation
about the field across the collar by a linear angle.  Given a global frame with the orientation of
the collar, its matrix is first made independent of the coordinate across, then moved along the
segment to its Gram-Schmidt factor, then through rotations to those about that field.

## Main definitions

* `SeibergWitten.Cylinder.IsAdaptedFrame`: a frame adapted to a collar.

## Main results

* `SeibergWitten.Cylinder.exists_isAdaptedFrame`: adapted frames for finitely many disjoint
  collars, in the orientation of a given frame and equal to it away from them.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The Gram-Schmidt factor of matrices with positive determinant: smooth, a rotation, and
joined to the matrix by a segment of invertible matrices. -/
theorem exists_orthonormalFactor :
    ∃ q : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ A, 0 < A.det → q A * (q A)ᵀ = 1 ∧ (q A).det = 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((1 - s) • A + s • q A).det) ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : P → Matrix (Fin 3) (Fin 3) ℝ},
        (∀ i j, ContDiff ℝ ∞ fun y => A y i j) → (∀ y, 0 < (A y).det) →
        ∀ i j, ContDiff ℝ ∞ fun y => q (A y) i j := by
  let V : TopologicalSpace.Opens (Fin 3 → Fin 3 → ℝ) :=
    ⟨{a | 0 < Matrix.det (Matrix.of a)},
      isOpen_lt continuous_const (Continuous.matrix_det (A := fun a => Matrix.of a) continuous_id)⟩
  have hdet : ∀ x : V, (x : Fin 3 → Fin 3 → ℝ) 0 ⬝ᵥ
      ((x : Fin 3 → Fin 3 → ℝ) 1 ⨯₃ (x : Fin 3 → Fin 3 → ℝ) 2) =
        Matrix.det (Matrix.of (x : Fin 3 → Fin 3 → ℝ)) := fun x => by
    rw [triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  obtain ⟨o, ho, hon, -, htri, hpos, hdo⟩ := Manifold.exists_contMDiff_orthonormal_triangular
    𝓘(ℝ, Fin 3 → Fin 3 → ℝ) (M := V) (a := fun i x => (x : Fin 3 → Fin 3 → ℝ) i)
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i).contMDiff.comp
      contMDiff_subtype_val)
    fun x => (hdet x).symm ▸ x.2
  classical
  let q : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun A =>
    if h : 0 < A.det then Matrix.of fun i => o i ⟨fun a b => A a b, h⟩ else 1
  refine ⟨q, fun A hA => ?_, fun {P _ _ A} hA hAd i j => ?_⟩
  · set x : V := ⟨fun a b => A a b, hA⟩ with hx
    have hq : q A = Matrix.of fun i => o i x := dif_pos hA
    have horth : q A * (q A)ᵀ = 1 := by
      ext i j
      rw [hq, Matrix.mul_apply, Matrix.one_apply]
      exact hon x i j
    have hd : (q A).det = 1 := by
      rw [← hdo x, triple_product_eq_det, hq]
      congr 1
      ext i j
      fin_cases i <;> rfl
    refine ⟨horth, hd, fun s hs => ?_⟩
    set T := A * (q A)ᵀ with hT
    have hTA : T * q A = A := by
      rw [hT, Matrix.mul_assoc, mul_eq_one_comm.1 horth, Matrix.mul_one]
    have hTe : ∀ i j, T i j = o j x ⬝ᵥ A i := fun i j => by
      rw [hT, Matrix.mul_apply', hq, dotProduct_comm]
      rfl
    have htriT : (((1 - s) • T + s • 1) : Matrix (Fin 3) (Fin 3) ℝ).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hTe, Matrix.one_apply_ne hij'.ne]
      simp [show o j x ⬝ᵥ A i = 0 from htri x i j hij']
    have hsplit : (1 - s) • A + s • q A = ((1 - s) • T + s • 1) * q A := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hTA, Matrix.one_mul]
    rw [hsplit, Matrix.det_mul, hd, mul_one, Matrix.det_of_isLowerTriangular _ htriT]
    refine Finset.prod_pos fun i _ => ?_
    have h1 : 0 < T i i := (hTe i i).symm ▸ hpos x i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rcases hs.2.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) h1, hs.1]
    · subst h
      simp
  · let xA : P → V := fun y => ⟨fun a b => A y a b, hAd y⟩
    have hxA : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ xA :=
      (ContMDiff.subtypeVal_comp_iff V xA).1
        (contDiff_pi.2 fun a => contDiff_pi.2 fun b => hA a b).contMDiff
    have h : (fun y => q (A y) i j) = fun y => o i (xA y) j :=
      funext fun y => congrFun (congrFun (dif_pos (hAd y)) i) j
    rw [h]
    exact contDiff_pi.1 (((ho i).comp hxA).contDiff) j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A frame is adapted to a collar on its slab of half-width `w` by the angle `φ`: there it is
the coordinate frame turned about the coordinate across by `φ`, which is linear in the other two
coordinates and a multiple of `2 π` on the periods. -/
structure IsAdaptedFrame (I : ModelWithCorners ℝ E H) (Φ : (Fin 3 → ℝ) → M)
    (L : AddSubgroup (Fin 3 → ℝ)) (w : ℝ) (e : Fin 3 → (x : M) → TangentSpace I x)
    (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) : Prop where
  /-- The angle does not depend on the coordinate across. -/
  angle_across : φ (Pi.single 2 1) = 0
  /-- It is a multiple of a full turn on the periods. -/
  angle_period : ∀ l ∈ L, ∃ n : ℤ, φ l = n * (2 * Real.pi)
  /-- The frame is the turned coordinate frame. -/
  apply_eq : ∀ y ∈ slab w, ∀ j, (e j (Φ y) : E) =
    ∑ k, axisRotation (φ y) j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E)

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] [T2Space M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The matrix of an adapted frame for one collar, with the rotation. -/
theorem IsTorusCollar.exists_adaptingMatrix {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
    {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ) (hℓ : 0 < ℓ) (he : IsLocalFrameOn I E ∞ e univ)
    (hpos : ∀ y ∈ slab ℓ, 0 < (collarMatrix he Φ y).det) :
    ∃ (G : M → Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) →L[ℝ] ℝ),
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => G x i j) ∧ (∀ x, 0 < (G x).det) ∧
      (∀ x ∉ Φ '' {y | |y 2| ≤ 3 * ℓ / 4}, G x = 1) ∧
      IsAdaptedFrame I Φ L (ℓ / 2) (fun j x => ∑ k, G x j k • e k x) φ := by
  obtain ⟨q, hq, hqs⟩ := exists_orthonormalFactor
  set F := collarMatrix he Φ with hF
  let mid : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => Function.update y 2 0
  have hmid : ∀ y, mid y ∈ slab ℓ := fun y => by simpa [mid, mem_slab] using hℓ
  have hmids : ContDiff ℝ ∞ mid := contDiff_pi.2 fun i => by
    by_cases hi : i = 2
    · subst hi
      simpa [mid] using contDiff_const
    · simpa [mid, Function.update_of_ne hi] using contDiff_apply ℝ ℝ i
  have hFs : ∀ y ∈ slab ℓ, ∀ i j, ContDiffAt ℝ ∞ (fun z => F z i j) y := fun y hy i j =>
    hΦ.contDiffAt_collarMatrix he hy i j
  have hinv : ∀ (σ : (Fin 3 → ℝ) → Fin 3 → ℝ), ContDiff ℝ ∞ σ → (∀ y, σ y ∈ slab ℓ) → ∀ i j,
      ContDiff ℝ ∞ fun y => (F (σ y))⁻¹ i j := fun σ hσ hσs =>
    FloerAnalysis.CR.contDiff_matrix_inv (A := fun y => F (σ y))
      (fun i j => contDiff_iff_contDiffAt.2 fun y => (hFs _ (hσs y) i j).comp y hσ.contDiffAt)
      fun y => (hpos _ (hσs y)).ne'
  have hBpos : ∀ y ∈ slab ℓ, 0 < ((F y)⁻¹).det := fun y hy => by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hpos y hy)
  let Q : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => q (F (mid y))⁻¹
  have hper : ∀ l ∈ L, ∀ y, F (mid (y + l)) = F (mid y) := fun l hl y => by
    rw [show mid (y + l) = mid y + l from funext fun i => by
      by_cases hi : i = 2
      · subst hi
        simp [mid, hΦ.horizontal l hl]
      · simp [mid, Function.update_of_ne hi]]
    exact hΦ.collarMatrix_add he hl (hmid y)
  obtain ⟨b₀, hb₀, hL⟩ := hΦ.exists_basis
  have hQs : ∀ i j, ContDiff ℝ ∞ fun y => Q y i j :=
    hqs (hinv mid hmids hmid) fun z => hBpos _ (hmid z)
  obtain ⟨φ, R, hφ2, hφL, hRs, hRper, hRso, hR0, hR1⟩ := exists_axisRotation_homotopy hb₀ hL hQs
    (fun y => Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 (hq _ (hBpos _ (hmid y))).1,
        (hq _ (hBpos _ (hmid y))).2.1⟩)
    (fun l hl y => by simp only [Q, hper l hl])
    (fun y z h0 h1 => by
      have hm : mid y = mid z := funext fun i => by
        fin_cases i <;> simp [mid, h0, h1]
      simp only [Q, hm])
  -- the profiles
  let r : ContDiffBump (0 : ℝ) := ⟨ℓ / 2, 5 * ℓ / 8, by linarith, by linarith⟩
  let s : ContDiffBump (0 : ℝ) := ⟨5 * ℓ / 8, 11 * ℓ / 16, by linarith, by linarith⟩
  let b : ContDiffBump (0 : ℝ) := ⟨11 * ℓ / 16, 3 * ℓ / 4, by linarith, by linarith⟩
  let χ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => Function.update y 2 ((1 - b (y 2)) * y 2)
  have hχ : ∀ y ∈ slab ℓ, χ y ∈ slab ℓ := fun y hy => by
    simp only [mem_slab, χ, Function.update_self, abs_mul,
      abs_of_nonneg (sub_nonneg.2 (b.le_one (x := y 2)))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [b.nonneg (x := y 2)])).trans_lt hy
  have hs0 : ∀ t, 11 * ℓ / 16 ≤ |t| → s t = 0 := fun t ht =>
    s.zero_of_le_dist (le_of_le_of_eq ht (by simp))
  have hs1 : ∀ t, |t| ≤ 5 * ℓ / 8 → s t = 1 := fun t ht =>
    s.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have hb1 : ∀ t, |t| ≤ 11 * ℓ / 16 → b t = 1 := fun t ht =>
    b.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have hr0 : ∀ t, 5 * ℓ / 8 ≤ |t| → r t = 0 := fun t ht =>
    r.zero_of_le_dist (le_of_le_of_eq ht (by simp))
  have hr1 : ∀ t, |t| ≤ ℓ / 2 → r t = 1 := fun t ht =>
    r.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have hb0 : ∀ t, 3 * ℓ / 4 ≤ |t| → b t = 0 := fun t ht =>
    b.zero_of_le_dist (le_of_le_of_eq ht (by simp))
  let B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y =>
    (1 - s (y 2)) • (F (χ y))⁻¹ + s (y 2) • R (r (y 2)) y
  have hBdet : ∀ y ∈ slab ℓ, 0 < (B y).det := fun y hy => by
    by_cases h : |y 2| ≤ 11 * ℓ / 16
    · have hm : χ y = mid y := by simp [χ, mid, hb1 _ h]
      simp only [B, hm]
      by_cases h' : |y 2| ≤ 5 * ℓ / 8
      · simp only [hs1 _ h', sub_self, zero_smul, one_smul, zero_add]
        rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hRso _ _)).2]
        exact one_pos
      · simp only [hr0 _ (not_le.1 h').le, hR0, Q]
        exact (hq _ (hBpos _ (hmid y))).2.2 _ ⟨s.nonneg, s.le_one⟩
    · simp only [B, hs0 _ (not_le.1 h).le, sub_zero, one_smul, zero_smul, add_zero]
      exact hBpos _ (hχ y hy)
  have hBs : ∀ y ∈ slab ℓ, ∀ i j, ContDiffAt ℝ ∞ (fun z => B z i j) y := fun y hy i j => by
    obtain ⟨σ, hσ, hσs, hσe⟩ := exists_clamp hy
    have hχs : ContDiff ℝ ∞ χ := contDiff_pi.2 fun k => by
      by_cases hk : k = 2
      · subst hk
        simpa [χ] using (contDiff_const.sub (b.contDiff.comp (contDiff_apply ℝ ℝ 2))).mul
          (contDiff_apply ℝ ℝ (2 : Fin 3))
      · simpa [χ, Function.update_of_ne hk] using contDiff_apply ℝ ℝ k
    have h1 : ContDiffAt ℝ ∞ (fun z => (F (χ z))⁻¹ i j) y :=
      (hinv (fun z => χ (σ z)) (hχs.comp hσ) (fun z => hχ _ (hσs z)) i
        j).contDiffAt.congr_of_eventuallyEq (by filter_upwards [hσe] with z hz; simp [hz])
    have h2 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => R (r (z 2)) z i j) y :=
      ((hRs i j).comp ((r.contDiff.comp (contDiff_apply ℝ ℝ 2)).prodMk contDiff_id)).contDiffAt
    have hst : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => s (z 2)) y :=
      (s.contDiff.comp (contDiff_apply ℝ ℝ 2)).contDiffAt
    simpa [B, Matrix.add_apply] using
      ((contDiffAt_const.sub hst).mul h1).add (hst.mul h2)
  have hBper : ∀ y ∈ slab ℓ, ∀ l ∈ L, B (y + l) = B y := fun y hy l hl => by
    have h2 : (y + l) 2 = y 2 := by simp [hΦ.horizontal l hl]
    have h3 : χ (y + l) = χ y + l := funext fun i => by
      by_cases hi : i = 2
      · subst hi
        simp [χ, hΦ.horizontal l hl]
      · simp [χ, Function.update_of_ne hi]
    have hFa : F (χ y + l) = F (χ y) := hΦ.collarMatrix_add he hl (hχ y hy)
    simp only [B, h2, h3, hRper _ l hl, hFa]
  -- the matrix on the manifold
  let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => B y * F y
  let G : M → Matrix (Fin 3) (Fin 3) ℝ := collarExtend Φ ℓ (fun _ => 1) g
  have hgper : ∀ y ∈ slab ℓ, ∀ l ∈ L, g (y + l) = g y := fun y hy l hl => by
    have hFa : F (y + l) = F y := hΦ.collarMatrix_add he hl hy
    simp only [g, hBper y hy l hl, hFa]
  have hedge : ∀ y ∈ slab ℓ, 3 * ℓ / 4 < |y 2| → g y = 1 := fun y hy h => by
    have hc : χ y = y := by simp [χ, hb0 _ h.le]
    simp only [g, B, hs0 _ (le_of_lt (lt_trans (by linarith) h)), hc, sub_zero, one_smul,
      zero_smul, add_zero]
    exact Matrix.nonsing_inv_mul _ (hpos y hy).ne'.isUnit
  have hGx : ∀ x ∉ Φ '' {y | |y 2| ≤ 3 * ℓ / 4}, G x = 1 := fun x hx => by
    by_cases h : x ∈ Φ '' slab ℓ
    · obtain ⟨y, hy, rfl⟩ := h
      refine (hΦ.collarExtend_apply hgper hy).trans ?_
      exact hedge y hy (not_le.1 fun hle => hx ⟨y, hle, rfl⟩)
    · exact collarExtend_of_notMem _ _ h
  refine ⟨G, φ, fun i j => ?_, fun x => ?_, hGx, ?_⟩
  · have h : (fun x => G x i j) = collarExtend Φ ℓ (fun _ => (1 : Matrix _ _ ℝ) i j)
        (fun y => g y i j) := funext fun x => by
      simp only [G, collarExtend]
      split_ifs <;> rfl
    rw [h]
    refine hΦ.contMDiff_collarExtend contMDiff_const
      (fun y hy l hl => by rw [hgper y hy l hl]) (fun y hy => ?_) (by linarith : 3 * ℓ / 4 < ℓ)
      fun y hy h => by rw [hedge y hy h]
    simp only [g, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hBs y hy i k).mul (hFs y hy k j)
  · by_cases h : x ∈ Φ '' slab ℓ
    · obtain ⟨y, hy, rfl⟩ := h
      simp only [G, hΦ.collarExtend_apply hgper hy, g, Matrix.det_mul]
      exact mul_pos (hBdet y hy) (hpos y hy)
    · simp [G, collarExtend_of_notMem _ _ h]
  · refine ⟨hφ2, hφL, fun y hy j => ?_⟩
    rw [mem_slab] at hy
    have hyℓ : y ∈ slab ℓ := hy.trans (by linarith)
    have hG : G (Φ y) = axisRotation (φ y) * F y := by
      simp only [G, hΦ.collarExtend_apply hgper hyℓ, g, B, hs1 _ (hy.le.trans (by linarith)),
        hr1 _ hy.le, hR1, sub_self, zero_smul, one_smul, zero_add]
    simp only [hG, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hF, sum_collarMatrix_smul]

/-- **Adapted frames exist**: for finitely many disjoint collars and a global frame with their
orientation there is a frame of that orientation, adapted to every collar and equal to the given
one away from them. -/
theorem exists_isAdaptedFrame {ι : Type*} [Finite ι] {Φ : ι → (Fin 3 → ℝ) → M}
    {L : ι → AddSubgroup (Fin 3 → ℝ)} {ℓ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (hΦ : ∀ i, IsTorusCollar I (Φ i) (L i) (ℓ i))
    (hdisj : Pairwise fun i j => Disjoint (Φ i '' slab (ℓ i)) (Φ j '' slab (ℓ j)))
    (he : IsLocalFrameOn I E ∞ e univ)
    (hpos : ∀ i, ∀ y ∈ slab (ℓ i), 0 < (collarMatrix he (Φ i) y).det) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace I x) (_ : IsLocalFrameOn I E ∞ e' univ),
      (∀ x, 0 < (frameMatrix he e' x).det) ∧
      (∀ x, (∀ i, x ∉ Φ i '' {y | |y 2| ≤ 3 * ℓ i / 4}) → ∀ j, e' j x = e j x) ∧
      ∀ i, ∃ φ, IsAdaptedFrame I (Φ i) (L i) (ℓ i / 2) e' φ := by
  classical
  choose G φ hGs hGd hG1 hGQ using fun i => (hΦ i).exists_adaptingMatrix (hℓ i) he (hpos i)
  let A : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if h : ∃ i, x ∈ Φ i '' slab (ℓ i) then G h.choose x else 1
  have hin : ∀ i, ∀ x ∈ Φ i '' slab (ℓ i), A x = G i x := fun i x hx => by
    have h : ∃ k, x ∈ Φ k '' slab (ℓ k) := ⟨i, hx⟩
    have hk : h.choose = i := by
      by_contra hne
      exact (hdisj hne).le_bot ⟨h.choose_spec, hx⟩
    simp only [A, dif_pos h]
    rw [hk]
  have hout : ∀ x, (∀ i, x ∉ Φ i '' {y | |y 2| ≤ 3 * ℓ i / 4}) → A x = 1 := fun x hx => by
    by_cases h : ∃ k, x ∈ Φ k '' slab (ℓ k)
    · simp only [A, dif_pos h]
      exact hG1 _ x (hx _)
    · simp only [A, dif_neg h]
  have hAs : ∀ a b, ContMDiff I 𝓘(ℝ) ∞ fun x => A x a b := fun a b x => by
    by_cases h : ∃ k, x ∈ Φ k '' slab (ℓ k)
    · obtain ⟨k, hk⟩ := h
      refine (hGs k a b x).congr_of_eventuallyEq ?_
      filter_upwards [(hΦ k).isOpen_image.mem_nhds hk] with z hz
      rw [hin k z hz]
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)).congr_of_eventuallyEq ?_
      have hev : ∀ i, ∀ᶠ z in 𝓝 x, z ∉ Φ i '' {y | |y 2| ≤ 3 * ℓ i / 4} := fun i =>
        ((hΦ i).isClosed_core (by linarith [hℓ i])).isOpen_compl.mem_nhds
          fun ⟨y, hy, hyx⟩ => h ⟨i, y,
            (show |y 2| ≤ 3 * ℓ i / 4 from hy).trans_lt (by linarith [hℓ i]), hyx⟩
      filter_upwards [eventually_all.2 hev] with z hz
      rw [hout z hz]
  have hAd : ∀ x, 0 < (A x).det := fun x => by
    by_cases h : ∃ k, x ∈ Φ k '' slab (ℓ k)
    · obtain ⟨k, hk⟩ := h
      rw [hin k x hk]
      exact hGd k x
    · simp only [A, dif_neg h, Matrix.det_one, zero_lt_one]
  refine ⟨_, isLocalFrameOn_sum_smul he hAs fun x => (hAd x).ne'.isUnit, fun x => ?_,
    fun x hx j => ?_, fun i => ⟨φ i, { hGQ i with apply_eq := fun y hy j => ?_ }⟩⟩
  · rw [frameMatrix_eq_of_forall_eq_sum_smul he (A := A x) fun _ => rfl]
    exact hAd x
  · simp only [hout x hx]
    simp [Matrix.one_apply]
  · refine Eq.trans ?_ ((hGQ i).apply_eq y hy j)
    have hy' : y ∈ slab (ℓ i) :=
      (show |y 2| < ℓ i / 2 from hy).trans_le (by linarith [hℓ i])
    simp only [hin i _ (mem_image_of_mem (Φ i) hy')]

end SeibergWitten.Cylinder
