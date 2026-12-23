/-
Frames adapted to whole ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Region

/-!
# Frames adapted to ends

An end in lattice coordinates is a map of three-space which is a collar of every width.  A frame
adapted to the middle of the end is continued along it by the same rotation of the coordinate
frame: the two agree near the middle, so the result is a frame, equal to a given one behind the
end, which is adapted at every point with coordinate above `-1/2`.

## Main results

* `SeibergWitten.Cylinder.exists_isAdaptedFrame_extend`: the continuation along the ends.
* `SeibergWitten.Cylinder.exists_isAdaptedFrame_end`: the frame.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
  {w : ℝ} {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- The coordinate frame in an adapted frame is the inverse rotation. -/
theorem IsAdaptedFrame.axisRotation_mul_collarMatrix (h : IsAdaptedFrame I Φ L w e φ)
    (he : IsLocalFrameOn I E ∞ e univ) {y : Fin 3 → ℝ} (hy : y ∈ slab w) :
    axisRotation (φ y) * collarMatrix he Φ y = 1 := by
  ext j m
  rw [Matrix.mul_apply, Matrix.one_apply]
  set v : Fin 3 → E := fun k => e k (Φ y)
  have hgen : ∀ (C : E →ₗ[ℝ] ℝ) (c : Fin 3 → ℝ) (a : Fin 3 → E) (z : E), z = ∑ k, c k • a k →
      C z = ∑ k, c k * C (a k) := fun C c a z hz => by simp [hz]
  refine (hgen (he.coeff m (Φ y)) (axisRotation (φ y) j) _ _ (h.apply_eq y hy j)).symm.trans ?_
  exact (he.coeff_self (mem_univ (Φ y)) m j).trans (by simp)

/-- A full turn on a period does not change the rotation. -/
theorem axisRotation_add_int_mul_two_pi (t : ℝ) (n : ℤ) :
    axisRotation (t + n * (2 * Real.pi)) = axisRotation t := by
  simp [axisRotation_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem contDiff_axisRotation (i j : Fin 3) : ContDiff ℝ ∞ fun t => axisRotation t i j := by
  simp only [axisRotation_eq]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
  {ι : Type*} [Finite ι] {Ψ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}

omit [T2Space M] in
/-- **A frame adapted to the middle of ends is continued along them** by the same angles, with
the same orientation and unchanged behind them. -/
theorem exists_isAdaptedFrame_extend (hΨ : ∀ i ℓ, IsTorusCollar I (Ψ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Ψ i)) (range (Ψ j)))
    (hclosed : ∀ i, IsClosed (Ψ i '' {y | 0 ≤ y 2})) {e₁ : Fin 3 → (x : M) → TangentSpace I x}
    (he₁ : IsLocalFrameOn I E ∞ e₁ univ) {φ : ι → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hφ : ∀ i, IsAdaptedFrame I (Ψ i) (L i) (1 / 2) e₁ (φ i)) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace I x) (_ : IsLocalFrameOn I E ∞ e' univ),
      (∀ x, 0 < (frameMatrix he₁ e' x).det) ∧
      (∀ x, (∀ i, x ∉ Ψ i '' {y | 0 ≤ y 2}) → ∀ j, e' j x = e₁ j x) ∧
      ∀ i, ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → ∀ j, (e' j (Ψ i y) : E) =
        ∑ k, axisRotation (φ i y) j k •
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Ψ i) y (Pi.single k 1) : E) := by
  classical
  have hmem : ∀ y : Fin 3 → ℝ, y ∈ slab (|y 2| + 1) := fun y => by simp [mem_slab]
  have heq : ∀ i y z, Ψ i y = Ψ i z → z - y ∈ L i := fun i y z h =>
    ((hΨ i (|y 2| + |z 2| + 1)).eq_iff y (by rw [mem_slab]; linarith [abs_nonneg (z 2)]) z
      (by rw [mem_slab]; linarith [abs_nonneg (y 2)])).1 h
  let rot : ι → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun i y =>
    axisRotation (φ i y) * collarMatrix he₁ (Ψ i) y
  let g : ι → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun i y =>
    if y 2 < 1 / 4 then 1 else rot i y
  have hmid : ∀ i y, |y 2| < 1 / 2 → rot i y = 1 := fun i y hy =>
    (hφ i).axisRotation_mul_collarMatrix he₁ (by simpa [mem_slab] using hy)
  have hg1 : ∀ i y, y 2 < 1 / 2 → g i y = 1 := fun i y hy => by
    by_cases h : y 2 < 1 / 4
    · exact if_pos h
    · exact (if_neg h).trans (hmid i y (abs_lt.2 ⟨by linarith [not_lt.1 h], hy⟩))
  have hgrot : ∀ i y, -(1 / 2) < y 2 → g i y = rot i y := fun i y hy => by
    by_cases h : y 2 < 1 / 4
    · exact (if_pos h).trans (hmid i y (abs_lt.2 ⟨hy, by linarith⟩)).symm
    · exact if_neg h
  have hrots : ∀ i y a b, ContDiffAt ℝ ∞ (fun z => rot i z a b) y := fun i y a b => by
    simp only [rot, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ =>
      (((contDiff_axisRotation a k).comp (φ i).contDiff).contDiffAt).mul
        ((hΨ i (|y 2| + 1)).contDiffAt_collarMatrix he₁ (hmem y) k b)
  have hgs : ∀ i y a b, ContDiffAt ℝ ∞ (fun z => g i z a b) y := fun i y a b => by
    by_cases h : y 2 < 1 / 2
    · refine (contDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage (continuous_apply 2)).mem_nhds h] with z hz
      rw [hg1 i z hz]
    · refine (hrots i y a b).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds
        (show -(1 / 2) < y 2 by linarith [not_lt.1 h])] with z hz
      rw [hgrot i z hz]
  have hgp : ∀ i y, ∀ l ∈ L i, g i (y + l) = g i y := fun i y l hl => by
    have h2 : (y + l) 2 = y 2 := by simp [(hΨ i 1).horizontal l hl]
    obtain ⟨n, hn⟩ := (hφ i).angle_period l hl
    simp only [g, rot, h2, map_add, hn, axisRotation_add_int_mul_two_pi,
      (hΨ i _).collarMatrix_add he₁ hl (hmem y)]
  have hgd : ∀ i y, 0 < (g i y).det := fun i y => by
    have hne : ∀ z, (g i z).det ≠ 0 := fun z => by
      by_cases h : z 2 < 1 / 2
      · simp [hg1 i z h]
      · rw [hgrot i z (by linarith [not_lt.1 h]), Matrix.det_mul]
        refine mul_ne_zero ?_ ((hΨ i _).det_collarMatrix_ne_zero he₁ (hmem z))
        simp [axisRotation_eq, Matrix.det_fin_three, ← sq]
    have hc : Continuous fun z => (g i z).det := by
      have h : ∀ a b, Continuous fun z => g i z a b := fun a b =>
        continuous_iff_continuousAt.2 fun z => (hgs i z a b).continuousAt
      simp only [Matrix.det_fin_three]
      fun_prop
    refine (hne y).lt_or_gt.resolve_left fun h => ?_
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ y)
      (mem_univ (0 : Fin 3 → ℝ)) hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, by simp [hg1 i 0 (by norm_num)]⟩)
    exact hne z hz
  let G : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if h : ∃ i y, Ψ i y = x then g h.choose h.choose_spec.choose else 1
  have hGin : ∀ i y, G (Ψ i y) = g i y := fun i y => by
    have h : ∃ k z, Ψ k z = Ψ i y := ⟨i, y, rfl⟩
    have hk : h.choose = i := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨_, h.choose_spec.choose_spec⟩ ⟨y, rfl⟩
    have key : ∀ k z, k = i → Ψ k z = Ψ i y → g k z = g i y := fun k z hk hz => by
      subst hk
      simpa using hgp k y _ (heq k y z hz.symm)
    simp only [G, dif_pos h]
    exact key _ _ hk h.choose_spec.choose_spec
  have hGout : ∀ x, (∀ i, x ∉ Ψ i '' {y | 0 ≤ y 2}) → G x = 1 := fun x hx => by
    by_cases h : ∃ i y, Ψ i y = x
    · obtain ⟨i, y, rfl⟩ := h
      rw [hGin, hg1 i y]
      by_contra hy
      exact hx i ⟨y, show 0 ≤ y 2 by linarith [not_lt.1 hy], rfl⟩
    · exact dif_neg h
  have hGs : ∀ a b, ContMDiff I 𝓘(ℝ) ∞ fun x => G x a b := fun a b x => by
    by_cases h : ∃ i y, Ψ i y = x
    · obtain ⟨i, y, rfl⟩ := h
      have hc := hΨ i (|y 2| + 1)
      have hper : ∀ z ∈ slab (|y 2| + 1), ∀ l ∈ L i, g i (z + l) a b = g i z a b :=
        fun z _ l hl => by rw [hgp i z l hl]
      refine (hc.contMDiffAt_collarExtend (d := fun _ => (0 : ℝ)) hper
        (fun z _ => hgs i z a b) (hmem y)).congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpen_image.mem_nhds (mem_image_of_mem _ (hmem y))] with z hz
      obtain ⟨v, hv, rfl⟩ := hz
      rw [hGin, hc.collarExtend_apply hper hv]
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.2 fun i => (hclosed i).isOpen_compl.mem_nhds
        (fun ⟨y, _, hy⟩ => h ⟨i, y, hy⟩)] with z hz
      rw [hGout z hz]
  have hGd : ∀ x, 0 < (G x).det := fun x => by
    by_cases h : ∃ i y, Ψ i y = x
    · obtain ⟨i, y, rfl⟩ := h
      rw [hGin]
      exact hgd i y
    · simp [G, dif_neg h]
  refine ⟨_, isLocalFrameOn_sum_smul he₁ hGs fun x => (hGd x).ne'.isUnit, fun x => ?_,
    fun x hx j => by simp [hGout x hx, Matrix.one_apply], fun i y hy j => ?_⟩
  · rw [frameMatrix_eq_of_forall_eq_sum_smul he₁ (A := G x) fun j => rfl]
    exact hGd x
  · have hG : G (Ψ i y) = axisRotation (φ i y) * collarMatrix he₁ (Ψ i) y :=
      (hGin i y).trans (hgrot i y hy)
    simp only [hG, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, IsTorusCollar.sum_collarMatrix_smul]

/-- **Frames adapted to ends exist**, positive for a given frame and equal to it behind the
ends. -/
theorem exists_isAdaptedFrame_end (hΨ : ∀ i ℓ, IsTorusCollar I (Ψ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Ψ i)) (range (Ψ j)))
    (hclosed : ∀ i, IsClosed (Ψ i '' {y | 0 ≤ y 2})) (he : IsLocalFrameOn I E ∞ e univ)
    (hpos : ∀ i, ∀ y ∈ slab 1, 0 < (collarMatrix he (Ψ i) y).det) :
    ∃ (e' : Fin 3 → (x : M) → TangentSpace I x) (_ : IsLocalFrameOn I E ∞ e' univ),
      (∀ x, 0 < (frameMatrix he e' x).det) ∧
      (∀ x, (∀ i, x ∉ Ψ i '' {y | -1 ≤ y 2}) → ∀ j, e' j x = e j x) ∧
      ∀ i, ∃ φ : (Fin 3 → ℝ) →L[ℝ] ℝ, φ (Pi.single 2 1) = 0 ∧
        (∀ l ∈ L i, ∃ n : ℤ, φ l = n * (2 * Real.pi)) ∧
        ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → ∀ j, (e' j (Ψ i y) : E) =
          ∑ k, axisRotation (φ y) j k •
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Ψ i) y (Pi.single k 1) : E) := by
  obtain ⟨e₁, he₁, hp₁, hout₁, had⟩ := exists_isAdaptedFrame (fun _ : ι => one_pos)
    (fun i => hΨ i 1) (fun i j hij => (hdisj hij).mono (image_subset_range _ _)
      (image_subset_range _ _)) he hpos
  choose φ hφ using had
  obtain ⟨e', he', hp', hout', hend⟩ := exists_isAdaptedFrame_extend hΨ hdisj hclosed he₁ hφ
  refine ⟨e', he', fun x => ?_, fun x hx j => ?_,
    fun i => ⟨φ i, (hφ i).angle_across, (hφ i).angle_period, hend i⟩⟩
  · have h1 : ∀ k, e₁ k x = ∑ m, frameMatrix he e₁ x k m • e m x := fun k => by
      conv_lhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr (e₁ k x)]
      simp [frameMatrix, IsLocalFrameOn.coeff]
    have h2 : ∀ j, e' j x = ∑ k, frameMatrix he₁ e' x j k • e₁ k x := fun j => by
      conv_lhs => rw [← (he₁.toBasisAt (mem_univ x)).sum_repr (e' j x)]
      simp [frameMatrix, IsLocalFrameOn.coeff]
    rw [frameMatrix_eq_of_forall_eq_sum_smul he
      (A := frameMatrix he₁ e' x * frameMatrix he e₁ x) fun j => ?_, Matrix.det_mul]
    · exact mul_pos (hp' x) (hp₁ x)
    · rw [h2 j]
      simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← h1]
  · rw [hout' x fun i hi => hx i (image_mono (fun y hy => by
      rw [mem_ofPred_eq] at hy ⊢
      linarith) hi)]
    exact hout₁ x (fun i hi => hx i (image_mono (fun y hy => by
      rw [mem_ofPred_eq] at hy ⊢
      linarith [abs_le.1 hy]) hi)) j

end SeibergWitten.Cylinder
