import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Linear maps of tubes and functions prescribed on bands

An affine map of the parameters of a tube about the ring of a saddle which keeps or reverses each
of them is induced by a linear map commuting with the linear field. Periodic functions given on
disjoint bands are, near the cores, restrictions of one smooth function.

## Main results

* `exists_linearEquiv_saddleTube`;
* `exists_contMDiff_eq_on_bands`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The map turning the plane `y₀ = 0` by the angle `α`, after reversing it if `a = -1`, and
scaling it by `k` and the axis by `k₀`. -/
def saddleTurn (a α k k₀ : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2
    ![k₀ * y 0, k * (cos α * y 1 - a * sin α * y 2), k * (sin α * y 1 + a * cos α * y 2)]
  map_add' y z := by ext l; fin_cases l <;> simp <;> ring
  map_smul' t y := by ext l; fin_cases l <;> simp <;> ring

/-- An affine map of the parameters of tubes about rings is induced by a linear map commuting
with the linear field. -/
theorem exists_linearEquiv_saddleTube {r r' η η' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hη : 0 < η)
    (hη' : 0 < η') {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (c : ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ y, L (rateMap 1 y) = rateMap 1 (L y)) ∧
      (∀ y, |L y 0| = η' / η * |y 0| ∧ radialSq (L y) = (r' / r) ^ 2 * radialSq y) ∧
      ∀ p : ℝ × ℝ, L (saddleTube r η p) = saddleTube r' η' (a * p.1 + c, b * p.2) := by
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : |b| = 1 := by rcases hb with rfl | rfl <;> norm_num
  set T := saddleTurn a (2 * π * c) (r' / r) (b * (η' / η))
  have hT0 : ∀ y, |T y 0| = η' / η * |y 0| := fun y => by
    simp [T, saddleTurn, abs_mul, hb2]
    exact .inl (by positivity)
  have hTR : ∀ y, radialSq (T y) = (r' / r) ^ 2 * radialSq y := fun y => by
    simp [T, saddleTurn, radialSq]
    linear_combination (r' / r) ^ 2 * (y 1 ^ 2 + a ^ 2 * y 2 ^ 2) *
      sin_sq_add_cos_sq (2 * π * c) + (r' / r) ^ 2 * y 2 ^ 2 * ha2
  have hinj : Injective T := (injective_iff_map_eq_zero T).2 fun y hy => by
    have h0 := hT0 y
    have hR := hTR y
    rw [hy] at h0 hR
    simp [radialSq, hη.ne', hη'.ne', hr.ne', hr'.ne'] at h0 hR
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hR
    ext l
    fin_cases l
    · simpa using h0
    · simpa using h1
    · simpa using h2
  refine ⟨(LinearEquiv.ofInjectiveEndo T hinj).toContinuousLinearEquiv,
    fun y => ?_, fun y => ⟨hT0 y, hTR y⟩, fun p => ?_⟩
  · change T (rateMap 1 y) = rateMap 1 (T y)
    ext l
    fin_cases l <;> simp [T, saddleTurn, rateMap, morseSign]
  · change T (saddleTube r η p) = saddleTube r' η' (a * p.1 + c, b * p.2)
    have e : 2 * π * (a * p.1 + c) = a * (2 * π * p.1) + 2 * π * c := by ring
    have hcs : cos (2 * π * (a * p.1 + c)) =
          cos (2 * π * c) * cos (2 * π * p.1) - a * sin (2 * π * c) * sin (2 * π * p.1) ∧
        sin (2 * π * (a * p.1 + c)) =
          sin (2 * π * c) * cos (2 * π * p.1) + a * cos (2 * π * c) * sin (2 * π * p.1) := by
      rw [e, cos_add, sin_add]
      rcases ha with rfl | rfl <;> constructor <;>
        simp only [one_mul, neg_mul, cos_neg, sin_neg] <;> ring
    simp only [saddleTube, hcs.1, hcs.2]
    ext l
    fin_cases l
    · rcases hb with rfl | rfl <;> simp [T, saddleTurn, arctan_neg] <;> field_simp
    all_goals
      simp [T, saddleTurn]
      field_simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]

/-- A periodic function vanishing off a narrower strip extends by zero from a band. -/
theorem contMDiff_extend_band {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {f : ℝ × ℝ → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f) (hper : ∀ x s, f (x + 1, s) = f (x, s)) {R : ℝ}
    (hR : ∀ x s, R < |s| → f (x, s) = 0) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (extend e f fun _ => 0) := by
  have hval : ∀ q, extend e f (fun _ => 0) (e q) = f q := fun q =>
    (he.factorsThrough (apply_add_int_of_periodic hper)).extend_apply _ q
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have hl := he.isLocalDiffeomorph q
    refine (hl.contMDiffAt_comp_iff_o).1 (hf.contMDiffAt.congr_of_eventuallyEq ?_)
    exact .of_forall fun p => hval p
  · have hK : IsCompact (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)) :=
      (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hx ⟨p, e⟩] with y hy
    by_cases hyr : y ∈ range e
    · obtain ⟨⟨u, s⟩, rfl⟩ := hyr
      rw [hval]
      by_contra h
      have hs : |s| ≤ R := not_lt.1 fun hs => h (hR u s hs)
      exact hy ⟨(Int.fract u, s), ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, abs_le.1 hs⟩, by
        rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]⟩
    · exact extend_apply' _ _ _ hyr

/-- Periodic functions on disjoint bands are, near the cores, restrictions of one smooth
function. -/
theorem exists_contMDiff_eq_on_bands {ι : Type*} [Finite ι] {e : ι → ℝ × ℝ → F}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hper : ∀ i x s, f i (x + 1, s) = f i (x, s)) :
    ∃ δ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ ∧ ∀ i x s, |s| < 1 → δ (e i (x, s)) = f i (x, s) := by
  cases nonempty_fintype ι
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : ι → ℝ × ℝ → ℝ := fun i q => χ q.2 * f i q
  have hg : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (extend (e i) (g i) fun _ => 0) := fun i =>
    contMDiff_extend_band (he i) ((χ.contDiff.comp contDiff_snd).mul (hf i)).contMDiff
      (fun x s => by simp only [g, hper]) (R := 2) fun x s hs => by
        simp only [g]
        rw [χ.zero_of_le_dist (by rw [dist_zero_right, norm_eq_abs]; exact hs.le), zero_mul]
  refine ⟨fun z => ∑ i, extend (e i) (g i) (fun _ => 0) z,
    contMDiff_finsetSum fun i _ => hg i, fun i x s hs => ?_⟩
  change ∑ j, extend (e j) (g j) (fun _ => 0) (e i (x, s)) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj =>
      extend_apply' (f := e j) (g j) (fun _ => (0 : ℝ)) _
        fun h => disjoint_left.1 (hd hj) h (mem_range_self _)),
    ((he i).factorsThrough
      (apply_add_int_of_periodic fun x s => by simp only [g, hper])).extend_apply]
  simp only [g]
  rw [χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, norm_eq_abs]; exact hs.le), one_mul]

end Canon
