import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Narrowing the tube of axis-parallel runs

A monotone map of the line that fixes the integers and narrows the intervals of half width `1 / 8`
about them to a smaller half width, applied to every coordinate, narrows the tube of axis-parallel
runs to the tube of the smaller width, since both are unions of boxes with corners next to integer
points.

## Main results

* `Canon.RunTube.exists_homeomorph_narrow`
-/

noncomputable section

open Set Filter Topology

namespace Canon.RunTube

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ε : ℝ}

/-- The narrowing of the unit interval, linear on three pieces. -/
private def unitNarrow (ε t : ℝ) : ℝ :=
  min (max (8 * ε * t) (ε + 4 / 3 * (1 - 2 * ε) * (t - 1 / 8))) (1 - 8 * ε * (1 - t))

/-- The narrowing of the line. -/
private def lineNarrow (ε x : ℝ) : ℝ := ⌊x⌋ + unitNarrow ε (Int.fract x)

private theorem strictMono_unitNarrow (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    StrictMono (unitNarrow ε) := fun s t h => by
  have h1 : 8 * ε * s < 8 * ε * t := mul_lt_mul_of_pos_left h (by linarith)
  exact min_lt_min (max_lt_max h1 (by nlinarith)) (by linarith)

private theorem unitNarrow_values (hε' : ε ≤ 1 / 8) :
    unitNarrow ε 0 = 0 ∧ unitNarrow ε (1 / 8) = ε ∧ unitNarrow ε (7 / 8) = 1 - ε ∧
      unitNarrow ε 1 = 1 := by
  simp only [unitNarrow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · exact Or.inr (by linarith)

private theorem lineNarrow_intCast_add (n : ℤ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    lineNarrow ε (n + t) = n + unitNarrow ε t := by
  simp [lineNarrow, Int.fract_eq_self.2 ht, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ht]

private theorem strictMono_lineNarrow (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    StrictMono (lineNarrow ε) := fun x y h => by
  obtain ⟨h0, -, -, h1⟩ := unitNarrow_values hε'
  have hm := strictMono_unitNarrow hε hε'
  rcases (Int.floor_mono h.le).lt_or_eq with hlt | heq
  · have e1 : unitNarrow ε (Int.fract x) < 1 := h1 ▸ hm (Int.fract_lt_one x)
    have e2 : 0 ≤ unitNarrow ε (Int.fract y) := h0 ▸ hm.monotone (Int.fract_nonneg y)
    have e3 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hlt
    simp only [lineNarrow]
    linarith
  · simp only [lineNarrow, heq, add_lt_add_iff_left]
    refine hm ?_
    rw [Int.fract, Int.fract, heq]
    linarith

/-- The narrowing of the line as a homeomorphism. -/
private theorem exists_homeomorph_line (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧
      ∀ n : ℤ, φ (n - 1 / 8) = n - ε ∧ φ (n + 1 / 8) = n + ε := by
  obtain ⟨h0, hlo, hhi, h1⟩ := unitNarrow_values hε'
  have hm := strictMono_unitNarrow hε hε'
  have hc : Continuous (lineNarrow ε) := by
    have hg : ContinuousOn (fun t => unitNarrow ε t - t) (Icc 0 1) := by
      unfold unitNarrow; fun_prop
    refine (continuous_id.add (hg.comp_fract'' (by simp [h0, h1]))).congr fun x => ?_
    simp only [Pi.add_apply, lineNarrow, Function.comp_apply, id]
    linarith [Int.floor_add_fract x]
  have hb : ∀ x, x - 1 ≤ lineNarrow ε x ∧ lineNarrow ε x ≤ x + 1 := fun x => by
    have e1 : unitNarrow ε (Int.fract x) ≤ 1 := h1 ▸ hm.monotone (Int.fract_lt_one x).le
    have e2 : 0 ≤ unitNarrow ε (Int.fract x) := h0 ▸ hm.monotone (Int.fract_nonneg x)
    simp only [lineNarrow]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have hs : Function.Surjective (lineNarrow ε) := hc.surjective
    (tendsto_atTop_mono (fun x => (hb x).1) (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    (tendsto_atBot_mono (fun x => (hb x).2) (tendsto_atBot_add_const_right _ 1 tendsto_id))
  refine ⟨(StrictMono.orderIsoOfSurjective _ (strictMono_lineNarrow hε hε') hs).toHomeomorph,
    strictMono_lineNarrow hε hε', fun n => ⟨?_, ?_⟩⟩
  · show lineNarrow ε (n - 1 / 8) = n - ε
    rw [show (n : ℝ) - 1 / 8 = ((n - 1 : ℤ) : ℝ) + 7 / 8 by push_cast; ring,
      lineNarrow_intCast_add _ ⟨by norm_num, by norm_num⟩, hhi]
    push_cast
    ring
  · show lineNarrow ε (n + 1 / 8) = n + ε
    rw [lineNarrow_intCast_add _ ⟨by norm_num, by norm_num⟩, hlo]

/-- The points near an axis-parallel run in every coordinate form a box. -/
theorem exists_near_segment_iff {r : Run} (hr : IsAxisParallel r) (hε : 0 < ε) (x : E) :
    (∃ q ∈ segment ℝ (spacePoint r.1) (spacePoint r.2), ∀ i, |x i - q i| < ε) ↔
      ∀ i, min (spacePoint r.1 i) (spacePoint r.2 i) - ε < x i ∧
        x i < max (spacePoint r.1 i) (spacePoint r.2 i) + ε := by
  set a := spacePoint r.1 with ha
  set b := spacePoint r.2 with hb
  constructor
  · rintro ⟨q, ⟨s, t, hs, ht, hst, rfl⟩, hq⟩ i
    have h := abs_lt.1 (hq i)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    have e : s * min (a i) (b i) + t * min (a i) (b i) = min (a i) (b i) := by
      rw [← add_mul, hst, one_mul]
    have e' : s * max (a i) (b i) + t * max (a i) (b i) = max (a i) (b i) := by
      rw [← add_mul, hst, one_mul]
    constructor <;>
      nlinarith [min_le_left (a i) (b i), min_le_right (a i) (b i), le_max_left (a i) (b i),
        le_max_right (a i) (b i)]
  · intro h
    obtain ⟨l, hl⟩ : ∃ l, ∀ i ≠ l, a i = b i := by
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨2, fun i hi => by fin_cases i <;> simp_all [spacePoint]⟩,
        ⟨1, fun i hi => by fin_cases i <;> simp_all [spacePoint]⟩,
        ⟨0, fun i hi => by fin_cases i <;> simp_all [spacePoint]⟩]
    set c := max (min (a l) (b l)) (min (max (a l) (b l)) (x l))
    have hc : c ∈ segment ℝ (a l) (b l) := by
      rw [segment_eq_uIcc]
      exact ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    obtain ⟨s, t, hs, ht, hst, hc'⟩ := hc
    refine ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := h i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc' ⊢
    by_cases hi : i = l
    · subst hi
      rw [hc', abs_lt]
      constructor <;>
        (simp only [c, max_def, min_def] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> linarith)
    · rw [hl i hi, ← add_mul, hst, one_mul, abs_lt]
      rw [hl i hi, min_self, max_self] at *
      constructor <;> linarith

/-- A homeomorphism of the three-sphere narrows the tube of axis-parallel runs to any smaller
half width. -/
theorem exists_homeomorph_narrow {R : List Run} (hR : ∀ r ∈ R, IsAxisParallel r) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 8) :
    ∃ H : SphereThree ≃ₜ SphereThree, H '' exterior R =
      (toSphereThree '' {x : E | ∃ q ∈ body R, ∀ i, |x i - q i| < ε})ᶜ := by
  obtain ⟨φ, hm, hφ⟩ := exists_homeomorph_line hε hε'
  let Φ : E ≃ₜ E := (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).trans
    ((Homeomorph.piCongrRight fun _ => φ).trans (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm)
  have hΦ : ∀ x i, Φ x i = φ (x i) := fun x i => rfl
  have hmem : ∀ x, x ∈ tube R ↔ ∃ q ∈ body R, ∀ i, |Φ x i - q i| < ε := fun x => by
    have key : ∀ (η : ℝ) (y : E), (∃ q ∈ body R, ∀ i, |y i - q i| < η) ↔
        ∃ r ∈ R, ∃ q ∈ segment ℝ (spacePoint r.1) (spacePoint r.2), ∀ i, |y i - q i| < η :=
      fun η y => by simp only [body, mem_iUnion₂]; aesop
    rw [tube, mem_ofPred_eq, key, key]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    rw [exists_near_segment_iff (hR r hr) (by norm_num), exists_near_segment_iff (hR r hr) hε]
    refine forall_congr' fun i => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℤ, min (spacePoint r.1 i) (spacePoint r.2 i) = n := by
      fin_cases i <;> exact ⟨_, Int.cast_min.symm⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, max (spacePoint r.1 i) (spacePoint r.2 i) = N := by
      fin_cases i <;> exact ⟨_, Int.cast_max.symm⟩
    rw [hn, hN, ← (hφ n).1, ← (hφ N).2, hΦ, hm.lt_iff_lt, hm.lt_iff_lt]
  let e : OnePoint E ≃ₜ SphereThree := OnePoint.equivOfIsEmbeddingOfRangeEq
    SphereThree.northPole toSphereThree isOpenEmbedding_toSphereThree.isEmbedding
    range_toSphereThree
  let H : SphereThree ≃ₜ SphereThree := e.symm.trans (Φ.onePointCongr.trans e)
  have hH : ∀ x, H (toSphereThree x) = toSphereThree (Φ x) := fun x => by
    have he : ∀ y : E, e y = toSphereThree y := fun y => rfl
    simp [H, ← he, e.symm_apply_apply]
  refine ⟨H, ?_⟩
  rw [exterior, image_compl_eq H.bijective, ← image_comp,
    show H ∘ toSphereThree = toSphereThree ∘ Φ from funext hH, image_comp]
  congr 2
  ext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  rw [Φ.injective.mem_set_image, mem_ofPred_eq, hmem]

end Canon.RunTube

end
