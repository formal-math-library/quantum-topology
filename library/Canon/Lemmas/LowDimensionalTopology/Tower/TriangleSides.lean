/-
The two sides of an inner triangle of a complex in space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The two sides of an inner triangle

The signed volume of four points of space changes sign as the orientation of a face changes.  In a
complex whose union is `P`, a triangle that is not in the frontier of `P` is a face of exactly two
tetrahedra, with their other vertices on opposite sides of its plane.

## Main definitions

* `LowDimensionalTopology.Tower.sideValue`: the signed volume over a triangle.

## Main results

* `LowDimensionalTopology.Tower.sideValue_succAbove`: the faces of a tetrahedron.
* `LowDimensionalTopology.Tower.exists_two_sides`: the two tetrahedra at an inner triangle.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Six times the signed volume of the tetrahedron on the triangle `u` and the point `w`. -/
def sideValue (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det (Matrix.of ![⇑(u 1 - u 0), ⇑(u 2 - u 0), ⇑(w - u 0)])

/-- The signed volume written out. -/
theorem sideValue_eq (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) :
    sideValue u w =
      (u 1 0 - u 0 0) * ((u 2 1 - u 0 1) * (w 2 - u 0 2) - (u 2 2 - u 0 2) * (w 1 - u 0 1))
      - (u 1 1 - u 0 1) * ((u 2 0 - u 0 0) * (w 2 - u 0 2) - (u 2 2 - u 0 2) * (w 0 - u 0 0))
      + (u 1 2 - u 0 2) * ((u 2 0 - u 0 0) * (w 1 - u 0 1) - (u 2 1 - u 0 1) * (w 0 - u 0 0)) := by
  simp [sideValue, Matrix.det_fin_three]
  ring

/-- The signed volume is affine in the point. -/
theorem sideValue_combination {ι : Type*} [Fintype ι] (u : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (a : ι → ℝ) (ha : ∑ i, a i = 1) (p : ι → EuclideanSpace ℝ (Fin 3)) :
    sideValue u (∑ i, a i • p i) = ∑ i, a i * sideValue u (p i) := by
  have hco : ∀ k, (∑ i, a i • p i) k - u 0 k = ∑ i, a i * (p i k - u 0 k) := fun k => by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha]
  simp only [sideValue_eq, hco, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The corners of the triangle are on its plane. -/
theorem sideValue_self (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    sideValue u (u k) = 0 := by
  fin_cases k <;> simp [sideValue_eq] <;> ring

/-- A point on the plane of the corners has no volume. -/
theorem sideValue_eq_zero_of_mem_hull {u : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ convexHull ℝ (range u)) : sideValue u z = 0 := by
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, a, -, ha, rfl⟩ := hz
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha, ← Finset.sum_coe_sort,
    sideValue_combination u (fun i : s => a i) (by rw [Finset.sum_coe_sort]; exact ha)]
  simp [sideValue_self]

/-- The face opposite a corner of a tetrahedron, up to the sign of the corner. -/
theorem sideValue_succAbove (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    sideValue (v ∘ i.succAbove) (v i) =
      -(-1 : ℝ) ^ (i : ℕ) * sideValue (v ∘ Fin.castSucc) (v 3) := by
  fin_cases i <;> simp [sideValue_eq, Fin.succAbove, Function.comp] <;> ring

/-- An independent point has volume. -/
theorem sideValue_ne_zero {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v) :
    sideValue (v ∘ Fin.castSucc) (v 3) ≠ 0 := by
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).1 hv
  let f : Fin 3 → {x : Fin 4 // x ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  have e : (fun x : {x : Fin 4 // x ≠ 0} => v x -ᵥ v 0) ∘ f =
      ![v 1 - v 0, v 2 - v 0, v 3 - v 0] := by
    funext k
    fin_cases k <;> rfl
  have h3 := hl.comp f (by decide)
  rw [e] at h3
  have h3' := h3.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
  have e' : ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![v 1 - v 0, v 2 - v 0, v 3 - v 0] =
      (Matrix.of ![⇑(v 1 - v 0), ⇑(v 2 - v 0), ⇑(v 3 - v 0)]).row := by
    funext k
    fin_cases k <;> rfl
  have hM : LinearIndependent ℝ
      (Matrix.of ![⇑(v 1 - v 0), ⇑(v 2 - v 0), ⇑(v 3 - v 0)]).row := e' ▸ h3'
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hM)).ne_zero

/-- The centre of a triangle is in its hull. -/
theorem centre_mem_hull (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ convexHull ℝ (range u) :=
  mem_convexHull_of_exists_fintype (fun _ => 3⁻¹) u (fun _ => by norm_num) (by simp)
    (fun i => mem_range_self i) (by simp [Fin.sum_univ_three, smul_add])

/-- The corners of a triangle and a fourth point. -/
theorem range_corners (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    range ![u 0, u 1, u 2, p] = insert p (range u) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]
  tauto

/-- The ordered corners of an independent tetrahedron are independent. -/
theorem affineIndependent_corners {u : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hu : Function.Injective u) {U : Finset (EuclideanSpace ℝ (Fin 3))}
    (hU : (U : Set _) = range u) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ U)
    (hs : AffineIndependent ℝ ((↑) : ↥(insert p U) → EuclideanSpace ℝ (Fin 3))) :
    AffineIndependent ℝ ![u 0, u 1, u 2, p] := by
  have hmem : ∀ i, ![u 0, u 1, u 2, p] i ∈ insert p U := fun i => by
    rw [← Finset.mem_coe, Finset.coe_insert, hU, ← range_corners]
    exact mem_range_self i
  have hinj : Function.Injective ![u 0, u 1, u 2, p] := by
    have hk : ∀ k, u k ≠ p := fun k hk => hp (Finset.mem_coe.1 (hU ▸ hk ▸ mem_range_self k))
    have e : ![u 0, u 1, u 2, p] = Fin.snoc u p := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact Fin.snoc_injective_iff.2 ⟨hu, fun ⟨k, h⟩ => hk k h⟩
  generalize ![u 0, u 1, u 2, p] = v at hmem hinj ⊢
  generalize insert p U = A at hs hmem
  let f : Fin 4 ↪ A := ⟨fun i => ⟨v i, hmem i⟩, fun i j h => hinj (congrArg Subtype.val h)⟩
  have h := hs.comp_embedding f
  exact h

variable {P : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}

/-- A coface of a triangle contains the points near its centre on the side of its apex. -/
theorem exists_segment_mem_hull {u : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {w w' : EuclideanSpace ℝ (Fin 3)} (hind : AffineIndependent ℝ ![u 0, u 1, u 2, w])
    (hw : 0 < sideValue u w' * sideValue u w) :
    ∃ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap ((3 : ℝ)⁻¹ • (u 0 + u 1 + u 2)) w' t ∈
      convexHull ℝ (range ![u 0, u 1, u 2, w]) := by
  set p := ![u 0, u 1, u 2, w] with hp
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨p, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩
  set a : Fin 4 → ℝ := fun i => b.coord i w' with ha
  have hsum : ∑ i, a i = 1 := b.sum_coord_apply_eq_one w'
  have hw' : ∑ i, a i • p i = w' := b.linear_combination_coord_eq_self w'
  have h3 : 0 < a 3 := by
    have e := sideValue_combination u a hsum p
    rw [hw'] at e
    simp [hp, Fin.sum_univ_four, sideValue_self] at e
    rw [e] at hw
    nlinarith [mul_self_nonneg (sideValue u w)]
  obtain ⟨t, ht, hta⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, ∀ i, t * |a i| ≤ (1 - t) / 3 := by
    set D := 4 + 3 * ∑ i, |a i| with hDdef
    have hD : 4 ≤ D := le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg (a i)))
    refine ⟨1 / D, ⟨one_div_pos.2 (by linarith), ?_⟩, fun i => ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · have hi : |a i| ≤ ∑ i, |a i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_univ i)
      have key : 1 / D * (3 * |a i| + 1) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by linarith)]
        linarith
      linarith
  refine ⟨t, ht, mem_convexHull_of_exists_fintype
    (fun i => (1 - t) * ![3⁻¹, 3⁻¹, 3⁻¹, 0] i + t * a i) p (fun i => ?_) ?_
    (fun i => mem_range_self i) ?_⟩
  · have := hta i
    have habs := neg_abs_le (a i)
    have ht0 := ht.1
    fin_cases i <;> simp at * <;> nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    simp [Fin.sum_univ_four]
    ring
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hw']
    simp [AffineMap.lineMap_apply_module, hp, Fin.sum_univ_four, smul_add, add_assoc]

/-- A set of points whose hull has the centre of an independent triangle holds its corners. -/
theorem range_subset_of_centre_mem {u : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hu : AffineIndependent ℝ u) {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ range u)
    (hy : (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ convexHull ℝ A) : range u ⊆ A := by
  rintro _ ⟨k, rfl⟩
  by_contra hk
  classical
  have hsub : A ⊆ ((Finset.univ.erase k).image u : Finset _) := fun z hz => by
    obtain ⟨i, rfl⟩ := hA hz
    simpa using ⟨i, fun h => hk (h ▸ hz), rfl⟩
  have hy' := convexHull_mono hsub hy
  rw [Finset.mem_convexHull'] at hy'
  obtain ⟨a, -, ha1, ha⟩ := hy'
  rw [Finset.sum_image hu.injective.injOn] at ha ha1
  obtain ⟨w, hw, hc⟩ : ∃ w : Fin 3 → ℝ, (∑ i, w i = 1 ∧ w k = 0) ∧
      ∑ i, w i • u i = (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) := by
    refine ⟨fun i => if i = k then 0 else a (u i), ⟨?_, if_pos rfl⟩, ?_⟩
    · rw [← ha1, ← Finset.sum_erase (Finset.univ) (a := k) (by simp)]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
    · rw [← ha, ← Finset.sum_erase (Finset.univ) (a := k) (by simp)]
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have h := affineIndependent_iff.1 hu Finset.univ (fun i => w i - 3⁻¹)
    (by simp [Finset.sum_sub_distrib, hw.1]) (by
      simp [sub_smul, Finset.sum_sub_distrib, hc, Fin.sum_univ_three, smul_add])
    k (Finset.mem_univ k)
  simp [hw.2] at h

/-- Some tetrahedron at an inner triangle has its apex on the side of a given point. -/
theorem exists_coface_side
    (hT : ∀ s ∈ T, s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : AffineIndependent ℝ u)
    {U : Finset (EuclideanSpace ℝ (Fin 3))} (hU : (U : Set _) = range u) (hUT : U ∈ T)
    (hy : (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ interior P) {d : EuclideanSpace ℝ (Fin 3)}
    (hd : sideValue u d ≠ 0) :
    ∃ p, p ∉ U ∧ insert p U ∈ T ∧ 0 < sideValue u p * sideValue u d := by
  classical
  set y := (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) with hydef
  have hyU : y ∈ convexHull ℝ (range u) := centre_mem_hull u
  -- points on the side of `d` tend to the centre inside one simplex
  have htend : Filter.Tendsto (fun n : ℕ => AffineMap.lineMap y d (1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds y) := by
    have hc : Continuous (AffineMap.lineMap y d : ℝ →ᵃ[ℝ] _) := AffineMap.lineMap_continuous
    have h := hc.tendsto (0 : ℝ)
    rw [AffineMap.lineMap_apply_zero] at h
    exact h.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ∃ s ∈ T,
      AffineMap.lineMap y d (1 / ((n : ℝ) + 1)) ∈ convexHull ℝ (s : Set _) :=
    (htend.eventually (mem_interior_iff_mem_nhds.1 hy)).mono fun n hn => by
      obtain ⟨s, hs, hmem⟩ := mem_iUnion₂.1 (hP ▸ hn :)
      exact ⟨s, hs, hmem⟩
  obtain ⟨s, hs, hfreq⟩ : ∃ s ∈ T, ∃ᶠ n : ℕ in Filter.atTop,
      AffineMap.lineMap y d (1 / ((n : ℝ) + 1)) ∈ convexHull ℝ (s : Set _) := by
    by_contra hcon
    simp only [not_exists, not_and, Filter.not_frequently] at hcon
    obtain ⟨n, hn, hno⟩ := (hev.and ((Finset.eventually_all T).2 hcon)).exists
    obtain ⟨s, hs, hmem⟩ := hn
    exact hno s hs hmem
  have hys : y ∈ convexHull ℝ (s : Set _) :=
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed.mem_of_frequently_of_tendsto hfreq htend
  have hus : range u ⊆ (s : Set _) := (range_subset_of_centre_mem hu
    (A := (s : Set _) ∩ U) (hU ▸ inter_subset_right)
    (hint s hs U hUT ⟨hys, hU ▸ hyU⟩)).trans inter_subset_left
  obtain ⟨n, hn⟩ := hfreq.exists
  set q := AffineMap.lineMap y d (1 / ((n : ℝ) + 1)) with hq
  have hsign : 0 < sideValue u q * sideValue u d := by
    have e : q = ∑ i, ![1 - 1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1)] i • ![y, d] i := by
      simp [hq, AffineMap.lineMap_apply_module]
    rw [e, sideValue_combination u _ (by simp) _]
    simp [sideValue_eq_zero_of_mem_hull hyU]
    have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith [mul_self_pos.2 hd]
  obtain ⟨p, hps, hp⟩ : ∃ p ∈ s, 0 < sideValue u p * sideValue u d := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    rw [Finset.mem_convexHull'] at hn
    obtain ⟨a, ha0, ha1, haq⟩ := hn
    rw [← haq, ← Finset.sum_coe_sort, sideValue_combination u (fun i : s => a i)
      (by rw [Finset.sum_coe_sort]; exact ha1), Finset.sum_mul] at hsign
    refine absurd hsign (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (ha0 _ i.2) (hcon _ i.2)
  have hpU : p ∉ U := fun h => by
    obtain ⟨k, rfl⟩ : p ∈ range u := hU ▸ h
    simp [sideValue_self] at hp
  refine ⟨p, hpU, ?_, hp⟩
  have hcard : U.card = 3 := by
    rw [show U = Finset.univ.image u by ext z; simp [← Finset.mem_coe, hU],
      Finset.card_image_of_injective _ hu.injective]
    simp
  have hsub : insert p U ⊆ s :=
    Finset.insert_subset hps fun z hz => hus (hU ▸ Finset.mem_coe.2 hz)
  have : insert p U = s := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_insert_of_notMem hpU, hcard]
    exact (hT s hs).1)
  exact this ▸ hs

/-- Two tetrahedra at a triangle with apexes on one side are one. -/
theorem eq_of_sideValue_pos
    (hT : ∀ s ∈ T, s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : AffineIndependent ℝ u)
    {U : Finset (EuclideanSpace ℝ (Fin 3))} (hU : (U : Set _) = range u)
    {p p' : EuclideanSpace ℝ (Fin 3)} (hpU : p ∉ U) (hp : insert p U ∈ T)
    (hp' : insert p' U ∈ T) (hsign : 0 < sideValue u p' * sideValue u p) : p' = p := by
  classical
  by_contra hne
  have hind := affineIndependent_corners hu.injective hU hpU (hT _ hp).2
  obtain ⟨t, ht, hmem⟩ := exists_segment_mem_hull hind hsign
  set y := (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) with hydef
  have hyU : y ∈ convexHull ℝ (U : Set _) := hU ▸ centre_mem_hull u
  rw [range_corners, ← hU, ← Finset.coe_insert] at hmem
  have hmem' : AffineMap.lineMap y p' t ∈ convexHull ℝ ((insert p' U : Finset _) : Set _) :=
    (convex_convexHull ℝ _).lineMap_mem
      (convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)) hyU)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self _ _))) ⟨ht.1.le, ht.2.le⟩
  have hUmem := convexHull_mono (t := range u) (fun z hz => ?_) (hint _ hp _ hp' ⟨hmem, hmem'⟩)
  · have h0 := sideValue_eq_zero_of_mem_hull hUmem
    have e : AffineMap.lineMap y p' t = ∑ i, ![1 - t, t] i • ![y, p'] i := by
      simp [AffineMap.lineMap_apply_module]
    rw [e, sideValue_combination u _ (by simp) _] at h0
    simp [sideValue_eq_zero_of_mem_hull (hU ▸ hyU), ht.1.ne'] at h0
    simp [h0] at hsign
  · obtain ⟨h1, h2⟩ := hz
    rw [← hU]
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 h1) with rfl | h1
    · rcases Finset.mem_insert.1 (Finset.mem_coe.1 h2) with h | h
      exacts [absurd h.symm hne, h]
    · exact h1

/-- **The two sides.**  A triangle not in the frontier is a face of exactly two tetrahedra, whose
other corners are on opposite sides. -/
theorem exists_two_sides
    (hT : ∀ s ∈ T, s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : AffineIndependent ℝ u)
    {U : Finset (EuclideanSpace ℝ (Fin 3))} (hU : (U : Set _) = range u) (hUT : U ∈ T)
    (hy : (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ interior P) :
    ∃ p q, p ∉ U ∧ q ∉ U ∧ insert p U ∈ T ∧ insert q U ∈ T ∧ 0 < sideValue u p ∧
      sideValue u q < 0 ∧ ∀ w ∉ U, insert w U ∈ T → w = p ∨ w = q := by
  classical
  -- some point off the plane
  obtain ⟨w₀, hw₀⟩ : ∃ w, sideValue u w ≠ 0 := by
    obtain ⟨w, hw⟩ : ∃ w, w ∉ affineSpan ℝ (range u) := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have := hu.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (eq_top_iff.2 fun x _ => hcon x)
      simp at this
    refine ⟨w, fun h => sideValue_ne_zero (v := ![u 0, u 1, u 2, w]) ?_ ?_⟩
    · refine AffineIndependent.affineIndependent_of_notMem_span (i := 3) ?_ ?_
      · have he : Function.Injective fun x : {x : Fin 4 // x ≠ 3} =>
            (x.1.castLT (by omega) : Fin 3) :=
          fun x y h => Subtype.ext (Fin.ext (congrArg Fin.val h :))
        refine (congrArg (AffineIndependent ℝ) (funext fun x => ?_)).mp (hu.comp_embedding ⟨_, he⟩)
        obtain ⟨x, hx⟩ := x
        fin_cases x <;> first | rfl | exact absurd rfl hx
      · have himg : ![u 0, u 1, u 2, w] '' {x | x ≠ 3} = range u := by
          ext z
          simp [Fin.exists_fin_succ, eq_comm]
        rw [himg]
        exact hw
    · refine Eq.trans ?_ h
      congr 1
      funext k
      fin_cases k <;> rfl
  set y := (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2)
  have hopp : sideValue u ((2 : ℝ) • y - w₀) = -sideValue u w₀ := by
    have e : (2 : ℝ) • y - w₀ = ∑ i, ![(2 : ℝ), -1] i • ![y, w₀] i := by
      simp [sub_eq_add_neg]
    rw [e, sideValue_combination u _ (by norm_num) _]
    have hy0 : sideValue u y = 0 := sideValue_eq_zero_of_mem_hull (centre_mem_hull u)
    simp [hy0]
  obtain ⟨p₁, hp₁, hT₁, h₁⟩ := exists_coface_side hT hint hP hu hU hUT hy hw₀
  obtain ⟨p₂, hp₂, hT₂, h₂⟩ := exists_coface_side hT hint hP hu hU hUT hy
    (d := (2 : ℝ) • y - w₀) (by rw [hopp]; exact neg_ne_zero.2 hw₀)
  rw [hopp] at h₂
  have huniq : ∀ w ∉ U, insert w U ∈ T → sideValue u w ≠ 0 → w = p₁ ∨ w = p₂ := by
    intro w hw hwT hne
    rcases lt_trichotomy (sideValue u w * sideValue u w₀) 0 with h | h | h
    · refine Or.inr (eq_of_sideValue_pos hT hint hu hU hp₂ hT₂ hwT ?_)
      by_contra hle
      nlinarith [mul_pos_of_neg_of_neg h (show sideValue u p₂ * sideValue u w₀ < 0 by linarith),
        mul_self_nonneg (sideValue u w₀)]
    · exact absurd ((mul_eq_zero.1 h).resolve_right hw₀) hne
    · refine Or.inl (eq_of_sideValue_pos hT hint hu hU hp₁ hT₁ hwT ?_)
      by_contra hle
      nlinarith [mul_pos h h₁, mul_self_nonneg (sideValue u w₀)]
  have hcoface : ∀ w ∉ U, insert w U ∈ T → sideValue u w ≠ 0 := by
    intro w hw hwT h0
    refine sideValue_ne_zero (affineIndependent_corners hu.injective hU hw (hT _ hwT).2) ?_
    refine Eq.trans ?_ h0
    congr 1
    funext k
    fin_cases k <;> rfl
  rcases hw₀.lt_or_gt with hneg | hpos
  · refine ⟨p₂, p₁, hp₂, hp₁, hT₂, hT₁, ?_, ?_, fun w hw hwT =>
      (huniq w hw hwT (hcoface w hw hwT)).symm⟩ <;> nlinarith
  · refine ⟨p₁, p₂, hp₁, hp₂, hT₁, hT₂, ?_, ?_, fun w hw hwT =>
      huniq w hw hwT (hcoface w hw hwT)⟩ <;> nlinarith

end LowDimensionalTopology.Tower

end
