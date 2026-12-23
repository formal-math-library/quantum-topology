import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The singular field of a linear subdivision

Near the boundary of each open simplex of a smooth triangulation both its singular field and that
of a linear subdivision move away from the boundary within the simplex. So the two are homotopic
through fields without zeros off compact parts of the open simplices. In the same way minus the
field of a triangulation and the field of its barycentric subdivision move away from the dual
faces.

## Main results

* `Canon.exists_margin_convex_simplexField`;
* `Canon.exists_margin_convex_neg_simplexField`;
* `Canon.SmoothTriangulation.exists_areHomotopicOn_subdivision`;
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The coordinates of a point of a simplex have squares summing to at least the inverse of the
number of its vertices. -/
theorem one_le_card_mul_sum_sq {W : Type*} [Fintype W] {t : Finset W} {z : W → ℝ}
    (hz : z ∈ closedSimplex t) : 1 ≤ (t.card : ℝ) * ∑ w, z w ^ 2 := by
  have h1 : ∑ w ∈ t, z w = 1 := by
    rw [Finset.sum_subset t.subset_univ fun w _ hw => hz.2 w hw]; exact hz.1.2
  have := sq_sum_le_card_mul_sum_sq (s := t) (f := z)
  rw [h1, one_pow] at this
  exact this.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _) (Nat.cast_nonneg _))

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ > 0, ∀ i, δ ≤ d i := by
  obtain ⟨c, hc⟩ := Finite.exists_le (fun i => (d i)⁻¹)
  refine ⟨(max c 1)⁻¹, by positivity, fun i => ?_⟩
  rw [inv_le_comm₀ (by positivity) (hd i)]
  exact (hc i).trans (le_max_left _ _)

/-- Where a linear function that is nonnegative at the vertices of a simplex is small and
positive, it grows along the field of the simplex. -/
theorem exists_margin_sum_simplexField_pos {W : Type*} [Fintype W] (s : Finset W) (c : W → ℝ)
    (hc : ∀ v ∈ s, 0 ≤ c v) :
    ∃ δ > 0, ∀ y ∈ closedSimplex s, 0 < ∑ v, y v * c v → ∑ v, y v * c v < δ →
      0 < ∑ v, simplexField y v * c v := by
  classical
  set m := (insert 1 ((s.filter fun v => 0 < c v).image c)).min' (Finset.insert_nonempty _ _)
  have hm : 0 < m := (Finset.lt_min'_iff _ _).2 fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | h
    · exact one_pos
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hv).2
  refine ⟨m / ((s.card : ℝ) + 1), by positivity, fun y hy hpos hlt => ?_⟩
  have hy0 : ∀ v, 0 ≤ y v * c v := fun v => by
    by_cases hv : v ∈ s
    · exact mul_nonneg (hy.1.1 v) (hc v hv)
    · simp [hy.2 v hv]
  have hsmall : ∀ v ∈ s, 0 < c v → y v < ∑ j, y j ^ 2 := fun v hv hcv => by
    have hle : m ≤ c v := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hv, hcv⟩)))
    have h3 : y v * m ≤ ∑ w, y w * c w := (mul_le_mul_of_nonneg_left hle (hy.1.1 v)).trans
      (Finset.single_le_sum (fun w _ => hy0 w) (Finset.mem_univ v))
    have h4 : (∑ w, y w * c w) * ((s.card : ℝ) + 1) < m := (lt_div_iff₀ (by positivity)).1 hlt
    have h := one_le_card_mul_sum_sq hy
    have h5 : y v * ((s.card : ℝ) + 1) < 1 := by
      have : y v * ((s.card : ℝ) + 1) * m < 1 * m := by nlinarith [hy.1.1 v]
      exact lt_of_mul_lt_mul_right this hm.le
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun w _ => sq_nonneg (y w)]
  have hterm : ∀ v, 0 ≤ simplexField y v * c v := fun v => by
    by_cases hv : v ∈ s
    · rcases (hc v hv).eq_or_lt with e | e
      · simp [← e]
      · exact mul_nonneg (mul_nonneg (hy.1.1 v) (sub_nonneg.2 (hsmall v hv e).le)) e.le
    · simp [simplexField, hy.2 v hv]
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, y v * c v ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hv' : v ∈ s := by by_contra hn; simp [hy.2 v hn] at hv
  have hyv : 0 < y v := (hy.1.1 v).lt_of_ne' (left_ne_zero_of_mul hv)
  have hcv : 0 < c v := (hc v hv').lt_of_ne' (right_ne_zero_of_mul hv)
  exact (mul_pos (mul_pos hyv (sub_pos.2 (hsmall v hv' hcv))) hcv).trans_le
    (Finset.single_le_sum (fun w _ => hterm w) (Finset.mem_univ v))

/-- Linear images of a simplex with vertices in a simplex lie in it. -/
theorem sum_smul_mem_closedSimplex_of_mem {V V' : Type*} [Fintype V] [Fintype V'] {p : V' → V → ℝ}
    {s' : Finset V'} {s : Finset V} (hp : ∀ v ∈ s', p v ∈ closedSimplex s) {y : V' → ℝ}
    (hy : y ∈ closedSimplex s') : ∑ v, y v • p v ∈ closedSimplex s := by
  refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun v _ => ?_
    by_cases hv : v ∈ s'
    · exact mul_nonneg (hy.1.1 v) ((hp v hv).1.1 w)
    · simp [hy.2 v hv]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, ← hy.1.2]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ s'
    · rw [← Finset.mul_sum, (hp v hv).1.2, mul_one]
    · simp [hy.2 v hv]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ s'
    · simp [(hp v hv).2 w hw]
    · simp [hy.2 v hv]

/-- Inside a simplex, next to a face, the field of a linear subdivision and the field of the
simplex both move away from the face, so no convex combination vanishes there. -/
theorem exists_margin_convex_simplexField {V V' : Type*} [Fintype V] [Fintype V']
    (p : V' → V → ℝ) (s' : Finset V') (s : Finset V) (hp : ∀ v ∈ s', p v ∈ closedSimplex s) :
    ∃ δ > 0, ∀ y ∈ closedSimplex s', ∀ i ∈ s, 0 < (∑ v, y v • p v) i →
      (∑ v, y v • p v) i < δ → ∀ a ∈ Icc (0 : ℝ) 1,
        0 < (1 - a) * simplexField (∑ v, y v • p v) i +
          a * (∑ v, simplexField y v • p v) i := by
  classical
  choose d hd hgrow using fun i =>
    exists_margin_sum_simplexField_pos s' (fun v => if v ∈ s' then p v i else 0) fun v hv => by
      simp [hv, (hp v hv).1.1 i]
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ i, δ ≤ d i :=
    exists_pos_le d hd
  refine ⟨min (1 / ((s.card : ℝ) + 1)) δ, lt_min (by positivity) hδ,
    fun y hy i hi hpos hlt a ha => ?_⟩
  set x := ∑ v, y v • p v
  have hx : x ∈ closedSimplex s := sum_smul_mem_closedSimplex_of_mem hp hy
  have h1 : 0 < simplexField x i := by
    refine mul_pos hpos (sub_pos.2 ?_)
    have h := one_le_card_mul_sum_sq hx
    have h' : x i * ((s.card : ℝ) + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_left _ _))
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun w _ => sq_nonneg (x w)]
  have h2 : 0 < (∑ v, simplexField y v • p v) i := by
    have e : ∀ g : V' → ℝ, (∀ v ∉ s', g v = 0) →
        (∑ v, g v • p v) i = ∑ v, g v * if v ∈ s' then p v i else 0 := fun g hg => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by split_ifs with hv <;> simp [*]
    rw [e _ fun v hv => by simp [simplexField, hy.2 v hv]]
    exact hgrow i y hy (e y hy.2 ▸ hpos)
      (e y hy.2 ▸ hlt.trans_le ((min_le_right _ _).trans (hδd i)))
  rcases ha.1.eq_or_lt with rfl | ha0
  · simpa using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) h1.le) (mul_pos ha0 h2)

/-- Next to the dual faces, where a second coordinate comes close to a greatest one, the field of a
subdivision along flags and minus the field of the simplex both make their difference grow. -/
theorem exists_margin_convex_neg_simplexField {V V' : Type*} [Fintype V] [Fintype V']
    (p : V' → V → ℝ) (s' : Finset V') (s : Finset V) (hp : ∀ v ∈ s', p v ∈ closedSimplex s)
    (hord : ∀ i j, (∀ v ∈ s', p v i ≤ p v j) ∨ ∀ v ∈ s', p v j ≤ p v i) :
    ∃ δ > 0, ∀ y ∈ closedSimplex s', ∀ i j, (∀ w, (∑ v, y v • p v) w ≤ (∑ v, y v • p v) i) →
      (∑ v, y v • p v) j < (∑ v, y v • p v) i →
      (∑ v, y v • p v) i - (∑ v, y v • p v) j < δ → ∀ a ∈ Icc (0 : ℝ) 1,
        0 < (1 - a) * (simplexField (∑ v, y v • p v) j - simplexField (∑ v, y v • p v) i) +
          a * ((∑ v, simplexField y v • p v) i - (∑ v, simplexField y v • p v) j) := by
  classical
  choose d hd hgrow using fun ij : {ij : V × V // ∀ v ∈ s', p v ij.2 ≤ p v ij.1} =>
    exists_margin_sum_simplexField_pos s' (fun v => p v ij.1.1 - p v ij.1.2) fun v hv =>
      sub_nonneg.2 (ij.2 v hv)
  obtain ⟨δ, hδ, hδd⟩ := exists_pos_le d hd
  refine ⟨min (1 / ((s.card : ℝ) + 1)) δ, lt_min (by positivity) hδ,
    fun y hy i j hmax hji hlt a ha => ?_⟩
  set x := ∑ v, y v • p v
  have hx : x ∈ closedSimplex s := sum_smul_mem_closedSimplex_of_mem hp hy
  have e : ∀ g : V' → ℝ, (∑ v, g v • p v) i - (∑ v, g v • p v) j =
      ∑ v, g v * (p v i - p v j) := fun g => by simp [mul_sub]
  have hij : ∀ v ∈ s', p v j ≤ p v i := (hord i j).resolve_left fun h => by
    refine hji.not_ge (sub_nonpos.1 ((e y).le.trans (Finset.sum_nonpos fun v _ => ?_)))
    by_cases hv : v ∈ s'
    · exact mul_nonpos_of_nonneg_of_nonpos (hy.1.1 v) (sub_nonpos.2 (h v hv))
    · simp [hy.2 v hv]
  have h2 : 0 < (∑ v, simplexField y v • p v) i - (∑ v, simplexField y v • p v) j := by
    rw [e]
    exact hgrow ⟨(i, j), hij⟩ y hy (e y ▸ sub_pos.2 hji)
      (e y ▸ hlt.trans_le ((min_le_right _ _).trans (hδd _)))
  have h1 : 0 < simplexField x j - simplexField x i := by
    have hQ : ∑ w, x w ^ 2 ≤ x i := calc
      ∑ w, x w ^ 2 ≤ ∑ w, x i * x w := Finset.sum_le_sum fun w _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hmax w) (hx.1.1 w)
      _ = x i := by rw [← Finset.mul_sum, hx.1.2, mul_one]
    have h := one_le_card_mul_sum_sq hx
    have h' : (x i - x j) * ((s.card : ℝ) + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_left _ _))
    have hj : ∑ w, x w ^ 2 - x i < x j := by nlinarith [hx.1.1 j, hx.1.1 i]
    simp only [simplexField]
    nlinarith [mul_pos (sub_pos.2 hji) (sub_pos.2 hj)]
  rcases ha.1.eq_or_lt with rfl | ha0
  · simpa using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) h1.le) (mul_pos ha0 h2)

/-- The barycentres of the simplices of a flag order all coordinates in the same way. -/
theorem simplexBarycentre_le_or_le {V V' : Type*} [DecidableEq V] (F : V' → Finset V)
    {s' : Finset V'} (hF : ∀ v ∈ s', ∀ w ∈ s', F v ⊆ F w ∨ F w ⊆ F v) (i j : V) :
    (∀ v ∈ s', simplexBarycentre (F v) i ≤ simplexBarycentre (F v) j) ∨
      ∀ v ∈ s', simplexBarycentre (F v) j ≤ simplexBarycentre (F v) i := by
  by_cases h : ∀ v ∈ s', i ∈ F v → j ∈ F v
  · refine Or.inl fun v hv => ?_
    by_cases hi : i ∈ F v
    · simp [simplexBarycentre, hi, h v hv hi]
    · simp only [simplexBarycentre, if_neg hi]; split_ifs <;> positivity
  · push Not at h
    obtain ⟨w, hw, hiw, hjw⟩ := h
    refine Or.inr fun v hv => ?_
    by_cases hj : j ∈ F v
    · have hi : i ∈ F v := (hF v hv w hw).elim (fun h => absurd (h hj) hjw) fun h => h hiw
      simp [simplexBarycentre, hi, hj]
    · simp only [simplexBarycentre, if_neg hj]; split_ifs <;> positivity

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T T' : SmoothTriangulation n M)

omit [Nonempty M] in
/-- Each simplex of a linear subdivision lies in a simplex of the triangulation. -/
theorem exists_face_of_subdivision (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y)
    {s' : Finset (Fin T'.numVertices)} (hs' : s' ∈ T'.complex.faces) :
    ∃ s ∈ T.complex.faces, ∀ v ∈ s', p v ∈ closedSimplex s := by
  classical
  have hvert : ∀ v, p v ∈ stdSimplex ℝ (Fin T.numVertices) := fun v => by
    obtain ⟨y, hy, -⟩ := hp ⟨Pi.single v 1, mem_iUnion₂.2 ⟨{v}, T'.complex.singleton_mem v,
      single_mem_stdSimplex ℝ v, fun w hw => Pi.single_eq_of_ne (by simpa using hw) _⟩⟩
    obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 y.2
    rw [hy, Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)] at ht
    simpa using ht.1
  have hne := Finset.card_ne_zero.2 (T'.complex.isRelLowerSet_faces hs').1
  obtain ⟨y, hy, -⟩ := hp ⟨simplexBarycentre s', mem_iUnion₂.2 ⟨s', hs', ⟨fun v => by
    simp only [simplexBarycentre]; split_ifs <;> positivity,
    by simp [simplexBarycentre, Finset.sum_ite_mem, hne]⟩, fun v hv => if_neg hv⟩⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  refine ⟨s, hs, fun v hv => ⟨hvert v, fun i hi => ?_⟩⟩
  have h0 := hys.2 i hi
  rw [hy, Finset.sum_apply] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => ?_).1 h0 v (Finset.mem_univ v)
  · simpa [simplexBarycentre, hv, hne] using h1
  · simp only [Pi.smul_apply, smul_eq_mul, simplexBarycentre]
    split_ifs
    · exact mul_nonneg (by positivity) ((hvert w).1 i)
    · simp

/-- A point of a subdivided simplex has the linear coordinates in the triangulation. -/
theorem homeo_symm_val_of_eq {p : Fin T'.numVertices → Fin T.numVertices → ℝ}
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) {s' : Finset (Fin T'.numVertices)} (hs' : s' ∈ T'.complex.faces)
    {x : Fin T'.numVertices → ℝ} (hx : x ∈ closedSimplex s') {y : geometricRealization T.complex}
    (hy : T.homeo y = T.extend (∑ v, x v • p v)) :
    (y : Fin T.numVertices → ℝ) = ∑ v, x v • p v := by
  obtain ⟨z, hz, -⟩ := hp ⟨x, mem_iUnion₂.2 ⟨_, hs', hx⟩⟩
  rw [← hz, T.extend_apply] at hy
  rw [T.homeo.injective hy, hz]

/-- The field that at `a = 0` is a multiple `r` of the singular field of a triangulation and at
`a = 1` the singular field of a subdivision whose vertices have the coordinates `p`, and affine in
`a`. -/
def mixField (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (r a : ℝ) (q : M) :
    TangentSpace (𝓡 n) q :=
  mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
    (closedSimplex (Finset.univ.filter fun i => (T.homeo.symm q).1 i ≠ 0)) (T.homeo.symm q).1
    ((1 - a) • r • simplexField (T.homeo.symm q).1 +
      a • ∑ v, simplexField (T'.homeo.symm q).1 v • p v)

/-- The mixed field is continuous, is the multiple of the singular field at zero and the field of
the subdivision at one, and vanishes only where the combination of coordinates does. -/
theorem mixField_spec (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) (r : ℝ) :
    (Continuous fun z : ℝ × M =>
      (⟨z.2, T.mixField T' p r z.1 z.2⟩ : TangentBundle (𝓡 n) M)) ∧
    (∀ q, T.mixField T' p r 0 q = r • T.stiefelField q) ∧
    (∀ q, T.mixField T' p r 1 q = T'.stiefelField q) ∧
    ∀ a q, T.mixField T' p r a q = 0 → ∀ s' ∈ T'.complex.faces, ∀ x ∈ closedSimplex s',
      T.extend (∑ v, x v • p v) = q →
        (1 - a) • r • simplexField (∑ v, x v • p v) + a • ∑ v, simplexField x v • p v = 0 := by
  classical
  choose c hc hcp using fun s' : {s // s ∈ T'.complex.faces} =>
    T.exists_face_of_subdivision T' p hp s'.2
  let X : M → Fin T'.numVertices → ℝ := fun q => (T'.homeo.symm q).1
  let Y : M → Fin T.numVertices → ℝ := fun q => (T.homeo.symm q).1
  have hXY : ∀ q, Y q = ∑ v, X q v • p v := fun q => by
    obtain ⟨y, hy, hy'⟩ := hp (T'.homeo.symm q)
    rw [T'.homeo.apply_symm_apply] at hy'
    show (T.homeo.symm q).1 = _
    rw [show T.homeo.symm q = y from T.homeo.injective (by simpa using hy')]
    exact hy
  let W : ℝ → M → Fin T.numVertices → ℝ := fun a q =>
    (1 - a) • r • simplexField (Y q) + a • ∑ v, simplexField (X q) v • p v
  -- on each simplex of the subdivision the family is read within the simplex around it
  have hX : ∀ q, ∃ s', X q ∈ closedSimplex (s' : {s // s ∈ T'.complex.faces}).1 := fun q => by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
    exact ⟨⟨t, ht⟩, hxt⟩
  have hY : ∀ s' q, X q ∈ closedSimplex s'.1 → Y q ∈ closedSimplex (c s') := fun s' q hq => by
    refine ⟨(mem_iUnion₂.1 (T.homeo.symm q).2).choose_spec.2.1, fun i hi => ?_⟩
    rw [hXY, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ s'.1
    · simp [(hcp s' v hv).2 i hi]
    · simp [hq.2 v hv]
  have hW0 : ∀ (a : ℝ) (s' : {s // s ∈ T'.complex.faces}) q, X q ∈ closedSimplex s'.1 →
      (∑ i, W a q i = 0) ∧ ∀ i, Y q i = 0 → W a q i = 0 := fun a s' q hq => by
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_simplexField_eq_zero (hY s' q hq), mul_zero, mul_zero, zero_add, Finset.sum_comm,
        Finset.sum_congr rfl fun v _ => (show ∑ i, simplexField (X q) v * p v i =
          simplexField (X q) v from ?_), sum_simplexField_eq_zero hq, mul_zero]
      by_cases hv : v ∈ s'.1
      · rw [← Finset.mul_sum, (hcp s' v hv).1.2, mul_one]
      · simp [simplexField, hq.2 v hv]
    · simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have h0 : ∀ v, simplexField (X q) v * p v i = 0 := fun v => by
        by_cases hv : v ∈ s'.1
        · have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => ?_).1
            (show ∑ v, X q v * p v i = 0 by simpa [hXY] using hi) v (Finset.mem_univ v)
          · rcases mul_eq_zero.1 this with e | e <;> simp [simplexField, e]
          · by_cases hw : w ∈ s'.1
            · exact mul_nonneg (hq.1.1 w) ((hcp s' w hw).1.1 i)
            · simp [hq.2 w hw]
        · simp [simplexField, hq.2 v hv]
      rw [Finset.sum_eq_zero fun v _ => h0 v]
      simp [simplexField, hi]
  have hWs : ∀ (a : ℝ) (s' : {s // s ∈ T'.complex.faces}) q, X q ∈ closedSimplex s'.1 →
      ∀ i ∉ c s', W a q i = 0 := fun a s' q hq i hi =>
    (hW0 a s' q hq).2 i ((hY s' q hq).2 i hi)
  have hH : ∀ (a : ℝ) (s' : {s // s ∈ T'.complex.faces}) q, X q ∈ closedSimplex s'.1 →
      T.mixField T' p r a q = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
        (closedSimplex (c s'))
        (Y q) (W a q) := fun a s' q hq => by
    refine mfderivWithin_closedSimplex_apply_of_subset (fun i hi => ?_)
      ⟨(hY s' q hq).1, fun i hi => by simpa using hi⟩
      ((T.contMDiffOn _ (hc s') _ (hY s' q hq)).mdifferentiableWithinAt one_ne_zero)
      (hW0 a s' q hq).1 fun i hi => (hW0 a s' q hq).2 i (by simpa using hi)
    by_contra h
    exact (by simpa using hi : Y q i ≠ 0) ((hY s' q hq).2 i h)
  refine ⟨?_, fun q => ?_, fun q => ?_, fun a q h s₀ hs₀ x hx hxq => ?_⟩
  · -- continuity
    refine (locallyFinite_of_finite fun s' : {s // s ∈ T'.complex.faces} =>
      {r : ℝ × M | X r.2 ∈ closedSimplex s'.1}).continuous
      (eq_univ_of_forall fun r => mem_iUnion.2 (hX r.2)) (fun s' => ?_) fun s' => ?_
    · exact (isClosed_closedSimplex _).preimage (by fun_prop)
    · refine (continuousOn_mfderivWithin_closedSimplex_apply (T.contMDiffOn _ (hc s'))
        (g := fun r : ℝ × M => Y r.2) (W := fun r : ℝ × M => W r.1 r.2)
        (Continuous.continuousOn (by fun_prop)) (fun r hr => hY s' r.2 hr)
        (Continuous.continuousOn ?_) (fun r hr => (hW0 r.1 s' r.2 hr).1)
        fun r hr => hWs r.1 s' r.2 hr).congr fun r hr => ?_
      · have h1 : ∀ m, Continuous (simplexField (V := Fin m)) := fun m => continuous_pi fun i => by
          simp only [simplexField]; fun_prop
        have h2 := h1 T.numVertices
        have h3 := h1 T'.numVertices
        fun_prop
      · exact Bundle.TotalSpace.ext
          (((T.extend_apply _).trans (T.homeo.apply_symm_apply _)).symm)
          (heq_of_eq (hH r.1 s' r.2 hr))
  · -- the field of the triangulation
    obtain ⟨s', hq⟩ := hX q
    rw [hH 0 s' q hq]
    conv_rhs => rw [← T.homeo.apply_symm_apply q,
      T.stiefelField_homeo (hc s') (T.homeo.symm q) (hY s' q hq)]
    simp only [W, sub_zero, one_smul, zero_smul, add_zero]
    exact (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex (c s'))
      (Y q)).map_smul r (simplexField (Y q))
  · -- the field of the subdivision
    obtain ⟨s', hq⟩ := hX q
    rw [hH 1 s' q hq]
    conv_rhs => rw [← T'.homeo.apply_symm_apply q,
      T'.stiefelField_homeo s'.2 (T'.homeo.symm q) hq]
    let L : (Fin T'.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
      ∑ v, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T'.numVertices => ℝ) v).smulRight
        (p v)
    have hL : ∀ x, L x = ∑ v, x v • p v := fun x => by simp [L]
    have hmaps : MapsTo L (closedSimplex s'.1) (closedSimplex (c s')) := fun x hx => by
      rw [hL]
      have := hY s' (T'.homeo ⟨x, mem_iUnion₂.2 ⟨_, s'.2, hx⟩⟩) (by simpa [X] using hx)
      simpa [hXY, X] using this
    have heq : EqOn T'.extend (T.extend ∘ L) (closedSimplex s'.1) := fun x hx => by
      obtain ⟨y, hy, hy'⟩ := hp ⟨x, mem_iUnion₂.2 ⟨_, s'.2, hx⟩⟩
      rw [Function.comp_apply, hL, ← hy, T.extend_apply,
        show x = (⟨x, mem_iUnion₂.2 ⟨_, s'.2, hx⟩⟩ : geometricRealization T'.complex).1 from rfl,
        T'.extend_apply, hy']
    have hLX : L (X q) = Y q := (hL _).trans (hXY _).symm
    have hD := ((T.contMDiffOn _ (hc s') (L (X q)) (hmaps hq)).mdifferentiableWithinAt
      one_ne_zero).hasMFDerivWithinAt
    have h1 := (((hD.comp (X q) (L.hasMFDerivAt.hasMFDerivWithinAt) hmaps)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall heq) (heq hq))
    have h2 := (h1.mdifferentiableWithinAt.hasMFDerivWithinAt).2
    have h1' := h1.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1' h2
    refine Eq.trans ?_ (hasFDerivWithinAt_closedSimplex_unique hq h1' h2
      (w := simplexField (X q)) (sum_simplexField_eq_zero hq) fun v hv => by
        simp [simplexField, hq.2 v hv])
    simp only [W, sub_self, zero_smul, zero_add, one_smul]
    show _ = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex (c s'))
      (L (X q)) (L (simplexField (X q)))
    rw [hLX, hL]
  · -- zeros
    obtain ⟨z, hz, hz'⟩ := hp ⟨x, mem_iUnion₂.2 ⟨_, hs₀, hx⟩⟩
    rw [← hz, T.extend_apply] at hxq
    have hXq : X q = x := by
      simp only [X]
      rw [← hxq, ← hz', T'.homeo.symm_apply_apply]
    rw [← hXq]
    obtain ⟨s', hq⟩ := hX q
    rw [hH a s' q hq] at h
    have := T.injective_mfderivWithin _ (hc s') _ (hY s' q hq) _ (hW0 a s' q hq).1
      (hWs a s' q hq) h
    simpa [W, hXY q] using this

/-- On a set where no convex combination of a multiple of the field of the simplex and the field of
the subdivision vanishes, the singular fields are homotopic without zeros. -/
theorem areHomotopicOn_subdivision (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) (r : ℝ) {A : Set M}
    (hA : ∀ x, ∀ s' ∈ T'.complex.faces, x ∈ closedSimplex s' → ∀ y,
      y = ∑ v, x v • p v → T.extend y ∈ A → ∀ a ∈ Icc (0 : ℝ) 1,
        (1 - a) • r • simplexField y + a • ∑ v, simplexField x v • p v ≠ 0) :
    AreHomotopicOn A (fun q => r • T.stiefelField q) T'.stiefelField := by
  obtain ⟨hc, h0, h1, hz⟩ := T.mixField_spec T' p hp r
  refine ⟨fun a q => T.mixField T' p r a q, hc.comp (by fun_prop : Continuous
    fun z : I × A => ((z.1 : ℝ), (z.2 : M))), fun a q h => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (T'.homeo.symm (q : M)).2
    obtain ⟨y, hy, hy'⟩ := hp (T'.homeo.symm (q : M))
    rw [T'.homeo.apply_symm_apply] at hy'
    have hq : T.extend (∑ v, (T'.homeo.symm (q : M)).1 v • p v) = q := by
      rw [← hy, T.extend_apply, ← hy']
    exact hA _ t ht hx _ rfl (hq.symm ▸ q.2) a a.2 (hz a q h t ht _ hx hq)
  · simp only [Icc.coe_zero]; exact h0 q
  · simp only [Icc.coe_one]; exact h1 q

/-- Off compact parts of the open simplices the singular field of a triangulation is homotopic
without zeros to that of a linear subdivision. -/
theorem exists_areHomotopicOn_subdivision (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) :
    ∃ δ > 0, AreHomotopicOn
      (T.homeo '' {y | ∃ i, 0 < (y : Fin T.numVertices → ℝ) i ∧
        (y : Fin T.numVertices → ℝ) i < δ}) T.stiefelField T'.stiefelField := by
  classical
  choose c hc hcp using fun s' : {s // s ∈ T'.complex.faces} =>
    T.exists_face_of_subdivision T' p hp s'.2
  choose d hd hmargin using fun s' => exists_margin_convex_simplexField p s'.1 (c s') (hcp s')
  obtain ⟨δ, hδ, hδd⟩ := exists_pos_le d hd
  refine ⟨δ, hδ, ?_⟩
  have h := T.areHomotopicOn_subdivision T' p hp 1 (A := T.homeo '' {y | ∃ i,
    0 < (y : Fin T.numVertices → ℝ) i ∧ (y : Fin T.numVertices → ℝ) i < δ}) ?_
  · simpa using h
  rintro x s' hs' hx _ rfl ⟨y, ⟨i, hi0, hiδ⟩, hy⟩ a ha h0
  have hy' := T.homeo_symm_val_of_eq T' hp hs' hx hy
  rw [hy'] at hi0 hiδ
  have hi : i ∈ c ⟨s', hs'⟩ := by
    by_contra hn
    exact hi0.ne' ((sum_smul_mem_closedSimplex_of_mem (hcp ⟨s', hs'⟩) hx).2 i hn)
  exact (hmargin ⟨s', hs'⟩ x hx i hi hi0 (hiδ.trans_le (hδd _)) a ha).ne'
    (by simpa using congrFun h0 i)

end SmoothTriangulation

end Canon

end
