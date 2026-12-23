/-
Oriented triangulations of closed manifolds: examples, reversal and a surface that has none.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.Facets
import Canon.Lemmas.CWComplex.HemiIcosahedron
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed oriented piecewise linear manifolds

In Kirillov and Balsam's paper a manifold is compact, piecewise linear and oriented. This file
compares the orientation of a triangulated manifold with those of its simplicial complex, reverses
it, and gives examples: spheres are such manifolds, while a surface with a Möbius band of five
triangles has no orientation, so the projective plane with six vertices has none.

## Main results

* `RefinedNotions.ClosedPLManifold.toOrientation`, `RefinedNotions.ClosedPLManifold.ofOrientation`: an
  oriented triangulation is a triangulation with an orientation of its complex.
* `RefinedNotions.ClosedPLManifold.reverse`: the manifold with the opposite orientation.
* `RefinedNotions.ClosedPLManifold.sphere`: the spheres of dimension `1`, `2` and `3`.
* `RefinedNotions.ClosedPLManifold.not_moebius`, `RefinedNotions.ClosedPLManifold.not_projectivePlane`:
  surfaces without an orientation.
-/

open Set Geometry Topology

noncomputable section

namespace RefinedNotions.ClosedPLManifold

section Orientation

open scoped Classical

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The lists of vertices of a simplex with `n + 1` vertices. -/
theorem isOrderedFace_iff {N : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {f : Fin (n + 1) → EuclideanSpace ℝ (Fin N)} :
    K.IsOrderedFace f ↔ Function.Injective f ∧ ∃ s ∈ K.faces, range f = ↑s := by
  refine and_congr_right fun _ => ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
  rintro ⟨s, hs, h⟩
  have : Finset.univ.image f = s := Finset.coe_injective (by simpa using h)
  rwa [this]

/-- The orientation of an oriented triangulation, as one of its complex. -/
def toOrientation (T : OrientedTriangulation n M) : T.complex.Orientation n where
  toFun f := if T.complex.IsOrderedFace f then (T.orientation (Finset.univ.image f) f : ℤ) else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    rw [if_pos hf]
    rcases Int.units_eq_one_or (T.orientation (Finset.univ.image f) f) with h | h <;> simp [h]
  toFun_comp_perm f π := by
    have himg : Finset.univ.image (f ∘ π) = Finset.univ.image f := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have h : T.complex.IsOrderedFace (f ∘ π) ↔ T.complex.IsOrderedFace f :=
      and_congr (EquivLike.injective_comp π f) (by rw [himg])
    by_cases hf : T.complex.IsOrderedFace f
    · rw [if_pos hf, if_pos (h.2 hf), himg,
        T.orientation_perm _ hf.2 f hf.1 (by simp) π, Units.val_mul]
    · rw [if_neg hf, if_neg (mt h.1 hf), mul_zero]
  opposite a b g hab hg ha hb := by
    rw [if_pos ha, if_pos hb, ← Units.val_neg, Units.val_inj]
    have hag : a ∉ Finset.univ.image g := by
      simpa using fun i h => (Fin.cons_injective_iff.1 ha.1).1 ⟨i, h⟩
    have hbg : b ∉ Finset.univ.image g := by
      simpa using fun i h => (Fin.cons_injective_iff.1 hb.1).1 ⟨i, h⟩
    have hcons : ∀ c, Finset.univ.image (Fin.cons c g : Fin (n + 1) → EuclideanSpace ℝ (Fin T.N)) =
        insert c (Finset.univ.image g) := fun c => Finset.coe_injective (by simp)
    refine T.orientation_coherent _ ha.2 _ hb.2 _ _ ha.1 (by simp) hb.1 (by simp) ?_ ?_ ?_
    · rw [hcons, hcons]
      intro h
      have := h ▸ Finset.mem_insert_self a _
      exact (Finset.mem_insert.1 this).elim hab hag
    · rwa [hcons, hcons, Finset.insert_inter_of_notMem, Finset.inter_eq_left.2
        (Finset.subset_insert _ _)]
      exact fun h => (Finset.mem_insert.1 h).elim hab hag
    · intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      rfl

/-- A finite complex with an orientation and a homeomorphism onto `M`, as an oriented
triangulation of `M`. -/
def ofOrientation {N : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    (hK : K.faces.Finite) (φ : K.space ≃ₜ M) (ω : K.Orientation n) : OrientedTriangulation n M where
  N := N
  complex := K
  finite_faces := hK
  homeo := φ
  orientation _ f := if ω.toFun f = 1 then 1 else -1
  orientation_perm s hs f hf hfs π := by
    have h := ω.toFun_comp_perm f π
    rcases ω.toFun_eq_one_or f (isOrderedFace_iff.2 ⟨hf, s, hs, hfs⟩) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;>
    rw [h1, h2] at h <;> simp [h1, h2, h]
  orientation_coherent s hs t ht f g hf hfs hg hgt hst h hfg := by
    have hf' := isOrderedFace_iff.2 ⟨hf, s, hs, hfs⟩
    have hg' := isOrderedFace_iff.2 ⟨hg, t, ht, hgt⟩
    obtain ⟨a, f, rfl⟩ : ∃ a f', f = Fin.cons a f' := ⟨_, _, (Fin.cons_self_tail f).symm⟩
    obtain ⟨b, g, rfl⟩ : ∃ b g', g = Fin.cons b g' := ⟨_, _, (Fin.cons_self_tail g).symm⟩
    obtain rfl : f = g := funext fun i => hfg _ i.succ_ne_zero
    have hab : a ≠ b := fun e => hst (Finset.coe_injective (by rw [← hfs, ← hgt, e]))
    have hst : s ∩ t = Finset.univ.image f := Finset.coe_injective <| by
      rw [Finset.coe_inter, ← hfs, ← hgt, Fin.range_cons, Fin.range_cons, Finset.coe_image,
        Finset.coe_univ, image_univ, insert_inter_of_notMem, inter_eq_left.2 (subset_insert _ _)]
      exact fun h => h.elim hab (Fin.cons_injective_iff.1 hf).1
    have key := ω.opposite a b f hab (hst ▸ h) hf' hg'
    rcases ω.toFun_eq_one_or _ hg' with h1 | h1 <;> rw [h1] at key <;> simp [h1, key]

/-- The manifold with the opposite orientation. -/
def reverse (X : ClosedPLManifold n M) : ClosedPLManifold n M where
  N := X.N
  complex := X.complex
  finite_faces := X.finite_faces
  homeo := X.homeo
  orientation s f := -X.orientation s f
  orientation_perm s hs f hf hfs π := by
    rw [X.orientation_perm s hs f hf hfs π, mul_neg]
  orientation_coherent s hs t ht f g hf hfs hg hgt hst h hfg := by
    rw [X.orientation_coherent s hs t ht f g hf hfs hg hgt hst h hfg]
  chartedSpace := X.chartedSpace
  dim_le := X.dim_le

/-- The five triangles of a Möbius band, each glued to the next along an edge, lie in no oriented
triangulation. -/
theorem not_moebius (T : OrientedTriangulation 2 M)
    {v : Fin 5 → EuclideanSpace ℝ (Fin T.N)} (hv : Function.Injective v) :
    ¬ ∀ i, ∃ s ∈ T.complex.faces, (s : Set (EuclideanSpace ℝ (Fin T.N))) =
      range (v ∘ ![i, i + 1, i + 2]) := by
  intro h
  choose s hs hsv using h
  have hinj : ∀ i, Function.Injective (v ∘ ![i, i + 1, i + 2]) := fun i =>
    hv.comp (by decide +revert)
  have hrot : ∀ i : Fin 5, (![i + 1, i + 1 + 1, i + 1 + 2] : Fin 3 → Fin 5) ∘
    (finRotate 3).symm = ![i + 3, i + 1, i + 2] := by decide
  have hinj' : ∀ i : Fin 5, Function.Injective (![i + 3, i + 1, i + 2] : Fin 3 → Fin 5) := by
    decide
  have hnot : ∀ (i : Fin 5) (j : Fin 3), (![i + 3, i + 1, i + 2] : Fin 3 → Fin 5) j ≠ i := by
    decide
  have hstep : ∀ i, T.orientation (s i) (v ∘ ![i, i + 1, i + 2]) =
      -T.orientation (s (i + 1)) (v ∘ ![i + 1, i + 1 + 1, i + 1 + 2]) := fun i => by
    have hr : range (v ∘ ![i + 3, i + 1, i + 2]) = (s (i + 1) : Set _) := by
      rw [hsv, ← hrot, ← Function.comp_assoc, EquivLike.range_comp]
    have h1 := T.orientation_perm (s (i + 1)) (hs _) _ (hinj (i + 1)) (hsv _).symm
      (finRotate 3).symm
    rw [Function.comp_assoc, hrot, (by decide : Equiv.Perm.sign (finRotate 3).symm = 1),
      one_mul] at h1
    rw [← h1]
    have hne : s i ≠ s (i + 1) := fun e => by
      have h2 : v i ∈ range (v ∘ ![i + 3, i + 1, i + 2]) := by
        rw [hr, ← e, hsv]
        exact ⟨0, rfl⟩
      obtain ⟨j, hj⟩ := h2
      exact hnot i j (hv hj)
    refine T.orientation_coherent _ (hs _) _ (hs _) _ _ (hinj i) (hsv i).symm
      (hv.comp (hinj' i)) hr hne ?_ ?_
    · refine T.complex.down_closed (hs i) Finset.inter_subset_left ⟨v (i + 1), ?_⟩
      rw [Finset.mem_inter, ← Finset.mem_coe, ← Finset.mem_coe, hsv, ← hr]
      exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  have h0 := hstep 0
  rw [hstep (0 + 1), hstep (0 + 1 + 1), hstep (0 + 1 + 1 + 1), hstep (0 + 1 + 1 + 1 + 1)] at h0
  simp only [neg_neg] at h0
  exact units_ne_neg_self _ h0

/-- The ten triangles of the projective plane with six vertices lie in no oriented
triangulation. -/
theorem not_projectivePlane (T : OrientedTriangulation 2 M)
    {v : Fin 6 → EuclideanSpace ℝ (Fin T.N)} (hv : Function.Injective v) :
    ¬ ∀ k, ∃ s ∈ T.complex.faces, (s : Set (EuclideanSpace ℝ (Fin T.N))) =
      range (v ∘ HemiIcosahedron.facet k) := fun h => by
  refine not_moebius T (hv.comp
    (by decide : Function.Injective (![1, 3, 5, 2, 4] : Fin 5 → Fin 6))) fun i => ?_
  obtain ⟨k, π, hk⟩ : ∃ (k : Fin 10) (π : Equiv.Perm (Fin 3)), HemiIcosahedron.facet k ∘ π =
      (![1, 3, 5, 2, 4] : Fin 5 → Fin 6) ∘ ![i, i + 1, i + 2] := by
    revert i
    decide
  obtain ⟨s, hs, hsk⟩ := h k
  refine ⟨s, hs, hsk.trans ?_⟩
  rw [Function.comp_assoc, ← hk, ← Function.comp_assoc, EquivLike.range_comp]

end Orientation

section Sphere

open ComplementaryLemmas.TetrahedronCap

variable {m : ℕ}

/-- The vector of `ℝ^N` with all coordinates `1`. -/
abbrev ones (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ => 1

theorem mem_orthogonal_ones {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ (ℝ ∙ ones N)ᗮ ↔ ∑ i, x i = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp

theorem finrank_orthogonal_ones (N : ℕ) :
    Module.finrank ℝ (ℝ ∙ ones (N + 1))ᗮ = N := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) := ⟨by simp⟩
  refine Submodule.finrank_orthogonal_span_singleton (n := N) fun h => ?_
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (N + 1)) => x 0) h
  simp at this

/-- The vector from the barycentre of a simplex to a point of its boundary. -/
def offset (x : (facets (m := m) Finset.univ).space) : (ℝ ∙ ones (m + 3))ᗮ :=
  ⟨x.1 - ((m : ℝ) + 3)⁻¹ • ones (m + 3), mem_orthogonal_ones.2 (by
    have h : (m : ℝ) + 3 ≠ 0 := by positivity
    simp [Finset.sum_sub_distrib, ((mem_space_facets _).1 x.2).2.1, h])⟩

theorem offset_apply (x : (facets (m := m) Finset.univ).space) (i : Fin (m + 3)) :
    (offset x).1 i = x.1 i - ((m : ℝ) + 3)⁻¹ := by
  simp [offset]

theorem continuous_offset : Continuous (offset (m := m)) := by
  unfold offset
  fun_prop

/-- A ray from the barycentre meets the boundary once. -/
theorem eq_of_offset_eq_smul {x y : (facets (m := m) Finset.univ).space} {c : ℝ} (hc : 0 < c)
    (h : offset x = c • offset y) : x = y := by
  obtain ⟨hx, -, i, -, hi⟩ := (mem_space_facets _).1 x.2
  obtain ⟨hy, -, j, -, hj⟩ := (mem_space_facets _).1 y.2
  have hk : ∀ k, x.1 k - ((m : ℝ) + 3)⁻¹ = c * (y.1 k - ((m : ℝ) + 3)⁻¹) := fun k => by
    rw [← offset_apply, ← offset_apply, h]
    rfl
  have hm : 0 < ((m : ℝ) + 3)⁻¹ := by positivity
  have h1 := hk i
  have h2 := hk j
  rw [hi] at h1
  rw [hj] at h2
  have hc1 : c = 1 := by
    apply le_antisymm
    · nlinarith [hx j, hy i]
    · nlinarith [hx j, hy i, mul_nonneg hc.le (hy i)]
  ext k
  have := hk k
  rw [hc1] at this
  linarith

theorem offset_ne_zero (x : (facets (m := m) Finset.univ).space) : offset x ≠ 0 := fun h => by
  obtain ⟨-, -, i, -, hi⟩ := (mem_space_facets _).1 x.2
  have hm : 0 < ((m : ℝ) + 3)⁻¹ := by positivity
  have h1 := offset_apply x i
  rw [h, hi] at h1
  simp only [ZeroMemClass.coe_zero, PiLp.zero_apply] at h1
  linarith

/-- Every ray from the barycentre meets the boundary. -/
theorem exists_offset_eq_smul {u : (ℝ ∙ ones (m + 3))ᗮ} (hu : u ≠ 0) :
    ∃ x, ∃ c > (0 : ℝ), offset (m := m) x = c • u := by
  have hsum := mem_orthogonal_ones.1 u.2
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => u.1 i) Finset.univ_nonempty
  have hneg : u.1 i < 0 := by
    by_contra h
    have h0 : ∀ k, 0 ≤ u.1 k := fun k => (not_lt.1 h).trans (hi k (Finset.mem_univ k))
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 hsum
    exact hu (Subtype.ext (PiLp.ext fun k => h1 k (Finset.mem_univ k)))
  have hm : 0 < (m : ℝ) + 3 := by positivity
  have hc : 0 < (-(((m : ℝ) + 3) * u.1 i))⁻¹ := inv_pos.2 (by nlinarith)
  set c := (-(((m : ℝ) + 3) * u.1 i))⁻¹ with hcdef
  have hci : c * u.1 i = -((m : ℝ) + 3)⁻¹ := by
    rw [hcdef, inv_neg, mul_inv, neg_mul, mul_assoc, inv_mul_cancel₀ hneg.ne, mul_one]
  refine ⟨⟨c • u.1 + ((m : ℝ) + 3)⁻¹ • ones (m + 3), (mem_space_facets _).2 ⟨fun k => ?_, ?_,
    i, Finset.mem_univ i, ?_⟩⟩, c, hc, Subtype.ext (by simp [offset])⟩
  · have := mul_le_mul_of_nonneg_left (hi k (Finset.mem_univ k)) hc.le
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum]
    simp [hm.ne']
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
    linarith

/-- The boundary of a simplex with `m + 3` vertices is a sphere of dimension `m + 1`. -/
theorem nonempty_homeomorph_sphere (m : ℕ) : Nonempty ((facets (m := m) Finset.univ).space ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
  have : CompactSpace (facets (m := m) Finset.univ).space := isCompact_iff_compactSpace.1
    (SimplicialComplex.isCompact_space_of_finite_faces
      (piece Finset.univ).isCombinatorialManifoldWithBoundary.1)
  let L : (ℝ ∙ ones (m + 3))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr (finrank_orthogonal_ones (m + 2)))).repr
  have hpos : ∀ x : (facets (m := m) Finset.univ).space, 0 < ‖offset x‖ := fun x =>
    norm_pos_iff.2 (offset_ne_zero x)
  let f : (facets (m := m) Finset.univ).space →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := fun x =>
    ⟨L (‖offset x‖⁻¹ • offset x), by
      rw [mem_sphere_zero_iff_norm, L.norm_map, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos x).ne']⟩
  have hf : Continuous f := (L.continuous.comp ((continuous_offset.norm.inv₀ fun x =>
    (hpos x).ne').smul continuous_offset)).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun u => ?_⟩
    · have h1 := L.injective (congrArg Subtype.val h)
      refine eq_of_offset_eq_smul (mul_pos (hpos x) (inv_pos.2 (hpos y))) ?_
      rw [mul_smul, ← h1, smul_inv_smul₀ (hpos x).ne']
    · have hu : L.symm u.1 ≠ 0 := fun h => by
        have h1 := mem_sphere_zero_iff_norm.1 u.2
        rw [← L.symm.norm_map, h, norm_zero] at h1
        exact zero_ne_one h1
      obtain ⟨x, c, hc, hx⟩ := exists_offset_eq_smul hu
      refine ⟨x, Subtype.ext ?_⟩
      change L (‖offset x‖⁻¹ • offset x) = u.1
      rw [hx, norm_smul, L.symm.norm_map, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg hc.le, inv_smul_smul₀ hc.ne', L.apply_symm_apply]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- The sphere of dimension `m + 1 ≤ 3`, triangulated as the boundary of a simplex. -/
def sphere (hm : m ≤ 2) :
    ClosedPLManifold (m + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) where
  toOrientedTriangulation := ofOrientation
    (piece Finset.univ).isCombinatorialManifoldWithBoundary.1
    (nonempty_homeomorph_sphere m).some (orientation _)
  chartedSpace :=
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 1 + 1) := ⟨by simp⟩
    inferInstance
  dim_le := by omega

end Sphere

end RefinedNotions.ClosedPLManifold
