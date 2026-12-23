import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplexRates

/-!
# Fields given in the coordinates of a smooth triangulation

A field of vectors parallel to the simplices, given in barycentric coordinates, is pushed to the
manifold by the differential along the smallest simplex through each point. For a barycentric
subdivision the mixed fields are pushed from the subdivision by the rates along the flags.

## Main definitions

* `Canon.SmoothTriangulation.IsParallel`, `Canon.SmoothTriangulation.pushField`;
* `Canon.SmoothTriangulation.IsFlagSubdivision`, `Canon.flagField`.

## Main results

* `Canon.SmoothTriangulation.pushField_homeo`, `Canon.SmoothTriangulation.continuous_pushField`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.mixField_eq`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The field of a simplex in the coordinates of a flag. -/
def flagField {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (F : ι → Finset κ)
    (y : ι → ℝ) (v : ι) : ℝ :=
  y v * flagRate F (∑ i, (∑ v, y v • simplexBarycentre (F v)) i ^ 2) y v

/-- The field of a simplex in the coordinates of a flag is continuous in them. -/
theorem continuous_flagField {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → Finset κ) : Continuous (flagField F) := by
  refine continuous_pi fun v => ?_
  unfold flagField flagRate upperWeight
  fun_prop

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T T' : SmoothTriangulation n M)

/-- A field in coordinates is parallel to the simplices: the sum of its components is zero and it
has none where the coordinate vanishes. -/
def IsParallel (W : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ) : Prop :=
  ∀ t ∈ T.complex.faces, ∀ y ∈ closedSimplex t, ∑ v, W y v = 0 ∧ ∀ v, y v = 0 → W y v = 0

open Classical in
/-- The field with the given coordinates along the smallest simplex through each point. -/
def pushField (W : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ) (q : M) :
    TangentSpace (𝓡 n) q :=
  mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
    (closedSimplex (Finset.univ.filter fun i => (T.homeo.symm q).1 i ≠ 0)) (T.homeo.symm q).1
    (W (T.homeo.symm q).1)

theorem pushField_simplexField : T.pushField simplexField = T.stiefelField := rfl

variable {T}

/-- A pushed field at a point of a closed simplex is the image of its coordinates there. -/
theorem pushField_homeo {W : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    (hW : T.IsParallel W) {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces)
    (x : geometricRealization T.complex) (hx : (x : Fin T.numVertices → ℝ) ∈ closedSimplex t) :
    T.pushField W (T.homeo x) = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
      (closedSimplex t) x (W x) := by
  classical
  rw [pushField, Homeomorph.symm_apply_apply]
  refine mfderivWithin_closedSimplex_apply_of_subset (fun v hv => ?_)
    ⟨hx.1, fun v hv => by simpa using hv⟩
    ((T.contMDiffOn t ht x hx).mdifferentiableWithinAt one_ne_zero) (hW t ht _ hx).1
    fun v hv => (hW t ht _ hx).2 v (by simpa using hv)
  by_contra h
  exact (Finset.mem_filter.1 hv).2 (hx.2 v h)

/-- A pushed field vanishes only where its coordinates do. -/
theorem eq_zero_of_pushField_eq_zero {W : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    (hW : T.IsParallel W) {q : M} (h : T.pushField W q = 0) : W (T.homeo.symm q).1 = 0 := by
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (T.homeo.symm q).2
  rw [← T.homeo.apply_symm_apply q, pushField_homeo hW ht _ hx] at h
  obtain ⟨h0, h1⟩ := hW t ht _ hx
  exact T.injective_mfderivWithin t ht _ hx _ h0 (fun v hv => h1 v (hx.2 v hv)) h

variable (T)

/-- Pushing is linear in the coordinates. -/
theorem pushField_combination (a b : ℝ) (W W' : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ)
    (q : M) : T.pushField (fun y => a • W y + b • W' y) q =
      a • T.pushField W q + b • T.pushField W' q := by
  classical
  let L := mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
    (closedSimplex (Finset.univ.filter fun i => (T.homeo.symm q).1 i ≠ 0)) (T.homeo.symm q).1
  exact (L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul a _) (L.map_smul b _))

variable {T}

/-- A continuous family of fields in coordinates gives a continuous family of fields. -/
theorem continuous_pushField {α : Type*} [TopologicalSpace α] {q : α → M} (hq : Continuous q)
    {W : α → (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ} (hWp : ∀ a, T.IsParallel (W a))
    (hW : Continuous fun a => W a (T.homeo.symm (q a)).1) :
    Continuous fun a => (⟨q a, T.pushField (W a) (q a)⟩ : TangentBundle (𝓡 n) M) := by
  classical
  have hY : Continuous fun a => (T.homeo.symm (q a)).1 := by fun_prop
  refine (locallyFinite_of_finite fun t : {t // t ∈ T.complex.faces} =>
    {a | (T.homeo.symm (q a)).1 ∈ closedSimplex t.1}).continuous
    (eq_univ_of_forall fun a => ?_) (fun t => (isClosed_closedSimplex _).preimage hY) fun t => ?_
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (T.homeo.symm (q a)).2
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hx⟩
  · refine (continuousOn_mfderivWithin_closedSimplex_apply (T.contMDiffOn _ t.2)
      (g := fun a => (T.homeo.symm (q a)).1) (W := fun a => W a (T.homeo.symm (q a)).1)
      hY.continuousOn (fun a ha => ha) hW.continuousOn (fun a ha => (hWp a _ t.2 _ ha).1)
      fun a ha v hv => (hWp a _ t.2 _ ha).2 v (ha.2 v hv)).congr fun a ha => ?_
    refine Bundle.TotalSpace.ext ((T.extend_apply _).trans (T.homeo.apply_symm_apply _)).symm
      (heq_of_eq ?_)
    conv_lhs => rw [← T.homeo.apply_symm_apply (q a), pushField_homeo (hWp a) t.2 _ ha]

omit [Nonempty M] in
theorem isParallel_simplexField : T.IsParallel simplexField := fun _ _ _ hy =>
  ⟨sum_simplexField_eq_zero hy, fun v hv => by simp [simplexField, hv]⟩

omit [Nonempty M] in
theorem IsParallel.combination {W W' : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    (hW : T.IsParallel W) (hW' : T.IsParallel W') (a b : ℝ) :
    T.IsParallel fun y => a • W y + b • W' y := fun t ht y hy =>
  ⟨by simp [Finset.sum_add_distrib, ← Finset.mul_sum, (hW t ht y hy).1, (hW' t ht y hy).1],
    fun v hv => by simp [(hW t ht y hy).2 v hv, (hW' t ht y hy).2 v hv]⟩

variable (T)

/-- The vertices of `T'` are at the barycentres of the faces `F` of `T`, and the faces on each
simplex of `T'` form a flag. -/
structure IsFlagSubdivision (F : Fin T'.numVertices → Finset (Fin T.numVertices)) : Prop where
  exists_linear : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
    (y : Fin T.numVertices → ℝ) =
        ∑ v, (x : Fin T'.numVertices → ℝ) v • simplexBarycentre (F v) ∧
      T'.homeo x = T.homeo y
  nonempty : ∀ v, (F v).Nonempty
  injective : Function.Injective F
  chain : ∀ s ∈ T'.complex.faces, ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v

variable {T T'} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

omit [Nonempty M] in
theorem IsFlagSubdivision.isParallel_flagField (h : T.IsFlagSubdivision T' F) :
    T'.IsParallel (flagField F) := fun t ht y hy => by
  refine ⟨?_, fun v hv => by simp [flagField, hv]⟩
  have hone : ∀ v, ∑ i, simplexBarycentre (F v) i = 1 := fun v => by
    simp [simplexBarycentre, Finset.sum_ite_mem, (h.nonempty v).ne_empty]
  obtain ⟨x, hx, -⟩ := h.exists_linear ⟨y, mem_iUnion₂.2 ⟨t, ht, hy⟩⟩
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 x.2
  calc ∑ v, flagField F y v
      = ∑ i, (∑ v, flagField F y v • simplexBarycentre (F v)) i := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hone, mul_one]
    _ = ∑ i, simplexField (x : Fin T.numVertices → ℝ) i := by
        rw [hx, simplexField_sum_simplexBarycentre hy (h.chain t ht) h.injective.injOn]
        rfl
    _ = 0 := sum_simplexField_eq_zero hxu

/-- The mixed fields of a subdivision along flags, pushed from the subdivision. -/
theorem IsFlagSubdivision.mixField_eq (h : T.IsFlagSubdivision T' F) (r a : ℝ) (q : M) :
    T.mixField T' (fun v => simplexBarycentre (F v)) r a q =
      T'.pushField (fun y => ((1 - a) * r) • flagField F y + a • simplexField y) q := by
  classical
  set p := fun v => simplexBarycentre (F v)
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  set y := (T'.homeo.symm q).1
  obtain ⟨c, hc, hcp⟩ := T.exists_face_of_subdivision T' p h.exists_linear hs
  obtain ⟨z, hz, hzq⟩ := h.exists_linear (T'.homeo.symm q)
  rw [T'.homeo.apply_symm_apply] at hzq
  have hzq' : T.homeo.symm q = z := T.homeo.injective (by simpa using hzq)
  set W := fun y => ((1 - a) * r) • flagField F y + a • simplexField y
  have hW : T'.IsParallel W := h.isParallel_flagField.combination isParallel_simplexField _ _
  obtain ⟨hW0, hW1⟩ := hW s hs y hy
  let L : (Fin T'.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ∑ v, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T'.numVertices => ℝ) v).smulRight
      (p v)
  have hL : ∀ x, L x = ∑ v, x v • p v := fun x => by simp [L]
  have hmaps : MapsTo L (closedSimplex s) (closedSimplex c) := fun x hx => by
    rw [hL]; exact sum_smul_mem_closedSimplex_of_mem hcp hx
  have heq : EqOn T'.extend (T.extend ∘ L) (closedSimplex s) := fun x hx => by
    obtain ⟨w, hw, hw'⟩ := h.exists_linear ⟨x, mem_iUnion₂.2 ⟨_, hs, hx⟩⟩
    rw [Function.comp_apply, hL, ← hw, T.extend_apply,
      show x = (⟨x, mem_iUnion₂.2 ⟨_, hs, hx⟩⟩ : geometricRealization T'.complex).1 from rfl,
      T'.extend_apply, hw']
  have hLy : L y = z.1 := (hL _).trans hz.symm
  have hD := ((T.contMDiffOn c hc (L y) (hmaps hy)).mdifferentiableWithinAt
    one_ne_zero).hasMFDerivWithinAt
  have h1 := ((hD.comp y L.hasMFDerivAt.hasMFDerivWithinAt hmaps).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall heq) (heq hy))
  have h2 := (h1.mdifferentiableWithinAt.hasMFDerivWithinAt).2
  have h1' := h1.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1' h2
  conv_rhs => rw [← T'.homeo.apply_symm_apply q, pushField_homeo hW hs _ hy]
  refine Eq.trans ?_ (hasFDerivWithinAt_closedSimplex_unique hy h1' h2 hW0
    fun v hv => hW1 v (hy.2 v hv))
  show T.mixField T' p r a q = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
    (closedSimplex c) (L y) (L (W y))
  have hLW : L (W y) = (1 - a) • r • simplexField z.1 + a • ∑ v, simplexField y v • p v := by
    rw [hz, simplexField_sum_simplexBarycentre hy (h.chain s hs) h.injective.injOn]
    simp only [W, hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
    simp only [p, flagField, mul_smul]
  rw [mixField, hzq', hLy, hLW]
  have hzc : z.1 ∈ closedSimplex c := hLy ▸ hmaps hy
  refine mfderivWithin_closedSimplex_apply_of_subset (fun i hi => ?_)
    ⟨hzc.1, fun i hi => by simpa using hi⟩
    ((T.contMDiffOn c hc _ hzc).mdifferentiableWithinAt one_ne_zero) ?_ fun i hi => ?_
  · by_contra h'
    exact (Finset.mem_filter.1 hi).2 (hzc.2 i h')
  · rw [← hLW, hL]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_congr rfl fun v _ => ?_).trans hW0
    have hone : ∑ i, p v i = 1 := by
      simp [p, simplexBarycentre, Finset.sum_ite_mem, (h.nonempty v).ne_empty]
    rw [hone, mul_one]
  · have hi0 : z.1 i = 0 := by simpa using hi
    rw [← hLW, hL, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hz, Finset.sum_apply] at hi0
    have hp0 : ∀ w, 0 ≤ p w i := fun w => by
      simp only [p, simplexBarycentre]
      split_ifs
      exacts [inv_nonneg.2 (Nat.cast_nonneg _), le_rfl]
    have h0 : y v * p v i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (hy.1.1 w) (hp0 w)).1 hi0 v (Finset.mem_univ v)
    rcases mul_eq_zero.1 h0 with e | e
    · simp [hW1 v e]
    · show W y v * p v i = 0
      rw [show p v i = 0 from e, mul_zero]

end SmoothTriangulation

end Canon

end
