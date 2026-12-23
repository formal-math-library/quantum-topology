import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Canon.Other.Proofs.Lemmas.Manifold.PL.Straighten

/-!
# Superlevel sets of functions affine on the faces

Let a function be affine on the faces of a finite complex and take no vertex to `c`. Where the
space is a piecewise-linear manifold, the set on which the function is at least `c` is one as well,
its boundary consisting of the level `c` and the old boundary above it; and it is triangulated so
that given polyhedra become full subcomplexes. A mod 2 cocycle on a triangulation of such a
superlevel set is a coboundary as soon as it is one on the union of the faces lying in it.
-/

open Set Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A piecewise-affine homeomorphism of an open part of a subset of Euclidean space onto an open
part of the half-space is a chart. -/
theorem isPLChartOn_of_leftInvOn {n : ℕ} [NeZero n] {M V W : Set (Fin n → ℝ)}
    {T S : (Fin n → ℝ) → Fin n → ℝ} (hV : IsOpen V) (hW : IsOpen W)
    (hT : IsPiecewiseAffineOn T (M ∩ V)) (hS : ContinuousOn S (W ∩ {u : Fin n → ℝ | 0 ≤ u 0}))
    (hTm : MapsTo T (M ∩ V) (W ∩ {u : Fin n → ℝ | 0 ≤ u 0}))
      (hSm : MapsTo S (W ∩ {u : Fin n → ℝ | 0 ≤ u 0}) (M ∩ V))
    (hST : LeftInvOn S T (M ∩ V)) (hTS : LeftInvOn T S (W ∩ {u : Fin n → ℝ | 0 ≤ u 0})) :
    IsPLChartOn n M V T where
  isOpen := hV
  isPiecewiseAffineOn := hT
  isEmbedding := by
    have h : IsEmbedding (hTm.restrict T (M ∩ V) _) :=
      Function.LeftInverse.isEmbedding (f := hSm.restrict S _ (M ∩ V))
        (fun a ↦ Subtype.ext (hST a.2)) (hS.mapsToRestrict hSm) (hT.1.mapsToRestrict hTm)
    exact IsEmbedding.subtypeVal.comp h
  exists_isOpen := ⟨W, hW, hTm.image_subset.antisymm fun u hu ↦ ⟨S u, hSm hu, hTS hu⟩⟩

/-- The intersection of the half-space with a further half-space, across another coordinate, has a
chart which sends the corner to the hyperplane. -/
theorem exists_corner_chart {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) (z : Fin n → ℝ)
    {q : ℝ} (hq : q ≠ 0) :
    ∃ T, IsPLChartOn n {u : Fin n → ℝ | 0 ≤ u 0 ∧ 0 ≤ q * (u i - z i)} univ T ∧
      ∀ u, u 0 = 0 → u i = z i → T u 0 = 0 := by
  let b : (Fin n → ℝ) → ℝ := fun u ↦ q * (u i - z i)
  let T : (Fin n → ℝ) → Fin n → ℝ := fun u j ↦
    if j = 0 then min (u 0) (b u) else if j = i then u 0 - b u else u j
  let S : (Fin n → ℝ) → Fin n → ℝ := fun v j ↦
    if j = 0 then v 0 + max (v i) 0 else if j = i then z i + q⁻¹ * (v 0 + max (-v i) 0) else v j
  let p : Fin n → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousAffineMap
  have hb : IsPiecewiseAffineOn b ({u | 0 ≤ u 0 ∧ 0 ≤ b u} ∩ univ) :=
    (isPiecewiseAffineOn_continuousAffineMap
      (q • (p i - ContinuousAffineMap.const ℝ _ (z i))) _).congr fun u _ ↦ by simp [b, p]
  have hS : Continuous S := by
    refine continuous_pi fun j ↦ ?_
    simp only [S]
    split_ifs <;> fun_prop
  refine ⟨T, isPLChartOn_of_leftInvOn (S := S) isOpen_univ isOpen_univ ?_ hS.continuousOn ?_ ?_ ?_
    ?_, fun u h0 hui ↦ by simp [T, b, h0, hui]⟩
  · refine isPiecewiseAffineOn_pi fun j ↦ ?_
    rcases eq_or_ne j 0 with h₀ | h₀
    · exact (((isPiecewiseAffineOn_continuousAffineMap (p 0) _).min hb)).congr fun u _ ↦ by
        simp [T, h₀, p]
    rcases eq_or_ne j i with h₁ | h₁
    · exact ((isPiecewiseAffineOn_continuousAffineMap
        (p 0 - q • (p i - ContinuousAffineMap.const ℝ _ (z i))) _)).congr fun u _ ↦ by
        simp [T, b, h₁, hi, p]
    · exact (isPiecewiseAffineOn_continuousAffineMap (p j) _).congr fun u _ ↦ by
        simp [T, h₀, h₁, p]
  · exact fun u hu ↦ ⟨trivial, by simpa [T] using le_min hu.1.1 hu.1.2⟩
  · rintro v ⟨-, hv⟩
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · simpa [S] using add_nonneg hv (le_max_right (v i) 0)
    · simp only [S, hi, if_false, if_true, add_sub_cancel_left, ← mul_assoc,
        mul_inv_cancel₀ hq, one_mul]
      exact add_nonneg hv (le_max_right _ _)
  · rintro u -
    funext j
    have hmax : min (u 0) (b u) + max (u 0 - b u) 0 = u 0 := by
      rcases le_total (u 0) (b u) with h | h <;> simp [h]
    have hmax' : min (u 0) (b u) + max (b u - u 0) 0 = b u := by
      rcases le_total (u 0) (b u) with h | h <;> simp [h]
    simp only [S, T, hi, if_false, if_true, neg_sub, hmax, hmax']
    split_ifs with h₀ h₁
    · rw [h₀]
    · rw [h₁]; simp [b, ← mul_assoc, inv_mul_cancel₀ hq]
    · rfl
  · rintro v -
    funext j
    simp only [T, S, b, hi, if_false, if_true, add_sub_cancel_left, ← mul_assoc,
      mul_inv_cancel₀ hq, one_mul]
    have hd : max (v i) 0 - max (-v i) 0 = v i := max_zero_sub_eq_self (v i)
    split_ifs with h₀ h₁
    · rw [h₀]; rcases le_total (v i) 0 with h | h <;> simp [h]
    · rw [h₁]; linarith
    · rfl

/-- In the open half-space a further half-space has a chart which sends its hyperplane to the one
that bounds the model. -/
theorem exists_halfSpace_level_chart {n : ℕ} [NeZero n] (i : Fin n) (z : Fin n → ℝ) {q : ℝ}
    (hq : q ≠ 0) :
    ∃ T, IsPLChartOn n {u : Fin n → ℝ | 0 ≤ u 0 ∧ 0 ≤ q * (u i - z i)} {u : Fin n → ℝ | 0 < u 0} T ∧
      ∀ u, u i = z i → T u 0 = 0 := by
  let σ := Equiv.swap 0 i
  let T : (Fin n → ℝ) → Fin n → ℝ := fun u j ↦ if j = 0 then q * (u i - z i) else u (σ j)
  let S : (Fin n → ℝ) → Fin n → ℝ := fun v j ↦ if j = i then z i + q⁻¹ * v 0 else v (σ j)
  have hS : Continuous S := by
    refine continuous_pi fun j ↦ ?_
    simp only [S]
    split_ifs <;> fun_prop
  have hσ : ∀ j, σ j = i ↔ j = 0 := fun j ↦ by
    rw [← σ.apply_eq_iff_eq (y := 0)]
    simp [σ]
  have hσ' : ∀ j, σ j = 0 ↔ j = i := fun j ↦ by
    rw [← σ.apply_eq_iff_eq (y := i)]
    simp [σ]
  have hTS : ∀ v, T (S v) = v := fun v ↦ funext fun j ↦ by
    simp only [T, S, hσ]
    split_ifs with h
    · subst h; simp [← mul_assoc, mul_inv_cancel₀ hq]
    · simp [σ]
  refine ⟨T, isPLChartOn_of_leftInvOn (S := S) (W := {v | 0 < S v 0})
    (isOpen_lt continuous_const (continuous_apply 0))
    (isOpen_lt continuous_const ((continuous_apply 0).comp hS)) ?_ hS.continuousOn ?_ ?_ ?_
    fun v _ ↦ hTS v, fun u hu ↦ by simp [T, hu]⟩
  · refine isPiecewiseAffineOn_pi fun j ↦ ?_
    let p : Fin n → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousAffineMap
    rcases eq_or_ne j 0 with h | h
    · exact (isPiecewiseAffineOn_continuousAffineMap
        (q • (p i - ContinuousAffineMap.const ℝ _ (z i))) _).congr fun u _ ↦ by simp [T, h, p]
    · exact (isPiecewiseAffineOn_continuousAffineMap (p (σ j)) _).congr fun u _ ↦ by
        simp [T, h, p]
  · intro u hu
    refine ⟨?_, by simpa [T] using hu.1.2⟩
    have : S (T u) = u := funext fun j ↦ by
      simp only [S, T, hσ']
      split_ifs with h
      · subst h; simp [← mul_assoc, inv_mul_cancel₀ hq]
      · simp [σ]
    show 0 < S (T u) 0
    rw [this]; exact hu.2
  · rintro v ⟨hv, hv0⟩
    refine ⟨⟨le_of_lt hv, ?_⟩, hv⟩
    simpa [S, ← mul_assoc, mul_inv_cancel₀ hq] using hv0
  · intro u _
    funext j
    simp only [S, T, hσ']
    split_ifs with h
    · subst h; simp [← mul_assoc, inv_mul_cancel₀ hq]
    · simp [σ]

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {n : ℕ} [NeZero n]

/-- At a point of the level `c` of a manifold point the superlevel set has a chart, which puts the
point on the boundary. -/
theorem exists_chart_level (hK : K.faces.Finite) {P : E → ℝ} {c : ℝ}
    (hP : ∀ t ∈ K.faces, ∀ v ∈ t, P v ≠ c) {x : E} (hxK : x ∈ K.space)
    (hx : vertexMap K P x = c) {U : Set E} {f : E → Fin n → ℝ} (hf : IsPLChartOn n K.space U f)
    (hxU : x ∈ U) :
    x ∈ plBoundary n {y ∈ K.space | c ≤ vertexMap K P y} := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hxK
  obtain ⟨v₀, h₀, v₁, h₁, hne⟩ : ∃ v₀ ∈ s, ∃ v₁ ∈ s, P v₀ ≠ P v₁ := by
    by_contra! h
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine hP s hs v hv ?_
    have hsx := openFace_subset_convexHull s hxs
    rw [← hx, vertexMap_eq_sum hs hsx, Finset.sum_congr rfl fun w hw ↦ by rw [h w hw v hv],
      ← Finset.sum_smul, (bary_spec hs hsx).2.2.1, one_smul]
  obtain ⟨W, W', g, h, i, q, hW, hW', hxW, hg, hh, hgm, hhm, hhg, hgh, hq, hg0, hval⟩ :=
    exists_affine_levelCoordinates hK P hs hxs h₀ h₁ hne hf hxU
  rw [hx] at hval
  let M : Set (Fin n → ℝ) := {u | 0 ≤ u 0 ∧ 0 ≤ q * (u i - g x i)}
  have hgm' : MapsTo g ({y ∈ K.space | c ≤ vertexMap K P y} ∩ W) (M ∩ W') := fun y hy ↦
    ⟨⟨(hgm ⟨hy.1.1, hy.2⟩).1, by linarith [hval y ⟨hy.1.1, hy.2⟩, hy.1.2]⟩,
      (hgm ⟨hy.1.1, hy.2⟩).2⟩
  have hhm' : MapsTo h (M ∩ W') ({y ∈ K.space | c ≤ vertexMap K P y} ∩ W) := fun u hu ↦ by
    have hu' : u ∈ {u : Fin n → ℝ | 0 ≤ u 0} ∩ W' := ⟨hu.1.1, hu.2⟩
    have := hval (h u) (hhm hu')
    rw [hgh hu'] at this
    exact ⟨⟨(hhm hu').1, by linarith [hu.1.2]⟩, (hhm hu').2⟩
  have hxX : x ∈ {y ∈ K.space | c ≤ vertexMap K P y} := ⟨hxK, hx.ge⟩
  suffices ∃ V T, IsPLChartOn n M V T ∧ g x ∈ V ∧ T (g x) 0 = 0 by
    obtain ⟨V, T, hT, hgV, hT0⟩ := this
    obtain ⟨U', hU', hU'eq⟩ := hT.transfer hW hW' (hg.mono fun y hy ↦ ⟨hy.1.1, hy.2⟩)
      (hh.mono fun u hu ↦ ⟨hu.1.1, hu.2⟩) hgm' hhm' (fun y hy ↦ hhg ⟨hy.1.1, hy.2⟩)
      fun u hu ↦ hgh ⟨hu.1.1, hu.2⟩
    exact ⟨hxX, U', _, hU', (hU'eq.symm.subset ⟨⟨hxX, hxW⟩, hgV⟩).2, hT0⟩
  rcases (show 0 ≤ g x 0 from (hgm ⟨hxK, hxW⟩).1).eq_or_lt with h0 | h0
  · obtain ⟨T, hT, hT0⟩ := exists_corner_chart (hg0 h0.symm) (g x) hq
    exact ⟨univ, T, hT, trivial, hT0 _ h0.symm rfl⟩
  · obtain ⟨T, hT, hT0⟩ := exists_halfSpace_level_chart i (g x) hq
    exact ⟨_, T, hT, h0, hT0 _ rfl⟩

/-- A superlevel set at a value not taken at vertices, all of whose points have charts in the
space, is a manifold; its boundary is the level together with the part of the old boundary in it.
-/
theorem isPLManifoldSet_superlevel (hK : K.faces.Finite) {P : E → ℝ} {c : ℝ}
    (hP : ∀ t ∈ K.faces, ∀ v ∈ t, P v ≠ c)
    (hX : ∀ x ∈ K.space, c ≤ vertexMap K P x → ∃ U f, IsPLChartOn n K.space U f ∧ x ∈ U) :
    IsPLManifoldSet n {y ∈ K.space | c ≤ vertexMap K P y} ∧
      plBoundary n {y ∈ K.space | c ≤ vertexMap K P y} =
        {y ∈ K.space | vertexMap K P y = c} ∪
          plBoundary n K.space ∩ {y | c ≤ vertexMap K P y} := by
  obtain ⟨O, hO, hOeq⟩ :=
    continuousOn_iff'.1 (isPiecewiseAffineOn_vertexMap hK P).1 (Ioi c) isOpen_Ioi
  have hopen : ∀ x ∈ K.space, c < vertexMap K P x → ∀ U f, IsPLChartOn n K.space U f → x ∈ U →
      IsPLChartOn n {y ∈ K.space | c ≤ vertexMap K P y} (U ∩ O) f ∧ x ∈ U ∩ O := by
    intro x hxK hx U f hf hxU
    have hf' := hf.mono (hf.isOpen.inter hO) inter_subset_left
    have he : {y ∈ K.space | c ≤ vertexMap K P y} ∩ (U ∩ O) = K.space ∩ (U ∩ O) :=
      Subset.antisymm (fun y hy ↦ ⟨hy.1.1, hy.2⟩) fun y hy ↦
        ⟨⟨hy.1, le_of_lt (hOeq.superset ⟨hy.2.2, hy.1⟩).1⟩, hy.2⟩
    exact ⟨⟨hf'.isOpen, he ▸ hf'.isPiecewiseAffineOn, he ▸ hf'.isEmbedding, he ▸ hf'.exists_isOpen⟩,
      hxU, (hOeq.subset ⟨hx, hxK⟩).1⟩
  refine ⟨fun x hx ↦ ?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨U, f, hf, hxU⟩ := hX x hx.1 hx.2
    rcases eq_or_lt_of_le hx.2 with h | h
    · obtain ⟨-, U', f', hf', hxU', -⟩ := exists_chart_level hK hP hx.1 h.symm hf hxU
      exact ⟨U', f', hf', hxU'⟩
    · exact ⟨_, f, hopen x hx.1 h U f hf hxU⟩
  · rintro x ⟨hx, U', f', hf', hxU', h0⟩
    rcases eq_or_lt_of_le hx.2 with h | h
    · exact .inl ⟨hx.1, h.symm⟩
    obtain ⟨U, f, hf, hxU⟩ := hX x hx.1 hx.2
    obtain ⟨hf'', hxU''⟩ := hopen x hx.1 h U f hf hxU
    exact .inr ⟨⟨hx.1, U, f, hf, hxU,
      (hf''.mem_plBoundary_iff ⟨hx, hxU''⟩).1 ⟨hx, U', f', hf', hxU', h0⟩⟩, hx.2⟩
  · rintro x (⟨hxK, hx⟩ | ⟨⟨hxK, U, f, hf, hxU, h0⟩, hx⟩)
    · obtain ⟨U, f, hf, hxU⟩ := hX x hxK hx.ge
      exact exists_chart_level hK hP hxK hx hf hxU
    · rcases eq_or_lt_of_le (show c ≤ vertexMap K P x from hx) with h | h
      · exact exists_chart_level hK hP hxK h.symm hf hxU
      · obtain ⟨hf', hxU'⟩ := hopen x hxK h U f hf hxU
        exact ⟨⟨hxK, hx⟩, _, f, hf', hxU', h0⟩

omit [NeZero n] in
/-- A superlevel set has a finite triangulation by small faces in which each union of given
simplices inside it is a full subcomplex. -/
theorem exists_triangulation_superlevel (hK : K.faces.Finite) (P : E → ℝ) (c : ℝ)
    {S : Set (Finset E)} (hS : S.Finite) :
    ∃ K₁ : SimplicialComplex ℝ E, K₁.faces.Finite ∧
      K₁.space = {y ∈ K.space | c ≤ vertexMap K P y} ∧
      (∀ u ∈ K₁.faces, ∃ t ∈ K.faces, (u : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      ∀ T ⊆ S, ∀ u ∈ K₁.faces,
        (↑u ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
          (openFace u ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
        convexHull ℝ (u : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
  classical
  choose g hg using fun t : K.faces ↦ exists_affine_interpolation (K.indep t.2) P
  have := hK.fintype
  let Φ : Finset (E →ᴬ[ℝ] ℝ) :=
    Finset.univ.image fun t ↦ g t - ContinuousAffineMap.const ℝ E c
  obtain ⟨K', hK', hsub, hsign, hfull⟩ := exists_subdivision hK Φ hS
  let X : Set E := {y ∈ K.space | c ≤ vertexMap K P y}
  let K₁ : SimplicialComplex ℝ E :=
    { faces := {u ∈ K'.faces | convexHull ℝ (u : Set E) ⊆ X}
      isRelLowerSet_faces := fun u hu ↦ ⟨K'.nonempty_of_mem_faces hu.1, fun v hvu hv ↦
        ⟨K'.down_closed hu.1 hvu hv, (convexHull_mono (Finset.coe_subset.2 hvu)).trans hu.2⟩⟩
      indep := fun hu ↦ K'.indep hu.1
      inter_subset_convexHull := fun hu hv ↦ K'.inter_subset_convexHull hu.1 hv.1 }
  refine ⟨K₁, hK'.subset fun u hu ↦ hu.1, Subset.antisymm ?_ ?_,
    fun u hu ↦ hsub.exists_face u hu.1, fun T hT u hu ↦ hfull T hT u hu.1⟩
  · intro y hy
    obtain ⟨u, hu, hyu⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact hu.2 hyu
  · rintro y ⟨hyK, hy⟩
    rw [← hsub.space_eq] at hyK
    obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace K' hyK
    refine SimplicialComplex.mem_space_iff.2 ⟨u, ⟨hu, fun z hz ↦ ?_⟩,
      openFace_subset_convexHull u hyu⟩
    obtain ⟨t, ht, hut⟩ := hsub.exists_face u hu
    have hut' : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_min hut (convex_convexHull ℝ _)
    have hgz : ∀ w ∈ convexHull ℝ (u : Set E), vertexMap K P w = g ⟨t, ht⟩ w := fun w hw ↦
      vertexMap_eq_affine ht (hut' hw) (hg ⟨t, ht⟩)
    refine ⟨K.convexHull_subset_space ht (hut' hz), ?_⟩
    by_contra hlt
    rw [hgz z hz, not_le] at hlt
    obtain ⟨w, hwu, hw⟩ := exists_mem_openFace_inter hz
      (isOpen_lt (g ⟨t, ht⟩).continuous continuous_const) hlt
    have hsw := hsign u hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨t, ht⟩)) y hyu w hwu
    simp only [ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply] at hsw
    rw [sign_neg (sub_neg.2 (show g ⟨t, ht⟩ w < c from hw)), sign_eq_neg_one_iff] at hsw
    rw [hgz y (openFace_subset_convexHull u hyu)] at hy
    linarith

omit [NeZero n] in
/-- A cocycle on a triangulation of a superlevel set is a coboundary if it is one on the union of
the faces of the given complex with no vertex below the level. -/
theorem exists_coboundary_superlevel (hK : K.faces.Finite) {P : E → ℝ} {c : ℝ}
    {K₁ : SimplicialComplex ℝ E} (hK₁ : K₁.faces.Finite)
    (hspace : K₁.space = {y ∈ K.space | c ≤ vertexMap K P y}) {z : E → E → ZMod 2}
    (hz : IsEdgeCocycle K₁ z) {A : Set E}
    (hA : A = ⋃ t ∈ {t ∈ K.faces | ∀ v ∈ t, c ≤ P v}, convexHull ℝ (t : Set E))
    (hAsub : ∀ u ∈ K₁.faces, (openFace u ∩ A).Nonempty → convexHull ℝ (u : Set E) ⊆ A)
    {φ : E → ZMod 2} (hφ : ∀ u ∈ K₁.faces, convexHull ℝ (u : Set E) ⊆ A →
      ∀ a ∈ u, ∀ b ∈ u, z a b = φ a + φ b) :
    ∃ ψ : E → ZMod 2, ∀ u ∈ K₁.faces, ∀ a ∈ u, ∀ b ∈ u, z a b = ψ a + ψ b := by
  classical
  let V : Finset E := hK₁.toFinset.biUnion id
  have hV : ∀ u ∈ K₁.faces, u ⊆ V := fun u hu ↦
    Finset.subset_biUnion_of_mem id (hK₁.mem_toFinset.2 hu)
  let σ : E → E × (V × ZMod 2 → ℝ) := vertexMap K₁ fun v ↦ DoubleCover.liftVertex V v (φ v)
  have hσc : ContinuousOn σ K₁.space := (isPiecewiseAffineOn_vertexMap hK₁ _).1
  have hAsp : A ⊆ K₁.space := by
    rw [hA, hspace]
    refine iUnion₂_subset fun t ht y hy ↦ ⟨K.convexHull_subset_space ht.1 hy, ?_⟩
    rw [vertexMap_eq_sum ht.1 hy]
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec ht.1 hy
    calc c = ∑ v ∈ t, bary K v y * c := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (ht.2 v hv) (hnn v)
  have hσA : ∀ y ∈ A, σ y ∈ (DoubleCover.complex V hz hV).space ∧ (σ y).1 = y := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace K₁ (hAsp hy)
    have huA := hAsub u hu ⟨y, hyu, hy⟩
    obtain ⟨a, ha⟩ := K₁.nonempty_of_mem_faces hu
    obtain ⟨w, hw, hw1, rfl⟩ := hyu
    have hrw : ∑ b ∈ u, w b • DoubleCover.liftVertex V b (φ b) =
        ∑ b ∈ u, w b • DoubleCover.liftVertex V b (φ a + z a b) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [hφ u hu huA a ha b hb, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hval : σ (∑ b ∈ u, w b • b) = ∑ b ∈ u, w b • DoubleCover.liftVertex V b (φ b) := by
      have hmem := Finset.mem_convexHull'.2 ⟨w, fun b hb ↦ (hw b hb).le, hw1, rfl⟩
      rw [show σ = vertexMap K₁ _ from rfl, vertexMap_eq_sum hu hmem]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [bary_eq hu (fun b hb ↦ (hw b hb).le) hw1, if_pos hb]
    rw [hval]
    exact ⟨hrw ▸ DoubleCover.sum_mem_space hz hV hu ha _ (fun b hb ↦ (hw b hb).le) hw1,
      DoubleCover.fst_sum ..⟩
  let I : Set (Finset E) := {t ∈ K.faces | ∃ v ∈ t, c ≤ P v}
  let C : Finset E → Set E := fun t ↦ convexHull ℝ (t : Set E) ∩ K₁.space
  have hconv : ∀ t ∈ K.faces, Convex ℝ (C t) := fun t ht ↦ by
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) P
    have : C t = convexHull ℝ (t : Set E) ∩ (g : E →ᵃ[ℝ] ℝ) ⁻¹' Ici c := by
      ext y
      simp only [C, hspace, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici,
        ContinuousAffineMap.coe_toAffineMap]
      exact ⟨fun h ↦ ⟨h.1, vertexMap_eq_affine ht h.1 hg ▸ h.2.2⟩,
        fun h ↦ ⟨h.1, K.convexHull_subset_space ht h.1, (vertexMap_eq_affine ht h.1 hg).symm ▸ h.2⟩⟩
    rw [this]
    exact (convex_convexHull ℝ _).inter ((convex_Ici c).affine_preimage _)
  have hvA : ∀ t ∈ K.faces, ∀ v ∈ t, c ≤ P v → v ∈ A := fun t ht v hv hc ↦ by
    rw [hA]
    exact mem_biUnion (x := {v}) ⟨K.down_closed ht (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), by simpa using hc⟩ (by simp)
  choose w hwt hwP using fun t : I ↦ t.2.2
  have hwC : ∀ t : I, w t ∈ C t := fun t ↦
    ⟨subset_convexHull ℝ _ (hwt t), hAsp (hvA t t.2.1 _ (hwt t) (hwP t))⟩
  choose L hL hLm hLs hLw using fun t : I ↦ DoubleCover.exists_lift hz hV hK₁ (hconv t t.2.1)
    ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).congr
      fun _ _ ↦ rfl) (fun y hy ↦ hy.2) (hwC t) (hσA _ (hvA t t.2.1 _ (hwt t) (hwP t))).1
    (hσA _ (hvA t t.2.1 _ (hwt t) (hwP t))).2
  -- the lift over a cell is the given one at the vertices above the level
  have hLv : ∀ t : I, ∀ v ∈ t.1, c ≤ P v → L t v = σ v := fun t v hv hc ↦ by
    let u := t.1.filter fun v ↦ c ≤ P v
    have hu : u ∈ K.faces := K.down_closed t.2.1 (Finset.filter_subset _ _)
      ⟨v, Finset.mem_filter.2 ⟨hv, hc⟩⟩
    have huA : convexHull ℝ (u : Set E) ⊆ A := fun y hy ↦ by
      rw [hA]
      exact mem_biUnion (show u ∈ {t ∈ K.faces | ∀ v ∈ t, c ≤ P v} from
        ⟨hu, fun v hv ↦ (Finset.mem_filter.1 hv).2⟩) hy
    have huC : convexHull ℝ (u : Set E) ⊆ C t := fun y hy ↦
      ⟨convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hy, hAsp (huA hy)⟩
    exact DoubleCover.eqOn_of_fst_eq hz hV hK₁ (convex_convexHull ℝ _).isPreconnected
      ((hL t).1.mono huC) (hσc.mono (huA.trans hAsp)) ((hLm t).mono_left huC)
      (fun y hy ↦ (hσA y (huA hy)).1)
      (fun y hy ↦ ((hLs t) y (huC hy)).trans (hσA y (huA hy)).2.symm)
      (subset_convexHull ℝ _ (Finset.mem_filter.2 ⟨hwt t, hwP t⟩ : w t ∈ u)) (hLw t)
      (subset_convexHull ℝ _ (Finset.mem_filter.2 ⟨hv, hc⟩ : v ∈ u))
  have hex : ∀ t ∈ K.faces, (C t).Nonempty → ∃ v ∈ t, c ≤ P v := by
    rintro t ht ⟨y, hyt, hy⟩
    by_contra! h
    rw [hspace] at hy
    have h' := hy.2
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec ht hyt
    obtain ⟨v, hv, hbv⟩ : ∃ v ∈ t, 0 < bary K v y := by
      by_contra! hb
      linarith [Finset.sum_nonpos hb]
    rw [vertexMap_eq_sum ht hyt] at h'
    have : ∑ v ∈ t, bary K v y • P v < ∑ v ∈ t, bary K v y * c :=
      Finset.sum_lt_sum (fun v hv ↦ mul_le_mul_of_nonneg_left (h v hv).le (hnn v))
        ⟨v, hv, mul_lt_mul_of_pos_left (h v hv) hbv⟩
    rw [← Finset.sum_mul, hsum, one_mul] at this
    linarith
  have hagree : ∀ t t' : I, EqOn (L t) (L t') (C t ∩ C t') := by
    intro t t' y hy
    have hu := K.inter_subset_convexHull t.2.1 t'.2.1 ⟨hy.1.1, hy.2.1⟩
    rw [← Finset.coe_inter] at hu
    have hne : (t.1 ∩ t'.1).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hu⟩)
    have huf := K.down_closed t.2.1 Finset.inter_subset_left hne
    obtain ⟨v, hv, hc⟩ := hex _ huf ⟨y, hu, hy.1.2⟩
    have hl : C (t.1 ∩ t'.1) ⊆ C t := inter_subset_inter_left _
      (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left))
    have hr : C (t.1 ∩ t'.1) ⊆ C t' := inter_subset_inter_left _
      (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right))
    exact DoubleCover.eqOn_of_fst_eq hz hV hK₁ (hconv _ huf).isPreconnected ((hL t).1.mono hl)
      ((hL t').1.mono hr) ((hLm t).mono_left hl) ((hLm t').mono_left hr)
      (fun y hy ↦ (hLs t y (hl hy)).trans (hLs t' y (hr hy)).symm)
      (a := v) ⟨subset_convexHull ℝ _ hv, hAsp (hvA _ huf v hv hc)⟩
      ((hLv t v (Finset.mem_inter.1 hv).1 hc).trans (hLv t' v (Finset.mem_inter.1 hv).2 hc).symm)
      ⟨hu, hy.1.2⟩
  have hcover : ∀ y ∈ K₁.space, ∃ t : I, y ∈ C t := fun y hy ↦ by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1
      (show y ∈ K.space from (hspace.subset hy).1)
    exact ⟨⟨t, ht, hex t ht ⟨y, hyt, hy⟩⟩, hyt, hy⟩
  have : Finite I := (hK.subset fun t ht ↦ ht.1).to_subtype
  let G : E → E × (V × ZMod 2 → ℝ) := fun y ↦
    if h : ∃ t : I, y ∈ C t then L h.choose y else 0
  have hG : ∀ t : I, EqOn G (L t) (C t) := fun t y hy ↦ by
    have h : ∃ t : I, y ∈ C t := ⟨t, hy⟩
    simp only [G, dif_pos h]
    exact hagree _ _ ⟨h.choose_spec, hy⟩
  have hcl : IsClosed K₁.space :=
    hK₁.isClosed_biUnion fun u _ ↦ u.finite_toSet.isClosed_convexHull ℝ
  have hGc : ContinuousOn G K₁.space := by
    refine ((locallyFinite_of_finite fun t : I ↦ C t).continuousOn_iUnion (fun t ↦ ?_)
      fun t ↦ (hL t).1.congr (hG t)).mono fun y hy ↦ mem_iUnion.2 (hcover y hy)
    exact (t.1.finite_toSet.isClosed_convexHull ℝ).inter hcl
  obtain ⟨ψ, hψ⟩ := DoubleCover.exists_coboundary_of_section hz hV hK₁ hGc
    (fun y hy ↦ by obtain ⟨t, ht⟩ := hcover y hy; rw [hG t ht]; exact hLm t ht)
    (fun y hy ↦ by obtain ⟨t, ht⟩ := hcover y hy; rw [hG t ht]; exact hLs t y ht)
  exact ⟨ψ, fun u hu ↦ hψ u hu (K₁.convexHull_subset_space hu)⟩

end Canon
