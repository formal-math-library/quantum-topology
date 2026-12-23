import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.StageField
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreHalfEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShiftRegions
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldHybrid

/-!
# The shifted singular field on shifted cores

Let the cores of disjoint shifted tubes make up a subcomplex of a triangulation. Then for small
widths the singular field, changed next to the subcomplex into a field that a finite stage of the
shift gives, vanishes only at the barycentres off the subcomplex and is homotopic to the singular
field off thin regions round the half edges and those barycentres.

## Main results

* `Canon.ShiftedTube.exists_regions_stageField`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Nonempty M]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- A small value of a continuous nonnegative function puts a point in a neighbourhood of its
zeros. -/
theorem exists_pos_forall_lt_mem {O : M → ℝ} (hO : Continuous O) (h0 : ∀ q, 0 ≤ O q) {W : Set M}
    (hW : IsOpen W) (hzero : ∀ q, O q = 0 → q ∈ W) : ∃ δ > 0, ∀ q, O q < δ → q ∈ W := by
  rcases (Wᶜ).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun q _ => compl_empty_iff.1 h ▸ mem_univ q⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hW.isClosed_compl.isCompact.exists_isMinOn h hO.continuousOn
  exact ⟨O q₀, (h0 q₀).lt_of_ne' fun h => hq₀ (hzero _ h),
    fun q hq => by_contra fun hqW => not_le.2 hq (hmin hqW)⟩

namespace SmoothTriangulation

variable {T T' : SmoothTriangulation 3 M}

omit [T2Space M] [CompactSpace M] in
/-- The singular field vanishes just at the barycentres of the faces. -/
private theorem stiefelField_eq_zero_iff' (p : M) :
    T.stiefelField p = 0 ↔ ∃ s ∈ T.complex.faces, p = T.extend (simplexBarycentre s) := by
  classical
  constructor
  · intro h
    have hzero := eq_zero_of_pushField_eq_zero T.isParallel_simplexField h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (T.homeo.symm p).2
    set x := (T.homeo.symm p).1
    set u := Finset.univ.filter fun v => x v ≠ 0
    have hune : u.Nonempty := by
      by_contra hu
      refine zero_ne_one (α := ℝ) (Eq.trans ?_ hxt.1.2)
      refine (Finset.sum_eq_zero fun v _ => ?_).symm
      by_contra hv
      exact hu ⟨v, by simp [u, x, hv]⟩
    have hsub : u ⊆ t := fun v hv => by_contra fun h => (Finset.mem_filter.1 hv).2 (hxt.2 v h)
    obtain ⟨w, hw⟩ := hune
    have hall : ∀ v ∈ u, x v = x w := fun v hv =>
      eq_of_simplexField_eq_zero hzero (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
    refine ⟨u, (T.complex.isRelLowerSet_faces ht).2 hsub ⟨w, hw⟩, ?_⟩
    have hsum : (u.card : ℝ) * x w = 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hall,
        Finset.sum_filter_ne_zero, hxt.1.2]
    have hx : x = simplexBarycentre u := funext fun v => by
      by_cases hv : v ∈ u
      · rw [simplexBarycentre, if_pos hv, hall v hv, eq_inv_of_mul_eq_one_right hsum]
      · rw [simplexBarycentre, if_neg hv]
        simpa [u] using hv
    rw [← hx]
    exact ((T.extend_apply _).trans (T.homeo.apply_symm_apply p)).symm
  · rintro ⟨s, hs, rfl⟩
    have hn := Finset.card_ne_zero.2 ((T.complex.isRelLowerSet_faces hs).1)
    have hb : simplexBarycentre s ∈ closedSimplex s := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
      · simp only [simplexBarycentre]; split_ifs <;> positivity
      · simp [simplexBarycentre, Finset.sum_ite_mem, hn]
    have h := pushField_homeo T.isParallel_simplexField hs ⟨_, mem_iUnion₂.2 ⟨s, hs, hb⟩⟩ hb
    rw [← T.extend_apply, pushField_simplexField] at h
    refine h.trans ?_
    rw [show simplexField (simplexBarycentre s) = 0 from funext fun i => ?_]
    · exact map_zero _
    have hsq : ∑ j, simplexBarycentre s j ^ 2 = (s.card : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl (g := fun j => if j ∈ s then ((s.card : ℝ)⁻¹) ^ 2 else 0)
        fun j _ => by simp only [simplexBarycentre]; split_ifs <;> simp, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, pow_two, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]
    simp only [simplexField, hsq, Pi.zero_apply]
    by_cases hi : i ∈ s <;> simp [simplexBarycentre, hi]

omit [CompactSpace M] [T2Space M] in
/-- Where the singular field has no zero, the point is no vertex of a subdivision along flags. -/
theorem IsFlagSubdivision.exists_ne_ne_zero {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
    (h : T.IsFlagSubdivision T' F) {q : M} (hq : T.stiefelField q ≠ 0) :
    ∃ a c, a ≠ c ∧ (T'.homeo.symm q).1 a ≠ 0 ∧ (T'.homeo.symm q).1 c ≠ 0 := by
  classical
  obtain ⟨x, hx, hxq⟩ := h.exists_linear (T'.homeo.symm q)
  rw [T'.homeo.apply_symm_apply] at hxq
  obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  set y := (T'.homeo.symm q).1
  obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by
    by_contra! h0
    exact zero_ne_one ((Finset.sum_eq_zero fun v _ => h0 v).symm.trans hy.1.2)
  by_contra! hall
  refine hq ((stiefelField_eq_zero_iff' q).2 ⟨F a, ?_, ?_⟩)
  · have hxF : x.1 = simplexBarycentre (F a) := by
      rw [hx, Finset.sum_eq_single a (fun v _ hv => by rw [hall a v hv.symm ha, zero_smul])
        (by simp)]
      have : y a = 1 := by
        rw [← hy.1.2, Finset.sum_eq_single a (fun v _ hv => hall a v hv.symm ha) (by simp)]
      rw [this, one_smul]
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 x.2
    refine (T.complex.isRelLowerSet_faces hu).2 (fun i hi => by_contra fun hiu => ?_) (h.nonempty a)
    have := hxu.2 i hiu
    rw [hxF] at this
    simp [simplexBarycentre, hi, (Finset.card_pos.2 (h.nonempty a)).ne'] at this
  · rw [hxq, ← T.extend_apply, hx,
      Finset.sum_eq_single a (fun v _ hv => by rw [hall a v hv.symm ha, zero_smul]) (by simp)]
    have : y a = 1 := by
      rw [← hy.1.2, Finset.sum_eq_single a (fun v _ hv => hall a v hv.symm ha) (by simp)]
    rw [this, one_smul]

end SmoothTriangulation

namespace ShiftedTube

omit [CompactSpace M] [Nonempty M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Less than a turn of the curve is the image of a segment under an open embedding of space. -/
theorem exists_isOpenEmbedding_segment (S : ShiftedTube M) {l u : ℝ} (h : |u - l| < 1) :
    ∃ (φ : (EuclideanSpace ℝ (Fin 3)) → M) (a c : (EuclideanSpace ℝ (Fin 3))), IsOpenEmbedding φ ∧
      φ '' segment ℝ a c = (fun t => S.tube (t, S.curve t)) '' uIcc l u := by
  obtain ⟨m, r, hr, hr2, hl, hu⟩ : ∃ m r : ℝ, 0 < r ∧ 2 * r < 1 ∧ l ∈ ball m r ∧ u ∈ ball m r := by
    refine ⟨(l + u) / 2, (|u - l| + 1) / 4, by linarith [abs_nonneg (u - l)], by linarith, ?_, ?_⟩
      <;> rw [mem_ball, Real.dist_eq, abs_lt] <;>
      constructor <;> linarith [neg_abs_le (u - l), le_abs_self (u - l)]
  set g₁ := OpenPartialHomeomorph.univBall m r
  set g₂ := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2)
  have hs₁ : g₁.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht₁ : g₁.target = ball m r := OpenPartialHomeomorph.univBall_target _ hr
  have hs₂ : g₂.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht₂ : g₂.target = ball 0 (1 / 2) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hb₁ : ∀ x, g₁ x ∈ ball m r := fun x => ht₁ ▸ g₁.map_source (by simp [hs₁])
  have hb₂ : ∀ x, g₂ x ∈ ball (0 : ℂ) (1 / 2) := fun x => ht₂ ▸ g₂.map_source (by simp [hs₂])
  obtain ⟨K, hK⟩ := S.exists_lipschitz
  let E : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℝ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let shear : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := fun p => (p.1, p.2 + S.curve p.1)
      invFun := fun p => (p.1, p.2 - S.curve p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hK.continuous.comp
        continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hK.continuous.comp
        continuous_fst)) }
  let g : (EuclideanSpace ℝ (Fin 3)) → ℝ × ℂ := fun x => shear (g₁ (E x).1, g₂ (E x).2)
  have hg : IsOpenEmbedding g := shear.isOpenEmbedding.comp
    (((g₁.isOpenEmbedding hs₁).prodMap (g₂.isOpenEmbedding hs₂)).comp
      E.toHomeomorph.isOpenEmbedding)
  have hsmall : ∀ x, ‖(g x).2‖ < 1 := fun x => by
    have h1 := mem_ball_zero_iff.1 (hb₂ (E x).2)
    exact (norm_add_le _ _).trans_lt (by linarith [S.norm_curve_le (g₁ (E x).1)])
  have hopen : IsOpenMap S.tube :=
    (show IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ S.tube from S.tube_localDiffeomorph).isOpenMap
  have hφ : IsOpenEmbedding (S.tube ∘ g) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((continuous_iff_continuousAt.2 fun p =>
        (S.tube_localDiffeomorph p).contMDiffAt.continuousAt).comp hg.continuous)
      (fun x y hxy => hg.injective ?_) (hopen.comp hg.isOpenMap)
    obtain ⟨h2, k, hk⟩ := S.tube_eq_imp _ _ (hsmall x) (hsmall y) hxy
    have hx := hb₁ (E x).1
    have hy := hb₁ (E y).1
    rw [mem_ball, Real.dist_eq, abs_lt] at hx hy
    have hk' : g₁ (E y).1 = g₁ (E x).1 + k := hk
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast this)
    exact Prod.ext (by rw [hk0, Int.cast_zero, add_zero] at hk; exact hk.symm) h2.symm
  have hmono : StrictMono g₁ ∨ StrictAnti g₁ :=
    (g₁.isOpenEmbedding hs₁).continuous.strictMono_of_inj (g₁.isOpenEmbedding hs₁).injective
  have hα : g₁ (g₁.symm l) = l := g₁.right_inv (ht₁.symm ▸ hl)
  have hβ : g₁ (g₁.symm u) = u := g₁.right_inv (ht₁.symm ▸ hu)
  refine ⟨S.tube ∘ g, E.symm (g₁.symm l, 0), E.symm (g₁.symm u, 0), hφ, ?_⟩
  have himage : g₁ '' uIcc (g₁.symm l) (g₁.symm u) = uIcc l u := by
    refine Subset.antisymm ?_ ?_
    · rcases hmono with h | h
      · exact h.monotone.image_uIcc_subset.trans_eq (by rw [hα, hβ])
      · exact h.antitone.image_uIcc_subset.trans_eq (by rw [hα, hβ])
    · have := intermediate_value_uIcc
        ((g₁.isOpenEmbedding hs₁).continuous.continuousOn (s := uIcc (g₁.symm l) (g₁.symm u)))
      rwa [hα, hβ] at this
  have h0 : g₂ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  rw [← himage, image_image, image_comp]
  have hseg : segment ℝ (E.symm (g₁.symm l, 0)) (E.symm (g₁.symm u, 0)) =
      (fun t : ℝ => E.symm (t, (0 : ℂ))) '' uIcc (g₁.symm l) (g₁.symm u) := by
    rw [← segment_eq_uIcc]
    exact (image_segment ℝ ((E.symm.toLinearMap.comp (LinearMap.inl ℝ ℝ ℂ)).toAffineMap) _ _).symm
  rw [hseg, image_image, image_image]
  refine congrArg (· '' _) (funext fun t => ?_)
  simp only [g, ContinuousLinearEquiv.apply_symm_apply, h0]
  change S.tube (g₁ t, (0 : ℂ) + S.curve (g₁ t)) = _
  rw [zero_add]

variable {ι : Type*} [Finite ι] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

omit [Finite ι] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The segments in graphs and finitely many further points lie on segments in charts that are
disjoint. -/
private theorem exists_segment_embeddings [IsManifold (𝓡 3) ∞ M] {J P : Type*}
    (S : ι → ShiftedTube M) (Seg : J → Set M) (pt : P → M)
    (hSeg : ∀ j, ∃ (i : ι) (l u : ℝ), |u - l| < 1 ∧
      Seg j = (fun t => (S i).tube (t, (S i).curve t)) '' uIcc l u)
    (hd : Pairwise fun j j' => Disjoint (Seg j) (Seg j')) (hoff : ∀ j k, pt k ∉ Seg j)
    (hpt : Injective pt) :
    ∃ (Φ : J ⊕ P → (EuclideanSpace ℝ (Fin 3)) → M) (a c : J ⊕ P → (EuclideanSpace ℝ (Fin 3))),
        (∀ j, IsOpenEmbedding (Φ j)) ∧
      (Pairwise fun i j => Disjoint (Φ i '' segment ℝ (a i) (c i))
        (Φ j '' segment ℝ (a j) (c j))) ∧
      (∀ j, Φ (Sum.inl j) '' segment ℝ (a (Sum.inl j)) (c (Sum.inl j)) = Seg j) ∧
      ∀ k, Φ (Sum.inr k) '' segment ℝ (a (Sum.inr k)) (c (Sum.inr k)) = {pt k} := by
  choose iv lv uv hlen himage using hSeg
  choose φv av cv hφv hseg' using fun j => (S (iv j)).exists_isOpenEmbedding_segment (hlen j)
  choose φp hφp _ hφp0 using fun k => Smoothing.exists_isOpenEmbedding_apply_zero (pt k)
  have hl : ∀ j, φv j '' segment ℝ (av j) (cv j) = Seg j := fun j =>
    (hseg' j).trans (himage j).symm
  have hr : ∀ k, φp k '' segment ℝ (0 : (EuclideanSpace ℝ (Fin 3))) 0 = {pt k} := fun k => by
    rw [segment_same, image_singleton, hφp0]
  refine ⟨Sum.elim φv φp, Sum.elim av fun _ => 0, Sum.elim cv fun _ => 0, Sum.rec hφv hφp, ?_,
    hl, hr⟩
  rintro (j | k) (j' | k') hne <;> simp only [Sum.elim_inl, Sum.elim_inr, hl, hr]
  · exact hd fun h => hne (congrArg Sum.inl h)
  · exact disjoint_singleton_right.2 (hoff j k')
  · exact disjoint_singleton_left.2 (hoff j' k)
  · exact disjoint_singleton.2 fun h => hne (congrArg Sum.inr (hpt h))

omit [Finite ι] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- A time at which the subcomplex has a slope in one parametrisation has one in another. -/
private theorem hasStrictDerivAt_curve_of_eq (S : ι → ShiftedTube M)
    (hinj : ∀ i j p q, (S i).tube p = (S j).tube q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    {i i' : ι} {t t' : ℝ} {σ : ℂ}
    (he : (S i').tube (t', (S i').curve t') = (S i).tube (t, (S i).curve t))
    (hσ : HasStrictDerivAt (S i').curve σ t') : HasStrictDerivAt (S i).curve σ t := by
  obtain ⟨rfl, -, k, hk⟩ := hinj _ _ _ _ he
  have hk' : t = t' + k := hk
  subst hk'
  have hper : (S i').curve = fun u => (S i').curve (u - k) := funext fun u => by
    simpa using (((S i').periodic_curve).sub_int_mul_eq k (x := u)).symm
  rw [hper]
  simpa [Function.comp_def] using (by simpa using hσ :
    HasStrictDerivAt (S i').curve σ (t' + k - k)).scomp (t' + k)
      ((hasStrictDerivAt_id (t' + k : ℝ)).sub_const (k : ℝ))

omit [Finite ι] [T2Space M] [CompactSpace M] in
/-- The barycentre of a face lies on a subcomplex only with the face. -/
private theorem offWeight_barycentre_eq_zero_iff (hF : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces) :
    T'.offWeight (Finset.univ.filter fun w => ¬F w ⊆ C) (T.extend (simplexBarycentre f)) = 0 ↔
      f ⊆ C := by
  have hn := Finset.card_ne_zero.2 ((T.complex.isRelLowerSet_faces hf).1)
  have hb : simplexBarycentre f ∈ closedSimplex f := by
    refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => if_neg hw⟩
    · simp only [simplexBarycentre]; split_ifs <;> positivity
    · simp [simplexBarycentre, Finset.sum_ite_mem, hn]
  rw [hF.offWeight_eq_zero_iff C, ← T.offWeight_compl_eq_zero_iff,
    show T.extend (simplexBarycentre f) =
    T.homeo ⟨_, mem_iUnion₂.2 ⟨f, hf, hb⟩⟩ from T.extend_apply ⟨_, mem_iUnion₂.2 ⟨f, hf, hb⟩⟩,
    SmoothTriangulation.offWeight, T.homeo.symm_apply_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun w _ => hb.1.1 w]
  refine ⟨fun h w hw => by_contra fun hwC => ?_, fun h w hw => ?_⟩
  · have := h w (Finset.mem_compl.2 hwC)
    simp [simplexBarycentre, hw, hn] at this
  · exact hb.2 w fun hwf => Finset.mem_compl.1 hw (h hwf)

omit [Finite ι] [T2Space M] [CompactSpace M] in
private theorem extend_barycentre_injective {C : Finset (Fin T.numVertices)} :
    Injective fun f : {f // f ∈ T.complex.faces ∧ ¬f ⊆ C} => T.extend (simplexBarycentre f.1) := by
  intro f f' heq
  have hz : ∀ g : {f // f ∈ T.complex.faces ∧ ¬f ⊆ C},
      simplexBarycentre g.1 ∈ geometricRealization T.complex := fun g => by
    have hn := Finset.card_ne_zero.2 ((T.complex.isRelLowerSet_faces g.2.1).1)
    refine mem_iUnion₂.2 ⟨g.1, g.2.1, ⟨⟨fun w => ?_, ?_⟩, fun w hw => if_neg hw⟩⟩
    · simp only [simplexBarycentre]; split_ifs <;> positivity
    · simp [simplexBarycentre, Finset.sum_ite_mem, hn]
  have hbe : simplexBarycentre f.1 = simplexBarycentre f'.1 := congrArg Subtype.val
    (T.homeo.injective ((T.extend_apply ⟨_, hz f⟩).symm.trans
      (heq.trans (T.extend_apply ⟨_, hz f'⟩))))
  refine Subtype.ext (Finset.ext fun w => ?_)
  have hw := congrFun hbe w
  have hf0 := (T.complex.isRelLowerSet_faces f.2.1).1.card_pos.ne'
  have hf0' := (T.complex.isRelLowerSet_faces f'.2.1).1.card_pos.ne'
  by_cases h1 : w ∈ f.1 <;> by_cases h2 : w ∈ f'.1 <;>
    simp [simplexBarycentre, h1, h2] at hw ⊢
  · exact hf0 (by simp [hw])
  · exact hf0' (by exact_mod_cast hw.symm)

omit [CompactSpace M] in
/-- Shifted cores that make up a subcomplex have half edges, one ending at each vertex, the later
one for the given signs. For all small widths and collar fields next to them, the singular field
shifted to a continuous field that agrees with the collar field from the width on, without a zero
on their segment, vanishes only at the barycentres off the subcomplex, is the singular field near
them, and is homotopic to it off any thin regions round the half edges and those barycentres. -/
theorem exists_regions_stageField [CompactSpace M] [ConnectedSpace M]
    (hF : T.IsFlagSubdivision T' F) (C : Finset (Fin T.numVertices)) (S : ι → ShiftedTube M)
    (hinj : ∀ i j p q, (S i).tube p = (S j).tube q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hslope : ∀ i t σ, HasStrictDerivAt (S i).curve σ t →
      Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
        (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 σ))
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hC : T.simplex C = ⋃ i, h '' range fun t => (S i).tube (t, 0)) :
    let D := Finset.univ.filter fun w => ¬F w ⊆ C
    ∃ (v : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} → Fin T.numVertices) (ε₀ : ℝ),
      Injective v ∧ (∀ e, v e ∈ e.1) ∧ (∀ w ∈ C, ∃ e, v e = w) ∧
      (∀ e, ∃ (i : ι) (l u : ℝ), 0 < s i * (u - l) ∧ |u - l| < 1 ∧
        h ((S i).tube (u, 0)) = T.extend (Pi.single (v e) 1) ∧
        T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) =
          (fun t => h ((S i).tube (t, 0))) '' uIcc l u) ∧
      0 < ε₀ ∧
      ∀ (e : ℝ) (b R bH : ∀ q : M, TangentSpace (𝓡 3) q), 0 < e → 4 * e ≤ ε₀ →
        (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
            (EuclideanSpace ℝ (Fin 3))) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x) ((s i * collarCutoff ‖x.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) →
        (∀ i, ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) →
        (∀ i, ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) →
        (∀ A : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A →
            ∃ σ, HasStrictDerivAt (S i).curve σ t ∧
              Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
                (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 σ)) →
          Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) →
        ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
          {q | 0 < T'.offWeight D q} →
        (∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ r ∈ Icc (0 : ℝ) 1,
          (1 - r) • b q + r • R q ≠ 0 ∧ (1 - r) • R q + r • T'.pushField (scaleOff D) q ≠ 0) →
        (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) →
        (∀ q, e ≤ T'.offWeight D q → bH q = b q) →
        (∀ q, T'.offWeight D q < e → bH q ≠ 0) →
        (∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • bH q ≠ 0) →
        (∀ q, T'.coreShift D e bH R T.stiefelField q = 0 ↔
          ∃ f ∈ T.complex.faces, ¬f ⊆ C ∧ q = T.extend (simplexBarycentre f)) ∧
        (∀ f ∈ T.complex.faces, ¬f ⊆ C → ∀ᶠ q in 𝓝 (T.extend (simplexBarycentre f)),
          T'.coreShift D e bH R T.stiefelField q = T.stiefelField q) ∧
        ∀ C' : Set M, IsClosed C' →
          (∀ e, Disjoint C'
            (T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1))) →
          (∀ f ∈ T.complex.faces, ¬f ⊆ C → T.extend (simplexBarycentre f) ∉ C') →
          ∃ U K : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} ⊕
              {f // f ∈ T.complex.faces ∧ ¬f ⊆ C} → Set M,
            (∀ j, IsPuncturedRegion (U j) (K j) ∧ Disjoint (U j) C') ∧
            Pairwise (fun i j => Disjoint (U i) (U j)) ∧
            (∀ e, T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) ⊆
              K (Sum.inl e)) ∧
            (∀ f, T.extend (simplexBarycentre f.1) ∈ K (Sum.inr f)) ∧
            AreHomotopicOn (⋃ j, K j)ᶜ T.stiefelField
              (T'.coreShift D e bH R T.stiefelField) := by
  intro D
  classical
  have hcurve : ∀ i t, h ((S i).tube (t, 0)) = (S i).tube (t, (S i).curve t) := fun i t => by
    rw [hh, shift_apply]
    simp [(S i).family_zero]
  have hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j :=
    fun i j p q _ _ e => (hinj i j p q e).1
  have hO : ∀ q, T.offWeight Cᶜ q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q := fun q => by
    rw [T.offWeight_compl_eq_zero_iff, hC]
    simp [hcurve]
  obtain ⟨v, hvinj, hvmem, hvsurj, hvdisj, hvtime, hvcore⟩ := exists_halfEdges hdisj hO hs
  let Seg : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} → Set M := fun e =>
    T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1)
  set O := T'.offWeight D
  have hO' : ∀ q, O q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q := fun q =>
    (hF.offWeight_eq_zero_iff C q).trans ((T.offWeight_compl_eq_zero_iff C q).symm.trans (hO q))
  have hOc : Continuous O := SmoothTriangulation.continuous_offWeight D
  have hO0 : ∀ q, 0 ≤ O q := fun q => Finset.sum_nonneg fun w _ => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
    exact hy.1.1 w
  have hK : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → (O ((S i).tube p) = 0 ↔ p.2 = (S i).curve p.1) :=
    fun i p hp => offWeight_tube_eq_zero_iff hdisj hO' i hp
  obtain ⟨ε, hε, hreg⟩ := SmoothTriangulation.exists_regions_coreShift hF C
  obtain ⟨ε', hε', hseg⟩ := hF.exists_segment_scale_mixField_ne_zero C
  have hSX : ∀ q, 0 < O q → O q < ε' → ∀ r ∈ Icc (0 : ℝ) 1,
      (1 - r) • T'.pushField (scaleOff D) q + r • T.stiefelField q ≠ 0 := fun q h0 h1 r hr => by
    have := hseg q h0 h1 0 (left_mem_Icc.2 zero_le_one) r hr
    rwa [(T.mixField_spec T' _ hF.exists_linear 1).2.1, one_smul] at this
  let Z : Set M :=
    range fun f : {f // f ∈ T.complex.faces ∧ ¬f ⊆ C} => T.extend (simplexBarycentre f.1)
  have hZfin : Z.Finite := finite_range _
  have hbaryO : ∀ f ∈ T.complex.faces,
      (O (T.extend (simplexBarycentre f)) = 0 ↔ f ⊆ C) := fun f hf =>
    offWeight_barycentre_eq_zero_iff hF C hf
  obtain ⟨δ₂, hδ₂, hfar⟩ := exists_pos_forall_lt_mem hOc hO0 hZfin.isClosed.isOpen_compl
    fun q hq => by
      rintro ⟨f, rfl⟩
      exact f.2.2 ((hbaryO f.1 f.2.1).1 hq)
  refine ⟨v, min (min ε ε') δ₂ / 2, hvinj, hvmem, hvsurj,
    fun e => by simpa only [← hcurve] using hvtime e, by positivity,
    fun e b R bH he he₀ hb hbLog hRLog hbc hRc hpair' hbHc hbH' hbH0 hbHseg => ?_⟩
  have he1 : 4 * e ≤ ε := by
    linarith [min_le_left (min ε ε') δ₂, min_le_left ε ε', le_min (le_min hε.le hε'.le) hδ₂.le]
  have he2 : 4 * e ≤ ε' := by
    linarith [min_le_left (min ε ε') δ₂, min_le_right ε ε', le_min (le_min hε.le hε'.le) hδ₂.le]
  have he5 : 4 * e < δ₂ := by linarith [min_le_right (min ε ε') δ₂]
  set X := T.stiefelField
  set Y := T'.coreShift D e bH R X with hYdef
  have hcoreOff : ∀ A : Set M, ∀ i t,
      (S i).tube (t, (S i).curve t) ∉ A ∩ {q | 0 < O q} := fun A i t hm =>
    hm.2.ne' ((hO' _).2 ⟨i, t, rfl⟩)
  have hXc : Continuous fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M) := T.continuous_stiefelField
  have hScont : Continuous fun q => (⟨q, T'.pushField (scaleOff D) q⟩ : TangentBundle (𝓡 3) M) :=
    SmoothTriangulation.continuous_pushField continuous_id
      (fun _ => SmoothTriangulation.isParallel_scaleOff D)
      ((continuous_scaleOff D).comp (by fun_prop))
  have hne : ∀ q, O q < 4 * e → Y q ≠ 0 := fun q hq => by
    rcases lt_or_ge (O q) e with hlt | hge
    · rw [hYdef, SmoothTriangulation.coreShift_of_le he hlt.le]
      exact hbH0 q hlt
    have h0 := he.trans_le hge
    refine SmoothTriangulation.coreShift_ne_zero he (fun r hr => ?_)
      (fun r hr => (hpair' q h0 hq r hr).2) (hSX q h0 (hq.trans_le he2))
    rw [hbH' q hge]
    exact (hpair' q h0 hq r hr).1
  have hYX : ∀ q, 4 * e ≤ O q → Y q = X q := fun q hq =>
    SmoothTriangulation.coreShift_of_ge he hq
  have hbary4 : ∀ f ∈ T.complex.faces, ¬f ⊆ C → 4 * e < O (T.extend (simplexBarycentre f)) :=
    fun f hf hfC => he5.trans_le (not_lt.1 fun hlt => hfar _ hlt ⟨⟨f, hf, hfC⟩, rfl⟩)
  refine ⟨fun q => ⟨fun hq0 => ?_, ?_⟩, fun f hf hfC => ?_, fun C' hC' hCseg hCpt => ?_⟩
  · have h4 : 4 * e ≤ O q := not_lt.1 fun hlt => hne q hlt hq0
    obtain ⟨f, hf, rfl⟩ := (SmoothTriangulation.stiefelField_eq_zero_iff' q).1 (hYX q h4 ▸ hq0)
    refine ⟨f, hf, fun hfC => ?_, rfl⟩
    linarith [(hbaryO f hf).2 hfC]
  · rintro ⟨f, hf, hfC, rfl⟩
    rw [hYX _ (hbary4 f hf hfC).le]
    exact (SmoothTriangulation.stiefelField_eq_zero_iff' _).2 ⟨f, hf, rfl⟩
  · filter_upwards [(isOpen_lt continuous_const hOc).mem_nhds (hbary4 f hf hfC)] with q hq
    exact hYX q (le_of_lt hq)
  -- the regions
  have hoff : ∀ j (f : {f // f ∈ T.complex.faces ∧ ¬f ⊆ C}),
      T.extend (simplexBarycentre f.1) ∉ Seg j := fun j f hm => by
    obtain ⟨i, l, u, -, -, -, himage⟩ := hvtime j
    rw [show Seg j = _ from himage] at hm
    obtain ⟨t, -, ht⟩ := hm
    exact f.2.2 ((hbaryO f.1 f.2.1).1 ((hO' _).2 ⟨i, t, ht⟩))
  obtain ⟨Φ, a, c, hΦ, hpw, hsegl, hsegr⟩ := exists_segment_embeddings S Seg
    (fun f : {f // f ∈ T.complex.faces ∧ ¬f ⊆ C} => T.extend (simplexBarycentre f.1))
    (fun j => by
      obtain ⟨i, l, u, -, hlen, -, himage⟩ := hvtime j
      exact ⟨i, l, u, hlen, himage⟩)
    hvdisj hoff extend_barycentre_injective
  set H := ⋃ j, Φ j '' segment ℝ (a j) (c j)
  have hHc : ∀ q ∉ H, (∀ j, q ∉ Seg j) ∧
      ∀ f ∈ T.complex.faces, ¬f ⊆ C → q ≠ T.extend (simplexBarycentre f) := fun q hq =>
    ⟨fun j hm => hq (mem_iUnion.2 ⟨Sum.inl j, (hsegl j).symm ▸ hm⟩),
      fun f hf hfC he => hq (mem_iUnion.2 ⟨Sum.inr ⟨f, hf, hfC⟩,
        (hsegr ⟨f, hf, hfC⟩).symm ▸ he⟩)⟩
  -- at the other points of the subcomplex the section has a slope and the fields agree
  have hpoint : ∀ q ∉ H, O q = 0 → ∃ i t σ, (S i).tube (t, (S i).curve t) = q ∧
      HasStrictDerivAt (S i).curve σ t ∧ X q ≠ 0 ∧ ∃ κ : ℝ, 0 < κ ∧ b q = κ • X q := by
    intro q hq h0
    obtain ⟨i, t, σ, κ, hκ, rfl, hσ, hval⟩ :=
      hvcore q ((T.offWeight_compl_eq_zero_iff C q).2 ((hF.offWeight_eq_zero_iff C q).1 h0))
        (hHc q hq).1
    refine ⟨i, t, σ, rfl, hσ, fun hX => ?_, κ, hκ, ?_⟩
    · rw [show (X ((S i).tube (t, (S i).curve t)) : (EuclideanSpace ℝ (Fin 3))) = 0 from hX,
        smul_zero, smul_eq_zero]
        at hval
      have := (((S i).tube_localDiffeomorph (t, (S i).curve t)).mfderivToContinuousLinearEquiv
        (by simp)).injective ((hval.resolve_left (hs i)).trans
          (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (t, (S i).curve t))).symm)
      exact one_ne_zero (congrArg Prod.fst this)
    · have hb' := hb i (t, 0) (by simp)
      simp only [norm_zero, collarCutoff_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8), mul_one,
        (S i).family_zero, hσ.hasDerivAt.deriv] at hb'
      rw [show (S i).shift (t, 0) = (t, (S i).curve t) by simp [shift_apply, (S i).family_zero]]
        at hb'
      exact hb'.trans ((map_smul _ _ _).trans hval)
  have hXH : ∀ q, X q = 0 → q ∈ H := fun q hq => by
    obtain ⟨f, hf, rfl⟩ := (SmoothTriangulation.stiefelField_eq_zero_iff' q).1 hq
    by_contra hqH
    by_cases hfC : f ⊆ C
    · obtain ⟨i, t, σ, -, -, hX, -⟩ := hpoint _ hqH ((hbaryO f hf).2 hfC)
      exact hX hq
    · exact (hHc _ hqH).2 f hf hfC rfl
  have hbHc' : Continuous fun q : ↥Hᶜ => (⟨q, b q⟩ : TangentBundle (𝓡 3) M) :=
    hbc _ fun i t hm => by
      obtain ⟨i', t', σ, he', hσ, -⟩ := hpoint _ hm ((hO' _).2 ⟨i, t, rfl⟩)
      have hσ' := hasStrictDerivAt_curve_of_eq S hinj he' hσ
      exact ⟨σ, hσ', hslope i t σ hσ'⟩
  have hwidth : ∀ A : Set M, IsClosed A → A ⊆ Hᶜ → ∃ δ > 0, ∀ q ∈ A, 0 < O q → O q < δ →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
        (1 - r') • ((1 - r) • b q + r • R q) + r' • T'.pushField (scaleOff D) q ≠ 0 :=
    fun A hA hAH => SmoothTriangulation.exists_width_collar_combination_ne_zero hA fun q hq h0 => by
      obtain ⟨i, t, σ, rfl, hσ, hX, -⟩ := hpoint q (hAH hq) h0
      exact Eventually.filter_mono (nhdsWithin_mono _ inter_subset_right)
        ((S i).eventually_collar_combination_ne_zero (hK i) (hbLog i) (hRLog i) hσ
          (hslope i t σ hσ) (hF.exists_ne_ne_zero hX))
  have hCH : Disjoint C' H := disjoint_iUnion_right.2 <| by
    rintro (j | f)
    · rw [hsegl]; exact hCseg j
    · rw [hsegr, disjoint_singleton_right]; exact hCpt f.1 f.2.1 f.2.2
  obtain ⟨U, K, hUK, hU, hsegK, hhom⟩ := hreg e he he1 b R hΦ a c hpw hXH
    (fun q hq h0 => by
      obtain ⟨-, -, -, -, -, -, hκ⟩ := hpoint q hq h0
      exact hκ)
    hbHc' ((continuousOn_iff_continuous_domRestrict.1 hRc).comp
      (continuous_inclusion inter_subset_right)) (fun q _ => hpair' q) hwidth C' hC' hCH
  refine ⟨U, K, hUK, hU, fun j => (hsegl j).symm.trans_subset (hsegK (Sum.inl j)),
    fun f => hsegK (Sum.inr f) ?_,
    hhom.trans ?_⟩
  · rw [hsegr]; exact mem_singleton _
  -- the last step: along segments from the shift by the one field to that by the other
  have hAH : (⋃ j, K j)ᶜ ⊆ Hᶜ := compl_subset_compl.2 (iUnion_mono hsegK)
  refine SmoothTriangulation.areHomotopicOn_coreShift_stage he
    (hbHc'.comp (continuous_inclusion hAH)) hRc T.continuous_stiefelField hbHc hbH'
    (fun q hq => ?_) hbHseg
  obtain ⟨G, -, hG, -, hG1⟩ := hhom
  exact hG1 ⟨q, hq⟩ ▸ hG 1 ⟨q, hq⟩

end ShiftedTube

end Canon

end
