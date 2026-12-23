import Canon.Lemmas.StatementNotions.PLFields.CollarFibres

/-!
# The intervals of a collaring homeomorphism

A collaring homeomorphism `M ∪ (Y × I) → M` determines for every point of `Y` an arc in `M` that
ends at this point: the image of the fibre of the collar.  Over the boundary of `Y`, where the
collar is pinched, the arc is a point.

## Main results

* `PLBlob.IsIntervalProduct.exists_arc`: the fibres of products.
* `PLBlob.CollaringHomeo.exists_path`: the arc of a point of `Y`.
* `PLBlob.CollaringHomeo.proj_inl_incl_eq_iff`: the boundary points that move.
* `PLBlob.CollaringHomeo.exists_of_proj_inl_ne`: the points that move.
-/

open Set Topology PLTopology unitInterval FurtherNotions.CollarFibres

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- The fibres of a product with an interval are arcs between boundary points, where it is not
pinched. -/
theorem IsIntervalProduct.exists_arc {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y}
    {π : E → Y} (h : IsIntervalProduct P π) {y : Y} (hy : y ∉ P) : ∃ g : I → E, Continuous g ∧
      Function.Injective g ∧ range g = π ⁻¹' {y} ∧ g 0 ∈ E.rim ∧ g 1 ∈ E.rim := by
  obtain ⟨φ, -, hP, e, he, hend⟩ := exists_chart h
  have ha := hP y hy
  let g (t : I) : E := e.symm ⟨(y.1, t * φ y), y.2, mul_nonneg t.2.1 ha.le,
    mul_le_of_le_one_left ha.le t.2.2⟩
  have hg (t : I) : (e (g t)).1 = (y.1, t * φ y) := congrArg Subtype.val (e.apply_symm_apply _)
  have hπ (t : I) : π (g t) = y := Subtype.ext ((he _).symm.trans (congrArg Prod.fst (hg t)))
  have hend' (t : I) (ht : t * φ y = 0 ∨ t * φ y = φ y) : g t ∈ E.rim :=
    hend _ (by rwa [hπ]) (by rwa [hg, hπ])
  refine ⟨g, (map_continuous e.symm).comp ((continuous_const.prodMk
    (continuous_subtype_val.mul continuous_const)).subtype_mk _), fun t s h => ?_,
    subset_antisymm (range_subset_iff.2 hπ) fun x hx => ?_, hend' 0 (.inl (zero_mul _)),
    hend' 1 (.inr (one_mul _))⟩
  · have h := congrArg (fun x => (e x).1.2) h
    simp only [hg] at h
    exact Subtype.ext (mul_right_cancel₀ ha.ne' h)
  · obtain ⟨h1, h2, h3⟩ := (e x).2
    have hx' : (⟨_, h1⟩ : Y) = y := Subtype.ext ((he x).trans (congrArg Subtype.val hx))
    rw [hx'] at h3
    exact ⟨⟨(e x).1.2 / φ y, div_nonneg h2 ha.le, (div_le_one ha).2 h3⟩,
      EquivLike.injective e (Subtype.ext ((hg _).trans (Prod.ext (congrArg Subtype.val hx').symm
        (div_mul_cancel₀ _ ha.ne'))))⟩

/-- The fibre of a product over a point of the part over which it is pinched is a point. -/
theorem IsIntervalProduct.eq_of_mem {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y} {π : E → Y}
    (h : IsIntervalProduct P π) {x x' : E} (hx : π x ∈ P) (hxx' : π x = π x') : x = x' :=
  h.subsingleton_iff.2 hx rfl hxx'.symm

namespace CollaringHomeo

variable {M : Manifold (k + 1)} (C : CollaringHomeo M)

/-- The fibre of the collar over an inner point of `Y` is taken to an arc that ends at the point. -/
theorem exists_path_of_notMem {y : C.glue.seam} (hy : y ∉ C.glue.seam.rim) :
    ∃ γ : Path (C.glue.proj (C.inl (M.incl (C.base y)))) (M.incl (C.base y)),
      Function.Injective γ ∧ range γ = (fun e => C.glue.proj (C.inr e)) '' (C.proj ⁻¹' {y}) := by
  obtain ⟨g, hg, hgi, hgr, hg0, hg1⟩ := C.isIntervalProduct_innerProj.exists_arc hy
  obtain ⟨g', hg', hgi', hgr', -, -⟩ := C.isIntervalProduct_proj.exists_arc hy
  let f (m : M) : M := C.glue.proj (C.inl m)
  let f' (e : C.collar) : M := C.glue.proj (C.inr e)
  have hf : Continuous f := C.glue.isPL_proj.continuous.comp C.isSum.isPL_left.continuous
  have hf' : Continuous f' := C.glue.isPL_proj.continuous.comp C.isSum.isPL_right.continuous
  let G (t : I) : M := C.innerIncl (g t)
  have hG : IsClosedEmbedding G := (C.isPL_innerIncl.continuous.comp hg).isClosedEmbedding
    (C.innerIncl_injective.comp hgi)
  let A : Set I := G ⁻¹' (f '' range G)
  let B : Set I := G ⁻¹' (f' '' range g')
  have himage : f '' range G ∪ f' '' range g' = range G := by
    have h := image_fibre C y
    rw [show {c | C.innerProj c = y} = range g from hgr.symm,
      show {e | C.proj e = y} = range g' from hgr'.symm] at h
    rw [show range G = C.innerIncl '' range g from range_comp _ _, image_image]
    exact h
  have hA : IsPreconnected A := by
    refine hG.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset (subset_union_left.trans_eq himage)]
    exact (isPreconnected_range hG.continuous).image _ hf.continuousOn
  have hB : IsPreconnected B := by
    refine hG.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset (subset_union_right.trans_eq himage)]
    exact (isPreconnected_range hg').image _ hf'.continuousOn
  -- the point of the seam
  obtain ⟨c, hc, hcy⟩ := C.exists_innerIncl_eq y
  obtain ⟨s₀, rfl⟩ : c ∈ range g := hgr ▸ hcy
  obtain ⟨e₀, he₀, hy₀⟩ := C.exists_inr_eq y
  have hfe : f' e₀ = f (M.incl (C.base y)) := by
    show C.glue.proj _ = C.glue.proj _
    rw [he₀, C.inl_base]
    exact (C.glue.proj_eq_iff _ _).2 (.inr ⟨y, .inr ⟨rfl, rfl⟩⟩)
  obtain ⟨p, hp⟩ : f (G s₀) ∈ range G := himage ▸ .inl ⟨_, ⟨s₀, rfl⟩, rfl⟩
  have hne (m e) : C.inl m ≠ C.inr e := fun h =>
    disjoint_left.1 C.isSum.isCompl_range.disjoint ⟨m, rfl⟩ ⟨e, h.symm⟩
  have hseam {m : M} {e : C.collar} (h : f m = f' e) (he : C.proj e = y) :
      m = M.incl (C.base y) := by
    rcases (C.glue.proj_eq_iff _ _).1 h with h1 | ⟨z, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
    · exact (hne _ _ h1).elim
    · obtain ⟨e', he', rfl⟩ := C.exists_inr_eq z
      rw [C.isSum.injective_right (he'.trans h2.symm), he, ← C.inl_base] at h1
      exact C.isSum.injective_left h1
    · obtain ⟨e', he', -⟩ := C.exists_inr_eq z
      exact (hne _ _ (h1.trans he'.symm)).elim
  have hfi' : Function.Injective f' := fun e e' h => by
    rcases (C.glue.proj_eq_iff _ _).1 h with h | ⟨z, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact C.isSum.injective_right h
    all_goals exact (hne _ _ ((C.inl_base z).trans h.symm)).elim
  have hAB {w : I} (hwA : w ∈ A) (hwB : w ∈ B) : w = p := by
    obtain ⟨m, hm, hw⟩ := hwA
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hwB
    rw [hseam (hw.trans ht.symm) (hgr'.subset (mem_range_self t)), ← hc] at hw
    exact hG.injective (hw.symm.trans hp.symm)
  have hAu : A ≠ univ := fun h => by
    have h' (t : I) : f' (g' t) = G p := by
      obtain ⟨w, hw⟩ : f' (g' t) ∈ range G := himage ▸ .inr ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [← hw, hAB (h ▸ mem_univ w) ⟨_, ⟨t, rfl⟩, hw.symm⟩]
    exact zero_ne_one (hgi' (hfi' ((h' 0).trans (h' 1).symm)))
  have hend {w : I} (hw : w = 0 ∨ w = 1) (h : w ≠ s₀) : w ∈ A := by
    refine ⟨_, ⟨w, rfl⟩, proj_inl_of_mem_rim C ?_ fun h' =>
      h (hG.injective ?_)⟩
    · rcases hw with rfl | rfl <;> assumption
    · refine h'.trans ?_
      rw [show C.innerProj (g w) = y from hgr.subset (mem_range_self w)]
      exact hc.symm
  have hAI (h0 : (0 : I) ∈ A) (h1 : (1 : I) ∈ A) : A = univ :=
    eq_univ_of_forall fun w => hA.Icc_subset h0 h1 ⟨w.2.1, w.2.2⟩
  obtain ⟨s₁, hs₁, hs⟩ : ∃ s₁ ∈ A, uIcc s₁ s₀ = univ := by
    by_cases h : 0 = s₀
    · exact ⟨1, hend (.inr rfl) (h ▸ one_ne_zero), eq_univ_of_forall fun w =>
        h ▸ mem_uIcc.2 (.inr ⟨w.2.1, w.2.2⟩)⟩
    · have h1 : 1 = s₀ := by_contra fun h1 => hAu (hAI (hend (.inl rfl) h) (hend (.inr rfl) h1))
      exact ⟨0, hend (.inl rfl) h, eq_univ_of_forall fun w =>
        h1 ▸ mem_uIcc.2 (.inl ⟨w.2.1, w.2.2⟩)⟩
  have hs₀ : s₀ ∉ A := fun h => hAu (eq_univ_of_univ_subset (hs.symm.subset.trans
    (hA.ordConnected.uIcc_subset hs₁ h)))
  have hunion (w : I) : w ∈ A ∨ w ∈ B := (himage.superset (mem_range_self w)).imp id id
  have hpA : p ∈ A := ⟨_, ⟨s₀, rfl⟩, hp.symm⟩
  have hpB : p ∈ B := ⟨e₀, hgr'.superset hy₀, hfe.trans (hc ▸ hp.symm)⟩
  have hBp : B = uIcc p s₀ := by
    refine subset_antisymm (fun w hw => ?_) (hB.ordConnected.uIcc_subset hpB
      ((hunion s₀).resolve_left hs₀))
    rcases uIcc_subset_uIcc_union_uIcc (hs.superset (mem_univ w) : w ∈ uIcc s₁ s₀) with h | h
    · exact hAB (hA.ordConnected.uIcc_subset hs₁ hpA h) hw ▸ left_mem_uIcc
    · exact h
  have hps : (p : ℝ) ≠ s₀ := fun h => hs₀ (Subtype.ext h ▸ hpA)
  let q (u : I) : I := ⟨AffineMap.lineMap (p : ℝ) s₀ (u : ℝ),
    (convex_Icc (0 : ℝ) 1).lineMap_mem p.2 s₀.2 u.2⟩
  have hq : range q = B := by
    rw [hBp]
    ext w
    refine Iff.trans ?_ (show (w : ℝ) ∈ uIcc (p : ℝ) s₀ ↔ _ from mem_uIcc.trans mem_uIcc.symm)
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, u.2, congrArg Subtype.val hu⟩, fun ⟨u, hu, h⟩ =>
      ⟨⟨u, hu⟩, Subtype.ext h⟩⟩
  refine ⟨⟨⟨fun u => G (q u), hG.continuous.comp (Continuous.subtype_mk
    (AffineMap.lineMap_continuous.comp continuous_subtype_val) _)⟩, ?_, ?_⟩, fun u v h => ?_, ?_⟩
  · rw [← hc]
    exact (congrArg G (Subtype.ext (AffineMap.lineMap_apply_zero _ _))).trans hp
  · exact (congrArg G (Subtype.ext (AffineMap.lineMap_apply_one _ _))).trans hc
  · exact Subtype.ext (AffineMap.lineMap_injective ℝ hps (congrArg Subtype.val (hG.injective h)))
  · refine (range_comp G q).trans ?_
    rw [hq, ← hgr']
    exact image_preimage_eq_of_subset (subset_union_right.trans_eq himage)

variable {C} in
/-- Over the boundary of `Y` the interval is a point. -/
theorem proj_inr_of_mem_rim {e : C.collar} (he : C.proj e ∈ C.glue.seam.rim) :
    C.glue.proj (C.inr e) = M.incl (C.base (C.proj e)) := by
  obtain ⟨c, hc, hce⟩ := C.glue_collar e
  obtain ⟨c', hc', hce'⟩ := C.exists_innerIncl_eq (C.proj e)
  rw [hc, ← hc', C.isIntervalProduct_innerProj.eq_of_mem (hce ▸ he) (hce.trans hce'.symm)]

/-- **The boundary points that move** are the inner points of `Y`. -/
theorem proj_inl_incl_eq_iff {b : M.boundary} : C.glue.proj (C.inl (M.incl b)) = M.incl b ↔
    b ∉ C.base '' C.glue.seam.rimᶜ := by
  constructor
  · rintro h ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ, -⟩ := C.exists_path_of_notMem hy
    exact zero_ne_one (hγ (γ.source.trans (h.trans γ.target.symm)))
  · intro h
    by_cases hb : b ∈ range C.base
    · obtain ⟨y, rfl⟩ := hb
      have hy : y ∈ C.glue.seam.rim := by_contra fun hy => h ⟨y, hy, rfl⟩
      obtain ⟨c, hc, hcy⟩ := C.exists_innerIncl_eq y
      obtain ⟨c', hc', hcy'⟩ := C.glue_inner c
      rw [← hc, hc', C.isIntervalProduct_innerProj.eq_of_mem (by rwa [hcy', hcy]) hcy']
    · exact C.glue_boundary b hb

/-- **The points that move** lie on the fibres of the bicollar over the inner points of `Y`. -/
theorem exists_of_proj_inl_ne {m : M} (hm : C.glue.proj (C.inl m) ≠ m) :
    ∃ c, C.innerIncl c = m ∧ C.innerProj c ∉ C.glue.seam.rim := by
  obtain ⟨c, rfl⟩ : m ∈ range C.innerIncl := by_contra fun h => hm (C.glue_outside m h)
  refine ⟨c, rfl, fun hc => hm ?_⟩
  obtain ⟨c', hc', hcc'⟩ := C.glue_inner c
  rw [hc', C.isIntervalProduct_innerProj.eq_of_mem (hcc' ▸ hc) hcc']

theorem base_injective : Function.Injective C.base := fun y y' h =>
  C.glue.fst_injective (C.sum.incl_injective (by rw [← C.inl_base, h, C.inl_base]))

/-- **The interval over a point of `Y`**: a collaring homeomorphism takes the fibre of the collar
over this point to an arc in `M` that ends at the point.  Over the boundary of `Y` the arc is a
point. -/
theorem exists_path (y : C.glue.seam) :
    ∃ γ : Path (C.glue.proj (C.inl (M.incl (C.base y)))) (M.incl (C.base y)),
      range γ = (fun e => C.glue.proj (C.inr e)) '' (C.proj ⁻¹' {y}) ∧
        (Function.Injective γ ↔ y ∉ C.glue.seam.rim) := by
  by_cases hy : y ∈ C.glue.seam.rim
  · have h : C.glue.proj (C.inl (M.incl (C.base y))) = M.incl (C.base y) :=
      C.proj_inl_incl_eq_iff.2 fun ⟨y', hy', h⟩ => hy' (C.base_injective h ▸ hy)
    refine ⟨(Path.refl _).cast h rfl, ?_, iff_of_false (fun h => zero_ne_one (h rfl))
      (not_not.2 hy)⟩
    obtain ⟨e, -, rfl⟩ := C.exists_inr_eq y
    refine subset_antisymm (range_subset_iff.2 fun _ => ⟨e, rfl, proj_inr_of_mem_rim hy⟩) ?_
    rintro _ ⟨e', he', rfl⟩
    have he' : C.proj e' = C.proj e := he'
    have h' : C.glue.proj (C.inr e') = M.incl (C.base (C.proj e')) :=
      proj_inr_of_mem_rim (by rwa [he'])
    exact ⟨0, (he' ▸ h').symm⟩
  · obtain ⟨γ, hγ, h⟩ := C.exists_path_of_notMem hy
    exact ⟨γ, h, iff_of_true hγ hy⟩

end CollaringHomeo

end PLBlob

end
