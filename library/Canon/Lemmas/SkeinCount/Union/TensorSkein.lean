/-
Lemmas only: the completed skein of a disjoint union.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.DisjointSum

/-!
# The completed skein of a disjoint union

* `SkeinsOnBranes.exists_append_sum`: a framed link in a disjoint union has a part on each side.
* `SkeinsOnBranes.exists_besideMap`: links in a submanifold beside a fixed link.
* `SkeinsOnBranes.exists_tensorMap`: the tensor product of the skeins of two connected manifolds
  maps to the completed skein of the disjoint union.
-/

open Skein Homfly Set
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM M']

/-- A framed link in a disjoint union consists of a link on each side. -/
theorem exists_append_sum [Nonempty M] [Nonempty M'] {n : ℕ} {b : Fin n → ℝ × ℝ → M ⊕ M'}
    (hb : IsBandFamily IM b) :
    ∃ (k l : ℕ) (c : Fin k → ℝ × ℝ → M) (d : Fin l → ℝ × ℝ → M') (σ : Fin n ≃ Fin (k + l)),
      IsBandFamily IM c ∧ IsBandFamily IM d ∧
        ∀ i, b i = Fin.append (fun j p => Sum.inl (c j p)) (fun j p => Sum.inr (d j p)) (σ i) := by
  classical
  let P : Fin n → Prop := fun i => b i 0 ∈ range Sum.inl
  let e₁ := Fintype.equivFin {i // P i}
  let e₂ := Fintype.equivFin {i // ¬ P i}
  let r : M ⊕ M' → M := Sum.elim id fun _ => Classical.arbitrary M
  let r' : M ⊕ M' → M' := Sum.elim (fun _ => Classical.arbitrary M') id
  have h1 (i : {i // P i}) (p : ℝ × ℝ) : Sum.inl (r (b i p)) = b i p := by
    obtain ⟨m, hm⟩ := forall_mem_of_isClopen (hb.1 i).continuous isClopen_range_inl i.2 p
    rw [← hm]
    rfl
  have h2 (i : {i // ¬ P i}) (p : ℝ × ℝ) : Sum.inr (r' (b i p)) = b i p := by
    have h0 : b i 0 ∈ range (Sum.inr : M' → M ⊕ M') := by
      rw [← compl_range_inl]
      exact i.2
    obtain ⟨m, hm⟩ := forall_mem_of_isClopen (hb.1 i).continuous isClopen_range_inr h0 p
    rw [← hm]
    rfl
  refine ⟨_, _, fun j => r ∘ b (e₁.symm j), fun j => r' ∘ b (e₂.symm j),
    (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv),
    hb.corestrict ContMDiff.inl (contMDiff_id.sumElim contMDiff_const)
      (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_left hx rfl)
      (Subtype.val_injective.comp e₁.symm.injective) fun j => h1 _,
    hb.corestrict ContMDiff.inr (contMDiff_const.sumElim contMDiff_id)
      (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_right hx rfl)
      (Subtype.val_injective.comp e₂.symm.injective) fun j => h2 _, fun i => ?_⟩
  by_cases hi : P i
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
      Fin.append_left, Equiv.symm_apply_apply]
    exact funext fun p => (h1 ⟨i, hi⟩ p).symm
  · rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
      Fin.append_right, Equiv.symm_apply_apply]
    exact funext fun p => (h2 ⟨i, hi⟩ p).symm

variable [IsManifold IM ∞ M]

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ F' HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N] [T2Space N] {o : Manifold.Orientation IM M} {o' : Manifold.Orientation IN N}

/-- Let `j` embed a connected manifold `M` in `N`, and let `c` be a link in `N` which misses the
image.  Placing `c` beside the image of a link maps the skein of `M`, with the framing variable of
the component of `N` that contains the image, to the completed skein of `N`. -/
theorem exists_besideMap [ConnectedSpace M] {j : M → N} (hj : ContMDiff IM IN ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) (p : M) {m : ℕ}
    {c : Fin m → ℝ × ℝ → N} (hc : IsBandFamily IN c) (hd : Disjoint (range j) (bandSet c))
    {δ : LaurentSeries (FramingRing N)}
    (hδ : HahnSeries.single 1 1 * δ = framingPower (j p) 1 - framingPower (j p) (-1)) :
    ∃ Φ : FramedSkein o (framingPower (j p) 1) (HahnSeries.single 1 1) δ
        →ₗ[LaurentSeries (FramingRing N)] CompletedSkein o',
      ∀ (k : ℕ) (b : Fin k → ℝ × ℝ → M) (hb : IsBandFamily IM b),
        Φ (FramedSkein.mk o _ _ _ b hb) = CompletedSkein.mk o' (.link
          (.mk (Fin.append (fun i q => j (b i q)) c) (hb.comp_append hj hinj ho hc hd).1)) := by
  have h1 : ∀ (q : M) (k : ℤ), framingPower (j q) k = framingPower (j p) k := fun q k =>
    congrArg (fun i => HahnSeries.single 0 (.single (.single i k) 1 : FramingRing N))
      (congrArg hj.continuous.connectedComponentsMap
        (Subsingleton.elim (q : ConnectedComponents M) p))
  refine ⟨FramedSkein.lift (Quotient.lift (fun L : OrientedFramedLink IM M =>
      CompletedSkein.mk o' (.link (.mk _ (L.2.2.comp_append hj hinj ho hc hd).1)))
      fun L L' h => congrArg (fun x => CompletedSkein.mk o' (.link x))
        (h.mk_comp_append hj hinj ho hc hd))
    (fun n m' bp bm bz hp hm hz h => ?_) (fun n b k t hb ht h => ?_)
    (fun n b φ hb hb' hφ hdis => ?_), fun k b hb => FramedSkein.lift_mk _ _ _ _ b hb⟩
  · have := mk_eq_zero_of_mem_relators (o := o') (Or.inl (Or.inl ⟨_, _, _, _, _,
      (hp.comp_append hj hinj ho hc hd).1, (hm.comp_append hj hinj ho hc hd).1,
      (hz.comp_append hj hinj ho hc hd).1, h.comp_append hj hinj ho hc hd, rfl⟩))
    rw [map_sub, map_sub, CompletedSkein.mk_smul] at this
    exact sub_eq_zero.1 this
  · have e : Fin.append (fun i q => j (Function.update b k t i q)) c =
        Function.update (Fin.append (fun i q => j (b i q)) c) (Fin.castAdd m k)
          fun q => j (t q) := by
      rw [← append_update_left]
      exact congrArg (Fin.append · c) (update_comp_left j b k t).symm
    have ht' := (ht.comp_append hj hinj ho hc hd).1
    have := mk_eq_zero_of_mem_relators (o := o') (Or.inl (Or.inr ⟨_, _, _, _,
      (hb.comp_append hj hinj ho hc hd).1, e ▸ ht', h.comp_append hj hinj ho hc hd, rfl⟩))
    rw [map_sub, CompletedSkein.mk_smul, sub_eq_zero, Fin.append_left, h1] at this
    refine Eq.trans ?_ this
    exact congrArg (fun x => CompletedSkein.mk o' (.link x))
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => congrFun e i)
  · have hB := hb.comp_append hj hinj ho hc hd
    have hB' := hb'.comp_append hj hinj ho hc hd
    have e : Fin.append (fun i q => j (Fin.append b (circleBand φ) i q)) c =
        Fin.append (Fin.append (fun i q => j (b i q)) (circleBand (j ∘ φ))) c := by
      rw [comp_append_bands]
      rfl
    have hdN : Disjoint ((j ∘ φ) '' standardBall)
        (bandSet (Fin.append (fun i q => j (b i q)) c)) := by
      rw [hB.2, image_comp, disjoint_union_right]
      exact ⟨(disjoint_image_iff hinj).2 hdis, hd.mono_left (image_subset_range _ _)⟩
    have hφN : IsBandFamily IN (Fin.append (Fin.append (fun i q => j (b i q)) c)
        (circleBand (j ∘ φ))) :=
      hB.1.append (hb'.of_append_right.comp_of_preserves hj hinj ho)
        (hdN.symm.mono_right (bandSet_circleBand_subset _))
    have := mk_eq_zero_of_mem_relators (o := o') (Or.inr ⟨_, _, _, hB.1, hφN, hφ.comp hj hinj ho,
      hdN, rfl⟩)
    rw [map_sub, CompletedSkein.mk_smul, CompletedSkein.mk_smul, Function.comp_apply, h1 _ 1,
      h1 _ (-1), ← hδ, mul_smul, sub_eq_zero] at this
    have hz : (HahnSeries.single (-1) 1 : LaurentSeries (FramingRing N)) * HahnSeries.single 1 1 =
        1 := by
      rw [HahnSeries.single_mul_single, one_mul, neg_add_cancel]
      rfl
    have h2 := congrArg ((HahnSeries.single (-1) 1 : LaurentSeries (FramingRing N)) • ·) this
    simp only [smul_smul, hz, one_smul] at h2
    have h3 : OrientedLinkClass.mk _ hB'.1 = OrientedLinkClass.mk _ hφN :=
      (OrientedLinkClass.mk_eq_of_reindex _ (e ▸ hB'.1) (Equiv.refl _) fun i => congrFun e i).trans
        (OrientedLinkClass.mk_append_right_comm _ _)
    refine (congrArg (fun x => CompletedSkein.mk o' (.link x)) h3).trans (h2.trans ?_)
    rw [← mul_assoc, hz, one_mul]
    rfl

/-- For a disjoint union of two connected manifolds, the tensor product of their framed skeins, each
with the framing variable of its component, maps to the completed skein by the union of links, and
each element is the image of an element of the tensor product up to a series of high degree. -/
theorem exists_tensorMap [ConnectedSpace M] [ConnectedSpace M'] [T2Space M] [T2Space M']
    [IsManifold IM ∞ M'] (o₂ : Manifold.Orientation IM M') (p : M) (p' : M')
    {δ δ' : LaurentSeries (FramingRing (M ⊕ M'))}
    (hδ : HahnSeries.single 1 1 * δ = framingPower (.inl p) 1 - framingPower (.inl p) (-1))
    (hδ' : HahnSeries.single 1 1 * δ' = framingPower (.inr p') 1 - framingPower (.inr p') (-1)) :
    ∃ Φ : FramedSkein o (framingPower (.inl p : M ⊕ M') 1) (HahnSeries.single 1 1) δ
          ⊗[LaurentSeries (FramingRing (M ⊕ M'))]
        FramedSkein o₂ (framingPower (.inr p' : M ⊕ M') 1) (HahnSeries.single 1 1) δ'
          →ₗ[LaurentSeries (FramingRing (M ⊕ M'))] CompletedSkein (o.sum o₂),
      (∀ (k l : ℕ) (b : Fin k → ℝ × ℝ → M) (c : Fin l → ℝ × ℝ → M') (hb : IsBandFamily IM b)
        (hc : IsBandFamily IM c) (hbc : IsBandFamily IM
          (Fin.append (fun i q => (Sum.inl (b i q) : M ⊕ M')) fun i q => Sum.inr (c i q))),
        Φ (FramedSkein.mk o _ _ _ b hb ⊗ₜ FramedSkein.mk o₂ _ _ _ c hc) =
          CompletedSkein.mk (o.sum o₂) (.link (.mk _ hbc))) ∧
      ∀ (f : SeriesSpace IM (M ⊕ M')) (n : ℤ), ∃ y, ∃ g : SeriesSpace IM (M ⊕ M'),
        (∀ i < n, g.coeff i = 0) ∧
          CompletedSkein.mk (o.sum o₂) f = Φ y + CompletedSkein.mk (o.sum o₂) g := by
  have hl : ContMDiff IM IM ∞ (Sum.inl : M → M ⊕ M') := ContMDiff.inl
  have hr : ContMDiff IM IM ∞ (Sum.inr : M' → M ⊕ M') := ContMDiff.inr
  have h : o.Preserves (o.sum o₂) Sum.inl := Manifold.Orientation.preserves_inl _ _
  have h' : o₂.Preserves (o.sum o₂) Sum.inr := Manifold.Orientation.preserves_inr _ _
  have hlr : Disjoint (range (Sum.inl : M → M ⊕ M')) (range (Sum.inr : M' → M ⊕ M')) :=
    isCompl_range_inl_range_inr.disjoint
  have hdr {l : ℕ} (c : Fin l → ℝ × ℝ → M') : Disjoint (range (Sum.inl : M → M ⊕ M'))
      (bandSet fun i q => (Sum.inr (c i q) : M ⊕ M')) :=
    hlr.mono_right (by rintro _ ⟨i, s, t, -, rfl⟩; exact mem_range_self _)
  have hdl {l : ℕ} (c : Fin l → ℝ × ℝ → M) : Disjoint (range (Sum.inr : M' → M ⊕ M'))
      (bandSet fun i q => (Sum.inl (c i q) : M ⊕ M')) :=
    hlr.symm.mono_right (by rintro _ ⟨i, s, t, -, rfl⟩; exact mem_range_self _)
  -- for a fixed link on the right, the skein on the left
  choose A hA using fun L : OrientedFramedLink IM M' => exists_besideMap hl Sum.inl_injective h p
    (L.2.2.comp_of_preserves hr Sum.inr_injective h') (hdr L.2.1) hδ
  -- for a fixed link on the left, the skein on the right
  choose B hB using fun L : OrientedFramedLink IM M => exists_besideMap hr Sum.inr_injective h' p'
    (L.2.2.comp_of_preserves hl Sum.inl_injective h) (hdl L.2.1) hδ'
  have hAB : ∀ (L : OrientedFramedLink IM M) (L' : OrientedFramedLink IM M'),
      A L' (FramedSkein.mk o _ _ _ L.2.1 L.2.2) = B L (FramedSkein.mk o₂ _ _ _ L'.2.1 L'.2.2) :=
    fun L L' => (hA L' _ _ L.2.2).trans ((congrArg (fun x => CompletedSkein.mk (o.sum o₂) (.link x))
      (OrientedLinkClass.mk_append_comm _ _)).trans (hB L _ _ L'.2.2).symm)
  let Q := FramedSkein o (framingPower (.inl p : M ⊕ M') 1) (HahnSeries.single 1 1) δ
    →ₗ[LaurentSeries (FramingRing (M ⊕ M'))] CompletedSkein (o.sum o₂)
  let f : OrientedLinkClass IM M' → Q := Quotient.lift A fun L L' hL =>
    FramedSkein.hom_ext fun n b hb => by
      rw [hAB ⟨n, b, hb⟩ L, hAB ⟨n, b, hb⟩ L',
        FramedSkein.mk_congr o₂ _ _ _ (hb := L.2.2) (hb' := L'.2.2) (Quotient.sound hL)]
  obtain ⟨β, hβ⟩ : ∃ β : FramedSkein o₂ (framingPower (.inr p' : M ⊕ M') 1) (HahnSeries.single 1 1)
      δ' →ₗ[LaurentSeries (FramingRing (M ⊕ M'))] Q,
      ∀ (l : ℕ) (c : Fin l → ℝ × ℝ → M') (hc : IsBandFamily IM c),
        β (FramedSkein.mk o₂ _ _ _ c hc) = A ⟨l, c, hc⟩ :=
    ⟨FramedSkein.lift f
      (fun n m bp bm bz hp hm hz ht => FramedSkein.hom_ext fun k b hb => by
        have := congrArg (B ⟨k, b, hb⟩) (FramedSkein.mk_triple hp hm hz ht)
        rw [map_sub, map_smul] at this
        exact (congrArg₂ (· - ·) (hAB ⟨k, b, hb⟩ ⟨n, bp, hp⟩) (hAB ⟨k, b, hb⟩ ⟨n, bm, hm⟩)).trans
          (this.trans (congrArg _ (hAB ⟨k, b, hb⟩ ⟨m, bz, hz⟩).symm)))
      (fun n c i t hc ht htw => FramedSkein.hom_ext fun k b hb => by
        have := congrArg (B ⟨k, b, hb⟩) (FramedSkein.mk_twist hc ht htw)
        rw [map_smul] at this
        exact (hAB ⟨k, b, hb⟩ ⟨n, _, ht⟩).trans
          (this.trans (congrArg _ (hAB ⟨k, b, hb⟩ ⟨n, c, hc⟩).symm)))
      (fun n c φ hc hc' hφ hd => FramedSkein.hom_ext fun k b hb => by
        have := congrArg (B ⟨k, b, hb⟩) (FramedSkein.mk_circle hc hc' hφ hd)
        rw [map_smul] at this
        exact (hAB ⟨k, b, hb⟩ ⟨n + 1, _, hc'⟩).trans
          (this.trans (congrArg _ (hAB ⟨k, b, hb⟩ ⟨n, c, hc⟩).symm))),
      fun l c hc => FramedSkein.lift_mk _ _ _ _ c hc⟩
  have hΦ : ∀ (k l : ℕ) (b : Fin k → ℝ × ℝ → M) (c : Fin l → ℝ × ℝ → M') (hb : IsBandFamily IM b)
      (hc : IsBandFamily IM c) (hbc : IsBandFamily IM
        (Fin.append (fun i q => (Sum.inl (b i q) : M ⊕ M')) fun i q => Sum.inr (c i q))),
      TensorProduct.lift β.flip (FramedSkein.mk o _ _ _ b hb ⊗ₜ FramedSkein.mk o₂ _ _ _ c hc) =
        CompletedSkein.mk (o.sum o₂) (.link (.mk _ hbc)) := fun k l b c hb hc hbc => by
    rw [TensorProduct.lift.tmul, LinearMap.flip_apply, hβ]
    exact hA ⟨l, c, hc⟩ k b hb
  have hs : ∀ c : OrientedLinkClass IM (M ⊕ M'),
      ∃ y, TensorProduct.lift β.flip y = CompletedSkein.mk (o.sum o₂) (.link c) := by
    rintro ⟨n, b, hb⟩
    obtain ⟨k, l, c, d, σ, hc, hd, e⟩ := exists_append_sum hb
    have hcd := (hc.comp_append hl Sum.inl_injective h
      (hd.comp_of_preserves hr Sum.inr_injective h') (hdr d)).1
    exact ⟨_, (hΦ k l c d hc hd hcd).trans (congrArg
      (fun x => CompletedSkein.mk (o.sum o₂) (.link x))
      (OrientedLinkClass.mk_eq_of_reindex hb hcd σ e).symm)⟩
  choose y hy using hs
  refine ⟨TensorProduct.lift β.flip, hΦ, fun f n => ?_⟩
  obtain ⟨x, hx⟩ := f.exists_linearCombination n
  refine ⟨Finsupp.linearCombination _ y x, f - Finsupp.linearCombination _ SeriesSpace.link x,
    fun i hi => (SeriesSpace.coeff_sub _ _ i).trans (sub_eq_zero.2 (hx i hi).symm), ?_⟩
  have e : TensorProduct.lift β.flip (Finsupp.linearCombination _ y x) =
      CompletedSkein.mk (o.sum o₂) (Finsupp.linearCombination _ SeriesSpace.link x) := by
    rw [Finsupp.apply_linearCombination, show ⇑(TensorProduct.lift β.flip) ∘ y =
      fun c => CompletedSkein.mk (o.sum o₂) (.link c) from funext hy]
    exact (Finsupp.apply_linearCombination _ (relationClosure _).mkQ SeriesSpace.link x).symm
  rw [e, ← map_add, add_sub_cancel]

end SkeinsOnBranes
