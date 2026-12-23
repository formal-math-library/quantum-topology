/-
Framed disks as slices of the pairs of a framed disk and a subspace.
-/
import Canon.Lemmas.Supplements.Proofs.PlainDisks

/-!
# Framed disks as subspaces of pairs

A framed disk `ℝ^d` is the subspace of the pair `ℝ^d ⊂ ℝ^n`, and every framed embedding of disjoint
unions of such disks extends to the pairs by the identity of the other coordinates.  This gives a
symmetric monoidal map of `Disk^fr_d` to `Disk^fr_{d⊂n}`.  The map `markedSlices` from the unions of
`d`-cubes with rectilinear embeddings is this map, up to an equivalence of the algebras.

## Main definitions and results

* `Supplements.SliceDisks.extend h e`: the framed embedding `(x, y) ↦ (e x, y)`.
* `Supplements.SliceDisks.sliceDisks h`: the map of `Disk^fr_d` to `Disk^fr_{d⊂n}`.
* `Supplements.SliceDisks.markedSlices_eq`: `markedSlices` is this map on the unions of cubes.
* `Supplements.SliceDisks.exists_isEquivalence_markedSlices`: restriction of algebras along
  `markedSlices` is restriction along this map, followed by an equivalence.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*,
Proposition 4.8.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Topology
open SimplicialCategory CoherentNerve InfinityCat FactorizationHomology ChainFactorization
open FurtherTheorems.FramedDisks FieldTheoryResults.DefectTriple
open scoped ContDiff unitInterval

noncomputable section

namespace Supplements.SliceDisks

open ChainFactorization.SliceExtension

variable {d n : ℕ} (h : d ≤ n) {k l : ℕ}

/-- The extension of an injective map of cubes by the identity is injective. -/
theorem injective_extendMap {j : C(Fin k × Cube d, Fin l × Cube d)} (hj : Function.Injective j) :
    Function.Injective (extendMap h j) := fun p q hpq => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
  have h₃ := congrArg (cubeRestrict h) h₂
  rw [cubeRestrict_cubeJoin, cubeRestrict_cubeJoin] at h₃
  obtain ⟨h₄, h₅⟩ := Prod.mk.inj (hj (Prod.ext h₁ h₃))
  refine Prod.ext h₄ (Subtype.ext ?_)
  have h₆ : rest d n p.2.1 = rest d n q.2.1 := by
    have := congrArg (rest d n) (congrArg Subtype.val h₂)
    simpa [cubeJoin, map_add, rest_pad, rest_rest] using this
  rw [← pad_restrict_add_rest h p.2.1, ← pad_restrict_add_rest h q.2.1, h₆]
  exact congrArg (fun z : Cube d => pad z.1 + rest d n q.2.1) h₅

/-- The extension of an open embedding of cubes by the identity is an open embedding. -/
theorem isOpenEmbedding_extendMap {j : C(Fin k × Cube d, Fin l × Cube d)}
    (hj : IsOpenEmbedding j) : IsOpenEmbedding (extendMap (n := n) h j) := by
  refine .of_continuous_injective_isOpenMap (extendMap h j).continuous
    (injective_extendMap h hj.injective) (isOpenMap_iff_nhds_le.2 fun p s hs => ?_)
  have : Nonempty (Fin k × Cube d) := ⟨(p.1, cubeRestrict h p.2)⟩
  let e := hj.toOpenPartialHomeomorph j
  let r : Fin l × Cube n → Fin l × Cube d := fun q => (q.1, cubeRestrict h q.2)
  have hr : Continuous r := continuous_fst.prodMk ((continuous_cubeRestrict h).comp continuous_snd)
  have hrp : r (extendMap h j p) = j (p.1, cubeRestrict h p.2) :=
    Prod.ext rfl (cubeRestrict_cubeJoin h _ _)
  let g : Fin l × Cube n → Fin k × Cube n := fun q =>
    ((e.symm (r q)).1, cubeJoin (e.symm (r q)).2 q.2)
  have hes : e.symm (r (extendMap h j p)) = (p.1, cubeRestrict h p.2) := by
    rw [hrp]
    exact e.left_inv (Set.mem_univ _)
  have hgp : g (extendMap h j p) = p := by
    refine Prod.ext (show (e.symm (r (extendMap h j p))).1 = p.1 by rw [hes]) ?_
    change cubeJoin (e.symm (r (extendMap h j p))).2 (cubeJoin _ p.2) = p.2
    rw [cubeJoin_cubeJoin, hes]
    exact Subtype.ext (pad_restrict_add_rest h p.2.1)
  have hmem : r (extendMap h j p) ∈ e.target := by
    rw [hrp]
    exact e.map_source (Set.mem_univ _)
  have hge : ContinuousAt g (extendMap h j p) := by
    have h₁ : ContinuousAt (fun q => e.symm (r q)) (extendMap h j p) :=
      (e.symm.continuousAt hmem).comp hr.continuousAt
    exact h₁.fst.prodMk (continuous_cubeJoin.continuousAt.comp
      (h₁.snd.prodMk continuous_snd.continuousAt))
  have hfg : ∀ᶠ q in 𝓝 (extendMap h j p), extendMap h j (g q) = q := by
    filter_upwards [hr.continuousAt (e.open_target.mem_nhds hmem)] with q hq
    have h₁ : j (e.symm (r q)) = r q := e.right_inv hq
    have h₂ : extendMap h j (g q) = ((j (e.symm (r q))).1, cubeJoin (j (e.symm (r q))).2 q.2) := by
      change ((j (_, cubeRestrict h (cubeJoin _ _))).1,
        cubeJoin (j (_, cubeRestrict h (cubeJoin _ _))).2 (cubeJoin _ _)) = _
      rw [cubeRestrict_cubeJoin, cubeJoin_cubeJoin]
    rw [h₂, h₁]
    exact Prod.ext rfl (Subtype.ext (pad_restrict_add_rest h q.2.1))
  have h₃ := hge.tendsto
  rw [hgp] at h₃
  filter_upwards [h₃ hs, hfg] with q h₄ h₅
  rw [← h₅]
  exact h₄

/-- The extension of a framed embedding of cubes by the identity is a framed embedding. -/
theorem isEmb1_extend {j : C(Fin k × Cube d, Fin l × Cube d)} {γ : C((Fin k × Cube d) × I, GLn d)}
    (hj : IsEmb1 (Sum.inl k : Piece d) (Sum.inl l) j γ) :
    IsEmb1 (Sum.inl k : Piece n) (Sum.inl l) (extendMap h j) (extendPath h γ) := by
  obtain ⟨ho, h0, hs⟩ := isEmb1_inl_iff.1 hj
  refine isEmb1_inl_iff.2 ⟨isOpenEmbedding_extendMap h ho, fun p => ?_, fun c => ?_⟩
  · change extendGL h (γ (_, 0)) = 1
    rw [h0, map_one]
  obtain ⟨r, f, hf, hfy⟩ := hs c
  have hd (y : Cube n) : HasFDerivAt f (fderiv ℝ f (restrict h y)) (restrict h y) :=
    ((hf.contDiffAt ((RectMap.isOpen_cube d).mem_nhds (cubeRestrict h y).2)).differentiableAt
      (by simp)).hasFDerivAt
  have hmaps : Set.MapsTo (restrict h) (Cube n) (Cube d) := fun y hy => (cubeRestrict h ⟨y, hy⟩).2
  have hfr := hf.comp (restrict h).contDiff.contDiffOn hmaps
  refine ⟨r, fun y => ((f (restrict h y)).1, pad (f (restrict h y)).2 + rest d n y),
    hfr.fst.prodMk ((pad.contDiff.comp_contDiffOn hfr.snd).add (rest d n).contDiff.contDiffOn),
    fun y => ⟨?_, fun v => ⟨extendMap h j (c, y), _, Prod.ext rfl (Prod.ext ?_ rfl)⟩⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hfy (cubeRestrict h y)).1
    exact Prod.ext h₁ (congrArg (fun z => pad z + rest d n y) h₂)
  · obtain ⟨p, w, he⟩ := (hfy (cubeRestrict h y)).2 (restrict h v)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he).2).1
    have h₃ : _ = w := (Prod.mk.inj (Prod.mk.inj he).2).2
    have hd' := (hd y).comp y.1 (restrict h).hasFDerivAt
    have hF : HasFDerivAt (fun y => ((f (restrict h y)).1, pad (f (restrict h y)).2 + rest d n y)) _
      y.1 := hd'.fst.prodMk ((pad.hasFDerivAt.comp y.1 hd'.snd).add (rest d n).hasFDerivAt)
    change toInf r n (fderiv ℝ _ y.1 v) = _
    rw [hF.fderiv]
    exact Prod.ext h₁ (congrArg (fun z => pad z + rest d n v) (h₂.trans h₃.symm))

/-- A framed embedding of unions of `d`-cubes, extended by the identity of the other coordinates. -/
def extend (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l)) :
    Emb1 (Sum.inl k : Piece n) (Sum.inl l) :=
  ⟨(extendMap h e.map, extendPath h e.path), isEmb1_extend h e.2⟩

/-- The extension of a composite. -/
theorem extend_comp {m : ℕ} (e' : Emb1 (Sum.inl l : Piece d) (Sum.inl m))
    (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l)) :
    extend (n := n) h (e'.comp e) = (extend h e').comp (extend h e) := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
  · change ((e'.map (e.map (p.1, cubeRestrict h p.2))).1,
      cubeJoin (e'.map (e.map (p.1, cubeRestrict h p.2))).2 p.2) = ((e'.map (_, cubeRestrict h
        (cubeJoin _ _))).1, cubeJoin (e'.map (_, cubeRestrict h (cubeJoin _ _))).2 (cubeJoin _ _))
    rw [cubeRestrict_cubeJoin, cubeJoin_cubeJoin]
    rfl
  · change extendGL h (e'.path (e.map (p.1, cubeRestrict h p.2), t) * e.path _) =
      extendGL h (e'.path ((_, cubeRestrict h (cubeJoin _ _)), t)) * extendGL h _
    rw [cubeRestrict_cubeJoin, map_mul]
    rfl

/-- The extension is continuous in the embedding. -/
theorem continuous_extend :
    Continuous fun e : Emb1 (Sum.inl k : Piece d) (Sum.inl l) => extend (n := n) h e := by
  have hm := Emb1.continuous_map (Sum.inl k : Piece d) (Sum.inl l)
  have hp := Emb1.continuous_path (Sum.inl k : Piece d) (Sum.inl l)
  refine (Continuous.prodMk ?_ ?_).subtype_mk _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun q : Emb1 (Sum.inl k : Piece d) (Sum.inl l) × (Fin k × Cube n) =>
        q.1.map (q.2.1, cubeRestrict h q.2.2) :=
      continuous_eval.comp ((hm.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_cubeRestrict h).comp (continuous_snd.comp continuous_snd))))
    exact (continuous_fst.comp h₁).prodMk (continuous_cubeJoin.comp
      ((continuous_snd.comp h₁).prodMk (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_extendGL h).comp (continuous_eval.comp ((hp.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_cubeRestrict h).comp
          (continuous_snd.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))))

/-- The functor that makes every framed disk `ℝ^d` of a union the subspace of a pair `ℝ^d ⊂ ℝ^n` and
extends every framed embedding by the identity of the other coordinates. -/
def slice : MarkedCubes d d ⥤ MarkedCubes d n where
  obj a := ⟨a.card, fun _ => true⟩
  map f := ⟨extend h f.1, fun p => and_congr Iff.rfl (mem_axis_cubeJoin_iff _ p.2),
    fun p _ t v hv i hi => by
      change (extendCLM h _ v : Fin n → ℝ) i = 0
      simp [extendCLM_apply, pad_apply, rest_apply, not_lt.2 hi, hv i hi]⟩
  map_id a := Subtype.ext (extendEmb_id h ⟨a.card⟩)
  map_comp f g := Subtype.ext (extend_comp h g.1 f.1)

/-- Embeddings with disjoint images have extensions with disjoint images. -/
theorem keepsDisjoint_slice :
    KeepsDisjoint (MarkedCubes.points d d) (MarkedCubes.points d n) (slice h) := by
  refine ⟨fun f hf => injective_extendMap h f.1.injective_map, fun {X X' Y} f g hfg => ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine Set.disjoint_left.1 hfg ⟨(p.1, cubeRestrict h p.2), rfl⟩
    ⟨(q.1, cubeRestrict h q.2), ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hq
  have h₃ := congrArg (cubeRestrict h) h₂
  rw [cubeRestrict_cubeJoin, cubeRestrict_cubeJoin] at h₃
  exact Prod.ext h₁ h₃

/-- The functor is continuous on the spaces of embeddings. -/
theorem continuous_slice_map (a b : MarkedCubes d d) :
    Continuous fun f : a ⟶ b => (slice (n := n) h).map f :=
  ((continuous_extend h).comp continuous_subtype_val).subtype_mk _

/-- The functor `slice` on finite families of disjoint unions. -/
def sliceFamilies : markedDiskOp d d ⟶ markedDiskOp d n :=
  operadicNerveMap (keepsDisjoint_slice h) (continuous_slice_map h)

/-- The map of `Disk^fr_d` to `Disk^fr_{d⊂n}` that makes a framed disk `ℝ^d` the subspace of the
pair `ℝ^d ⊂ ℝ^n` and extends every framed embedding by the identity of the other coordinates. -/
def sliceDisks : (diskFamilies d : SSet.{1}) ⟶ markedDiskOp d n :=
  PlainDisks.plainDisks d d ≫ sliceFamilies h

/-- **The marked slices are framed disks**: `markedSlices` is the map of the unions of `d`-cubes
with rectilinear embeddings to the framed disks with all framed embeddings, followed by the map of
`Disk^fr_d` to `Disk^fr_{d⊂n}`. -/
theorem markedSlices_eq : markedSlices h = cubesToDisks d ≫ sliceDisks h := by
  rw [sliceDisks, ← Category.assoc, ← PlainDisks.plainCubes_eq]
  refine (congrArg ((cubesAsNerve d).hom ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  refine Eq.trans (congrArg CoherentNerve.mapOfEnriched ?_) (CoherentNerve.mapOfEnriched_comp _ _)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine Eq.trans (congrArg TopCat.toSSet.map ?_) (TopCat.toSSet.map_comp _ _)
  ext F
  refine Subtype.ext (funext fun i => ?_)
  change componentMap (sliceEmbedding h) (F.1 i) =
    componentMap (slice h) (componentMap (plainFunctor d d) (F.1 i))
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

/-- The map of the framed disks to the pairs is symmetric monoidal. -/
theorem isSymMonFunctor_sliceDisks :
    IsSymMonFunctor (diskFamilies.proj d) (markedDiskOp.proj d n) (sliceDisks h) := by
  refine ⟨?_, fun e he => isCoCartesianEdge_map_of_exists_lift
    (isCoCartesianFibration_diskFamilies d).1
    (isSymmetricMonoidal_markedDiskOp d n).isCoCartesianFibration.1 _ (fun x f hf => ?_) he⟩
  · rw [sliceDisks, Category.assoc]
    exact (congrArg (PlainDisks.plainDisks d d ≫ ·) (operadicNerveMap_comp_proj _ _)).trans
      (PlainDisks.isSymMonFunctor_plainDisks d d).1
  · obtain ⟨u, hu, hu', hc⟩ := (isCoCartesianFibration_cubeFamilies.{1} d).2
      ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ f hf
    refine ⟨(cubesToDisks d).app _ u, Subtype.ext (congrArg Subtype.val hu :), hu',
      (isSymMonFunctor_cubesToDisks d).2 u hc, ?_⟩
    rw [← NatTrans.comp_app_apply, ← markedSlices_eq]
    exact (isSymMonFunctor_markedSlices h).2 u hc

/-- **Restriction along the marked slices is restriction to the framed disks** `ℝ^d` of the pairs
`ℝ^d ⊂ ℝ^n`, up to an equivalence: it is restriction `r` along the product with `ℝ^(n-d)` for all
framed embeddings, followed by restriction `E` from the framed disks to the little cubes, which is
an equivalence of the algebras in `V`. -/
theorem exists_isEquivalence_markedSlices {V : SSet.{1}} (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q] : ∃ r E,
      IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) q (markedSlices h) (r ≫ E) ∧
      IsRestrictionAlong (diskFamilies.proj d) (markedDiskOp.proj d n) q (sliceDisks h) r ∧
      IsRestrictionAlong (cubeFamilies.proj d) (diskFamilies.proj d) q (cubesToDisks d) E ∧
      IsEquivalence E := by
  obtain ⟨r, hr⟩ := exists_isRestrictionAlong (isSymMonFunctor_sliceDisks h) q
  obtain ⟨E, hE⟩ := exists_isRestrictionAlong (isSymMonFunctor_cubesToDisks d) q
  refine ⟨r, E, ?_, hr, hE, isEquivalence_of_isRestrictionAlong_cubesToDisks hE⟩
  rw [IsRestrictionAlong] at hr hE ⊢
  rw [Category.assoc, hE, reassoc_of% hr, markedSlices_eq, MonoidalClosed.pre_map,
    NatTrans.comp_app]

end Supplements.SliceDisks

end
