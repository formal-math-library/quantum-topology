/-
Maps to a space as fields on an interval that is cut at a point.
-/
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Functions
import Canon.Models.StatementNotions.PLBlobTensorProduct.Maps

/-!
# Maps to a space on an interval that is cut at a point

Two intervals that are glued at an end, with a collar in between, form an interval.  The maps from
it to a space `T` with given ends, up to homotopy, are the homotopy classes of paths.

## Main results

* `PLBlob.isBall_of_isCover`: two intervals that are glued at an end form an interval.
* `PLBlob.exists_pathClass`: the homotopy classes of maps on the glued interval.
* `PLBlob.exists_modules_maps`: categories and modules for an interval that is cut at a point.
-/

open Set Function PLTopology FurtherNotions

universe w

noncomputable section

namespace PLBlob

open PLFieldsSanity PLLocalRelationsSanity LocalRelations SystemOfFields BlobCategory CutFields

/-- An interval can be read from either end. -/
theorem exists_homeo_interval {X : Manifold 1} (h : X.IsBall) (x : X.boundary) :
    ∃ e : X.Homeo interval, interval.coord (e (X.incl x)) = 0 := by
  obtain ⟨f⟩ := OrientedArc.nonempty_hom_interval ⟨⟨X, h⟩, x⟩
  exact ⟨f.1, congrArg (fun q => q.1 (0 : Fin 1)) f.2⟩

/-- Two intervals that are **glued at an end** form an interval. -/
theorem isBall_of_isCover {X M M' : Manifold 1} {a : M → X} {b : M' → X} {c : point → M.boundary}
    {c' : point → M'.boundary} (h : IsCover a b c c') (hM : M.IsBall) (hM' : M'.IsBall) :
    X.IsBall := by
  obtain ⟨e, he⟩ := exists_homeo_interval hM (c point.mk)
  obtain ⟨e', he'⟩ := exists_homeo_interval hM' (c' point.mk)
  have h1 := ((h.comp_homeo e.symm).symm.comp_homeo e'.symm).symm
  let p : interval.boundary := (Manifold.Homeo.boundary e.symm).symm (c point.mk)
  have hp : interval.coord (interval.incl p) = 0 := he
  obtain ⟨q, hq, h2⟩ := interval.exists_isCover
    (a := interval.affine (-2⁻¹) 2⁻¹ (by norm_num) (by norm_num)) (interval.isPL_affine _ _)
    (interval.affine_injective _ _ (by norm_num)) (by
      refine subset_antisymm (range_subset_iff.2 fun x => ?_) fun x hx => ?_
      · have := (interval.coord_mem x).1
        show -2⁻¹ * interval.coord x + 2⁻¹ ≤ 2⁻¹
        linarith
      · have h0 := (interval.coord_mem x).1
        replace hx : interval.coord x ≤ 2⁻¹ := hx
        refine ⟨interval.mk (1 - 2 * interval.coord x) ⟨by linarith, by linarith⟩,
          interval.ext ?_⟩
        show -2⁻¹ * (1 - 2 * interval.coord x) + 2⁻¹ = interval.coord x
        ring) (p := p) (by rw [interval.coord_affine, hp]; norm_num)
  have hc : (Manifold.Homeo.boundary e.symm).symm ∘ c = fun _ => p :=
    funext fun x => congrArg _ (point.eq x point.mk)
  have hc' : (Manifold.Homeo.boundary e'.symm).symm ∘ c' = fun _ => q :=
    funext fun x => interval.incl_injective (interval.ext
      ((congrArg (fun x => interval.coord (e' (M'.incl (c' x)))) (point.eq x point.mk)).trans
        (he'.trans hq.symm)))
  obtain ⟨f, -⟩ := (hc ▸ hc' ▸ h1).exists_homeo_comp_eq h2
  exact ⟨f⟩

variable {T : Type} [TopologicalSpace T]

variable {M M' W : Manifold (0 + 1)} (G : GluedAlong M M' point W)
  (hM : (G.left.collar .unit 0 (.inl rfl)).IsBall)
  (hM' : (G.right.collar .unit 1 (.inr rfl)).IsBall)

include hM hM' in
/-- Two intervals with an interval in between form an interval, which can be read from the free end
of the first one to that of the second one. -/
theorem exists_homeo_stretch (x : G.left.rest) (x' : G.right.rest) :
    ∃ e : G.stretch.Homeo interval, interval.coord (e (G.leftRest x)) = 0 ∧
      interval.coord (e (G.rightRest x')) = 1 := by
  obtain ⟨p, hp⟩ := G.mem_range_stretch_incl.2 (.inl ⟨x, rfl⟩)
  obtain ⟨p', hp'⟩ := G.mem_range_stretch_incl.2 (.inr (.inl ⟨x', rfl⟩))
  obtain ⟨_, _, _, _, h⟩ := G.exists_isCover_stretch one_half_pos one_half_lt_one
  obtain ⟨e, he⟩ := exists_homeo_interval
    (isBall_of_isCover h (isBall_right hM _) (isBall_left hM' _)) p
  refine ⟨e, hp ▸ he, hp' ▸ ?_⟩
  refine ((interval.mem_range_incl_iff _).1 ⟨e.boundary p', rfl⟩).resolve_left fun h => ?_
  exact G.leftRest_ne_rightRest x x'
    (hp.symm.trans ((EquivLike.injective e (interval.ext (he.trans h.symm))).trans hp'))

variable {G} {d : (maps (0 + 1) T).Field point.bdry} {r : (maps (0 + 1) T).Field G.left.rest}
  {r' : (maps (0 + 1) T).Field G.right.rest}

include hM hM' in
/-- **The class of a map** on the glued interval: a homotopy class of paths. -/
theorem exists_pathClass (x : G.left.rest) (x' : G.right.rest) : G.stretch.IsBall ∧
    ∃ f : {w : (maps (0 + 1) T).Field G.stretch //
      (maps (0 + 1) T).bd w ∈ G.stretchConditions r r' d} →
        Path.Homotopic.Quotient (r.1 x) (r'.1 x'),
      Surjective f ∧ ∀ w w', f w = f w' ↔ w.1.1.HomotopicRel w'.1.1 (range G.stretch.incl) := by
  obtain ⟨e, he, he'⟩ := exists_homeo_stretch G hM hM' x x'
  let v : C(unitInterval, G.stretch) := ⟨fun t => e.symm (interval.mk t t.2),
    e.symm.isPL.continuous.comp ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)⟩
  let u : C(G.stretch, unitInterval) := ⟨fun q => ⟨interval.coord (e q), interval.coord_mem _⟩,
    (interval.continuous_coord.comp e.isPL.continuous).subtype_mk _⟩
  have huv (t) : u (v t) = t := Subtype.ext (congrArg interval.coord (e.apply_symm_apply _))
  have hvu (q) : v (u q) = q := e.symm_apply_eq.2 (interval.ext rfl)
  have hu0 : u (G.leftRest x) = 0 := Subtype.ext he
  have hu1 : u (G.rightRest x') = 1 := Subtype.ext he'
  have hv0 : v 0 = G.leftRest x := hu0 ▸ hvu _
  have hv1 : v 1 = G.rightRest x' := hu1 ▸ hvu _
  have hr (q) : q ∈ range G.stretch.incl ↔ u q = 0 ∨ u q = 1 :=
    (Manifold.mem_rim_homeo e).symm.trans ((interval.mem_range_incl_iff (e q)).trans
      (or_congr (Subtype.ext_iff (a1 := u q) (a2 := 0)).symm
        (Subtype.ext_iff (a1 := u q) (a2 := 1)).symm))
  have hl (y : G.left.rest) : y = x := by
    refine G.leftRest_injective ?_
    rcases (hr (G.leftRest y)).1 (G.mem_range_stretch_incl.2 (.inl ⟨y, rfl⟩)) with h | h
    · rw [← hvu (G.leftRest y), h, hv0]
    · exact (G.leftRest_ne_rightRest y x' (by rw [← hvu (G.leftRest y), h, hv1])).elim
  have hl' (y : G.right.rest) : y = x' := by
    refine G.rightRest_injective ?_
    rcases (hr (G.rightRest y)).1 (G.mem_range_stretch_incl.2 (.inr (.inl ⟨y, rfl⟩))) with h | h
    · exact (G.leftRest_ne_rightRest x y (by rw [← hvu (G.rightRest y), h, hv0])).elim
    · rw [← hvu (G.rightRest y), h, hv1]
  have key (z : {w : (maps (0 + 1) T).Field G.stretch //
      (maps (0 + 1) T).bd w ∈ G.stretchConditions r r' d}) :
      z.1.1 (G.leftRest x) = r.1 x ∧ z.1.1 (G.rightRest x') = r'.1 x' := by
    obtain ⟨h, h', -⟩ := GluedAlong.bd_mem_stretch_iff.1 z.2
    exact ⟨(congrFun h x).symm, (congrFun h' x').symm⟩
  let f (z : {w : (maps (0 + 1) T).Field G.stretch //
      (maps (0 + 1) T).bd w ∈ G.stretchConditions r r' d}) : Path (r.1 x) (r'.1 x') :=
    ⟨z.1.1.comp v, (congrArg z.1.1 hv0).trans (key z).1, (congrArg z.1.1 hv1).trans (key z).2⟩
  refine ⟨⟨e⟩, fun z => .mk (f z), fun q => ?_, fun z z' => ?_⟩
  · obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    let w : (maps (0 + 1) T).Field G.stretch := ⟨p.toContinuousMap.comp u, le_rfl⟩
    have hw : (maps (0 + 1) T).bd w ∈ G.stretchConditions r r' d := by
      refine GluedAlong.bd_mem_stretch_iff.2 ⟨funext fun y => ?_, funext fun y => ?_,
        ⟨w.1.comp ⟨G.side, G.isPL_side.continuous⟩, by omega⟩, funext fun y => ?_, rfl⟩
      · obtain rfl := hl y
        exact p.source.symm.trans (congrArg p hu0.symm)
      · obtain rfl := hl' y
        exact p.target.symm.trans (congrArg p hu1.symm)
      · exact isEmptyElim (point.bdry.cylinderProj _ y)
    exact ⟨⟨w, hw⟩, congrArg _ (Path.ext (funext fun t => congrArg p (huv t)))⟩
  · refine Path.Homotopic.Quotient.eq.trans ⟨fun h => ?_, fun h =>
      homotopicRel_comp h v fun t ht => (hr _).2 (by rwa [huv])⟩
    have hz (z : C(G.stretch, T)) : (z.comp v).comp u = z :=
      ContinuousMap.ext fun q => congrArg z (hvu q)
    exact hz z.1.1 ▸ hz z'.1.1 ▸ homotopicRel_comp h u fun q hq => (hr q).1 hq

/-- An interval has two ends, so one of them is not glued. -/
theorem nonempty_rest {X : Manifold 1} (hX : X.IsBall) {N : Type} {f : N → X} {g : point → X}
    (h : ∀ q ∈ range X.incl, q ∈ range f ∨ q ∈ range g) : Nonempty N := by
  obtain ⟨e⟩ := hX
  let e : X.Homeo interval := e
  by_contra! hN
  have key (t : ℝ) (ht : t = 0 ∨ t = 1) (ht' : t ∈ Icc (0 : ℝ) 1) :
      e.symm (interval.mk t ht') = g point.mk := by
    rcases h (e.symm (interval.mk t ht')) ((Manifold.mem_rim_homeo e.symm).2
      ((interval.mem_range_incl_iff _).2 ht)) with ⟨y, -⟩ | ⟨y, hy⟩
    · exact isEmptyElim y
    · exact hy.symm.trans (congrArg g (point.eq y point.mk))
  have := EquivLike.injective e.symm ((key 0 (.inl rfl) (by simp)).trans
    (key 1 (.inr rfl) (by simp)).symm)
  exact zero_ne_one (congrArg interval.coord this)

/-- A constant map, as a field on a manifold of dimension zero. -/
def constantMap (X : Manifold 0) (t : T) : (maps (0 + 1) T).Field X := ⟨.const _ t, by omega⟩

/-- **An interval that is cut at a point**, with a category and modules, for maps to a space. -/
theorem exists_modules_maps (K : Type w) [Field K] (a b : T) : ∃ (M M' W : Manifold (0 + 1))
    (G : GluedAlong M M' point W) (d : (maps (0 + 1) T).Field point.bdry)
    (A : (homotopyRelations K T).BlobCategory d), W.IsBall ∧
      (G.left.collar .unit 0 (.inl rfl)).IsBall ∧ (G.right.collar .unit 1 (.inr rfl)).IsBall ∧
        Nonempty G.left.rest ∧ Nonempty G.right.rest ∧
          Nonempty (A.RightModule G.left (constantMap _ a)) ∧
            Nonempty (A.LeftModule G.right (constantMap _ b)) := by
  obtain ⟨G, h, h'⟩ := point.exists_gluedAlong_cylinder zero_lt_one one_lt_two
  have hY : point.IsBall := ⟨.refl _⟩
  have hM := BoundaryPart.isBall_collar_end hY h .unit
  have hM' := BoundaryPart.isBall_collar_start hY h' .unit
  obtain ⟨A⟩ := nonempty_blobCategory_maps K (constantMap point.bdry a) hY
  refine ⟨_, _, _, G, _, A, hY.cylinder _, hM, hM', ?_, ?_, nonempty_rightModule_maps _ _ A hM,
    nonempty_leftModule_maps _ _ A hM'⟩
  · exact nonempty_rest hM fun q hq => (G.left.mem_range_collar_right_incl.1 hq).imp_right
      (Or.resolve_right · fun ⟨y, _⟩ => isEmptyElim (point.bdry.cylinderProj _ y))
  · exact nonempty_rest hM' fun q hq => (G.right.mem_range_collar_left_incl.1 hq).imp_right
      (Or.resolve_right · fun ⟨y, _⟩ => isEmptyElim (point.bdry.cylinderProj _ y))

end PLBlob

end
