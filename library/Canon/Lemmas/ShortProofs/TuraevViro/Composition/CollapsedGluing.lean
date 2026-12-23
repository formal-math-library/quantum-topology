/-
The collapsed space of a vertical gluing of cobordisms with corners.
-/
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Topology.CompactQuotient
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Collapsing the sides of a vertical gluing

Let `X` be a vertical gluing of the cobordisms with corners `W` and `W'` along the surface `T`.
After the sides over the outgoing end are collapsed along their segments, `X` is the union of
the collapsed `W` and `W'`, which meet in their copies of `T` and nowhere else.

## Main results

* `collapsed_mk_eq_iff`: the collapse identifies the points of one segment
  and nothing else.
* `instT2SpaceCollapsed`: a collapsed cobordism is Hausdorff.
* `injective_mk_sourceCollar`, `injective_mk_targetCollar`: the two surfaces
  are embedded in the collapsed cobordism.
* `exists_collapsed_maps`: the collapsed gluing is the
  union of the two collapsed pieces along the middle surface.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

variable {M N : ClosedOrientedManifold 1} {S T U : BordismB M N}

/-- The end point of the half line, written as `0`. -/
theorem zero_eq_halfLineMk :
    (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = halfLineMk 0 :=
  (halfLine_coord_eq_zero_iff _).1 rfl

/-- The point `y` of the end `{0} × N` of the cylinder. -/
theorem cylinder_inCollar_zero (N : ClosedOrientedManifold 1) (y : N.carrier) :
    (cylinder N).inCollar (halfLineMk 0, y) = (cylinderDiffeomorph N).symm (0, y) :=
  (cylinderDiffeomorph N).injective <| by
    refine Eq.trans ?_ ((cylinderDiffeomorph N).apply_symm_apply _).symm
    exact Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff (X := N.carrier) _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The point `y` of the end `{1} × N` of the cylinder. -/
theorem cylinder_outCollar_zero (N : ClosedOrientedManifold 1) (y : N.carrier) :
    (cylinder N).outCollar (halfLineMk 0, y) = (cylinderDiffeomorph N).symm (1, y) :=
  (cylinderDiffeomorph N).injective <| by
    refine Eq.trans ?_ ((cylinderDiffeomorph N).apply_symm_apply _).symm
    exact Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff (X := N.carrier) _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The point `(u, y)` of the side of `W` over the outgoing end. -/
def sidePoint (W : BordismB.TwoBordism S T) (u : Icc (0 : ℝ) 1) (y : N.carrier) : W.carrier :=
  W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y))

variable (W : BordismB.TwoBordism S T)

/-- Two points are on one segment when they are points of the side over one point of the end. -/
theorem sameSegment_iff (p q : W.carrier) :
    W.SameSegment p q ↔ ∃ y u u', p = sidePoint W u y ∧ q = sidePoint W u' y := by
  simp only [TwoBordism.SameSegment, sidePoint, zero_eq_halfLineMk]
  exact ⟨fun ⟨u, u', y, hp, hq⟩ => ⟨y, u, u', hp, hq⟩, fun ⟨y, u, u', hp, hq⟩ => ⟨u, u', y, hp, hq⟩⟩

/-- A point of the side determines its coordinates. -/
theorem sidePoint_injective {u u' : Icc (0 : ℝ) 1} {y y' : N.carrier}
    (h : sidePoint W u y = sidePoint W u' y') : u = u' ∧ y = y' :=
  Prod.mk.inj ((cylinderDiffeomorph N).symm.injective (Prod.mk.inj (W.injective_outCollar h)).2)

/-- The relation of being equal or on one segment is an equivalence. -/
theorem equivalence_eq_or_sameSegment :
    Equivalence fun p q => p = q ∨ W.SameSegment p q := by
  refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
  · rintro p q (rfl | h)
    · exact Or.inl rfl
    · obtain ⟨u, u', y, hp, hq⟩ := h
      exact Or.inr ⟨u', u, y, hq, hp⟩
  · rintro p q r (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · rw [(sameSegment_iff W)] at h h'
      obtain ⟨y, u, u₁, hp, hq⟩ := h
      obtain ⟨y', u₂, u', hq', hr⟩ := h'
      obtain ⟨-, rfl⟩ := sidePoint_injective W (hq.symm.trans hq')
      exact Or.inr ((sameSegment_iff W _ _).2 ⟨y, u, u', hp, hr⟩)

/-- The collapse identifies the points of one segment and nothing else. -/
theorem collapsed_mk_eq_iff {p q : W.carrier} :
    (Quot.mk W.SameSegment p = Quot.mk _ q) ↔
      p = q ∨ ∃ y u u', p = sidePoint W u y ∧ q = sidePoint W u' y := by
  constructor
  · intro h
    have h' : p = q ∨ W.SameSegment p q :=
      (equivalence_eq_or_sameSegment W).eqvGen_iff.1
        ((Quot.eqvGen_exact h).mono fun _ _ => Or.inr)
    exact h'.imp id (sameSegment_iff W p q).1
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound ((sameSegment_iff W p q).2 h)

/-- The points of one segment are one point of the collapsed cobordism. -/
theorem mk_sidePoint (u u' : Icc (0 : ℝ) 1) (y : N.carrier) :
    Quot.mk W.SameSegment (sidePoint W u y) = Quot.mk _ (sidePoint W u' y) :=
  (collapsed_mk_eq_iff W).2 (Or.inr ⟨y, u, u', rfl, rfl⟩)

/-- A collapsed cobordism is Hausdorff. -/
instance instT2SpaceCollapsed : T2Space W.Collapsed := by
  refine isQuotientMap_quot_mk.t2Space_of_isClosed_ker ?_
  let g : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × N.carrier → W.carrier × W.carrier :=
    fun a => (sidePoint W a.1.1 a.2, sidePoint W a.1.2 a.2)
  have hs : Continuous fun a : Icc (0 : ℝ) 1 × N.carrier => sidePoint W a.1 a.2 :=
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk (cylinderDiffeomorph N).symm.continuous)
  have hg : Continuous g :=
    (hs.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (hs.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have heq : {p : W.carrier × W.carrier |
      Quot.mk W.SameSegment p.1 = Quot.mk W.SameSegment p.2} = diagonal W.carrier ∪ range g := by
    ext ⟨p, q⟩
    rw [mem_ofPred_eq, (collapsed_mk_eq_iff W)]
    constructor
    · rintro (h | ⟨y, u, u', h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨((u, u'), y), (Prod.ext h h').symm⟩
    · rintro (h | ⟨⟨⟨u, u'⟩, y⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, u, u', (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
  rw [heq]
  exact isClosed_diagonal.union (isCompact_range hg).isClosed

/-- A point of the source face on the side is the end point of a segment. -/
theorem exists_of_sourceCollar_eq_sidePoint {q : S.carrier} {u : Icc (0 : ℝ) 1} {y : N.carrier}
    (h : W.sourceCollar (halfLineMk 0, q) = sidePoint W u y) :
    q = S.outCollar (halfLineMk 0, y) ∧ u = 0 := by
  obtain ⟨ε, hε, hW⟩ := W.forget.exists_of_sourceCollar_eq_outCollar_zero
  obtain ⟨y', hq, hc⟩ := hW _ q _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  obtain ⟨hu, rfl⟩ := Prod.mk.inj ((cylinderDiffeomorph N).symm.injective
    (hc.trans (cylinder_inCollar_zero N y')))
  exact ⟨hq, hu⟩

/-- A point of the target face on the side is the end point of a segment. -/
theorem exists_of_targetCollar_eq_sidePoint {q : T.carrier} {u : Icc (0 : ℝ) 1} {y : N.carrier}
    (h : W.targetCollar (halfLineMk 0, q) = sidePoint W u y) :
    q = T.outCollar (halfLineMk 0, y) ∧ u = 1 := by
  obtain ⟨ε, hε, hW⟩ := W.forget.exists_of_targetCollar_eq_outCollar_zero
  obtain ⟨y', hq, hc⟩ := hW _ q _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  obtain ⟨hu, rfl⟩ := Prod.mk.inj ((cylinderDiffeomorph N).symm.injective
    (hc.trans (cylinder_outCollar_zero N y')))
  exact ⟨hq, hu⟩

/-- The corner of the source face over `y` is the start of the segment over `y`. -/
theorem sourceCollar_corner (y : N.carrier) :
    W.sourceCollar (halfLineMk 0, S.outCollar (halfLineMk 0, y)) = sidePoint W 0 y :=
  (W.forget.sourceCollar_outCollar_zero y).trans
    (congrArg (fun c => W.outCollar (halfLineMk 0, c)) (cylinder_inCollar_zero N y))

/-- The corner of the target face over `y` is the end of the segment over `y`. -/
theorem targetCollar_corner (y : N.carrier) :
    W.targetCollar (halfLineMk 0, T.outCollar (halfLineMk 0, y)) = sidePoint W 1 y :=
  (W.forget.targetCollar_outCollar_zero y).trans
    (congrArg (fun c => W.outCollar (halfLineMk 0, c)) (cylinder_outCollar_zero N y))

/-- The source surface is embedded in the collapsed cobordism. -/
theorem injective_mk_sourceCollar :
    Injective fun q : S.carrier => Quot.mk W.SameSegment (W.sourceCollar (halfLineMk 0, q)) := by
  intro q q' h
  rcases (collapsed_mk_eq_iff W).1 h with h | ⟨y, u, u', hu, hu'⟩
  · exact (Prod.mk.inj (W.injective_sourceCollar h)).2
  · exact (exists_of_sourceCollar_eq_sidePoint W hu).1.trans
      (exists_of_sourceCollar_eq_sidePoint W hu').1.symm

/-- The target surface is embedded in the collapsed cobordism. -/
theorem injective_mk_targetCollar :
    Injective fun q : T.carrier => Quot.mk W.SameSegment (W.targetCollar (halfLineMk 0, q)) := by
  intro q q' h
  rcases (collapsed_mk_eq_iff W).1 h with h | ⟨y, u, u', hu, hu'⟩
  · exact (Prod.mk.inj (W.injective_targetCollar h)).2
  · exact (exists_of_targetCollar_eq_sidePoint W hu).1.trans
      (exists_of_targetCollar_eq_sidePoint W hu').1.symm

variable {W} {W' : BordismB.TwoBordism T U} {X : BordismB.TwoBordism S U}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- **The collapsed vertical gluing is the union of the collapsed pieces along the middle
surface.** -/
theorem exists_collapsed_maps (h : TwoBordism.IsVerticalGluing W W' X j j') :
    ∃ (Φ : W.Collapsed → X.Collapsed) (Φ' : W'.Collapsed → X.Collapsed),
      Continuous Φ ∧ Continuous Φ' ∧ Injective Φ ∧ Injective Φ' ∧
      (∀ p, Φ (Quot.mk _ p) = Quot.mk _ (j p)) ∧
      (∀ p, Φ' (Quot.mk _ p) = Quot.mk _ (j' p)) ∧
      range Φ ∪ range Φ' = univ ∧
      (∀ a b, Φ a = Φ' b ↔ ∃ q : T.carrier,
        a = Quot.mk _ (W.targetCollar (halfLineMk 0, q)) ∧
          b = Quot.mk _ (W'.sourceCollar (halfLineMk 0, q))) ∧
      (∀ q : S.carrier, Φ (Quot.mk _ (W.sourceCollar (halfLineMk 0, q))) =
        Quot.mk _ (X.sourceCollar (halfLineMk 0, q))) ∧
      ∀ q : U.carrier, Φ' (Quot.mk _ (W'.targetCollar (halfLineMk 0, q))) =
        Quot.mk _ (X.targetCollar (halfLineMk 0, q)) := by
  obtain ⟨k, k', hV⟩ := h.exists_isVGluing_forget
  obtain ⟨hc, hi, ⟨hcov, hmeet⟩, -, -, -, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩, -, hN, ε, hε, -, -,
    hout, hout'⟩ := hV
  have hz : ∀ {δ : ℝ}, 0 < δ → (halfLineMk 0).1 0 < δ := fun hδ =>
    Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hδ
  have hside : ∀ u y, j (sidePoint W u y) = sidePoint X (k u) y := by
    intro u y
    refine (hout (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y)) (hz hε)).trans ?_
    show X.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm
      (k (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).1,
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).2)) = _
    rw [(cylinderDiffeomorph N).apply_symm_apply]
    rfl
  have hside' : ∀ u y, j' (sidePoint W' u y) = sidePoint X (k' u) y := by
    intro u y
    refine (hout' (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y)) (hz hε)).trans ?_
    show X.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm
      (k' (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).1,
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).2)) = _
    rw [(cylinderDiffeomorph N).apply_symm_apply]
    rfl
  -- every point of the side comes from a side of a piece
  have hlift : ∀ (v : Icc (0 : ℝ) 1) (y : N.carrier), (∃ u, k u = v) ∨ ∃ u, k' u = v := by
    intro v y
    rcases hN.2.2.1.1.ge (mem_univ ((cylinderDiffeomorph N).symm (v, y))) with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨_, (Prod.mk.inj ((cylinderDiffeomorph N).symm.injective hc)).1⟩
    · exact Or.inr ⟨_, (Prod.mk.inj ((cylinderDiffeomorph N).symm.injective hc)).1⟩
  have hseg : ∀ p v y, j p = sidePoint X v y → ∃ u, p = sidePoint W u y := by
    intro p v y hp
    rcases hlift v y with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨u, hi.1 (hp.trans (hside u y).symm)⟩
    · obtain ⟨q, rfl, hq⟩ := (hmeet _ _).1 (hp.trans (hside' u y).symm)
      obtain ⟨rfl, -⟩ := exists_of_sourceCollar_eq_sidePoint W' hq.symm
      exact ⟨1, targetCollar_corner W y⟩
  have hseg' : ∀ p v y, j' p = sidePoint X v y → ∃ u, p = sidePoint W' u y := by
    intro p v y hp
    rcases hlift v y with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (hmeet _ _).1 ((hside u y).trans hp.symm)
      obtain ⟨rfl, -⟩ := exists_of_targetCollar_eq_sidePoint W hq.symm
      exact ⟨0, sourceCollar_corner W' y⟩
    · exact ⟨u, hi.2 (hp.trans (hside' u y).symm)⟩
  let Φ : W.Collapsed → X.Collapsed := Quot.lift (fun p => Quot.mk _ (j p)) fun p q hpq => by
    obtain ⟨y, u, u', rfl, rfl⟩ := (sameSegment_iff W p q).1 hpq
    rw [hside, hside]
    exact mk_sidePoint X _ _ _
  let Φ' : W'.Collapsed → X.Collapsed := Quot.lift (fun p => Quot.mk _ (j' p)) fun p q hpq => by
    obtain ⟨y, u, u', rfl, rfl⟩ := (sameSegment_iff W' p q).1 hpq
    rw [hside', hside']
    exact mk_sidePoint X _ _ _
  refine ⟨Φ, Φ', continuous_quot_lift _ (continuous_quot_mk.comp hc.1),
    continuous_quot_lift _ (continuous_quot_mk.comp hc.2), ?_, ?_, fun p => rfl, fun p => rfl,
    ?_, ?_, fun q => congrArg (Quot.mk _) (hsrc (halfLineMk 0, q) (hz hεs)),
    fun q => congrArg (Quot.mk _) (htgt (halfLineMk 0, q) (hz hεt))⟩
  · rintro ⟨p⟩ ⟨q⟩ he
    rcases (collapsed_mk_eq_iff X).1 he with he | ⟨y, v, v', hp, hq⟩
    · exact congrArg (Quot.mk _) (hi.1 he)
    · obtain ⟨u, rfl⟩ := hseg p v y hp
      obtain ⟨u', rfl⟩ := hseg q v' y hq
      exact mk_sidePoint W u u' y
  · rintro ⟨p⟩ ⟨q⟩ he
    rcases (collapsed_mk_eq_iff X).1 he with he | ⟨y, v, v', hp, hq⟩
    · exact congrArg (Quot.mk _) (hi.2 he)
    · obtain ⟨u, rfl⟩ := hseg' p v y hp
      obtain ⟨u', rfl⟩ := hseg' q v' y hq
      exact mk_sidePoint W' u u' y
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := Quot.exists_rep x
    rcases hcov.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨Quot.mk _ p, rfl⟩
    · exact Or.inr ⟨Quot.mk _ p, rfl⟩
  · rintro ⟨p⟩ ⟨q⟩
    constructor
    · intro he
      rcases (collapsed_mk_eq_iff X).1 he with he | ⟨y, v, v', hp, hq⟩
      · obtain ⟨t, rfl, rfl⟩ := (hmeet p q).1 he
        exact ⟨t, rfl, rfl⟩
      · obtain ⟨u, rfl⟩ := hseg p v y hp
        obtain ⟨u', rfl⟩ := hseg' q v' y hq
        refine ⟨T.outCollar (halfLineMk 0, y), ?_, ?_⟩
        · rw [(targetCollar_corner W)]
          exact mk_sidePoint W u 1 y
        · rw [(sourceCollar_corner W')]
          exact mk_sidePoint W' u' 0 y
    · rintro ⟨t, hp, hq⟩
      rw [hp, hq]
      exact congrArg (Quot.mk _) ((hmeet _ _).2 ⟨t, rfl, rfl⟩)

end ShortProofs.TuraevViroExtended
