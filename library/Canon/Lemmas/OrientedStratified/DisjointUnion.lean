/-
Laws of disjoint unions and reparametrisations of stratified bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion
import Canon.Lemmas.OrientedStratified.Units

/-!
# Laws of disjoint unions

* `OrientedStratified.Bord.comp_ofHomeo`, `OrientedStratified.Bord.ofHomeo_comp`: gluing the
  cylinder of an isomorphism reparametrises an end.
* `OrientedStratified.Bord.sum_comp`: disjoint union commutes with gluing.
* `OrientedStratified.Bord.sum_ofHomeo`: the disjoint union of two cylinders of isomorphisms is
  the cylinder of their sum.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

namespace Closed

variable {n : ℕ} {M N P M' N' : Closed.{u} n}

theorem IsIso.sumCongr {e : M.carrier ≃ₜ M'.carrier} {e' : N.carrier ≃ₜ N'.carrier} (he : IsIso e)
    (he' : IsIso e') :
    IsIso (M := M.sum N) (N := M'.sum N') (e.sumCongr e') :=
  Stratification.isOrientedIsoAt_sum
    (fun x => (he x).comp (Stratification.isOrientedIsoAt_inl _))
    fun x => (he' x).comp (Stratification.isOrientedIsoAt_inr _)

theorem isIso_sumComm (M N : Closed.{u} n) :
    IsIso (M := M.sum N) (N := N.sum M) (Homeomorph.sumComm M.carrier N.carrier) :=
  Stratification.isOrientedIsoAt_sum (fun _ => Stratification.isOrientedIsoAt_inr _)
    fun _ => Stratification.isOrientedIsoAt_inl _

theorem isIso_sumAssoc (M N P : Closed.{u} n) :
    IsIso (M := (M.sum N).sum P) (N := M.sum (N.sum P))
      (Homeomorph.sumAssoc M.carrier N.carrier P.carrier) :=
  Stratification.isOrientedIsoAt_sum
    (Stratification.isOrientedIsoAt_sum (fun _ => Stratification.isOrientedIsoAt_inl _)
      fun x => (Stratification.isOrientedIsoAt_inl x).comp (Stratification.isOrientedIsoAt_inr _))
    fun x => (Stratification.isOrientedIsoAt_inr (S := N.strat) x).comp
      (Stratification.isOrientedIsoAt_inr (S := M.strat) _)

instance : IsEmpty (empty.{u} n).carrier := inferInstanceAs (IsEmpty PEmpty)

theorem isIso_emptySum (M : Closed.{u} n) :
    IsIso (M := (empty n).sum M) (N := M) (Homeomorph.emptySum M.carrier (empty n).carrier) :=
  Stratification.isOrientedIsoAt_sum (fun x => isEmptyElim x)
    fun x => Stratification.isOrientedIsoAt_id _ x

theorem isIso_sumEmpty (M : Closed.{u} n) :
    IsIso (M := M.sum (empty n)) (N := M) (Homeomorph.sumEmpty M.carrier (empty n).carrier) :=
  Stratification.isOrientedIsoAt_sum (fun x => Stratification.isOrientedIsoAt_id _ x)
    fun x => isEmptyElim x

end Closed

namespace Bord

open Gluing

variable {n : ℕ} {M N P M' N' P' M'' N'' : Closed.{u} n}

/-- Reparametrising an end respects equivalence. -/
theorem mapOut_congr {W W' : Bord M N} (h : Equiv W W') (e : N.carrier ≃ₜ N'.carrier)
    (he : Closed.IsIso e) : Equiv (W.mapOut e he) (W'.mapOut e he) := by
  obtain ⟨f, hf, δ, hδ, hi, ho⟩ := h
  exact ⟨f, hf, δ, hδ, hi, fun p hp => ho (e.symm p.1, p.2) hp⟩

/-- Reparametrising by an equal map gives an equivalent bordism. -/
theorem mapOut_ext (W : Bord M N) {e e' : N.carrier ≃ₜ N'.carrier} (he : Closed.IsIso e)
    (he' : Closed.IsIso e') (h : e = e') : Equiv (W.mapOut e he) (W.mapOut e' he') := by
  subst h
  exact equiv_equivalence.refl _

/-- Two reparametrisations of an end compose. -/
theorem mapOut_mapOut (W : Bord M N) (e : N.carrier ≃ₜ N'.carrier) (he : Closed.IsIso e)
    (e' : N'.carrier ≃ₜ N''.carrier) (he' : Closed.IsIso e') :
    Equiv ((W.mapOut e he).mapOut e' he') (W.mapOut (e.trans e') (he.trans he')) :=
  ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Reparametrising by the identity changes nothing. -/
theorem mapOut_refl (W : Bord M N) : Equiv (W.mapOut _ (Closed.isIso_refl N)) W :=
  ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- A reparametrisation of the last end passes through gluing. -/
theorem comp_mapOut (W₁ : Bord M N) (W₂ : Bord N P) (e : P.carrier ≃ₜ P'.carrier)
    (he : Closed.IsIso e) : Equiv (W₁.comp (W₂.mapOut e he)) ((W₁.comp W₂).mapOut e he) :=
  ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- A reparametrisation of the first end passes through gluing. -/
theorem mapIn_comp (W₁ : Bord M N) (W₂ : Bord N P) (e : M'.carrier ≃ₜ M.carrier)
    (he : Closed.IsIso e) : Equiv ((W₁.mapIn e he).comp W₂) ((W₁.comp W₂).mapIn e he) :=
  ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- An isomorphism moves from one side of a seam to the other, by a map that fixes the points of the
two bordisms. -/
theorem exists_isEquiv_mapOut_comp (W₁ : Bord M N) (W₂ : Bord N' P) (e : N.carrier ≃ₜ N'.carrier)
    (he : Closed.IsIso e) : ∃ h, IsEquiv ((W₁.mapOut e he).comp W₂) (W₁.comp (W₂.mapIn e he)) h ∧
      (∀ x, h (GluedSpace.inl _ _ x) = GluedSpace.inl _ _ x) ∧
        ∀ x, h (GluedSpace.inr _ _ x) = GluedSpace.inr _ _ x := by
  let Φ : Space (W₁.mapOut e he) W₂ ≃ₜ Space W₁ (W₂.mapIn e he) :=
    GluedSpace.congr (Homeomorph.refl _) (Homeomorph.refl _)
      (fun y => ⟨e.symm y, rfl, congrArg (fun z => W₂.inCollar.toFun (z, halfLineZero))
        (e.apply_symm_apply y).symm⟩)
      (fun y => ⟨e y, congrArg (fun z => W₁.outCollar.toFun (z, halfLineZero))
        (e.symm_apply_apply y).symm, rfl⟩)
  refine ⟨Φ, ⟨fun x => isIsoAt_of_parts (W₁.mapOut e he) W₂ (H := Φ) x (fun p hp _ => ?_)
    (fun p hp _ => ?_) fun y => ?_, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl,
    fun _ => rfl⟩
  · refine (isOrientedIsoAt_inl W₁ (W₂.mapIn e he) p ?_).2
    rintro ⟨y, rfl⟩
    exact hp ⟨e y, congrArg (fun z => W₁.outCollar.toFun (z, halfLineZero))
      (e.symm_apply_apply y)⟩
  · refine (isOrientedIsoAt_inr W₁ (W₂.mapIn e he) p ?_).2
    rintro ⟨y, rfl⟩
    exact hp ⟨e y, rfl⟩
  · let g : N'.carrier × ℝ → N.carrier × ℝ := Prod.map e.symm id
    have hg : (pieceStrat (W₁.mapOut e he) W₂ 1).IsOrientedIsoAt
        (pieceStrat W₁ (W₂.mapIn e he) 1) g (y, 0) := by
      refine Stratification.IsOrientedIsoAt.of_comp_left
        (Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine
          (isOpenEmbedding_expLine _) (g (y, 0))) ?_
        ((e.symm.continuous.prodMap continuous_id).continuousAt)
      exact (Stratification.isOrientedIsoAt_comap N'.strat.prodHalf expLine
        (isOpenEmbedding_expLine _) (y, 0)).comp ((he.symm y).prodHalf _)
    refine (hg.comp (Gluing.isOrientedIsoAt_incl W₁ (W₂.mapIn e he) 1 _)).2.congr
      (Eventually.of_forall fun r => ?_)
    show Φ (seam (W₁.mapOut e he) W₂ r) = seam W₁ (W₂.mapIn e he) (g r)
    rcases le_total r.2 0 with h | h
    · rw [seam_of_nonpos _ _ h, seam_of_nonpos _ _ (show (g r).2 ≤ 0 from h)]
      rfl
    · rw [seam_of_nonneg _ _ h, seam_of_nonneg _ _ (show 0 ≤ (g r).2 from h)]
      show GluedSpace.inr _ _ _ = GluedSpace.inr _ _ (W₂.inCollar.toFun (e (e.symm r.1), _))
      rw [e.apply_symm_apply]
      rfl

/-- An isomorphism moves from one side of a seam to the other. -/
theorem mapOut_comp (W₁ : Bord M N) (W₂ : Bord N' P) (e : N.carrier ≃ₜ N'.carrier)
    (he : Closed.IsIso e) : Equiv ((W₁.mapOut e he).comp W₂) (W₁.comp (W₂.mapIn e he)) :=
  have ⟨h, hh, _⟩ := exists_isEquiv_mapOut_comp W₁ W₂ e he
  ⟨h, hh⟩

/-- Gluing the cylinder of an isomorphism after a bordism reparametrises its outgoing end. -/
theorem comp_ofHomeo (W : Bord M N) (e : N.carrier ≃ₜ N'.carrier) (he : Closed.IsIso e) :
    Equiv (W.comp (ofHomeo e he)) (W.mapOut e he) :=
  equiv_equivalence.trans (comp_mapOut W (cylinder N) e he)
    (mapOut_congr (comp_cylinder W) e he)

/-- Gluing the cylinder of an isomorphism before a bordism reparametrises its incoming end. -/
theorem ofHomeo_comp (W : Bord N P) (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e) :
    Equiv ((ofHomeo e he).comp W) (W.mapIn e he) :=
  equiv_equivalence.trans (mapOut_comp (cylinder M) W e he) (cylinder_comp (W.mapIn e he))

/-- The cylinders of isomorphisms compose as the isomorphisms do. -/
theorem ofHomeo_trans (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e)
    (e' : N.carrier ≃ₜ P.carrier) (he' : Closed.IsIso e') :
    Equiv ((ofHomeo e he).comp (ofHomeo e' he')) (ofHomeo (e.trans e') (he.trans he')) :=
  equiv_equivalence.trans (comp_ofHomeo (ofHomeo e he) e' he') (mapOut_mapOut _ e he e' he')

/-- Equivalences side by side. -/
theorem IsEquiv.sumCongr {W V : Bord M N} {W' V' : Bord M' N'} {f : W.carrier ≃ₜ V.carrier}
    {g : W'.carrier ≃ₜ V'.carrier} (h : IsEquiv W V f) (h' : IsEquiv W' V' g) :
    IsEquiv (W.sum W') (V.sum V') (f.sumCongr g) := by
  obtain ⟨hf, δ, hδ, hi, ho⟩ := h
  obtain ⟨hg, ε, hε, hi', ho'⟩ := h'
  refine ⟨Stratification.isIsoAt_sum
    (fun x => Stratification.IsIsoAt.comp (f := ⇑f) (g := Sum.inl) f.continuous.continuousAt
      (hf x) (Stratification.isOrientedIsoAt_inl _).2)
    (fun x => Stratification.IsIsoAt.comp (f := ⇑g) (g := Sum.inr) g.continuous.continuousAt
      (hg x) (Stratification.isOrientedIsoAt_inr _).2),
    min δ ε, lt_min hδ hε, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨y | y, t⟩ := p
    · exact congrArg Sum.inl (hi (y, t) (hp.trans_le (min_le_left _ _)))
    · exact congrArg Sum.inr (hi' (y, t) (hp.trans_le (min_le_right _ _)))
  · obtain ⟨y | y, t⟩ := p
    · exact congrArg Sum.inl (ho (y, t) (hp.trans_le (min_le_left _ _)))
    · exact congrArg Sum.inr (ho' (y, t) (hp.trans_le (min_le_right _ _)))

/-- Disjoint union respects equivalence. -/
theorem sum_congr {W V : Bord M N} {W' V' : Bord M' N'} (h : Equiv W V) (h' : Equiv W' V') :
    Equiv (W.sum W') (V.sum V') :=
  have ⟨_, hf⟩ := h
  have ⟨_, hg⟩ := h'
  ⟨_, IsEquiv.sumCongr hf hg⟩

/-- The disjoint union of two reparametrised bordisms. -/
theorem sum_mapOut (W : Bord M N) (W' : Bord M' N') (e : N.carrier ≃ₜ P.carrier)
    (he : Closed.IsIso e) (e' : N'.carrier ≃ₜ P'.carrier) (he' : Closed.IsIso e') :
    Equiv ((W.mapOut e he).sum (W'.mapOut e' he'))
      ((W.sum W').mapOut (e.sumCongr e') (he.sumCongr he')) := by
  refine ⟨Homeomorph.refl _, fun x => Stratification.isIsoAt_id _ x, 1, one_pos, ?_, ?_⟩
  · rintro ⟨y | y, t⟩ - <;> rfl
  · rintro ⟨y | y, t⟩ - <;> rfl

/-- The evident map from the disjoint union of two cylinders to the cylinder of the disjoint union
is an equivalence. -/
theorem isEquiv_sum_cylinder (M N : Closed.{u} n) :
    IsEquiv ((cylinder M).sum (cylinder N)) (cylinder (M.sum N))
      (Homeomorph.sumProdDistrib (X := M.carrier) (Y := N.carrier) (Z := unitInterval)).symm := by
  let Φ : (M.carrier × unitInterval) ⊕ (N.carrier × unitInterval) ≃ₜ
      (M.carrier ⊕ N.carrier) × unitInterval := Homeomorph.sumProdDistrib.symm
  have hl : ∀ x, (Cylinder.strat M.toMfd).IsOrientedIsoAt (Cylinder.strat (M.sum N).toMfd)
      (Φ ∘ Sum.inl) x := by
    intro x
    obtain ⟨b, p, rfl⟩ := Cylinder.exists_mem_range_incl M.toMfd x
    refine (Cylinder.isOrientedIsoAt_incl M.toMfd b p).of_comp_right ?_
    cases b
    · exact ((Stratification.isOrientedIsoAt_inl p.1).prodHalf p.2).comp
        (Cylinder.isOrientedIsoAt_incl (M.sum N).toMfd false _)
    · exact ((Stratification.isOrientedIsoAt_inl p.1).prodHalf p.2).rev.comp
        (Cylinder.isOrientedIsoAt_incl (M.sum N).toMfd true _)
  have hr : ∀ x, (Cylinder.strat N.toMfd).IsOrientedIsoAt (Cylinder.strat (M.sum N).toMfd)
      (Φ ∘ Sum.inr) x := by
    intro x
    obtain ⟨b, p, rfl⟩ := Cylinder.exists_mem_range_incl N.toMfd x
    refine (Cylinder.isOrientedIsoAt_incl N.toMfd b p).of_comp_right ?_
    cases b
    · exact ((Stratification.isOrientedIsoAt_inr p.1).prodHalf p.2).comp
        (Cylinder.isOrientedIsoAt_incl (M.sum N).toMfd false _)
    · exact ((Stratification.isOrientedIsoAt_inr p.1).prodHalf p.2).rev.comp
        (Cylinder.isOrientedIsoAt_incl (M.sum N).toMfd true _)
  refine ⟨Stratification.isIsoAt_sum (fun x => (hl x).2) (fun x => (hr x).2), 1, one_pos, ?_, ?_⟩
  · rintro ⟨y | y, t⟩ - <;> rfl
  · rintro ⟨y | y, t⟩ - <;> rfl

/-- The cylinder of a disjoint union is the disjoint union of the cylinders. -/
theorem sum_cylinder (M N : Closed.{u} n) :
    Equiv ((cylinder M).sum (cylinder N)) (cylinder (M.sum N)) :=
  ⟨_, isEquiv_sum_cylinder M N⟩

/-- The disjoint union of two cylinders of isomorphisms. -/
theorem sum_ofHomeo (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e)
    (e' : M'.carrier ≃ₜ N'.carrier) (he' : Closed.IsIso e') :
    Equiv ((ofHomeo e he).sum (ofHomeo e' he')) (ofHomeo (e.sumCongr e') (he.sumCongr he')) :=
  equiv_equivalence.trans (sum_mapOut _ _ e he e' he') (mapOut_congr (sum_cylinder M M') _ _)

/-- Disjoint union commutes with gluing, by the evident map. -/
theorem exists_isEquiv_sum_comp (W₁ : Bord M N) (W₂ : Bord N P) (V₁ : Bord M' N')
    (V₂ : Bord N' P') :
    ∃ h, IsEquiv ((W₁.sum V₁).comp (W₂.sum V₂)) ((W₁.comp W₂).sum (V₁.comp V₂)) h ∧
      (∀ x, h (GluedSpace.inl _ _ x) = Sum.map (GluedSpace.inl _ _) (GluedSpace.inl _ _) x) ∧
        ∀ x, h (GluedSpace.inr _ _ x) =
          Sum.map (GluedSpace.inr _ _) (GluedSpace.inr _ _) x := by
  let h : ∀ y, Sum.map (GluedSpace.inl _ _) (GluedSpace.inl _ _) (outEnd (W₁.sum V₁) y) =
      Sum.map (GluedSpace.inr (outEnd W₁) (inEnd W₂)) (GluedSpace.inr (outEnd V₁) (inEnd V₂))
        (inEnd (W₂.sum V₂) y) := by
    rintro (y | y)
    · exact congrArg Sum.inl (GluedSpace.inl_seam y)
    · exact congrArg Sum.inr (GluedSpace.inl_seam y)
  have i₁ := GluedSpace.inl_injective (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective
  have j₁ := GluedSpace.inl_injective (isClosedEmbedding_outEnd V₁).injective
    (isClosedEmbedding_inEnd V₂).injective
  have i₂ := GluedSpace.inr_injective (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective
  have j₂ := GluedSpace.inr_injective (isClosedEmbedding_outEnd V₁).injective
    (isClosedEmbedding_inEnd V₂).injective
  have : T2Space (Space W₁ W₂) :=
    GluedSpace.t2Space (isClosedEmbedding_outEnd W₁) (isClosedEmbedding_inEnd W₂)
  have : T2Space (Space V₁ V₂) :=
    GluedSpace.t2Space (isClosedEmbedding_outEnd V₁) (isClosedEmbedding_inEnd V₂)
  have hmeet : ∀ (x : W₁.carrier ⊕ V₁.carrier) (z : W₂.carrier ⊕ V₂.carrier),
      Sum.map (GluedSpace.inl (outEnd W₁) (inEnd W₂)) (GluedSpace.inl (outEnd V₁) (inEnd V₂)) x =
        Sum.map (GluedSpace.inr _ _) (GluedSpace.inr _ _) z →
      ∃ y, x = outEnd (W₁.sum V₁) y ∧ z = inEnd (W₂.sum V₂) y := by
    rintro (x | x) (z | z) hxz
    · obtain ⟨y, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff (isClosedEmbedding_outEnd W₁).injective
        (isClosedEmbedding_inEnd W₂).injective).1 (Sum.inl.inj hxz)
      exact ⟨Sum.inl y, rfl, rfl⟩
    · exact absurd hxz Sum.inl_ne_inr
    · exact absurd hxz Sum.inr_ne_inl
    · obtain ⟨y, rfl, rfl⟩ := (GluedSpace.inl_eq_inr_iff (isClosedEmbedding_outEnd V₁).injective
        (isClosedEmbedding_inEnd V₂).injective).1 (Sum.inr.inj hxz)
      exact ⟨Sum.inr y, rfl, rfl⟩
  have hcover : range (Sum.map (GluedSpace.inl (outEnd W₁) (inEnd W₂))
      (GluedSpace.inl (outEnd V₁) (inEnd V₂))) ∪
      range (Sum.map (GluedSpace.inr _ _) (GluedSpace.inr _ _)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases x with x | x <;> rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [Or.inl ⟨.inl p, rfl⟩, Or.inr ⟨.inl p, rfl⟩, Or.inl ⟨.inr p, rfl⟩,
      Or.inr ⟨.inr p, rfl⟩]
  let Φ : Space (W₁.sum V₁) (W₂.sum V₂) ≃ₜ Space W₁ W₂ ⊕ Space V₁ V₂ :=
    GluedSpace.homeomorphOfCover h (GluedSpace.continuous_inl.sumMap GluedSpace.continuous_inl)
      (GluedSpace.continuous_inr.sumMap GluedSpace.continuous_inr) (i₁.sumMap j₁) (i₂.sumMap j₂)
      hmeet hcover
  refine ⟨Φ, ⟨fun x => isIsoAt_of_parts (W₁.sum V₁) (W₂.sum V₂) (H := Φ) x (fun p hp _ => ?_)
    (fun p hp _ => ?_) fun y => ?_, 1, one_pos, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rcases p with p | p
    · exact ((Stratification.isOrientedIsoAt_inl p).of_comp_right
        (g := Sum.map (GluedSpace.inl (outEnd W₁) (inEnd W₂))
          (GluedSpace.inl (outEnd V₁) (inEnd V₂)))
        ((isOrientedIsoAt_inl W₁ W₂ p fun ⟨y, hy⟩ => hp ⟨.inl y, congrArg Sum.inl hy⟩).comp
          (Stratification.isOrientedIsoAt_inl _))).2
    · exact ((Stratification.isOrientedIsoAt_inr p).of_comp_right
        (g := Sum.map (GluedSpace.inl (outEnd W₁) (inEnd W₂))
          (GluedSpace.inl (outEnd V₁) (inEnd V₂)))
        ((isOrientedIsoAt_inl V₁ V₂ p fun ⟨y, hy⟩ => hp ⟨.inr y, congrArg Sum.inr hy⟩).comp
          (Stratification.isOrientedIsoAt_inr _))).2
  · rcases p with p | p
    · exact ((Stratification.isOrientedIsoAt_inl p).of_comp_right
        (g := Sum.map (GluedSpace.inr (outEnd W₁) (inEnd W₂))
          (GluedSpace.inr (outEnd V₁) (inEnd V₂)))
        ((isOrientedIsoAt_inr W₁ W₂ p fun ⟨y, hy⟩ => hp ⟨.inl y, congrArg Sum.inl hy⟩).comp
          (Stratification.isOrientedIsoAt_inl _))).2
    · exact ((Stratification.isOrientedIsoAt_inr p).of_comp_right
        (g := Sum.map (GluedSpace.inr (outEnd W₁) (inEnd W₂))
          (GluedSpace.inr (outEnd V₁) (inEnd V₂)))
        ((isOrientedIsoAt_inr V₁ V₂ p fun ⟨y, hy⟩ => hp ⟨.inr y, congrArg Sum.inr hy⟩).comp
          (Stratification.isOrientedIsoAt_inr _))).2
  · rcases y with y | y
    · let g : N.carrier × ℝ → (N.sum N').carrier × ℝ := Prod.map Sum.inl id
      have hg : (pieceStrat W₁ W₂ 1).IsOrientedIsoAt
          (pieceStrat (W₁.sum V₁) (W₂.sum V₂) 1) g (y, 0) := by
        refine Stratification.IsOrientedIsoAt.of_comp_left
          (Stratification.isOrientedIsoAt_comap (N.sum N').strat.prodHalf expLine
            (isOpenEmbedding_expLine _) (g (y, 0))) ?_
          (continuous_inl.prodMap continuous_id).continuousAt
        exact (Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine
          (isOpenEmbedding_expLine _) (y, 0)).comp
            ((Stratification.isOrientedIsoAt_inl (S' := N'.strat) y).prodHalf _)
      refine hg.2.of_comp_right hg.map_nhds ?_
      refine ((Gluing.isOrientedIsoAt_incl W₁ W₂ 1 (y, 0)).comp
        (Stratification.isOrientedIsoAt_inl _)).2.congr
          (Eventually.of_forall fun r : N.carrier × ℝ => ?_)
      show Φ (seam (W₁.sum V₁) (W₂.sum V₂) (g r)) = Sum.inl (seam W₁ W₂ r)
      rcases le_total r.2 0 with hr | hr
      · rw [seam_of_nonpos _ _ (q := g r) hr, seam_of_nonpos _ _ (q := r) hr]
        rfl
      · rw [seam_of_nonneg _ _ (q := g r) hr, seam_of_nonneg _ _ (q := r) hr]
        rfl
    · let g : N'.carrier × ℝ → (N.sum N').carrier × ℝ := Prod.map Sum.inr id
      have hg : (pieceStrat V₁ V₂ 1).IsOrientedIsoAt
          (pieceStrat (W₁.sum V₁) (W₂.sum V₂) 1) g (y, 0) := by
        refine Stratification.IsOrientedIsoAt.of_comp_left
          (Stratification.isOrientedIsoAt_comap (N.sum N').strat.prodHalf expLine
            (isOpenEmbedding_expLine _) (g (y, 0))) ?_
          (continuous_inr.prodMap continuous_id).continuousAt
        exact (Stratification.isOrientedIsoAt_comap N'.strat.prodHalf expLine
          (isOpenEmbedding_expLine _) (y, 0)).comp
            ((Stratification.isOrientedIsoAt_inr (S := N.strat) y).prodHalf _)
      refine hg.2.of_comp_right hg.map_nhds ?_
      refine ((Gluing.isOrientedIsoAt_incl V₁ V₂ 1 (y, 0)).comp
        (Stratification.isOrientedIsoAt_inr _)).2.congr (Eventually.of_forall fun r => ?_)
      show Φ (seam (W₁.sum V₁) (W₂.sum V₂) (g r)) = Sum.inr (seam V₁ V₂ r)
      rcases le_total r.2 0 with hr | hr
      · rw [seam_of_nonpos _ _ (q := g r) hr, seam_of_nonpos _ _ (q := r) hr]
        rfl
      · rw [seam_of_nonneg _ _ (q := g r) hr, seam_of_nonneg _ _ (q := r) hr]
        rfl
  · rintro ⟨y | y, t⟩ - <;> rfl
  · rintro ⟨y | y, t⟩ - <;> rfl

/-- Disjoint union commutes with gluing. -/
theorem sum_comp (W₁ : Bord M N) (W₂ : Bord N P) (V₁ : Bord M' N') (V₂ : Bord N' P') :
    Equiv ((W₁.sum V₁).comp (W₂.sum V₂)) ((W₁.comp W₂).sum (V₁.comp V₂)) :=
  have ⟨h, hh, _⟩ := exists_isEquiv_sum_comp W₁ W₂ V₁ V₂
  ⟨h, hh⟩

/-- The exchange of two bordisms is an equivalence. -/
theorem isEquiv_sum_comm (W : Bord M N) (W' : Bord M' N') :
    IsEquiv ((W.sum W').mapOut _ (Closed.isIso_sumComm N N'))
      ((W'.sum W).mapIn _ (Closed.isIso_sumComm M M'))
      (Homeomorph.sumComm W.carrier W'.carrier) := by
  refine ⟨Stratification.isIsoAt_sum
    (fun _ => (Stratification.isOrientedIsoAt_inr _).2)
    (fun _ => (Stratification.isOrientedIsoAt_inl _).2), 1, one_pos, ?_, ?_⟩
  · rintro ⟨y | y, t⟩ - <;> rfl
  · rintro ⟨y | y, t⟩ - <;> rfl

/-- The braiding is natural. -/
theorem sum_comm (W : Bord M N) (W' : Bord M' N') :
    Equiv ((W.sum W').mapOut _ (Closed.isIso_sumComm N N'))
      ((W'.sum W).mapIn _ (Closed.isIso_sumComm M M')) :=
  ⟨_, isEquiv_sum_comm W W'⟩

/-- The rebracketing of three bordisms is an equivalence. -/
theorem isEquiv_sum_assoc (W : Bord M N) (W' : Bord M' N') (W'' : Bord M'' N'') :
    IsEquiv (((W.sum W').sum W'').mapOut _ (Closed.isIso_sumAssoc N N' N''))
      ((W.sum (W'.sum W'')).mapIn _ (Closed.isIso_sumAssoc M M' M''))
      (Homeomorph.sumAssoc W.carrier W'.carrier W''.carrier) := by
  refine ⟨Stratification.isIsoAt_sum
    (Stratification.isIsoAt_sum (fun _ => (Stratification.isOrientedIsoAt_inl _).2)
      fun x => ((Stratification.isOrientedIsoAt_inl x).comp
        (Stratification.isOrientedIsoAt_inr _)).2)
    (fun x => ((Stratification.isOrientedIsoAt_inr x).comp
      (Stratification.isOrientedIsoAt_inr _)).2), 1, one_pos, ?_, ?_⟩
  · rintro ⟨(y | y) | y, t⟩ - <;> rfl
  · rintro ⟨y | y | y, t⟩ - <;> rfl

/-- The associator is natural. -/
theorem sum_assoc (W : Bord M N) (W' : Bord M' N') (W'' : Bord M'' N'') :
    Equiv (((W.sum W').sum W'').mapOut _ (Closed.isIso_sumAssoc N N' N''))
      ((W.sum (W'.sum W'')).mapIn _ (Closed.isIso_sumAssoc M M' M'')) :=
  ⟨_, isEquiv_sum_assoc W W' W''⟩

instance : IsEmpty (cylinder (Closed.empty.{u} n)).carrier :=
  inferInstanceAs (IsEmpty (PEmpty × unitInterval))

/-- An empty cylinder before a bordism can be dropped. -/
theorem isEquiv_empty_sum (W : Bord M N) :
    IsEquiv (((cylinder (Closed.empty n)).sum W).mapOut _ (Closed.isIso_emptySum N))
      (W.mapIn _ (Closed.isIso_emptySum M))
      (Homeomorph.emptySum W.carrier (cylinder (Closed.empty.{u} n)).carrier) := by
  refine ⟨Stratification.isIsoAt_sum (fun x => isEmptyElim x)
    (fun x => Stratification.isIsoAt_id _ x), 1, one_pos, ?_, fun p _ => rfl⟩
  rintro ⟨y | y, t⟩ -
  · exact isEmptyElim y
  · rfl

/-- The left unitor is natural. -/
theorem empty_sum (W : Bord M N) :
    Equiv (((cylinder (Closed.empty n)).sum W).mapOut _ (Closed.isIso_emptySum N))
      (W.mapIn _ (Closed.isIso_emptySum M)) :=
  ⟨_, isEquiv_empty_sum W⟩

/-- An empty cylinder after a bordism can be dropped. -/
theorem isEquiv_sum_empty (W : Bord M N) :
    IsEquiv ((W.sum (cylinder (Closed.empty n))).mapOut _ (Closed.isIso_sumEmpty N))
      (W.mapIn _ (Closed.isIso_sumEmpty M))
      (Homeomorph.sumEmpty W.carrier (cylinder (Closed.empty.{u} n)).carrier) := by
  refine ⟨Stratification.isIsoAt_sum
    (fun x => Stratification.isIsoAt_id _ x) (fun x => isEmptyElim x), 1, one_pos, ?_,
    fun p _ => rfl⟩
  rintro ⟨y | y, t⟩ -
  · rfl
  · exact isEmptyElim y

/-- The right unitor is natural. -/
theorem sum_empty (W : Bord M N) :
    Equiv ((W.sum (cylinder (Closed.empty n))).mapOut _ (Closed.isIso_sumEmpty N))
      (W.mapIn _ (Closed.isIso_sumEmpty M)) :=
  ⟨_, isEquiv_sum_empty W⟩

end Bord

end OrientedStratified

end
