/-
A part of a labelled stratified bordism without incoming end.
-/
import Canon.Lemmas.OrientedStratified.GluingRecognition
import Canon.Lemmas.OrientedStratified.Labelled.Laws

/-!
# Parts of labelled bordisms

A bordism that contains a ball is the composite of the ball, next to the cylinder of the incoming
end, and the rest.

## Main definition

* `OrientedStratified.LabelledBord.IsCut`

## Main result

* `OrientedStratified.LabelledBord.IsCut.equiv`
-/

open Set Filter Topology

noncomputable section

universe u v

namespace OrientedStratified.LabelledBord

open Gluing SignedModel

variable {Λ : Type v} {n : ℕ} {M N S : LabelledClosed.{u} Λ n} {W : LabelledBord M N}
  {B : LabelledBord (.empty Λ n) S} {U : LabelledBord (M.sum S) N} {i : B.carrier → W.carrier}
  {j : U.carrier → W.carrier} {c : S.carrier × ℝ → W.carrier}

/-- The bordism `W` consists of a part `B` with the boundary `S` and of the rest `U`: the inclusions
`i` and `j` respect the strata and the labels, and so does the collar `c` of `S` on both sides. -/
structure IsCut (W : LabelledBord M N) (B : LabelledBord (.empty Λ n) S)
    (U : LabelledBord (M.sum S) N) (i : B.carrier → W.carrier) (j : U.carrier → W.carrier)
    (c : S.carrier × ℝ → W.carrier) : Prop where
  continuous_left : Continuous i
  continuous_right : Continuous j
  injective_left : Function.Injective i
  injective_right : Function.Injective j
  cover : ∀ x, x ∈ range i ∨ x ∈ range j
  eq_iff : ∀ x y, i x = j y ↔ ∃ z, x = outEnd B.toBord z ∧ y = inEnd U.toBord (.inr z)
  isIsoAt_left : ∀ x ∈ B.strat.interior, B.strat.IsIsoAt W.strat i x
  isIsoAt_right : ∀ y ∈ U.strat.interior, U.strat.IsIsoAt W.strat j y
  isOrientedIsoAt : ∀ z, (S.strat.prodHalf.comap expLine
    (isOpenEmbedding_expLine _)).IsOrientedIsoAt W.strat c (z, 0)
  eq_left : ∀ z, ∀ᶠ q in 𝓝 (z, (0 : ℝ)), ∀ h : q.2 ≤ 0,
    c q = i (B.outCollar.toFun (q.1, ⟨-q.2, mem_Ici.2 (neg_nonneg.2 h)⟩))
  eq_right : ∀ z, ∀ᶠ q in 𝓝 (z, (0 : ℝ)), ∀ h : 0 ≤ q.2,
    c q = j (U.inCollar.toFun (.inr q.1, ⟨q.2, mem_Ici.2 h⟩))
  exists_in : ∃ δ > 0, ∀ (y : M.carrier) (t : (Ici 0 : Set ℝ)), (t : ℝ) < δ →
    j (U.inCollar.toFun (.inl y, t)) = W.inCollar.toFun (y, t)
  exists_out : ∃ δ > 0, ∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) < δ →
    j (U.outCollar.toFun p) = W.outCollar.toFun p
  label_left : ∀ x ∈ B.strat.interior, W.label (i x) = B.label x
  label_right : ∀ y ∈ U.strat.interior, W.label (j y) = U.label y
  label_seam : ∀ z, W.label (c (z, 0)) = S.label z

theorem eventually_sum_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {t : ℝ}
    {P : (X ⊕ Y) × ℝ → Prop} (x : X ⊕ Y) (hl : ∀ x, ∀ᶠ q in 𝓝 (x, t), P (.inl q.1, q.2))
    (hr : ∀ y, ∀ᶠ q in 𝓝 (y, t), P (.inr q.1, q.2)) : ∀ᶠ q in 𝓝 (x, t), P q := by
  rcases x with x | y
  · have := (IsOpenEmbedding.inl (X := X) (Y := Y)).prodMap (.id (X := ℝ)) |>.map_nhds_eq (x, t)
    exact this ▸ eventually_map.2 (hl x)
  · have := (IsOpenEmbedding.inr (X := X) (Y := Y)).prodMap (.id (X := ℝ)) |>.map_nhds_eq (y, t)
    exact this ▸ eventually_map.2 (hr y)

/-- An isomorphism of manifolds gives one of their products with the line. -/
theorem isOrientedIsoAt_expLine {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Stratification fullSpace n X} {R' : Stratification fullSpace n Y} {f : X → Y} {x : X}
    (h : R.IsOrientedIsoAt R' f x) :
    (R.prodHalf.comap expLine (isOpenEmbedding_expLine _)).IsOrientedIsoAt
      (R'.prodHalf.comap expLine (isOpenEmbedding_expLine _)) (Prod.map f id) (x, 0) :=
  Stratification.IsOrientedIsoAt.of_comp_left
    (Stratification.isOrientedIsoAt_comap R'.prodHalf expLine (isOpenEmbedding_expLine _) _)
    ((Stratification.isOrientedIsoAt_comap R.prodHalf expLine (isOpenEmbedding_expLine _)
      (x, 0)).comp
      (h.prodHalf _)) (.prodMap h.1.continuousAt continuousAt_id)

namespace IsCut

variable (h : IsCut W B U i j c)

include h

theorem label_apply_left (x : B.carrier) : W.label (i x) = B.label x := by
  by_cases hx : x ∈ B.strat.interior
  · exact h.label_left x hx
  · rcases B.boundary_eq.subset hx with ⟨y, -⟩ | ⟨z, rfl⟩
    · exact isEmptyElim y
    · have h₀ : c (z, 0) = i (outEnd B.toBord z) := by
        simpa [outEnd, halfLineZero] using (h.eq_left z).self_of_nhds le_rfl
      exact (congrArg W.label h₀).symm.trans
        ((h.label_seam z).trans (B.label_out (z, halfLineZero)).symm)

theorem label_apply_right (y : U.carrier) : W.label (j y) = U.label y := by
  by_cases hy : y ∈ U.strat.interior
  · exact h.label_right y hy
  · rcases U.boundary_eq.subset hy with ⟨z | z, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨δ, hδ, hi⟩ := h.exists_in
      exact (congrArg W.label (hi z halfLineZero hδ)).trans
        ((W.label_in _).trans (U.label_in (.inl z, halfLineZero)).symm)
    · exact (congrArg W.label ((h.eq_right z).self_of_nhds le_rfl)).symm.trans
        ((h.label_seam z).trans (U.label_in (.inr z, halfLineZero)).symm)
    · obtain ⟨δ, hδ, ho⟩ := h.exists_out
      exact (congrArg W.label (ho (z, halfLineZero) hδ)).trans
        ((W.label_out _).trans (U.label_out (z, halfLineZero)).symm)

/-- **A bordism with a part cut off** is the composite of this part, next to the cylinder of the
incoming end, and the rest. -/
theorem equiv : Equiv ((((cylinder M).sum B).mapIn _ (LabelledClosed.isIso_sumEmpty M).symm).comp U)
    W := by
  refine equiv_equivalence.trans ?_ (cylinder_comp W)
  let C := cylinder M
  let W₁ := (C.sum B).mapIn _ (LabelledClosed.isIso_sumEmpty M).symm
  have i₁ := GluedSpace.inl_injective (isClosedEmbedding_outEnd C.toBord).injective
    (isClosedEmbedding_inEnd W.toBord).injective
  have i₂ := GluedSpace.inr_injective (isClosedEmbedding_outEnd C.toBord).injective
    (isClosedEmbedding_inEnd W.toBord).injective
  have hi₁₂ {p : C.carrier} {x : W.carrier} : GluedSpace.inl (outEnd C.toBord) (inEnd W.toBord) p =
      GluedSpace.inr _ _ x ↔ ∃ y, p = outEnd C.toBord y ∧ x = inEnd W.toBord y :=
    GluedSpace.inl_eq_inr_iff (isClosedEmbedding_outEnd C.toBord).injective
      (isClosedEmbedding_inEnd W.toBord).injective
  have hin (y : M.carrier) : j (inEnd U.toBord (.inl y)) = inEnd W.toBord y := by
    obtain ⟨δ, hδ, h⟩ := h.exists_in
    exact h y halfLineZero hδ
  have hne (y : M.carrier) (x : B.carrier) : i x ≠ inEnd W.toBord y := fun hx => by
    obtain ⟨z, -, hz⟩ := (h.eq_iff x _).1 (hx.trans (hin y).symm)
    exact Sum.inl_ne_inr ((isClosedEmbedding_inEnd U.toBord).injective hz)
  let j₁ : W₁.carrier → (C.comp W).carrier :=
    Sum.elim (GluedSpace.inl _ _) (GluedSpace.inr _ _ ∘ i)
  let j₂ : U.carrier → (C.comp W).carrier := GluedSpace.inr _ _ ∘ j
  let c' (q : (M.sum S).carrier × ℝ) : (C.comp W).carrier :=
    Sum.elim (fun y => seam C.toBord W.toBord (y, q.2))
      (fun z => GluedSpace.inr _ _ (c (z, q.2))) q.1
  have hc₁ : Continuous j₁ :=
    GluedSpace.continuous_inl.sumElim (GluedSpace.continuous_inr.comp h.continuous_left)
  have hj₁ : Function.Injective j₁ := i₁.sumElim (i₂.comp h.injective_left) fun p x hp => by
    obtain ⟨y, -, hy⟩ := hi₁₂.1 hp
    exact hne y x hy
  have hcov (x : (C.comp W).carrier) : x ∈ range j₁ ∨ x ∈ range j₂ := by
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact .inl ⟨.inl p, rfl⟩
    · rcases h.cover p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [.inl ⟨.inr x, rfl⟩, .inr ⟨x, rfl⟩]
  have hseam (x : W₁.carrier) (y : U.carrier) :
      j₁ x = j₂ y ↔ ∃ z, x = outEnd W₁.toBord z ∧ y = inEnd U.toBord z := by
    constructor
    · intro hxy
      rcases x with p | x
      · obtain ⟨z, rfl, hz⟩ := hi₁₂.1 hxy
        exact ⟨.inl z, rfl, h.injective_right (hz.trans (hin z).symm)⟩
      · obtain ⟨z, rfl, rfl⟩ := (h.eq_iff x y).1 (i₂ hxy)
        exact ⟨.inr z, rfl, rfl⟩
    · rintro ⟨y | z, rfl, rfl⟩
      · exact hi₁₂.2 ⟨y, rfl, hin y⟩
      · exact congrArg (GluedSpace.inr _ _) ((h.eq_iff _ _).2 ⟨z, rfl, rfl⟩)
  have hr₀ {x : W.carrier} (hx : ∀ y, x ≠ inEnd W.toBord y) :
      W.strat.IsIsoAt (C.comp W).strat (GluedSpace.inr _ _) x :=
    (isOrientedIsoAt_inr C.toBord W.toBord x fun ⟨y, hy⟩ => hx y hy.symm).2
  have h₁ (x) (hx : x ∉ range (outEnd W₁.toBord)) : W₁.strat.IsIsoAt (C.comp W).strat j₁ x := by
    rcases x with p | x
    · exact ((Stratification.isOrientedIsoAt_inl p).of_comp_right (g := j₁)
        (isOrientedIsoAt_inl C.toBord W.toBord p fun ⟨y, hy⟩ => hx ⟨.inl y, congrArg _ hy⟩)).2
    · have hB : x ∈ B.strat.interior := by_contra fun hB => by
        rcases B.boundary_eq.subset hB with ⟨y, -⟩ | ⟨z, hz⟩
        exacts [isEmptyElim y, hx ⟨.inr z, congrArg Sum.inr hz⟩]
      have hr := Stratification.isOrientedIsoAt_inr (S := C.strat) (S' := B.strat) x
      exact hr.2.of_comp_right (g := j₁) hr.map_nhds (.comp (f := i) (g := GluedSpace.inr _ _)
        h.continuous_left.continuousAt (h.isIsoAt_left x hB) (hr₀ fun y => hne y x))
  have h₂ (x) (hx : x ∈ U.strat.interior) : U.strat.IsIsoAt (C.comp W).strat j₂ x :=
    .comp h.continuous_right.continuousAt (h.isIsoAt_right x hx) (hr₀ fun y hy =>
      U.boundary_eq.ge (Or.inl ⟨.inl y, h.injective_right ((hin y).trans hy.symm)⟩) hx)
  have h₀ (y) : ((M.sum S).strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).IsIsoAt
      (C.comp W).strat c' (y, 0) := by
    rcases y with y | z
    · have hg := isOrientedIsoAt_expLine
        (Stratification.isOrientedIsoAt_inl (S := M.strat) (S' := S.strat) y)
      exact hg.2.of_comp_right hg.map_nhds
        (Gluing.isOrientedIsoAt_incl C.toBord W.toBord 1 (y, 0)).2
    · have hg := isOrientedIsoAt_expLine
        (Stratification.isOrientedIsoAt_inr (S := M.strat) (S' := S.strat) z)
      refine hg.2.of_comp_right hg.map_nhds (.comp (f := c) (g := GluedSpace.inr _ _)
        (h.isOrientedIsoAt z).1.continuousAt (h.isOrientedIsoAt z).2 (hr₀ fun y hy => ?_))
      exact hne y _ (((h.eq_left z).self_of_nhds le_rfl).symm.trans hy)
  have hcn (y) : ∀ᶠ q in 𝓝 (y, (0 : ℝ)), ∀ h : q.2 ≤ 0,
      c' q = j₁ (W₁.outCollar.toFun (q.1, ⟨-q.2, mem_Ici.2 (neg_nonneg.2 h)⟩)) := by
    refine eventually_sum_prod y (fun y => ?_) fun z => ?_
    · exact .of_forall fun q hq => seam_of_nonpos C.toBord W.toBord hq
    · exact (h.eq_left z).mono fun q hq hq' => congrArg (GluedSpace.inr _ _) (hq hq')
  have hcp (y) : ∀ᶠ q in 𝓝 (y, (0 : ℝ)), ∀ h : 0 ≤ q.2,
      c' q = j₂ (U.inCollar.toFun (q.1, ⟨q.2, mem_Ici.2 h⟩)) := by
    refine eventually_sum_prod y (fun y => ?_) fun z => ?_
    · obtain ⟨δ, hδ, hi⟩ := h.exists_in
      filter_upwards
        [(continuous_snd (X := M.carrier)).continuousAt.eventually_lt_const hδ] with q hq
        hq'
      exact (seam_of_nonneg C.toBord W.toBord hq').trans
        (congrArg (GluedSpace.inr _ _) (hi q.1 ⟨q.2, hq'⟩ hq).symm)
    · exact (h.eq_right z).mono fun q hq hq' => congrArg (GluedSpace.inr _ _) (hq hq')
  obtain ⟨H, hH, hl, hr⟩ := Bord.exists_isEquiv_comp (W₁ := W₁.toBord) (W₂ := U.toBord)
    (V := (C.comp W).toBord) hc₁ (GluedSpace.continuous_inr.comp h.continuous_right) hj₁
    (i₂.comp h.injective_right) hcov hseam (fun x hx => h₁ x fun hx' =>
      W₁.boundary_eq.ge (Or.inr hx') hx) h₂ h₀ hcn hcp ⟨1, one_pos, fun p _ => rfl⟩
    (h.exists_out.imp fun δ hδ => ⟨hδ.1, fun p hp => congrArg _ (hδ.2 p hp)⟩)
  refine ⟨H, hH, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p | p, rfl⟩ | ⟨p, rfl⟩
  · exact congrArg (C.comp W).label (hl (.inl p))
  · exact (congrArg (C.comp W).label (hl (.inr p))).trans (h.label_apply_left p)
  · exact (congrArg (C.comp W).label (hr p)).trans (h.label_apply_right p)

end IsCut

end OrientedStratified.LabelledBord

end
