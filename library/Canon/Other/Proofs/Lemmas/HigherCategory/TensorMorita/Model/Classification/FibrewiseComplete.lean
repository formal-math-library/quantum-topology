import Canon.Other.Proofs.Lemmas.HigherCategory.ConstantSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSource
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison

/-!
# Completeness is fibrewise over complete bases

A discrete fibration onto a complete Segal space has complete source if and only if its fibres over
constant points meeting every component of the base are complete: restriction to the first vertex
of the walking chain, relative to the map, is pulled back to the constant points along a weak
equivalence, a Kan fibration with trivial fibres is trivial, and the property of the fibre being
trivial moves along edges.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A Kan fibration with trivial fibres over all vertices is a trivial fibration. -/
theorem rlp_of_rlp_fibres {E T : SSet.{u}} {q : E ⟶ T} [Fibration q]
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T,
      (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd q t)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_lift_of_fibre u v sq.w (h _)
  exact CommSq.HasLift.mk' ⟨l, h₁, h₂⟩

/-- Fibres over equal points are trivial together. -/
theorem rlp_fibre_congr {E T : SSet.{u}} {q : E ⟶ T} {t t' : (Δ[0] : SSet.{u}) ⟶ T} (e : t = t')
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd q t)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd q t') := by
  subst e
  exact h

/-- The fibre of a Kan fibration over the end of an edge is trivial if that over its start is. -/
theorem rlp_fibre_of_edge {E T : SSet.{u}} {q : E ⟶ T} [Fibration q] (e : (Δ[1] : SSet.{u}) ⟶ T)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd q (SSet.stdSimplex.δ (1 : Fin 2) ≫ e))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd q (SSet.stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  -- cone off the simplex over the edge
  let c : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ if i = 0 then 0 else 1, fun a b hab ↦ by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (hab.trans_eq hb) (Fin.zero_le _)) ha
      · exact le_rfl⟩
  have h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2))) ≫
      SSet.stdSimplex.map c = (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ _) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_)
    ext i
    fin_cases i
    rfl
  have h₁ : SSet.stdSimplex.δ (0 : Fin (m + 2)) ≫ SSet.stdSimplex.map c =
      v ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_)
    ext i
    change ((if (0 : Fin (m + 2)).succAbove i = 0 then 0 else 1 : Fin 2) : ℕ) = _
    rw [if_neg (Fin.succAbove_ne _ _)]
    obtain rfl := SSet.stdSimplex.isTerminalObj₀.hom_ext v (SSet.stdSimplex.isTerminalObj₀.from _)
    rfl
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_fibre (i := (∂Δ[m] : SSet.Subcomplex Δ[m]).ι ≫
      SSet.stdSimplex.δ (0 : Fin (m + 2))) (u ≫ pullback.fst _ _) (SSet.stdSimplex.map c ≫ e)
    (by rw [Category.assoc, pullback.condition, reassoc_of% sq.w, Category.assoc, ← Category.assoc
      (SSet.stdSimplex.δ _) (SSet.stdSimplex.map c), h₁, Category.assoc])
    (rlp_fibre_congr (by rw [← Category.assoc, h₀]) h)
  refine CommSq.HasLift.mk' ⟨pullback.lift (SSet.stdSimplex.δ (0 : Fin (m + 2)) ≫ l) v ?_,
    pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, hl', ← Category.assoc, h₁, Category.assoc]
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hl]
  · rw [Category.assoc, pullback.lift_snd, sq.w]

/-- Maps of diagrams into a terminal one form a terminal simplicial set. -/
def isTerminalMapSpace {J : Type} [SmallCategory J] (X : J ⥤ SSet.{u}) {Y : J ⥤ SSet.{u}}
    (h : IsTerminal Y) : IsTerminal (mapSpace X Y) :=
  IsTerminal.ofUniqueHom (fun _ ↦
    { app := fun _ ↦ ↾fun _ ↦ h.from _
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ h.hom_ext _ _ })
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ h.hom_ext _ _

namespace SimplicialSpace

/-- The constant simplicial space on a point is terminal. -/
def isTerminalPoint : IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
                                naturality := fun _ _ _ ↦ rfl }
               naturality := fun _ _ _ ↦ rfl })
    fun _ _ ↦ NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- A point is discretely fibrant. -/
theorem isDiscretelyFibrant_point : IsDiscretelyFibrant point := fun K L c _ ↦ by
  have := isIso_of_isTerminal (isTerminalMapSpace (discreteSpace L) isTerminalPoint)
    (isTerminalMapSpace (discreteSpace K) isTerminalPoint)
    (mapSpace.precomp (discreteSpaceMap c) point)
  infer_instance

variable {X B P : SimplicialSpace.{u}} {p : X ⟶ B} {K L : SSet.{u}}

/-- Over a base which restricts by a trivial fibration, the total space does so exactly when the
relative restriction is a trivial fibration. -/
theorem restrictionEquivalences_iff_rlp_relativeRestriction (hp : IsDiscreteFibration p)
    (hB : B.IsDiscretelyFibrant) (c : K ⟶ L) [Mono c] (h : B.restrictionEquivalences c) :
    X.restrictionEquivalences c ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction p c) := by
  refine ⟨fun h' ↦ rlp_relativeRestriction hp (hp.isDiscretelyFibrant hB) hB c h' h, fun h' ↦ ?_⟩
  rw [restrictionEquivalences, show mapSpace.precomp (discreteSpaceMap c) X =
    relativeRestriction p c ≫ pullback.snd _ _ from (pullback.lift_snd _ _ _).symm]
  exact MorphismProperty.comp_mem _ _ _ h'
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h)

/-- Restriction in the fibre over a point is a base change of the relative restriction. -/
theorem exists_isPullback_fibreRestriction {q : P ⟶ X} {r : P ⟶ point} {b : point ⟶ B}
    (sq : IsPullback q r p b) (c : K ⟶ L) :
    ∃ g, IsPullback (discretePostcomp q L) (mapSpace.precomp (discreteSpaceMap c) P)
        (relativeRestriction p c) g ∧
      g ≫ pullback.fst _ _ = (isTerminalMapSpace (discreteSpace L) isTerminalPoint).from _ ≫
        discretePostcomp b L ∧
      g ≫ pullback.snd _ _ = discretePostcomp q K := by
  let hT := fun M : SSet.{u} ↦ isTerminalMapSpace (discreteSpace M) isTerminalPoint
  have sK := isPullback_discretePostcomp sq K
  have sL := isPullback_discretePostcomp sq L
  refine ⟨pullback.lift ((hT L).from _ ≫ discretePostcomp b L) (discretePostcomp q K) ?_,
    IsPullback.mk' ?_ ?_ ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, discretePostcomp_precomp, ← Category.assoc, sK.w]
    exact congrArg (· ≫ _) ((hT K).hom_ext _ _)
  · refine pullback.hom_ext ?_ ?_
    · simp only [relativeRestriction, Category.assoc, pullback.lift_fst]
      rw [sL.w, ← Category.assoc]
      exact congrArg (· ≫ _) ((hT L).hom_ext _ _)
    · simp only [relativeRestriction, Category.assoc, pullback.lift_snd]
      exact discretePostcomp_precomp q c
  · intro W u u' h₁ _
    exact sL.hom_ext h₁ ((hT L).hom_ext _ _)
  · intro W u w h
    have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    refine ⟨sL.lift u ((hT L).from W) ?_, IsPullback.lift_fst _ _ _ _,
        sK.hom_ext ?_ ((hT K).hom_ext _ _)⟩
    · rw [h₁, ← Category.assoc]
      exact congrArg (· ≫ _) ((hT L).hom_ext _ _)
    · rw [Category.assoc, ← discretePostcomp_precomp, IsPullback.lift_fst_assoc]
      exact h₂

/-- The discrete simplicial space of a point, times a point, is terminal. -/
def isTerminalDiscretePoint : IsTerminal
    (discreteSpace (SSet.stdSimplex.{u}.obj ⦋0⦌) ⋙ tensorRight (SSet.stdSimplex.{u}.obj ⦋0⦌)) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ { app := fun _ ↦ ↾fun _ ↦
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
                         naturality := fun _ _ _ ↦ rfl }
        naturality := fun _ _ _ ↦ rfl })
    fun _ _ ↦ NatTrans.ext (funext fun j ↦ by
      have (l : SimplexCategoryᵒᵖ) : Subsingleton ((SSet.stdSimplex.{u}.obj ⦋0⦌).obj l) :=
        SSet.stdSimplex.objEquiv.subsingleton
      refine SSet.hom_ext fun l ↦ ?_
      ext x
      exact Prod.ext ((this j).elim _ _) ((this l).elim _ _))

/-- The fibre over a point of a discrete fibration with complete source and base is complete. -/
theorem IsDiscreteFibration.isCompleteSegalSpace_fibre (hp : IsDiscreteFibration p)
    (hB : B.IsDiscretelyFibrant) (cX : X.IsCompleteSegalSpace) (cB : B.IsCompleteSegalSpace)
    {q : P ⟶ X} {r : P ⟶ point} {b : point ⟶ B} (sq : IsPullback q r p b) :
    P.IsCompleteSegalSpace := by
  have hX := hp.isDiscretelyFibrant hB
  have hBv := (hB.isCompleteSegalSpace_iff cB.toIsSegalSpace).1 cB
  have hPt := isCompleteSegalSpace_const (discreteSSet PUnit.{u + 1}) inferInstance
  obtain ⟨g, hg, -⟩ := exists_isPullback_fibreRestriction sq invertibleChainVertex
  refine (((hp.of_isPullback sq).isDiscretelyFibrant
    isDiscretelyFibrant_point).isCompleteSegalSpace_iff (IsSegalSpace.of_isPullback sq hp hX
      isDiscretelyFibrant_point hB cX.toIsSegalSpace hPt.toIsSegalSpace cB.toIsSegalSpace)).2 ?_
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) hg
    ((restrictionEquivalences_iff_rlp_relativeRestriction hp hB _ hBv).1
      ((hX.isCompleteSegalSpace_iff cX.toIsSegalSpace).1 cX))

/-- The vertex of the objects picked by a point. -/
abbrev pointVertex (b : point ⟶ B) : (B _⦋0⦌) _⦋0⦌ :=
  (b.app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit

/-- A discrete fibration onto a complete discretely fibrant Segal space has complete source, if
Segal, when the fibres over points meeting all components of the objects are complete. -/
theorem IsDiscreteFibration.isCompleteSegalSpace_of_fibres (hp : IsDiscreteFibration p)
    (hB : B.IsDiscretelyFibrant) (sX : X.IsSegalSpace) (cB : B.IsCompleteSegalSpace)
    (h : ∀ w : (B _⦋0⦌) _⦋0⦌, ∃ (P : SimplicialSpace.{u}) (q : P ⟶ X) (r : P ⟶ point)
      (b : point ⟶ B), IsPullback q r p b ∧ SSet.π₀.mk (pointVertex b) = SSet.π₀.mk w ∧
        P.IsCompleteSegalSpace) :
    X.IsCompleteSegalSpace := by
  let v := invertibleChainVertex
  have hX := hp.isDiscretelyFibrant hB
  have hBv := (hB.isCompleteSegalSpace_iff cB.toIsSegalSpace).1 cB
  rw [hX.isCompleteSegalSpace_iff sX,
    restrictionEquivalences_iff_rlp_relativeRestriction hp hB v hBv]
  -- pull back along the constant chains, a weak equivalence
  let σ := SSet.stdSimplex.isTerminalObj₀.from invertibleChainShape
  let s : mapSpace (discreteSpace (SSet.stdSimplex.{u}.obj ⦋0⦌)) X ⟶
      pullback (mapSpace.precomp (discreteSpaceMap v) B)
        (discretePostcomp p (SSet.stdSimplex.{u}.obj ⦋0⦌)) :=
    pullback.lift (discretePostcomp p _ ≫ mapSpace.precomp (discreteSpaceMap σ) B) (𝟙 _) (by
      rw [Category.assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (v ≫ σ) (𝟙 _)]
      simp)
  have := hp v inferInstance
  have := kanComplex_relativeTarget (F := p) hX hB v
  have := hX.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj ⦋0⦌)
  have := hB.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj ⦋0⦌)
  have := hp.fibration_discretePostcomp (SSet.stdSimplex.{u}.obj ⦋0⦌)
  have hs : IsWeakEquivalence s := by
    refine (IsWeakEquivalence.comp_iff_left
      (.of_rlp (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hBv))).1 ?_
    rw [pullback.lift_snd]
    exact .id _
  have := fibration_pullback_snd (relativeRestriction p v) s
  refine IsWeakEquivalence.rlp_of_fibration ((IsWeakEquivalence.comp_iff_right
    (IsWeakEquivalence.of_isPullback hs
      (IsPullback.of_hasPullback (relativeRestriction p v) s))).1 ?_)
  rw [pullback.condition]
  refine IsWeakEquivalence.comp (.of_rlp (rlp_of_rlp_fibres fun x ↦ ?_)) hs
  -- move the object over a chosen point of the base
  obtain ⟨P, q, r, b, sq, hb, cP⟩ :=
    h ((evalStd ⦋0⦌ B).hom.app _ (SSet.yonedaEquiv (x ≫ discretePostcomp p _)))
  let hT := fun M : SSet.{u} ↦ isTerminalMapSpace (discreteSpace M) isTerminalPoint
  let z : (Δ[0] : SSet.{u}) ⟶ mapSpace (discreteSpace (SSet.stdSimplex.{u}.obj ⦋0⦌)) B :=
    (hT _).from _ ≫ discretePostcomp b _
  obtain ⟨e⟩ : Nonempty (SSet.Edge (SSet.yonedaEquiv z)
      (SSet.yonedaEquiv (x ≫ discretePostcomp p _))) := by
    refine nonempty_edge_of_π₀_mk_eq ((mapπ₀_bijective_of_rlp (evalStd ⦋0⦌ B).hom
      (MorphismProperty.of_isIso _ _)).1 ?_)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hb
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom (discretePostcomp p _) x 0
    (SSet.yonedaEquiv.symm e.edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg SSet.yonedaEquiv.symm e.tgt_eq).trans (Equiv.symm_apply_apply _ _))
  let x₀ := SSet.stdSimplex.δ (1 : Fin 2) ≫ y
  have hx : x₀ ≫ discretePostcomp p _ = (hT _).from _ ≫ discretePostcomp b _ := by
    rw [Category.assoc, hy', SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg SSet.yonedaEquiv.symm e.src_eq).trans (Equiv.symm_apply_apply _ z)
  -- the fibre there is restriction in the fibre over the point
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_isPullback_fibreRestriction sq v
  let l := (isPullback_discretePostcomp sq _).lift x₀ ((hT _).from _) hx
  have hl : l ≫ g = x₀ ≫ s := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hg₁, Category.assoc, pullback.lift_fst, ← Category.assoc x₀, hx,
        Category.assoc, discretePostcomp_precomp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) ((hT _).hom_ext _ _)
    · rw [Category.assoc, hg₂, IsPullback.lift_fst, Category.assoc, pullback.lift_snd,
        Category.comp_id]
  have hP := (hp.of_isPullback sq).isDiscretelyFibrant isDiscretelyFibrant_point
  have h₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (relativeRestriction p v) (l ≫ g)) :=
    MorphismProperty.of_isPullback (IsPullback.of_right
      (h₁₁ := hg.lift (pullback.fst (relativeRestriction p v) (l ≫ g))
        (pullback.snd _ _ ≫ l) (pullback.condition.trans (Category.assoc _ _ _).symm))
      (by rw [IsPullback.lift_fst]; exact IsPullback.of_hasPullback _ _)
      (IsPullback.lift_snd _ _ _ _) hg)
      ((hP.isCompleteSegalSpace_iff cP.toIsSegalSpace).1 cP)
  have h₁ := rlp_fibre_congr ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) hy))
    (rlp_fibre_of_edge (y ≫ s) (rlp_fibre_congr (hl.trans (Category.assoc _ _ _)) h₀))
  exact MorphismProperty.of_isPullback (IsPullback.of_right (h₂₁ := 𝟙 _)
    (h₁₁ := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition, pullback.condition_assoc]))
    (by rw [pullback.lift_fst, Category.id_comp]
        exact (IsPullback.of_hasPullback (pullback.snd (relativeRestriction p v) s) x).paste_horiz
          (IsPullback.of_hasPullback (relativeRestriction p v) s))
    (by rw [pullback.lift_snd, Category.comp_id])
    (IsPullback.of_hasPullback (relativeRestriction p v) (x ≫ s))) h₁

/-- The fibre product of complete discretely fibrant Segal spaces along a discrete fibration is
complete. -/
theorem IsCompleteSegalSpace.of_isPullback {X₁ X₂ X₀ : SimplicialSpace.{u}} {p₁ : P ⟶ X₁}
    {p₂ : P ⟶ X₂} {q₁ : X₁ ⟶ X₀} {q₂ : X₂ ⟶ X₀} (sq : IsPullback p₁ p₂ q₁ q₂)
    (hq : IsDiscreteFibration q₁) (h₂ : X₂.IsDiscretelyFibrant) (h₀ : X₀.IsDiscretelyFibrant)
    (c₁ : X₁.IsCompleteSegalSpace) (c₂ : X₂.IsCompleteSegalSpace)
    (c₀ : X₀.IsCompleteSegalSpace) : P.IsCompleteSegalSpace := by
  have h₁ := hq.isDiscretelyFibrant h₀
  have hp := hq.of_isPullback sq
  obtain ⟨t, ht⟩ := exists_isPullback_relativeRestriction sq invertibleChainVertex
  refine ((hp.isDiscretelyFibrant h₂).isCompleteSegalSpace_iff (IsSegalSpace.of_isPullback sq hq
    h₁ h₂ h₀ c₁.toIsSegalSpace c₂.toIsSegalSpace c₀.toIsSegalSpace)).2 ?_
  have h₂' := (h₂.isCompleteSegalSpace_iff c₂.toIsSegalSpace).1 c₂
  refine (restrictionEquivalences_iff_rlp_relativeRestriction hp h₂ _ h₂').2 ?_
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) ht
    ((restrictionEquivalences_iff_rlp_relativeRestriction hq h₀ _
      ((h₀.isCompleteSegalSpace_iff c₀.toIsSegalSpace).1 c₀)).1
      ((h₁.isCompleteSegalSpace_iff c₁.toIsSegalSpace).1 c₁))

/-- A discretely fibrant simplicial space maps to the point by a discrete fibration. -/
theorem IsDiscretelyFibrant.isDiscreteFibration_toPoint (hX : X.IsDiscretelyFibrant) :
    IsDiscreteFibration (isTerminalPoint.from X) := fun K L c _ ↦ by
  have := isIso_of_isTerminal (isTerminalMapSpace (discreteSpace L) isTerminalPoint)
    (isTerminalMapSpace (discreteSpace K) isTerminalPoint)
    (mapSpace.precomp (discreteSpaceMap c) point)
  have := hX c inferInstance
  rw [show relativeRestriction (isTerminalPoint.from X) c =
    mapSpace.precomp (discreteSpaceMap c) X ≫ inv (pullback.snd _ _) from
      (IsIso.eq_comp_inv _).2 (pullback.lift_snd _ _ _)]
  infer_instance

end SimplicialSpace

end Canon
