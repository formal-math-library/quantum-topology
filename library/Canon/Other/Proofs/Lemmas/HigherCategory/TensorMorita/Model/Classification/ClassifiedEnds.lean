import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomSecond
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PairFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.RelativeVertices

/-!
# Sources and targets of classifications

A classification in the first direction has Kan fibrations as sources and targets. One in the
second direction has them when, over the first direction only, invertible edges between pairs of
vertices lift to edges of the first direction with given start.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {V W V₁ W₁ V₂ W₂ : SSet.{u}}

/-- An isomorphism respecting subcomplexes in both directions restricts to one. -/
theorem isIso_restrictMap_of_isIso (G : V ⟶ W) [IsIso G] {T : V.Subcomplex} {T' : W.Subcomplex}
    (h : T ≤ T'.preimage G) (h' : T' ≤ T.preimage (inv G)) : IsIso (SSet.restrictMap G h) := by
  refine ⟨SSet.restrictMap (inv G) h', (cancel_mono T.ι).1 ?_, (cancel_mono T'.ι).1 ?_⟩
  · show (T.ι ≫ G) ≫ inv G = 𝟙 _ ≫ T.ι
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · show (T'.ι ≫ inv G) ≫ G = 𝟙 _ ≫ T'.ι
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- A pair of restrictions to images along monomorphisms is a Kan fibration when the pair of
restrictions to the sources of these is one. -/
theorem fibration_lift_restrictMap_image {d : V ⟶ W} {d₁ : V₁ ⟶ W₁} {d₂ : V₂ ⟶ W₂} [Mono d]
    [Mono d₁] [Mono d₂] {g₁ : V ⟶ V₁} {g₂ : V ⟶ V₂} {f₁ : W ⟶ W₁} {f₂ : W ⟶ W₂}
    (c₁ : d ≫ f₁ = g₁ ≫ d₁) (c₂ : d ≫ f₂ = g₂ ≫ d₂) {U : V.Subcomplex} {U₁ : V₁.Subcomplex}
    {U₂ : V₂.Subcomplex} (u₁ : U ≤ U₁.preimage g₁) (u₂ : U ≤ U₂.preimage g₂)
    (hf : Fibration (lift (SSet.restrictMap g₁ u₁) (SSet.restrictMap g₂ u₂))) {T : W.Subcomplex}
    {T₁ : W₁.Subcomplex} {T₂ : W₂.Subcomplex} (hT : T = U.image d) (hT₁ : T₁ = U₁.image d₁)
    (hT₂ : T₂ = U₂.image d₂) (h₁ : T ≤ T₁.preimage f₁) (h₂ : T ≤ T₂.preimage f₂) :
    Fibration (lift (SSet.restrictMap f₁ h₁) (SSet.restrictMap f₂ h₂)) := by
  subst hT hT₁ hT₂
  have := isIso_restrictMap_image d U fun _ x hx ↦ ⟨x, hx, rfl⟩
  have := isIso_restrictMap_image d₁ U₁ fun _ x hx ↦ ⟨x, hx, rfl⟩
  have := isIso_restrictMap_image d₂ U₂ fun _ x hx ↦ ⟨x, hx, rfl⟩
  have e : ∀ {V' W' : SSet.{u}} {d' : V' ⟶ W'} {g : V ⟶ V'} {f : W ⟶ W'} {U' : V'.Subcomplex}
      (_ : d ≫ f = g ≫ d') (u : U ≤ U'.preimage g) (h : U.image d ≤ (U'.image d').preimage f),
      SSet.restrictMap d (T := U) (T' := U.image d) (fun _ x hx ↦ ⟨x, hx, rfl⟩) ≫
          SSet.restrictMap f h =
        SSet.restrictMap g u ≫
          SSet.restrictMap d' (T := U') (T' := U'.image d') fun _ x hx ↦ ⟨x, hx, rfl⟩ :=
    fun {_ _ d' _ _ U'} c u h ↦ (cancel_mono (U'.image d').ι).1 (congrArg (U.ι ≫ ·) c)
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  refine (MorphismProperty.cancel_left_of_respectsIso _
    (SSet.restrictMap d (T := U) (T' := U.image d) fun _ x hx ↦ ⟨x, hx, rfl⟩) _).1 ?_
  rw [CartesianMonoidalCategory.comp_lift, e c₁ u₁ h₁, e c₂ u₂ h₂,
    ← CartesianMonoidalCategory.lift_map]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hf

namespace MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ}

/-- A classification in the first direction has Kan fibrations as sources and targets. -/
theorem hasFibrantEnds_classify {H : MultiSimplicialSpace.{u} (n + 1)} (hH : IsSegalAlong 0 H) :
    HasFibrantEnds (classify 0 H) := by
  intro k
  let p : SimplexCategory → (MultiSimplex (n + 1))ᵒᵖ := fun a ↦ op ((cons n).obj (a, k.unop))
  let u : ∀ (a b : SimplexCategory), (a ⟶ b) → (p b ⟶ p a) := fun a b θ ↦
    ((cons n).map (X := (a, k.unop)) (Y := (b, k.unop)) (Prod.mkHom θ (𝟙 k.unop))).op
  let E := directionVertices 0 H
  have := quasicategory_directionVertices hH (p ⦋1⦌)
  have := kanComplex_directionObjects hH (p ⦋1⦌)
  let T := directionObjects 0 H (p ⦋1⦌)
  let T' := directionObjects 0 H (p ⦋0⦌)
  have hiso : ∀ i : Fin 2,
      IsIso (SSet.restrictMap (E.map (u _ _ (SimplexCategory.δ i)))
        (directionObjects_le_preimage 0 H (u _ _ (SimplexCategory.δ i)))) := fun i ↦ by
    have hG : IsIso (E.map (u _ _ (SimplexCategory.δ i))) := by
      refine isIso_directionVertices_map 0 H _ fun j hj ↦ ?_
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j => exact inferInstanceAs (IsIso (𝟙 (k.unop j)))
    have hinv : inv (E.map (u _ _ (SimplexCategory.δ i))) =
        E.map (u _ _ (SimplexCategory.σ 0)) := by
      refine IsIso.inv_eq_of_inv_hom_id ?_
      rw [← E.map_comp, ← E.map_id]
      refine congrArg E.map (Quiver.Hom.unop_inj (((cons n).map_comp _ _).symm.trans
        ((congrArg (cons n).map ?_).trans ((cons n).map_id _))))
      exact Prod.ext (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)
        (Category.comp_id _)
    refine isIso_restrictMap_of_isIso _ _ ?_
    rw [hinv]
    exact directionObjects_le_preimage 0 H _
  have e : ∀ (i t : Fin 2), t = 1 - i →
      ((classify 0 H).slice.map (SimplexCategory.δ i).op).app k ≫
          evalPinned T' (SSet.stdSimplex.obj₀Equiv.symm 0) =
        evalPinned T (SSet.stdSimplex.obj₀Equiv.symm t) ≫
          SSet.restrictMap _ (directionObjects_le_preimage 0 H (u _ _ (SimplexCategory.δ i))) := by
    intro i t ht
    have hpt : (SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.stdSimplex.obj₀Equiv.symm t := by
      subst ht
      fin_cases i <;> decide
    refine (cancel_mono T'.ι).1 ?_
    rw [← hpt]
    show ((pinnedMaps T _).ι ≫ (ihom _).map (E.map (u _ _ (SimplexCategory.δ i))) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.map (SimplexCategory.δ i))).app _) ≫ evalVertex _ _ =
        ((pinnedMaps T _).ι ≫ evalVertex _ _) ≫ E.map (u _ _ (SimplexCategory.δ i))
    simp only [Category.assoc, pre_evalVertex, ihom_map_evalVertex]
  let φ : Fin 2 → ((T : SSet.{u}) ⟶ (pinnedMaps T' (Δ[0] : SSet.{u}) : SSet.{u})) := fun i ↦
    SSet.restrictMap _ (directionObjects_le_preimage 0 H (u _ _ (SimplexCategory.δ i))) ≫
      inv (evalPinned T' (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hφ : ∀ i, IsIso (φ i) := fun i ↦ inferInstanceAs (IsIso (_ ≫ _))
  have key : ∀ (i t : Fin 2), t = 1 - i →
      ((classify 0 H).slice.map (SimplexCategory.δ i).op).app k =
        evalPinned T (SSet.stdSimplex.obj₀Equiv.symm t) ≫ φ i := fun i t ht ↦ by
    exact ((@IsIso.eq_comp_inv _ _ _ _ _ _ (isIso_evalPinned_point _) _ _).2 (e i t ht)).trans
      (Category.assoc _ _ _)
  have hp := fibration_evalPinned_pair (T := T) (P := (Δ[1] : SSet.{u}))
    (hasEquivalenceHornFillers_directionVertices hH (p ⦋1⦌)) (directionObjects_le_core (p ⦋1⦌))
    (p := SSet.stdSimplex.obj₀Equiv.symm 0) (q := SSet.stdSimplex.obj₀Equiv.symm 1) (by decide)
  have el : lift ((classify 0 H).sourceMap.app k) ((classify 0 H).targetMap.app k) =
      lift (evalPinned T (SSet.stdSimplex.obj₀Equiv.symm 0))
        (evalPinned T (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (φ 1 ⊗ₘ φ 0) := by
    rw [CartesianMonoidalCategory.lift_map]
    exact congrArg₂ lift (key 1 0 (by decide)) (key 0 1 (by decide))
  rw [SSet.modelCategoryQuillen.fibration_iff] at hp ⊢
  rw [el]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hp

variable {X : MultiSimplicialSpace.{u} (n + 2)}

/-- The ends of a classification in the second direction are pairs of maps of classifications. -/
theorem classify_second_end_app (i : Fin 2) (k : (MultiSimplex (n + 1))ᵒᵖ) :
    ((classify 1 X).slice.map (SimplexCategory.δ i).op).app k =
      (pinnedDiagramMap (endVertices X i k)
        (directionObjects_le_preimage 1 X _)).app (op (k.unop 0)) := by
  refine Eq.trans ?_ (Category.comp_id _)
  exact congrArg (((classifyFamily 1 X).map _).app (op (k.unop 0)) ≫ ·)
    (((classifyFamily 1 X).obj _).map_id _)

/-- Along the second direction, over the first direction only, an index is that vanishing above
it. -/
theorem exists_isIso_directionVertices_cons (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    ∃ w : op ((cons (n + 1)).obj (a, MultiSimplex.zero (n + 1))) ⟶
        op (zeroAbove 1 ((cons (n + 1)).obj (a, k))),
      IsIso ((directionVertices 1 X).map w) ∧
        w ≫ (toZeroAbove 1 ((cons (n + 1)).obj (a, k))).op =
          (((Functor.curry.obj (cons (n + 1))).obj a).map (toZero k)).op := by
  let K := (Functor.curry.obj (cons (n + 1))).obj a
  refine ⟨(eqToHom (zeroAbove_cons a k) ≫ K.map (toZero (zeroAbove 0 k))).op, ?_, ?_⟩
  · rw [op_comp, Functor.map_comp]
    have : IsIso ((directionVertices 1 X).map (K.map (toZero (zeroAbove 0 k))).op) := by
      refine isIso_directionVertices_map 1 X _ fun j hj ↦ ?_
      cases j using Fin.cases with
      | zero => exact inferInstanceAs (IsIso (𝟙 a))
      | succ j => cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ l =>
          change IsIso (toZero (zeroAbove 0 k) l.succ)
          have h : zeroAbove 0 k l.succ = ⦋0⦌ := if_pos (Fin.succ_pos l)
          rw [show toZero (zeroAbove 0 k) l.succ = eqToHom h from
            Subsingleton.elim (α := zeroAbove 0 k l.succ ⟶ (⦋0⦌ : SimplexCategory)) _ _]
          infer_instance
    exact IsIso.comp_isIso' this inferInstance
  · rw [← op_comp, ← Category.assoc, toZeroAbove_cons a k, ← K.map_comp]
    exact congrArg (fun f ↦ (K.map f).op) (funext fun _ ↦ Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)

/-- The objects along the second direction are degeneracies of the equivalences over the first
direction only. -/
theorem directionObjects_cons (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    directionObjects 1 X (op ((cons (n + 1)).obj (a, k))) =
      (SSet.core _).image ((directionVertices 1 X).map
        (((Functor.curry.obj (cons (n + 1))).obj a).map (toZero k)).op) := by
  let E := directionVertices 1 X
  obtain ⟨w, hw, e⟩ := exists_isIso_directionVertices_cons (X := X) a k
  refine le_antisymm ?_ ?_ <;> rintro l _ ⟨x, hx, rfl⟩
  · refine ⟨(inv (E.map w)).app l x, SSet.core_le_preimage (inv (E.map w)) l hx, ?_⟩
    rw [← e, Functor.map_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id_assoc (E.map w) _) l) x
  · refine ⟨(E.map w).app l x, SSet.core_le_preimage (E.map w) l hx, ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp w _) l) x).symm.trans
      (congrArg (fun f ↦ (E.map f).app l x) e)

/-- The vertices over the first direction only are included by a monomorphism. -/
theorem mono_directionVertices_cons (a : SimplexCategory) (k : MultiSimplex (n + 1)) :
    Mono ((directionVertices 1 X).map
      (((Functor.curry.obj (cons (n + 1))).obj a).map (toZero k)).op) := by
  obtain ⟨w, hw, e⟩ := exists_isIso_directionVertices_cons (X := X) a k
  rw [← e, Functor.map_comp]
  exact @mono_comp _ _ _ _ _ _ inferInstance _ (mono_degeneracy _)

/-- A classification in the second direction has Kan fibrations as sources and targets if, over
the first direction only, invertible edges between pairs of vertices lift to edges of the first
direction with given start. -/
theorem hasFibrantEnds_classify_second (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong 1 X)
    (h₀ : HasLiftingProperty
      (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (SSet.invertibleArrowsOver
        (SimplicialSpace.levelVerticesMap (endsMap 0 (MultiSimplex.zero (n + 1)) X)))) :
    HasFibrantEnds (classify 1 X) := by
  intro k
  let E := directionVertices 1 X
  let ix : SimplexCategory → MultiSimplex (n + 1) → (MultiSimplex (n + 2))ᵒᵖ := fun a k' ↦
    op ((cons (n + 1)).obj (a, k'))
  let from₀ : ∀ k', SimplicialSpace.levelVertices (laterLine 0 k' X ⦋0⦌) ⟶ (Δ[0] : SSet.{u}) :=
    fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
  -- the pair of ends on vertices
  have sq : ∀ k', IsPullback
      (SimplicialSpace.levelVerticesMap (pullback.fst _ _ : endsBase 0 k' X ⟶ _))
      (SimplicialSpace.levelVerticesMap (pullback.snd _ _ : endsBase 0 k' X ⟶ _))
      (from₀ k') (from₀ k') := by
    intro k'
    have pb := (IsPullback.of_hasPullback
      (SimplicialSpace.isTerminalPoint.from (laterLine 0 k' X ⦋0⦌))
      (SimplicialSpace.isTerminalPoint.from (laterLine 0 k' X ⦋0⦌))).map
        ((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
          ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
    refine IsPullback.mk' (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun _ u u' e₁ e₂ ↦ pb.hom_ext e₁ e₂) fun C u v _ ↦ ?_
    have w : u ≫ SimplicialSpace.levelVerticesMap (SimplicialSpace.isTerminalPoint.from _) =
        v ≫ SimplicialSpace.levelVerticesMap (SimplicialSpace.isTerminalPoint.from _) :=
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    exact ⟨pb.lift u v w, pb.lift_fst _ _ w, pb.lift_snd _ _ w⟩
  have hd := fun (a : SimplexCategory) (k' : MultiSimplex (n + 1)) ↦
    isDiscretelyFibrant_direction hX 1 ((cons (n + 1)).obj (a, k'))
  have hb := fun k' : MultiSimplex (n + 1) ↦ isDiscretelyFibrant_endsBase (j := 0) (k := k') hX
  have hbS := fun k' : MultiSimplex (n + 1) ↦
    isSegalSpace_endsBase (j := 0) (k := k') hX (hS.isSegalSpace _)
  have hq := fun (a : SimplexCategory) (k' : MultiSimplex (n + 1)) ↦
    quasicategory_directionVertices hS (ix a k')
  have hqb : ∀ k', SSet.Quasicategory (SimplicialSpace.levelVertices (endsBase 0 k' X)) :=
    fun k' ↦ (hb k').quasicategory_levelVertices (hbS k')
  have hfib := fun k' ↦ SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_endsMap 0 k' hX)
  have hin : ∀ k', SSet.InnerFibration (SimplicialSpace.levelVerticesMap (endsMap 0 k' X)) :=
    fun k' ↦ (hfib k').innerFibration_levelVerticesMap (hd ⦋1⦌ k') (hb k') (hS.isSegalSpace _)
      (hbS k')
  have hho : ∀ k', SSet.HasEquivalenceHornLifts
      (SimplicialSpace.levelVerticesMap (endsMap 0 k' X)) :=
    fun k' ↦ (hfib k').hasEquivalenceHornLifts_levelVerticesMap (hd ⦋1⦌ k') (hb k')
      (hS.isSegalSpace _) (hbS k')
  have hfst : ∀ k', SimplicialSpace.levelVerticesMap (endsMap 0 k' X) ≫
      SimplicialSpace.levelVerticesMap (pullback.fst _ _) = endVertices X 1 (op k') := fun k' ↦
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_fst _ _ _))
  have hsnd : ∀ k', SimplicialSpace.levelVerticesMap (endsMap 0 k' X) ≫
      SimplicialSpace.levelVerticesMap (pullback.snd _ _) = endVertices X 0 (op k') := fun k' ↦
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_snd _ _ _))
  -- the equivalences over the first direction only
  let k₀ := MultiSimplex.zero (n + 1)
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine 0 k₀ X ⦋1⦌)) := hq ⦋1⦌ k₀
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine 0 k.unop X ⦋1⦌)) :=
    hq ⦋1⦌ k.unop
  have : SSet.Quasicategory (E.obj (ix ⦋0⦌ k₀)) := hq ⦋0⦌ k₀
  have hK := SSet.kanComplex_core (hasEquivalenceHornFillers_directionVertices hS (ix ⦋0⦌ k₀))
  have hcore := fibration_lift_coreMap (sq k₀) hK hK (hfst k₀) (hsnd k₀)
    (SSet.fibration_coreMap ((hb k₀).hasEquivalenceHornFillers_levelVertices (hbS k₀)) (hho k₀)
      h₀)
  have hmono := fun a ↦ mono_directionVertices_cons (X := X) a k.unop
  have hcomm : ∀ i : Fin 2,
      E.map (((Functor.curry.obj (cons (n + 1))).obj ⦋1⦌).map (toZero k.unop)).op ≫
          endVertices X i k =
        endVertices X i (op k₀) ≫
          E.map (((Functor.curry.obj (cons (n + 1))).obj ⦋0⦌).map (toZero k.unop)).op := by
    intro i
    refine (E.map_comp _ _).symm.trans ((congrArg E.map (Quiver.Hom.unop_inj ?_)).trans
      (E.map_comp _ _))
    refine ((cons (n + 1)).map_comp _ _).symm.trans (Eq.trans ?_ ((cons (n + 1)).map_comp _ _))
    exact congrArg (cons (n + 1)).map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hobj := fibration_lift_restrictMap_image (hcomm 1) (hcomm 0) (SSet.core_le_preimage _)
    (SSet.core_le_preimage _) hcore (directionObjects_cons ⦋1⦌ k.unop)
    (directionObjects_cons ⦋0⦌ k.unop) (directionObjects_cons ⦋0⦌ k.unop)
    (directionObjects_le_preimage 1 X _) (directionObjects_le_preimage 1 X _)
  have := fibration_lift_pinnedDiagramMap_app (sq k.unop)
    ((hb k.unop).hasEquivalenceHornFillers_levelVertices (hbS k.unop)) (hho k.unop) (hfst k.unop)
    (hsnd k.unop) (directionObjects_le_core (ix ⦋1⦌ k.unop)) _ _ hobj (op (k.unop 0))
  rw [show lift ((classify 1 X).sourceMap.app k) ((classify 1 X).targetMap.app k) = _ from
    congrArg₂ lift (classify_second_end_app 1 k) (classify_second_end_app 0 k)]
  exact this

end MultiSimplicialSpace

end Canon
