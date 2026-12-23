import Canon.Lemmas.StandardForms.AnySize.CutPaths

/-!
# Paths between the values of pairs given by natural transformations, in any universe

When the theory and the family of a pair are natural transformations, all the paths between their
values are constant.

## Main results

* `StandardForms.AnySize.pathMap_evalEdge_ofNatTrans`
* `StandardForms.AnySize.exists_isComposite_ofNatTrans`: the value on a disc, read as a 2-morphism
  from the composite of a composable pair, is the image of the disc.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- The path of a natural transformation on an arrow is constant. -/
theorem pathMap_evalEdge_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{w}}
    (η : F ⟶ G) {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    pathMap ((evalEdge α x).app _ (coherentNat.ofNatTrans η)) =
      SSet.const ((η.app d').app _ ((F.map α).app _ x)) := by
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun t => ?_)
  show (η.app d').app q ((F.map (ComposableArrows.mk₁ α).hom).app q (F.obj d |>.map _ x)) =
    (G.obj d').map _ ((η.app d').app _ ((F.map α).app _ x))
  refine Eq.trans ?_ (NatTrans.naturality_apply (η.app d') _ _)
  refine congrArg ((η.app d').app q) ?_
  exact NatTrans.naturality_apply (F.map α) _ x

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}

/-- For a pair of natural transformations the identification that precedes the value on a disc is an
identity. -/
theorem exists_isComposite_ofNatTrans (hC : IsSymmetricMonoidalComplete C)
    (x : (fillingPairs E C) _⦋0⦌)
    {θ : objectsDiagram (liftGamma.{w} (oneDimensional E)) ⟶
      Functor.uncurry.obj (C ⋙ truncation 1 1)}
    {ψ : (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj C}
    (hθ : x.1.1 = coherentNat.ofNatTrans θ) (hψ : x.1.2 = coherentNat.ofNatTrans ψ)
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    (hT : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    ∃ u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
      HoArrow.IsComposite u (sourceArrow E C k x.1.2) (cutArrow E C T x.1.1) ∧
      HoArrow.IsComposite u (discCell E C k x.1.2)
        (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
          ((ψ.app discTop).app _ (ULift.up k)))) := by
  let Y := C.obj (1 : ℕ)
  let S := pairLevels Y _⦋1⦌
  let R : Y.obj (op ((appendZeroFunctor 1 1).obj fun _ => ⦋1⦌)) ⟶ S _⦋0⦌ :=
    Y.map (relabelLow ⦋1⦌).op
  have hc : ∀ {Z : SSet.{w}} (P : (pathSpace Z) _⦋0⦌) {z : Z _⦋0⦌}, pathMap P = SSet.const z →
      ∀ i, (pathSpace.ev Z i).app _ P = z := fun P z e i => by
    rw [← intervalVertex_pathMap, e, SSet.comp_const, SSet.yonedaEquiv_const]
  have h₁ := (congrArg (fun t => pathMap ((cutPath E C T).app (op ⦋0⦌) t)) hθ).trans
    (pathMap_evalEdge_ofNatTrans θ _ _)
  have h₂ := (congrArg (fun t => pathMap ((discPath E C k).app (op ⦋0⦌) t)) hψ).trans
    (pathMap_evalEdge_ofNatTrans ψ _ _)
  have he : (discValue E C k discTop).app _ x.1.2 = (ψ.app discTop).app _ (ULift.up k) := by
    rw [hψ]
    exact coherentNat.evalAt_ofNatTrans _ _ _
  have hs := (discEdge_source E C k x.1.2).trans ((yonedaEquiv_pathMap_comp _ _ _).trans
    (congrArg (R.app (op ⦋0⦌)) (hc _ h₂ 0)))
  have p₁ := (congrArg (fun t => pathHoArrow S (t ≫ R)) h₁).trans (pathHoArrow_const_comp S _ R)
  have p₂ := (congrArg (fun t => pathHoArrow S (t ≫ R)) h₂).trans (pathHoArrow_const_comp S _ R)
  have hend := (congrArg HoArrow.tgt p₂).symm.trans
    (((tgt_sourceArrow_eq_iff hT).2 (discValue_end (k := k) 0 x)).trans (congrArg HoArrow.tgt p₁))
  rw [HoArrow.tgt_id, HoArrow.tgt_id] at hend
  rw [← he]
  refine ⟨_, (congrArg₂ (HoArrow.IsComposite _) p₂ p₁).mpr ?_, isComposite_id_left_of_segal
    (isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)) (HoArrow.ofEdge _)⟩
  rw [← hend, ← hs]
  exact HoArrow.isComposite_id _

end StandardForms.AnySize
