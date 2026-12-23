import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantMonoidal
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ChangedValues

/-!
# The values of tuples of sections over one space

Over operations on which a space `Z` moves constantly, a section over the parts of a chain of
pointed sets has one section over `Z` for every part (`constantValues`). The value of a part and the
edge of a map of parts are read there (`sectionsPullback_partValue`, `sectionsPullback_valueEdge`).
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {n m : ℕ}

section Points

variable (Z) (σ : ComposableArrows FinPtd.{w} n)

/-- The points of one space over the parts of a chain. -/
def constantParts :
    Z ⊗ nerve (SubOperation (𝟭 FinPtd.{w}) σ) ⟶ partPoints (constantOperations Z) σ :=
  pullback.lift (snd _ _) (lift (snd _ _ ≫ nerveMap (SubOperation.toOperation σ)) (fst _ _))
    (lift_fst _ _).symm

variable {σ}

/-- The points of one space over one part. -/
def constantPartPoint (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    Z ⟶ partSpace (constantOperations Z) x :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (lift (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x))) (𝟙 Z))
    ((SSet.comp_const _ _).trans (lift_fst _ _).symm)

variable (x : SubOperation (𝟭 FinPtd.{w}) σ)

theorem constantPartPoint_snd : constantPartPoint Z x ≫ pullback.snd _ _ ≫ snd _ _ = 𝟙 Z :=
  (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- They are points over all parts. -/
theorem constantPartPoint_toPoints : constantPartPoint Z x ≫ toPoints (constantOperations Z) σ x =
    lift (𝟙 Z) (SSet.const (nerveEquiv.symm x)) ≫ constantParts Z σ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toPoints, pullback.lift_fst, Category.assoc, constantParts,
      pullback.lift_fst, lift_snd]
    exact SSet.comp_const _ _
  · rw [Category.assoc, toPoints_snd, constantPartPoint, pullback.lift_snd, Category.assoc,
      constantParts, pullback.lift_snd, comp_lift, lift_snd_assoc, lift_fst]
    exact congrArg (lift · _) (const_nerveMap_toOperation x).symm

end Points

variable {σ : ComposableArrows FinPtd.{w} n} {s : partPoints (constantOperations Z) σ ⟶ E}
  (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)

/-- **The values of a tuple of sections over one space** at the parts of its chain. -/
def constantValues : nerve (SubOperation (𝟭 FinPtd.{w}) σ) ⟶ sectionsOn p b :=
  partsValue (𝟙 _) (lift (snd _ _ ≫ nerveMap (SubOperation.toOperation σ)) (fst _ _))
    ((lift_fst _ _).trans (congrArg (snd _ _ ≫ ·) (Category.id_comp _).symm)) b
    (lift_snd_assoc _ _ _) hs

/-- They lie over the pointed sets of positions. -/
theorem constantValues_proj : constantValues hs ≫ coCartesianSectionsProj p (b ▷ NFin.{w}) =
    nerveMap (SubOperation.toFinPtd σ) :=
  (partsValue_proj _ _ _ _ _ hs).trans (Category.id_comp _)

/-- Their family is the section. -/
theorem whiskerLeft_constantValues :
    Z ◁ constantValues hs ≫ familiesMap p (b ▷ NFin.{w}) = constantParts Z σ ≫ s := by
  rw [← uncurry_eq_familiesMap, constantValues, uncurry_partsValue]
  refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans
      ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

theorem familyAt_constantValues (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    familyAt ((constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm x)) =
      constantPartPoint Z x ≫ toPoints _ σ x ≫ s := by
  have h := constantPartPoint_toPoints Z x =≫ s
  rw [Category.assoc, Category.assoc, ← whiskerLeft_constantValues hs, lift_whiskerLeft_assoc] at h
  exact (congrArg (lift _ · ≫ _) (SSet.const_comp _ _)).symm.trans h.symm

/-- The values of a face are those at its parts. -/
theorem constantValues_restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    constantValues (hs.restrict _ _ _ τ) =
      nerveMap (SubOperation.restrict σ τ) ≫ constantValues hs := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, whiskerLeft_constantValues,
      whiskerLeft_comp_assoc, whiskerLeft_constantValues, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, partPoints.restrict, pullback.lift_fst, constantParts,
        pullback.lift_fst_assoc, Category.assoc, constantParts, pullback.lift_fst, whiskerLeft_snd]
    · rw [Category.assoc, partPoints.restrict, pullback.lift_snd, constantParts, pullback.lift_snd,
        Category.assoc, constantParts, pullback.lift_snd, comp_lift, whiskerLeft_fst,
        whiskerLeft_snd_assoc]
      rfl
  · have h₁ := constantValues_proj (hs.restrict _ _ _ τ)
    have h₂ := congrArg (nerveMap (SubOperation.restrict σ τ) ≫ ·) (constantValues_proj hs)
    refine h₁.trans (Eq.trans ?_ h₂.symm |>.trans (Category.assoc _ _ _).symm)
    rfl

section Transport

variable {x y : SubOperation (𝟭 FinPtd.{w}) σ} (f : x ⟶ y)

theorem constantPartPoint_base (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    constantPartPoint Z x ≫ partSpace.base (constantOperations Z) (snd _ _ ≫ b) x = b := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  rw [lift_snd_assoc, Category.id_comp]

/-- Over one space all points move constantly. -/
def constantTransport (b : Z ⟶ B) : PartTransport (constantOperations Z) (snd _ _ ≫ b) f where
  target := (pullback.snd _ _ ≫ snd _ _) ≫ constantPartPoint Z y
  path := lift (snd _ _ ≫ partEdge f ≫ nerveMap (SubOperation.toOperation σ))
    (fst _ _ ≫ pullback.snd _ _ ≫ snd _ _)
  path_toOperation := lift_fst _ _
  path_base := by simp
  ι₀_path := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    rw [Category.assoc, lift_fst, ι₀_snd_assoc, ← Category.assoc, SSet.const_comp,
      yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq, ← pullback.condition]
    exact (const_nerveMap_toOperation x).trans (SSet.comp_const _ _).symm
  ι₁_path := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_snd_assoc, ← Category.assoc, SSet.const_comp,
        yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq, Category.assoc, ← pullback.condition]
      exact (const_nerveMap_toOperation y).trans
        ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).symm
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) (constantPartPoint_snd Z y)).trans (Category.comp_id _) |>.symm

/-- The value of a part, read at the points of the space. -/
theorem sectionsPullback_partValue (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    (sectionsPullback p (constantPartPoint Z x) (constantPartPoint_base x)).app _
      (SSet.yonedaEquiv (partValue x hs)) =
        (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm x) := by
  refine familyAt_ext ?_ ?_
  · rw [pointedSetAt_sectionsPullback, pointedSetAt_partValue]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (constantValues_proj hs) _) _).symm
  · rw [familyAt_sectionsPullback, familyAt_partValue, familyAt_constantValues]

/-- The edge of a map of parts, read at the points of the space. -/
theorem sectionsPullback_valueEdge :
    (sectionsPullback p (constantPartPoint Z x) (constantPartPoint_base x)).app _
      ((constantTransport f b).valueEdge hs).edge =
        (constantValues hs).app (op ⦋1⦌) (nerve.edgeMk f).edge := by
  refine edgeFamily_ext ?_ ?_
  · rw [proj_sectionsPullback, proj_valueEdge]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (constantValues_proj hs) _) _).symm
    exact (SSet.yonedaEquiv_comp _ _).trans
      (congrArg (ConcreteCategory.hom ((nerveMap (SubOperation.toFinPtd σ)).app (op ⦋1⦌)))
        (Equiv.apply_symm_apply _ _))
  · rw [edgeFamily_sectionsPullback, edgeFamily_valueEdge, edgeFamily, ← SSet.yonedaEquiv_symm_comp,
      whiskerLeft_comp_assoc, whiskerLeft_constantValues, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc, Category.assoc, constantParts,
        pullback.lift_fst, whiskerLeft_snd]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, constantParts, pullback.lift_snd,
        constantTransport, comp_lift, comp_lift, whiskerRight_snd_assoc, whiskerRight_fst_assoc,
        whiskerLeft_snd_assoc, whiskerLeft_fst, constantPartPoint_snd, Category.comp_id]

end Transport

end SatakeTheory.MainEquivalence
