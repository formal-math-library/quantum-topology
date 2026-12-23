import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FibreBaseChange

/-!
# Cocones under a vertex

The cocones under a vertex `s : Δ[0] ⟶ S` form the alternative slice under `s`. It contracts,
along the interval, to the constant cocone at `s`. For a right fibration `p : K ⟶ S` the
contraction lifts backwards, so the fibre of `p` over `s` is weakly equivalent to the base change of
`p` along the cone point map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

namespace coconeSpace_o

variable {S K : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)

/-- The constant cocone under a vertex. -/
noncomputable def constantCocone : (Δ[0] : SSet.{u}) ⟶ coconeSpace_o s :=
  ofCylinder s (fst _ _ ≫ fst _ _ ≫ s) (ι₀_fst_assoc _ _) (by
    rw [ι₁_fst_assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A cocone under a vertex, cut at a time of the interval. -/
noncomputable def cut :
    ((Δ[0] : SSet.{u}) ⊗ (coconeSpace_o s ⊗ Δ[1])) ⊗ Δ[1] ⟶ S :=
  lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
    (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _) ≫ Canon.intervalMin) ≫
      cylinderOf (𝟙 (coconeSpace_o s))

/-- The cone points of the cut cocones. -/
noncomputable def cutApex : coconeSpace_o s ⊗ Δ[1] ⟶ S :=
  lift (lift (toPt_o _) (fst _ _)) (snd _ _) ≫ cylinderOf (𝟙 (coconeSpace_o s))

/-- The cylinder of a cocone at time `0` is the vertex. -/
theorem cylinderOf_app_zero {m : SimplexCategoryᵒᵖ}
    (z : ((Δ[0] : SSet.{u}) ⊗ coconeSpace_o s).obj m) {e : (Δ[1] : SSet.{u}).obj m}
    (he : ∀ k, stdSimplex.asOrderHom e k = 0) :
    (cylinderOf (𝟙 (coconeSpace_o s))).app m (z, e) = s.app m z.1 := by
  rw [app_end_zero _ z he, ι₀_cylinderOf]
  rfl

/-- The cut at time `0` is the vertex. -/
theorem ι₀_cut : ι₀ ≫ cut s = fst _ _ ≫ s := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, w, t⟩ ↦ ?_
  refine cylinderOf_app_zero s (b, w) fun k ↦ ?_
  exact bot_inf_eq _

/-- The cut at time `1` is the cone point. -/
theorem ι₁_cut : ι₁ ≫ cut s = snd _ _ ≫ cutApex s := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b, w, t⟩ ↦ ?_
  refine congrArg ((cylinderOf (𝟙 (coconeSpace_o s))).app m)
    (Prod.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl) (stdSimplex.objEquiv.injective ?_))
  ext k
  exact congrArg Fin.val (top_inf_eq (stdSimplex.asOrderHom t k))

/-- The contraction of the cocones under a vertex to the constant one. -/
noncomputable def contraction : coconeSpace_o s ⊗ Δ[1] ⟶ coconeSpace_o s :=
  ofCylinder (cutApex s) (cut s) (ι₀_cut s) (ι₁_cut s)

/-- The contraction starts at the constant cocone. -/
theorem ι₀_contraction : ι₀ ≫ contraction s = toPt_o _ ≫ constantCocone s := by
  refine hom_ext_cylinderOf ?_ ?_
  · rw [Category.assoc, Category.assoc, contraction, constantCocone, ofCylinder_apex,
      ofCylinder_apex]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      cylinderOf_app_zero s _ fun _ ↦ rfl
  · rw [cylinderOf_comp, cylinderOf_comp, contraction, constantCocone, cylinderOf_ofCylinder,
      cylinderOf_ofCylinder]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, w⟩, e⟩ ↦ ?_
    refine cylinderOf_app_zero s (b, w) fun k ↦ ?_
    exact inf_bot_eq _

/-- The contraction ends at the identity. -/
theorem ι₁_contraction : ι₁ ≫ contraction s = 𝟙 _ := by
  refine hom_ext_cylinderOf ?_ ?_
  · rw [Category.assoc, contraction, ofCylinder_apex, Category.id_comp]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ι₁_cylinderOf (𝟙 (coconeSpace_o s))) m)
      (((toPt_o _).app m w, w) : ((Δ[0] : SSet.{u}) ⊗ coconeSpace_o s).obj m)
  · rw [cylinderOf_comp, contraction, cylinderOf_ofCylinder]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, w⟩, e⟩ ↦ ?_
    refine congrArg ((cylinderOf (𝟙 (coconeSpace_o s))).app m)
      (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext k
    exact congrArg Fin.val (inf_top_eq (stdSimplex.asOrderHom e k))

/-- The cylinder of the constant cocone is the vertex. -/
theorem cylinderOf_app_constantCocone {m : SimplexCategoryᵒᵖ} (b y : (Δ[0] : SSet.{u}).obj m)
    (e : (Δ[1] : SSet.{u}).obj m) :
    (cylinderOf (𝟙 (coconeSpace_o s))).app m ((b, (constantCocone s).app m y), e) = s.app m b := by
  have h : ((Δ[0] : SSet.{u}) ◁ constantCocone s) ▷ Δ[1] ≫ cylinderOf (𝟙 (coconeSpace_o s)) =
      fst _ _ ≫ fst _ _ ≫ s := by
    rw [← cylinderOf_comp, Category.comp_id, constantCocone, cylinderOf_ofCylinder]
  revert h
  generalize cylinderOf (𝟙 (coconeSpace_o s)) = G
  generalize constantCocone s = g
  intro h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m)
    (((b, y), e) : (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1]).obj m)

/-- The contraction keeps the constant cocone. -/
theorem constantCocone_contraction :
    constantCocone s ▷ Δ[1] ≫ contraction s = fst _ _ ≫ constantCocone s := by
  refine hom_ext_cylinderOf ?_ ?_
  · rw [Category.assoc, Category.assoc, contraction, ofCylinder_apex, constantCocone,
      ofCylinder_apex, ← constantCocone]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ ↦ ?_
    exact (cylinderOf_app_constantCocone s _ y t).trans
      (congrArg (s.app m) (eq_of_stdSimplex_zero _ _))
  · rw [cylinderOf_comp, cylinderOf_comp, contraction, constantCocone, cylinderOf_ofCylinder,
      cylinderOf_ofCylinder, ← constantCocone]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b, y, t⟩, e⟩ ↦ ?_
    exact cylinderOf_app_constantCocone s b y _

/-- The constant cocone lies over the vertex. -/
theorem constantCocone_apex : constantCocone s ≫ apex s = s :=
  ofCylinder_apex _ _ _ _

/-- The fibre of a right fibration over a vertex is weakly equivalent to the base change along the
cone point map of the cocones under that vertex. -/
theorem isWeakEquivalence_fibreInclusion {p : K ⟶ S} (hp : IsRightFibration_o p) :
    Canon.IsWeakEquivalence (baseChange.fibreInclusion (apex s) (constantCocone_apex s) p) :=
  baseChange.isWeakEquivalence_fibreInclusion (apex s) (constantCocone_apex s)
    (ι₀_contraction s) (ι₁_contraction s) (constantCocone_contraction s) hp

/-- The cocones under a vertex are contractible. -/
theorem isWeakEquivalence_constantCocone :
    Canon.IsWeakEquivalence (constantCocone s) :=
  Canon.IsWeakEquivalence.of_isHomotopic (g := toPt_o _)
    (Canon.IsHomotopic.of_eq (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (Canon.IsHomotopic.of_homotopy (contraction s) (ι₀_contraction s) (ι₁_contraction s))

end coconeSpace_o

end SSet
