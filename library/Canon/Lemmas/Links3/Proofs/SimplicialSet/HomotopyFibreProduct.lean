import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.GroupoidSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Published3.SimplicialSet.HomotopyFibreProduct

/-!
# The maps of the homotopy fibre product

The proofs' homotopy fibre product of maps of simplicial sets to a Kan complex and the official one
are isomorphic by `HigherCat.Bridge.fibreProductComparison`.  The isomorphism respects the maps that
belong to the homotopy fibre product: the projections, the homotopy between the two maps to the
base, the map to the path space, and for functors to a groupoid the comparison from the nerve of the
categorical fibre product.  The proofs' path space is the homotopy fibre product of the identity
with itself.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.Bridge Opposite

namespace Published3.Links.HomotopyFibreProduct

variable {X Y Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)

/-- **The projections to the first factor agree.** -/
theorem comparison_fst :
    fibreProductComparison f g ≫ Published3.HomotopyFibreProduct.fst f g = Canon.hofibSource f g :=
  fibreProductComparison_fst f g

private theorem fibreProductPath_eq :
    fibreProductPath f g = curry ((β_ _ _).hom ≫ Canon.hofibEval f g) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm s) _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))
  refine congrArg SSet.yonedaEquiv ?_
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    Canon.whiskerRight_hofibEval]

/-- **The homotopies agree.** -/
theorem comparison_homotopy :
    fibreProductComparison f g ▷ Δ[1] ≫ (Published3.HomotopyFibreProduct.homotopy f g).h =
      Canon.hofibEval f g := by
  change fibreProductComparison f g ▷ Δ[1] ≫ (β_ _ _).hom ≫ uncurry (hoPullback.path f g) = _
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    fibreProductComparison_path, fibreProductPath_eq, uncurry_curry]
  exact (SymmetricCategory.symmetry_assoc _ _ _)

variable (Z) in
omit [SSet.KanComplex Z] in
/-- The homotopy fibre product of the identity with itself is the path space. -/
private theorem isIso_path : IsIso (hoPullback.path (𝟙 Z) (𝟙 Z)) := by
  refine ⟨hoPullback.mk (pathSpace.ev Z 0) (pathSpace.ev Z 1) (𝟙 _) (by simp) (by simp),
    hoPullback.hom_ext ?_ ?_ ?_, hoPullback.mk_path _ _ _ _ _⟩
  · rw [Category.assoc, hoPullback.mk_fst, ← hoPullback.condition₀, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, hoPullback.mk_snd, ← hoPullback.condition₁, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, hoPullback.mk_path, Category.comp_id, Category.id_comp]

variable (Z) in
/-- The path spaces agree: paths are points of the homotopy fibre product of the identity with
itself. -/
noncomputable def pathIso : Canon.hofib (𝟙 Z) (𝟙 Z) ≅ pathSpace Z :=
  haveI := isIso_path Z
  haveI := isIso_fibreProductComparison (𝟙 Z) (𝟙 Z)
  asIso (fibreProductComparison (𝟙 Z) (𝟙 Z) ≫ hoPullback.path (𝟙 Z) (𝟙 Z))

variable (Z) in
/-- **The end point maps agree.** -/
theorem pathIso_pathEnds : (pathIso Z).hom ≫ pathEnds Z = Canon.hofibEnds Z := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · change ((fibreProductComparison _ _ ≫ hoPullback.path _ _) ≫ lift _ _) ≫ fst _ _ =
      lift _ _ ≫ fst _ _
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← hoPullback.condition₀,
      Category.comp_id, fibreProductComparison_fst]
    rfl
  · change ((fibreProductComparison _ _ ≫ hoPullback.path _ _) ≫ lift _ _) ≫ snd _ _ =
      lift _ _ ≫ snd _ _
    rw [Category.assoc, Category.assoc, lift_snd, lift_snd, ← hoPullback.condition₁,
      Category.comp_id, fibreProductComparison_snd]
    rfl

/-- **The maps to the path space agree.** -/
theorem hofibPaths_pathIso : Canon.hofibPaths f g ≫ (pathIso Z).hom =
    fibreProductComparison f g ≫ Published3.HomotopyFibreProduct.path f g := by
  have h : Canon.hofibPaths f g ▷ Δ[1] ≫ Canon.hofibEval (𝟙 Z) (𝟙 Z) = Canon.hofibEval f g :=
    Canon.toFiberProduct_whiskerRight_hofibEval _ _ _ _ _
  change Canon.hofibPaths f g ≫ fibreProductComparison _ _ ≫ hoPullback.path _ _ =
    fibreProductComparison f g ≫ hoPullback.path f g
  rw [fibreProductComparison_path, fibreProductComparison_path, fibreProductPath_eq,
    fibreProductPath_eq, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h]

section Nerve

open FurtherTheory.RelativeMapping

variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]

/-- The two ways to write the path of a natural transformation agree. -/
private theorem simplexPath_eq {n : ℕ} {F G : ComposableArrows E n} (τ : F ⟶ G) :
    simplexPath τ = (β_ _ _).hom ≫ Canon.GroupoidNerve.path τ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b h ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (((ComposableArrows.mk₁ τ).map _).naturality _).symm

/-- **The comparisons from the nerve of the categorical fibre product agree.** -/
theorem toHomotopyFiberProduct_comparison [IsGroupoid E] (F : C ⥤ E) (G : D ⥤ E) :
    haveI := Canon.kanComplex_nerve E
    Canon.GroupoidNerve.toHomotopyFiberProduct F G ≫
        fibreProductComparison (nerveMap F) (nerveMap G) =
      Published3.HomotopyFibreProduct.ofNerve F G := by
  have := Canon.kanComplex_nerve E
  change _ = nerveToHoPullback F G
  refine hoPullback.hom_ext ?_ ?_ ?_ <;> rw [Category.assoc, nerveToHoPullback]
  · rw [fibreProductComparison_fst, hoPullback.mk_fst]
    rfl
  · rw [fibreProductComparison_snd, hoPullback.mk_snd]
    rfl
  · rw [fibreProductComparison_path, hoPullback.mk_path]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine Eq.trans ?_ ((SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm s) _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _)))
    refine congrArg SSet.yonedaEquiv ?_
    rw [← curry_natural_left]
    exact congrArg curry ((simplexPath_eq _).symm.trans
      (whiskerLeft_path (s : ComposableArrows _ l.unop.len)).symm)

end Nerve

end Published3.Links.HomotopyFibreProduct
