import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FibreBaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderNerve

/-!
# Functors with contractible categories of structured arrows

If every category of structured arrows of a functor `Φ : K ⥤ L` has a contractible nerve, its nerve
factors as a right anodyne map followed by a right fibration with contractible fibres, that is a
trivial fibration, and a section of the latter is right anodyne too.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

namespace underNerve

variable {L : Type} [SmallCategory L] (l : L)

/-- The chain under `l` constant at the identity of `l`. -/
def constUnder : nerve (Under l) ⟶ nerve (Under l) :=
  nerveMap ((Functor.const (Under l)).obj (Under.mk (𝟙 l)))

/-- The identity of `l` maps to every object under `l`. -/
def fromId : (Functor.const (Under l)).obj (Under.mk (𝟙 l)) ⟶ 𝟭 (Under l) where
  app X := Under.homMk X.hom (Category.id_comp _)
  naturality _ _ _ := Under.mkIdInitial.hom_ext _ _

/-- The contraction of the nerve of the coslice category to the identity of `l` keeps that
point. -/
theorem cylinderMap_fromId_constUnder {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m)
    (e : (Δ[1] : SSet.{0}).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m ((constUnder l).app m w, e) =
      (constUnder l).app m w := by
  have hobj : ∀ k, ((NerveFunctor.cylinderMap (fromId l)).app m
      ((constUnder l).app m w, e)).obj k = Under.mk (𝟙 l) := fun k ↦ by
    change ((ComposableArrows.mk₁ (fromId l)).obj (stdSimplex.asOrderHom e k)).obj
      (Under.mk (𝟙 l)) = _
    generalize stdSimplex.asOrderHom e k = c
    fin_cases c <;> rfl
  refine CategoryTheory.Functor.ext hobj fun a b f ↦ ?_
  exact (Under.mkIdInitial.ofIso (eqToIso (hobj a).symm)).hom_ext _ _

/-- The cylinder of a natural transformation at time `0`. -/
theorem cylinderMap_ι₀ {C D : Type} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D} (τ : F ⟶ G)
    {m : SimplexCategoryᵒᵖ} (w : (nerve C).obj m) :
    (NerveFunctor.cylinderMap τ).app m ((ι₀ : nerve C ⟶ nerve C ⊗ Δ[1]).app m w) =
      (nerveMap F).app m w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NerveFunctor.nerveHomotopy τ).h₀ m) w
  rw [NatTrans.comp_app_apply] at h
  exact h

/-- The cylinder of a natural transformation at time `1`. -/
theorem cylinderMap_ι₁ {C D : Type} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D} (τ : F ⟶ G)
    {m : SimplexCategoryᵒᵖ} (w : (nerve C).obj m) :
    (NerveFunctor.cylinderMap τ).app m ((ι₁ : nerve C ⟶ nerve C ⊗ Δ[1]).app m w) =
      (nerveMap G).app m w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NerveFunctor.nerveHomotopy τ).h₁ m) w
  rw [NatTrans.comp_app_apply] at h
  exact h

/-- The contraction starts at the identity of `l`. -/
theorem cylinderMap_fromId_ι₀ {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m
      ((ι₀ : nerve (Under l) ⟶ nerve (Under l) ⊗ Δ[1]).app m w) = (constUnder l).app m w :=
  cylinderMap_ι₀ (fromId l) w

/-- The contraction ends at the identity map. -/
theorem cylinderMap_fromId_ι₁ {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m
      ((ι₁ : nerve (Under l) ⟶ nerve (Under l) ⊗ Δ[1]).app m w) = w :=
  cylinderMap_ι₁ (fromId l) w

/-- The identity of `l`, as a vertex of the nerve of the coslice category. -/
noncomputable def idVertex : (Δ[0] : SSet.{0}) ⟶ nerve (Under l) :=
  yonedaEquiv.symm (nerveEquiv.symm (Under.mk (𝟙 l)))

/-- The constant chain at the identity is the degenerate one on that vertex. -/
theorem constUnder_app_eq_idVertex {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m)
    (y : (Δ[0] : SSet.{0}).obj m) : (constUnder l).app m w = (idVertex l).app m y :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _

/-- A vertex at `l` lies under the vertex of the identity of `l`. -/
theorem idVertex_forget (σ : (Δ[0] : SSet.{0}) ⟶ nerve L) (hl : nerveEquiv (yonedaEquiv σ) = l) :
    idVertex l ≫ nerveMap (Under.forget l) = σ := by
  refine yonedaEquiv.injective (nerveEquiv.injective (Eq.trans ?_ hl.symm))
  rfl

/-- The fibre of a right fibration over a vertex `l` is weakly equivalent to its base change along
`nerve (Under l) ⟶ nerve L`. -/
theorem isWeakEquivalence_fibreInclusion {Z : SSet.{0}} {p : Z ⟶ nerve L}
    (hp : IsRightFibration_o p) (σ : (Δ[0] : SSet.{0}) ⟶ nerve L)
    (hl : nerveEquiv (yonedaEquiv σ) = l) :
    Canon.IsWeakEquivalence (baseChange.fibreInclusion (nerveMap (Under.forget l))
      (idVertex_forget l σ hl) p) :=
  baseChange.isWeakEquivalence_fibreInclusion (nerveMap (Under.forget l)) (idVertex_forget l σ hl)
    (c := NerveFunctor.cylinderMap (fromId l))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      (cylinderMap_fromId_ι₀ l w).trans (constUnder_app_eq_idVertex l w _))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ cylinderMap_fromId_ι₁ l w)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, e⟩ ↦ by
      change (NerveFunctor.cylinderMap (fromId l)).app m ((idVertex l).app m y, e) =
        (idVertex l).app m y
      rw [← constUnder_app_eq_idVertex l ((idVertex l).app m y) y]
      exact cylinderMap_fromId_constUnder l _ e) hp

/-- The fibre of a right fibration over a vertex `l` is contractible if its base change along
`nerve (Under l) ⟶ nerve L` is. -/
theorem isWeakEquivalence_vertexFibre {Z : SSet.{0}} {p : Z ⟶ nerve L} (hp : IsRightFibration_o p)
    (σ : (Δ[0] : SSet.{0}) ⟶ nerve L) (hl : nerveEquiv (yonedaEquiv σ) = l)
    (hE : Canon.IsWeakEquivalence (terminal.from
      (baseChange.complex (nerveMap (Under.forget l)) p : SSet.{0}))) :
    Canon.IsWeakEquivalence (terminal.from (vertexFibre p σ : SSet.{0})) := by
  have := (isWeakEquivalence_fibreInclusion l hp σ hl).comp hE
  rwa [terminal.comp_from] at this

end underNerve

open underNerve in
/-- The nerve of a functor with contractible categories of structured arrows is a right anodyne
map followed by a map with a right anodyne section. -/
theorem exists_finalFactorisation {K L : Type} [SmallCategory K] [SmallCategory L] (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ)))) :
    ∃ (Z : SSet.{0}) (i : nerve K ⟶ Z) (p : Z ⟶ nerve L) (s : nerve L ⟶ Z),
      rightAnodyne i ∧ rightAnodyne s ∧ i ≫ p = nerveMap Φ ∧ s ≫ p = 𝟙 _ := by
  obtain ⟨Z, i, p, -, hi, hp, hip⟩ := exists_rightAnodyne_comp_isRightFibration (nerveMap Φ)
  obtain ⟨s, -, hs, hsp⟩ := exists_rightAnodyne_section
    (hp.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      refine isWeakEquivalence_vertexFibre _ hp σ rfl ?_
      let l := nerveEquiv (yonedaEquiv σ)
      have := isIso_toComplex (l := l) (Iso.refl _) (nerveMap Φ) (Category.id_comp _)
      have hK : Canon.IsWeakEquivalence (terminal.from
          (baseChange.complex (nerveMap (Under.forget l)) (nerveMap Φ) : SSet.{0})) :=
        (Canon.IsWeakEquivalence.of_isIso (toComplex (l := l) (Iso.refl _) (nerveMap Φ)
          (Category.id_comp _))).comp_iff_right.1 (by rw [terminal.comp_from]; exact hΦ l)
      refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
        (anodyneExtensions_of_rightAnodyne
          (underNerve.rightAnodyne_baseChange_map (l := l) hi hip)))).1 ?_
      rw [terminal.comp_from]
      exact hK)
  exact ⟨Z, i, p, s, hi, hs, hip, hsp⟩

end SSet
