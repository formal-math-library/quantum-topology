import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.SatakeTheory.Existence.Pairs.FibreProduct
import Canon.Lemmas.SatakeTheory.Existence.Scalars.FibreScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.OperatorScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.PulledScalars
import Canon.Lemmas.SatakeTheory.Existence.TupleTensor

/-!
# Tensor products of multiplications by scalars

The tensor product of the multiplications of two families of modules by scalars is multiplication of
their tensor product by the product of the scalars.

## Main results

* `SatakeTheory.homMk_sectionTensor`: tensor products of multiplications of sections.
* `SatakeTheory.map_comp_tensor_scalarMap`: those of objects over a tuple with one position.
-/

universe u w

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry SSet LanglandsSpectral
open InfinityCat.LocalizationExistence (pairEdge)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K L : SSet.{w}}
  [Quasicategory B] {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r)
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}} (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β) (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)
  {s t u : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
  {z : K ⊗ L ⟶ Limits.pullback p p} (h₀ : z ≫ pullback.fst p p = familyOf s)
  (h₁ : z ≫ pullback.snd p p = familyOf t) (hu : z ≫ τ.map = familyOf u)

include h₀ h₁ hu in
/-- **The tensor product of the objects of sections** is that of their tensor product. -/
theorem lift_ofSections_tensor (h : (s ≫ correspondenceFamily.ofSections hr ω β p a j hj) ≫
      correspondenceFamily.proj ω β p = (t ≫ correspondenceFamily.ofSections hr ω β p a j hj) ≫
        correspondenceFamily.proj ω β p) :
    pullback.lift (s ≫ correspondenceFamily.ofSections hr ω β p a j hj)
        (t ≫ correspondenceFamily.ofSections hr ω β p a j hj) h ≫
          LanglandsTheory.FamilyTransform.tensor ω β τ hp =
      u ≫ correspondenceFamily.ofSections hr ω β p a j hj := by
  obtain ⟨i, R, hR, hR'⟩ : ∃ (i : partPoints ω (constantChain (ComposableArrows.mk₀ X) 0) ⟶ K)
      (R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
        vertexSections ω β p (ComposableArrows.mk₀ X)),
      (∀ s : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}),
        partPoints ω (constantChain (ComposableArrows.mk₀ X) 0) ◁ (s ≫ R) ≫
          vertexFamily ω β p (ComposableArrows.mk₀ X) = i ▷ L ≫ familyOf s) ∧
        correspondenceFamily.ofSections hr ω β p a j hj =
          R ≫ toFamily ω β p (ComposableArrows.mk₀ X) := by
    obtain ⟨R, hR⟩ := LanglandsTheory.LevelFibre.exists_restrictToTuple hr ω β p a j hj
    refine ⟨partPoints.toIdentity hr ω 0 ≫ j, R, fun s => ?_, (congrArg (· ≫ (fibre _ _).ι)
      (LanglandsTheory.LevelFibre.restrictToTuple_toFibre hr ω β p a j hj hR)).symm⟩
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hR]
    exact whisker_exchange_assoc _ _ _
  have hz : familyPair (s ≫ R) (t ≫ R) = i ▷ L ≫ z := by
    refine pullback.hom_ext ?_ ?_
    · rw [familyPair, pullback.lift_fst, hR, Category.assoc, h₀]
    · rw [familyPair, pullback.lift_snd, hR, Category.assoc, h₁]
  simp only [hR'] at h ⊢
  exact lift_toFamily_tensor τ hp (s := s ≫ R) (t := t ≫ R) (u := u ≫ R)
    (by rw [hz, hR, Category.assoc, hu]) h

include hp in
/-- The tensor product of two families of sections. -/
theorem exists_familyOf_map
    (s t : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})) :
    ∃ (z : K ⊗ L ⟶ Limits.pullback p p)
      (b : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})),
      z ≫ pullback.fst p p = familyOf s ∧ z ≫ pullback.snd p p = familyOf t ∧
        z ≫ τ.map = familyOf b := by
  let z : K ⊗ L ⟶ Limits.pullback p p :=
    pullback.lift (familyOf s) (familyOf t) ((familyOf_comp s).trans (familyOf_comp t).symm)
  have h₀ : z ≫ pullback.fst p p = familyOf s := pullback.lift_fst _ _ _
  have h₁ : z ≫ pullback.snd p p = familyOf t := pullback.lift_snd _ _ _
  obtain ⟨b, hb⟩ := MarkedPair.exists_hom_sectionsAt (q := p) (g := a ▷ NFin.{w})
    (t := NFin.pt 1) (z ≫ τ.map) (by
      rw [Category.assoc, τ.map_comp, reassoc_of% h₀]
      exact (MarkedPair.whiskerLeft_sectionFamily_spec s).1)
    fun e y => τ.isCoCartesianEdge_map hp _ (isCoCartesianEdge_app_of_sectionFamily h₀ e y)
      (isCoCartesianEdge_app_of_sectionFamily h₁ e y)
  exact ⟨z, b, h₀, h₁, hb.symm⟩

omit [Quasicategory B] in
include hj in
/-- **Every object over a tuple with one position** is one of sections on the points over it. -/
theorem exists_ofSections_eq [IsIso j] {v : (correspondenceFamily ω β p) _⦋0⦌}
    (hv : (correspondenceFamily.proj ω β p).app _ v = nerveEquiv.symm X) :
    ∃ x, (correspondenceFamily.ofSections hr ω β p a j hj).app _ x = v := by
  obtain ⟨σ, s, hs⟩ := v
  obtain rfl : σ = constChain X 0 := Eq.trans hv (ComposableArrows.ext₀ rfl)
  have := LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hr ω
  let i := partPoints.toIdentity hr ω 0 ≫ j
  have hi : (fst K Δ[0] ≫ inv i ≫ s) ≫ p =
      fst K Δ[0] ≫ MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hs.1]
    exact congrArg (_ ≫ ·) ((IsIso.inv_comp_eq i).2
      (LanglandsTheory.SpectralFibre.toIdentity_zero_base hr ω β a j hj).symm)
  obtain ⟨x, hx⟩ := MarkedPair.exists_hom_sectionsAt _ hi fun e _ =>
    hs.2 _ (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨SSet.yonedaEquiv x, CorrespondenceSimplex.mk_congr ?_ _ _⟩
  refine (congrArg (fun x => partPoints.toSpace hr ω j 0 ≫ K ◁ x ≫ sectionsEvaluation p a)
    (SSet.yonedaEquiv.symm_apply_apply x)).trans ((congrArg (_ ≫ ·) hx).trans ?_)
  exact (lift_fst_assoc _ _ _).trans (IsIso.hom_inv_id_assoc i s)

end Sections

section Scalars

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K L : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  {s t b : L ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1})} {x pr v}

/-- **The tensor product of multiplications of sections by scalars** is multiplication by the
product of the scalars. -/
theorem homMk_sectionTensor
    (h : IsPointwiseTensorOf (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}))
      ![s, t] x pr b v) {l : L _⦋0⦌} (e : Edge l l) {c d : k}
    (hs : HomotopyCategory.homMk (e.map s).toTruncated = sectionScalar (HomotopyCategory.mk _) c)
    (ht : HomotopyCategory.homMk (e.map t).toTruncated = sectionScalar (HomotopyCategory.mk _) d) :
    HomotopyCategory.homMk (e.map b).toTruncated =
      sectionScalar (HomotopyCategory.mk _) (c * d) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let q := coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})
  have hP : Operators.IsOperatorCategory (indexFunctor q) :=
    isOperatorCategory_sectionsIndex (isCoCartesianFamily_moduleFamilyProj k) a
  have : InnerFibration q :=
    (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianFibration_familiesProj.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (sectionsOn (moduleFamilyProj k) a) := quasicategory_of_innerFibration q
  have hι : ∀ {f : L ⟶ (underlying q : SSet.{u + 1})} {c : k},
      HomotopyCategory.homMk (e.map f).toTruncated = sectionScalar (HomotopyCategory.mk _) c →
        HomotopyCategory.homMk (e.map (f ≫ (underlying q).ι)).toTruncated =
          (sectionScaling a).scalarMap (HomotopyCategory.mk _) fun _ => c := fun {f c} h =>
    (congrArg (mapHomotopyCategory ((truncation 2).map (underlying q).ι)).map h).trans
      ((sectionScaling a).map_fibre_scalarMap _ _)
  have key := (sectionScaling a).homMk_tensor hP h e ![c, d] (Fin.forall_fin_two.2 ⟨hι hs, hι ht⟩)
  rw [Fin.prod_univ_two] at key
  exact homMk_eq_of_map_fibre_ι q (NFin.pt 1) (e.map b)
    (((sectionScaling a).onFibre (NFin.pt 1)).scaleEdge (Edge.id _) _)
      (key.trans ((sectionScaling a).map_fibre_scalarMap (HomotopyCategory.mk _) _).symm)

end Scalars

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {k : Type u} [CommRing k]
  [Algebra ℚ k] {W K L : SSet.{u + 1}} {X : O} {r : Fin (π.obj X).card} (hr : ∀ s, s = r)
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}

section

variable {a : K ⟶ DGAlgebra k}
  {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K} {hj : j ≫ a = pullback.snd _ _ ≫ β}

omit [Algebra ℚ k] in
/-- Multiplication of a family of sections by a scalar is that of its objects. -/
theorem homMk_ofSections {f : L ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
    {s : L ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
      SSet.{u + 1})}
    (hf : s ≫ correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) a j hj = f)
    {l : L _⦋0⦌} {e : Edge l l} {c : k}
    (hs : HomotopyCategory.homMk (e.map s).toTruncated = sectionScalar (HomotopyCategory.mk _) c) :
    HomotopyCategory.homMk (e.map f).toTruncated =
      scalarMap (HomotopyCategory.mk (f.app _ l)) fun _ => c := by
  subst hf
  exact (congrArg (mapHomotopyCategory ((truncation 2).map (correspondenceFamily.ofSections hr ω β
    (moduleFamilyProj k) a j hj))).map hs).trans (map_ofSections_sectionScalar hr ω β a j hj _ c)

end

include hr in
/-- **The tensor product of multiplications by scalars** over a tuple with one position. -/
theorem map_tensor_scalarMap
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    (τ : PointwiseTensor (moduleFamilyProj k)) [Quasicategory (DGAlgebra k)]
    (hp : IsCoCartesianFibration (moduleFamilyProj k))
    {z : ((truncation 2).obj (Limits.pullback (correspondenceFamily.proj ω β (moduleFamilyProj k))
      (correspondenceFamily.proj ω β (moduleFamilyProj k)))).HomotopyCategory}
    (hz : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).obj
      ((mapHomotopyCategory ((truncation 2).map (pullback.fst _ _))).obj z) = X)
    {e : z ⟶ z} {c d : k}
    (h₁ : (mapHomotopyCategory ((truncation 2).map (pullback.fst _ _))).map e =
      scalarMap _ fun _ => c)
    (h₂ : (mapHomotopyCategory ((truncation 2).map (pullback.snd _ _))).map e =
      scalarMap _ fun _ => d) :
    (mapHomotopyCategory ((truncation 2).map
      (LanglandsTheory.FamilyTransform.tensor ω β τ hp))).map e = scalarMap _ fun _ => c * d := by
  let P := correspondenceFamily.proj ω β (moduleFamilyProj k)
  have : InnerFibration P := ‹_›
  have := quasicategory_of_innerFibration P
  have : InnerFibration (pullback.fst P P) := Straightening.innerFibration_of_isPullback
    (IsPullback.of_hasPullback P P).flip inferInstance
  have := quasicategory_of_innerFibration (pullback.fst P P)
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective z
  let K := pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω
  let a : K ⟶ DGAlgebra k := pullback.snd _ _ ≫ β
  let Q : SSet.{u + 1} :=
    underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}))
  let F : Q ⟶ _ :=
    correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) a (𝟙 K) (Category.id_comp _)
  have hv : NatTrans.app P _ ((pullback.fst P P).app _ v) = nerveEquiv.symm X :=
    (Equiv.eq_symm_apply _).2 hz
  obtain ⟨x, hx⟩ := exists_ofSections_eq hr ω β a (𝟙 K) (Category.id_comp _) hv
  have hv' : NatTrans.app P _ ((pullback.snd P P).app _ v) = nerveEquiv.symm X :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := P) (g := P))
      (op ⦋0⦌)) v).symm.trans hv
  obtain ⟨y, hy⟩ := exists_ofSections_eq hr ω β a (𝟙 K) (Category.id_comp _) hv'
  have hF (f : Q ⊗ Q ⟶ Q) : (f ≫ F) ≫ P = SSet.const (nerveEquiv.symm X) :=
    (congrArg ((f ≫ correspondenceFamily.sectionsToFibre hr ω β (moduleFamilyProj k) a (𝟙 K)
      (Category.id_comp _)) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  let T : Q ⊗ Q ⟶ pullback P P :=
    pullback.lift (fst Q Q ≫ F) (snd Q Q ≫ F) ((hF _).trans (hF _).symm)
  have hT₁ : T ≫ pullback.fst P P = fst Q Q ≫ F := pullback.lift_fst _ _ _
  have hT₂ : T ≫ pullback.snd P P = snd Q Q ≫ F := pullback.lift_snd _ _ _
  obtain rfl : T.app (op ⦋0⦌) (x, y) = v := pullback_simplex_ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hT₁ _) _).trans hx)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hT₂ _) _).trans hy)
  have hs (x : Q _⦋0⦌) (c : k) : ∃ ε : Edge x x, HomotopyCategory.homMk ε.toTruncated =
    sectionScalar (HomotopyCategory.mk x) c := ⟨_, rfl⟩
  obtain ⟨ε, hε₁, hε₂⟩ : ∃ ε : Edge (X := Q ⊗ Q) (x, y) (x, y),
      HomotopyCategory.homMk (ε.map (fst Q Q)).toTruncated =
        sectionScalar (HomotopyCategory.mk ((fst Q Q).app _ (x, y))) c ∧
      HomotopyCategory.homMk (ε.map (snd Q Q)).toTruncated =
        sectionScalar (HomotopyCategory.mk ((snd Q Q).app _ (x, y))) d := by
    obtain ⟨ε₁, h₁⟩ := hs x c
    obtain ⟨ε₂, h₂⟩ := hs y d
    exact ⟨pairEdge ε₁ ε₂, h₁, h₂⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq e
  have he : HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk (ε.map T).toTruncated :=
    homMk_eq_of_components (h₁.trans (homMk_ofSections hr hT₁.symm hε₁).symm)
      (h₂.trans (homMk_ofSections hr hT₂.symm hε₂).symm)
  obtain ⟨z, b, hz₀, hz₁, hb⟩ := exists_familyOf_map a τ hp (fst Q Q) (snd Q Q)
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_map hp τ hz₀ hz₁ hb
  exact (congrArg _ he).trans (homMk_ofSections hr
    (lift_ofSections_tensor hr ω β a _ _ τ hp hz₀ hz₁ hb _).symm
      (homMk_sectionTensor ht ε hε₁ hε₂))

include hr in
/-- The tensor product of two maps to the family multiplies scalars. -/
theorem map_comp_tensor_scalarMap
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    (τ : PointwiseTensor (moduleFamilyProj k)) [Quasicategory (DGAlgebra k)]
    (hp : IsCoCartesianFibration (moduleFamilyProj k))
    (Φ : L ⟶ Limits.pullback (correspondenceFamily.proj ω β (moduleFamilyProj k))
      (correspondenceFamily.proj ω β (moduleFamilyProj k)))
    {z : ((truncation 2).obj L).HomotopyCategory}
    (hz : (indexFunctor (Φ ≫ pullback.fst _ _ ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k))).obj z = X) {e : z ⟶ z} {c d : k}
    (h₁ : (mapHomotopyCategory ((truncation 2).map (Φ ≫ pullback.fst _ _))).map e =
      scalarMap _ fun _ => c)
    (h₂ : (mapHomotopyCategory ((truncation 2).map (Φ ≫ pullback.snd _ _))).map e =
      scalarMap _ fun _ => d) :
    (mapHomotopyCategory ((truncation 2).map
      (Φ ≫ LanglandsTheory.FamilyTransform.tensor ω β τ hp))).map e = scalarMap _ fun _ => c * d := by
  refine (mapHomotopyCategory_comp_map Φ _ e).trans (map_tensor_scalarMap hr τ hp
    (z := (mapHomotopyCategory ((truncation 2).map Φ)).obj z) hz ?_ ?_)
  · exact (mapHomotopyCategory_comp_map Φ (pullback.fst _ _) e).symm.trans h₁
  · exact (mapHomotopyCategory_comp_map Φ (pullback.snd _ _) e).symm.trans h₂

end Family

end SatakeTheory

end
