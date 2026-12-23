import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.FibreFinal

/-!
# Right adjoints over a base

Let `F : M ⟶ N` be a map of coCartesian fibrations over the nerve of a category that keeps
coCartesian edges and colimits of boundaries of simplices in the fibres.  If every object of `N` has
a final arrow from a value of `F` over its identity, then `F` has a right adjoint `G` over the base.
On a fibre where `F` has a right adjoint, `G` is that right adjoint.

## Main definitions and results

* `SatakeTheory.IsRightAdjointOver`
* `SatakeTheory.exists_isRightAdjointOver`: existence from final arrows.
* `SatakeTheory.IsRightAdjointOver.areNaturallyEquivalent_fibreMap`: its value on a fibre.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {D : Type u} [Category.{v} D] {M N : SSet.{max u v}} (p : M ⟶ nerve D) (q : N ⟶ nerve D)
  (F : M ⟶ N)

/-- **Right adjoints over a base**: `G` lies over the base, there are natural final arrows
`F (G y) ⟶ y` over identities, and `G` is determined by its values on objects with such arrows. -/
structure IsRightAdjointOver (G : N ⟶ M) : Prop where
  comp_proj : G ≫ p = q
  exists_counit : ∃ σ : mapHomotopyCategory ((truncation 2).map G) ⋙
      mapHomotopyCategory ((truncation 2).map F) ⟶ 𝟭 _,
    ∀ y, IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map F))
      ((indexFunctor q).obj y) (σ.app y)
  areNaturallyEquivalentOver : ∀ {B : SSet.{max u v}} (i : B ⟶ N) (S : B ⟶ M) (w : B ⊗ Δ[1] ⟶ N)
    (h₀ : ι₀ ≫ w = S ≫ F) (h₁ : ι₁ ≫ w = i), w ≫ q = fst _ _ ≫ i ≫ q →
      (∀ b : B _⦋0⦌, IsFinalFrom (indexFunctor p) (indexFunctor q)
        (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (q.app _ (i.app _ b)))
        (a := HomotopyCategory.mk (S.app _ b)) (y := HomotopyCategory.mk (i.app _ b))
        (HomotopyCategory.homMk (MapEdge.component w h₀ h₁ b).toTruncated)) →
      AreNaturallyEquivalentOver p (i ≫ G) S

variable {p q F}

/-- **A right adjoint over the base from final arrows.** -/
theorem exists_isRightAdjointOver (hFp : F ≫ q = p) (hM : IsCoCartesianFibration p)
    (hN : IsCoCartesianFibration q)
    (hFc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    (hC : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ), HasColimitsOfShape (∂Δ[n + 1] : SSet.{max u v})
      (fibre p s : SSet.{max u v}))
    (hF : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ),
      PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{max u v}) (fibreMap F hFp s))
    (h : ∀ y, ∃ (a : ((truncation 2).obj M).HomotopyCategory)
      (c : (mapHomotopyCategory ((truncation 2).map F)).obj a ⟶ y),
      IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map F))
        ((indexFunctor q).obj y) c) :
    ∃ G, IsRightAdjointOver p q F G := by
  have := hM.1
  have := hN.1
  have hT : mapHomotopyCategory ((truncation 2).map (𝟙 N)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id N)
  obtain ⟨G, hG, hσ, hu⟩ := exists_map_of_isFinalFrom (T := 𝟙 N) hFp (Category.id_comp q) hM hN
    hFc hC hF fun r => by
      obtain ⟨r, rfl⟩ := HomotopyCategory.mk_surjective r
      exact h _
  rw [hT] at hσ
  exact ⟨G, hG, hσ, fun i S w h₀ h₁ => hu i S w h₀ (h₁.trans (Category.comp_id i).symm)⟩

/-- **A right adjoint over the base is the right adjoint** on every fibre that has one. -/
theorem IsRightAdjointOver.areNaturallyEquivalent_fibreMap [InnerFibration p] [InnerFibration q]
    {G : N ⟶ M} (hG : IsRightAdjointOver p q F G) (hFp : F ≫ q = p) (s : (nerve D) _⦋0⦌)
    [hM : Quasicategory (fibre p s : SSet.{max u v})]
    [hN : Quasicategory (fibre q s : SSet.{max u v})]
    {R : (⟨fibre q s, hN⟩ : SSet.QCat.{max u v}) ⟶ ⟨fibre p s, hM⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F hFp s)) R) :
    AreNaturallyEquivalent (fibreMap G hG.comp_proj s) R.hom := by
  have h₀ : ι₀ ≫ adj.counit ≫ (fibre q s).ι = (R.hom ≫ (fibre p s).ι) ≫ F :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fibre q s).ι) adj.ι₀_counit)
  have h₁ : ι₁ ≫ adj.counit ≫ (fibre q s).ι = (fibre q s).ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fibre q s).ι) adj.ι₁_counit).trans
      (Category.id_comp _))
  have hfin : ∀ b : (fibre q s : SSet.{max u v}) _⦋0⦌, IsFinalFrom (indexFunctor p) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map F)) (nerveEquiv (q.app _ ((fibre q s).ι.app _ b)))
      (a := HomotopyCategory.mk ((R.hom ≫ (fibre p s).ι).app _ b)) (y := HomotopyCategory.mk b.1)
      (HomotopyCategory.homMk (MapEdge.component _ h₀ h₁ b).toTruncated) := fun b => by
    rw [show q.app _ ((fibre q s).ι.app _ b) = s from (vertex_mem_fibre_iff _ _ _).1 b.2]
    exact (isFinalFrom_iff_isHomUniversal hFp _).2 (adj.isHomUniversal_counit b)
  obtain ⟨v, hv₀, hv₁, hv, hi⟩ := (hG.areNaturallyEquivalentOver (fibre q s).ι _ _ h₀ h₁ (by
    rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
      hfin).exists_invertibleTransformation
  refine areNaturallyEquivalent_fibre v (hv₀.trans ?_) hv₁ (hv.trans ?_) hi
  · exact (Subcomplex.lift_ι _ _).symm
  · rw [Category.assoc, hG.comp_proj, fibre_ι_comp, comp_const]

end SatakeTheory
