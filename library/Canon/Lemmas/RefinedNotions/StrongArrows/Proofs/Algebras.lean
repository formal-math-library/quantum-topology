import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.RefinedNotions.StrongArrows.Colimits
import Canon.Lemmas.RefinedNotions.StrongArrows.Monoidal
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Powers

/-!
# Composite algebras of strong arrows

The strong arrows have the colimits of the rows, formed at every vertex.  So they have good relative
tensor products, and an algebra of strong arrows is composite if and only if its values at all
vertices are.

## Main results

* `RefinedNotions.hasGoodRelativeTensorProducts_strongProj`
* `RefinedNotions.isComposite_strongProj_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K L : SSet.{u}} {l : Fin m → SimplexCategory}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))

include hπ

/-- The colimits of strong arrows are the colimits at all vertices. -/
theorem detectsColimits_vertexValue (hL : IsCompatibleRows L π) (v₀ : K _⦋0⦌) :
    DetectsColimits L (vertexValue (π := π) (l := l) v₀) := by
  obtain ⟨G, hG, hGL⟩ := hL.2 l
  have hc := fun l => (hπ l).isCoCartesianFibration
  have := innerFibration_strongProj (l := l) hc v₀
  have := (hc (op (zeroIndex m))).1
  have : Quasicategory (underlying (strongProj π K l v₀) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying (π.app (op (zeroIndex m)) :
    𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) : SSet.{u}) := quasicategory_fibre _ _
  intro h x hx
  refine ⟨fun hh v => ?_, isColimitCocone_strong hG hc hGL hx⟩
  obtain ⟨h', x', h₀, hh', hv⟩ := exists_isColimitCocone_strong hG hc hGL (hL.1.1 _ rfl) (ι₀ ≫ h)
  exact hh.map_of_map hh' h₀.symm (hv v)

variable
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hdeg

/-- The values at the vertices keep coCartesian edges. -/
theorem isCoCartesianEdge_strongEval (v₀ v : K _⦋0⦌) {e : (strongArrows π K l : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (strongProj π K l v₀) e) :
    IsCoCartesianEdge (π.app (op (zeroIndex m))) ((strongEval π K l v).app _ e) :=
  (isCoCartesianEdge_strongProj_iff (fun l => (hπ l).isCoCartesianFibration) hdeg v₀).1 he v

/-- The strong arrows are compatible with colimits if the rows are. -/
theorem isCompatibleWithColimitsOfShape_strongProj (hL : IsCompatibleRows L π) (v₀ : K _⦋0⦌) :
    IsCompatibleWithColimitsOfShape L (𝟙 NFin.{u}) (strongProj π K l v₀) := by
  obtain ⟨G, hG, hGL⟩ := hL.2 l
  have hc := fun l => (hπ l).isCoCartesianFibration
  refine isCompatibleWithColimitsOfShape_of_values (hπ _) (strongEval_over v₀)
    (fun v e he => isCoCartesianEdge_strongEval hπ hdeg v₀ v he) (fun f => ?_)
    (detectsColimits_vertexValue hπ hL v₀) hL.1
  obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_strong hG hc hGL (hL.1.1 _ rfl) f
  exact ⟨h, x, h₀, hh⟩

variable (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)

include hc

/-- The strong arrows have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_strongProj (v₀ : K _⦋0⦌) {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} (hr : IsDeltaOfSymmetric (strongProj π K l v₀) r) :
    HasGoodRelativeTensorProducts r :=
  have := isSymmetricMonoidal_strongProj (l := l) hπ hdeg v₀
  hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isCompatibleWithColimitsOfShape_strongProj hπ hdeg hc v₀) hr

/-- **An algebra of strong arrows is composite if and only if its values at the vertices are.** -/
theorem isComposite_strongProj_iff {n : ℕ} {I : Fin n → SimplexCategory}
    (hI : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, IsCompatibleRows (nerve (DeltaN.ActCell ξ)ᵒᵖ) π)
    (hn : 1 ≤ n) (k : SegalGamma) (v₀ : K _⦋0⦌)
    (M : NDelta.over.{u} I ⟶ (deltaPower (strongProj π K l v₀) n k : SSet.{u})) :
    DeltaAlg.IsComposite (deltaPower.proj (strongProj π K l v₀) n k) I M ↔
      ∀ v, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I
        (M ≫ deltaPowerPush (strongEval_over v₀ v)
          (fun _ he => isCoCartesianEdge_strongEval hπ hdeg v₀ v he) n k) := by
  have : Nonempty (K _⦋0⦌) := ⟨v₀⟩
  have := hπ (op (zeroIndex m))
  exact isComposite_deltaPower_iff (isSymmetricMonoidal_strongProj hπ hdeg v₀) (hπ _)
    (strongEval_over v₀) (fun v _ he => isCoCartesianEdge_strongEval hπ hdeg v₀ v he)
    (fun _ he => isCoCartesianEdge_strongProj (fun l => (hπ l).isCoCartesianFibration) hdeg v₀ he)
    (fun _ _ hr => hasGoodRelativeTensorProducts_strongProj hπ hdeg hc v₀ hr)
    (fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr)
    (fun ξ => detectsColimits_vertexValue hπ (hI ξ) v₀) hn k M

end RefinedNotions
