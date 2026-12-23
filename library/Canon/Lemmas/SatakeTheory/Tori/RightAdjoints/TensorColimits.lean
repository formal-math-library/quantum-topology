import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# Tensor products with constant factors

In a symmetric monoidal infinity-category whose tensor product preserves small colimits in each
variable, a pointwise tensor product of functors preserves small colimits if one of them does and
the others are constant.

## Main results

* `SatakeTheory.preservesSmallColimits_of_isPointwiseTensorOf`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {E K : SSet.{u}} {q : E ⟶ NFin.{u}} {n : ℕ} {F : Fin n → (K ⟶ (underlying q : SSet.{u}))}
  {x : K ⟶ E} {r : Fin n → (K ⊗ Δ[1] ⟶ E)} {P : K ⟶ (underlying q : SSet.{u})}
  {t : K ⊗ Δ[1] ⟶ E}

/-- **A tensor product with constant factors preserves small colimits.** -/
theorem preservesSmallColimits_of_isPointwiseTensorOf [hq : IsSymmetricMonoidal q]
    (hc : ∀ J : SSet.{u}, (∀ m, Small.{v} (J.obj m)) →
      IsCompatibleWithColimitsOfShape J (𝟙 NFin.{u}) q)
    (h : IsPointwiseTensorOf q F x r P t) (i : Fin n) (hi : SSet.PreservesSmallColimits.{v} (F i))
    (hF : ∀ j ≠ i, ∃ y, AreNaturallyEquivalent (F j) (SSet.const y)) :
    SSet.PreservesSmallColimits.{v} P := by
  have hp := hq.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre q _
  choose y hy using hF
  let G : Fin n → ((underlying q : SSet.{u}) ⟶ underlying q) := fun j =>
    if hj : j = i then 𝟙 _ else SSet.const (y j hj)
  obtain ⟨x₀, r₀, P₀, t₀, h₀⟩ := exists_isPointwiseTensorOf q G
  obtain ⟨L, hLx, hL⟩ := exists_isTransport_of_isTupleOf h₀.1
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.fold.{u} n)
  choose R hR using fun j =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.rho.{u} n j)
  have hLR : ∀ j, AreNaturallyEquivalent (L ≫ R j) (G j) := fun j =>
    (hR j).areNaturallyEquivalent_comp_of_transformation hp (hL j).1 (hL j).2.1 (hL j).2.2
  have hLT : AreNaturallyEquivalent (L ≫ T) P₀ :=
    hT.areNaturallyEquivalent_comp_of_transformation hp h₀.2.2
      (h₀.2.1.ι₀_eq.trans hLx.symm) h₀.2.1.ι₁_eq
  have hG : ∀ j (hj : j ≠ i), G j = SSet.const (y j hj) := fun j hj => dif_neg hj
  have hGi : G i = 𝟙 _ := dif_pos rfl
  have hP₀ : SSet.PreservesSmallColimits.{v} P₀ :=
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hLT).1
      ((preservesSmallColimits_iff _).2 fun J hJ => (hc J hJ).2 n (NFin.pt n) (NFin.pt 1)
        (fun _ => NFin.pt 1) (NFin.rho n) (NFin.fold n)
        (fun j => ⟨rfl, isCoCartesianEdge_id _⟩) rfl i (fun j => y j j.2) _
        ⟨R, T, L, hR, hT, rfl, hGi ▸ hLR i, fun j => hG j j.2 ▸ hLR j⟩)
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (h.areNaturallyEquivalent (h₀.comp_left (F i)) fun j => ?_)).2
      (PresentableObj.preservesSmallColimits_comp hi hP₀)
  by_cases hj : j = i
  · subst hj
    rw [hGi, Category.comp_id]
    exact areNaturallyEquivalent_refl _
  · rw [hG j hj, comp_const]
    exact hy j hj

end SatakeTheory
