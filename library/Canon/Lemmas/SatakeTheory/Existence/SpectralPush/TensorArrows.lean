import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ProductArrows

/-!
# Tensor products of functors on arrows

A tensor product of functors to a symmetric monoidal infinity-category takes an arrow to the tensor
product of its images.  So it takes an arrow to a class when at most one of these images is only in
this class and the others are in a smaller class by which its arrows may be multiplied.

## Main results

* `SatakeTheory.property_tensor_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}} {n : ℕ}
  {a : Fin n → (K ⟶ (underlying C.proj : SSet.{u}))} {x : K ⟶ C.total}
  {r : Fin n → (K ⊗ Δ[1] ⟶ C.total)} {b : K ⟶ (underlying C.proj : SSet.{u})}
  {t : K ⊗ Δ[1] ⟶ C.total} (h : IsPointwiseTensorOf C.proj a x r b t)
  {𝒢 𝒞 : MorphismProperty (Colours (isOperatorCategory_homotopyIndex C))} [𝒢.RespectsIso]
  [𝒞.RespectsIso] (h₀ : 𝒢 ≤ 𝒞)
  (h₁ : 𝒢 (𝟙 (𝟙_ _)))
  (h₂ : ∀ {x x' y y' : Colours (isOperatorCategory_homotopyIndex C)} (u : x ⟶ x') (v : y ⟶ y'),
    𝒢 u → 𝒢 v → 𝒢 (u ⊗ₘ v))
  (h₃ : ∀ {x x' y y' : Colours (isOperatorCategory_homotopyIndex C)} (u : x ⟶ x') (v : y ⟶ y'),
    𝒞 u → 𝒢 v → 𝒞 (u ⊗ₘ v))

/-- The image of an arrow under a functor to the underlying infinity-category. -/
@[reducible]
def imageArrow (f : K ⟶ (underlying C.proj : SSet.{u})) {v v' : hoFunctor.obj K} (m : v ⟶ v') :
    (underlyingToColours C).obj ((hoFunctor.map f).toFunctor.obj v) ⟶
      (underlyingToColours C).obj ((hoFunctor.map f).toFunctor.obj v') :=
  (underlyingToColours C).map ((hoFunctor.map f).toFunctor.map m)

include h h₀ h₁ h₂ h₃ in
/-- **A tensor product of functors takes an arrow to a class** when all functors do, and all but one
take it to arrows by which those of the class may be multiplied. -/
theorem property_tensor_map [Quasicategory K] {v v' : hoFunctor.obj K} (m : v ⟶ v')
    (hC : ∀ i, 𝒞 (imageArrow (a i) m))
    (hG : ∀ i j, ¬ 𝒢 (imageArrow (a i) m) → ¬ 𝒢 (imageArrow (a j) m) → i = j) :
    𝒞 (imageArrow b m) := by
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  obtain ⟨v', rfl⟩ := HomotopyCategory.mk_surjective v'
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨hr, hb, ht⟩ := h
  have key : ∀ {s : K ⊗ Δ[1] ⟶ C.total} {ε : NFin.{u} _⦋1⦌},
      s ≫ C.proj = snd _ _ ≫ SSet.yonedaEquiv.symm ε → ∀ w : K _⦋0⦌,
        C.proj.app _ (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ s)) = ε := by
    intro s ε hs w
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hs, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  have hπ := fun i w => isStronglyCocartesian_edgeClass (FinPtd.rho.{u} n i)
    (MapEdge.component (r i) (hr.ι₀_proj i) (hr.ι₁_proj i) w) ((hr.isCoCartesian i).2 w)
      (key (hr.isCoCartesian i).1 w)
  have hτ := fun w => isStronglyCocartesian_edgeClass (FinPtd.fold.{u} n)
    (MapEdge.component t hb.ι₀_eq hb.ι₁_eq w) (ht.2 w) (key ht.1 w)
  have ha := fun w => IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} n)
    (edgeClass C (MapEdge.component t hb.ι₀_eq hb.ι₁_eq w))
  let π : ∀ (w : K _⦋0⦌) i, HomotopyCategory.mk (V := (truncation 2).obj C.total) (x.app _ w) ⟶
      (underlyingColour ((a i).app _ w)).1 := fun w i =>
    edgeClass C (MapEdge.component (r i) (hr.ι₀_proj i) (hr.ι₁_proj i) w)
  let τ : ∀ w : K _⦋0⦌, HomotopyCategory.mk (V := (truncation 2).obj C.total) (x.app _ w) ⟶
      (underlyingColour (b.app _ w)).1 := fun w =>
    edgeClass C (MapEdge.component t hb.ι₀_eq hb.ι₁_eq w)
  have uπ := fun w i => isUniversalArrow_of_isStronglyCocartesian (hπ i w)
  have uτ := fun w => isUniversalArrow_of_isStronglyCocartesian (hτ w)
  have sπ := fun w i => selection_of_isHomLift (π w i) (hπ i w).toIsHomLift
  have sτ := fun w => selection_of_isHomLift (τ w) (hτ w).toIsHomLift
  have nπ := fun i => (homMk_component_square (r i) (hr.ι₀_proj i) (hr.ι₁_proj i) e).symm
  have nτ := (homMk_component_square t hb.ι₀_eq hb.ι₁_eq e).symm
  by_cases hi : ∃ i, ¬ 𝒢 (imageArrow (a i) (HomotopyCategory.homMk e.toTruncated))
  · obtain ⟨i, hi⟩ := hi
    exact property_of_productArrow_of_ne (isOperatorCategory_homotopyIndex C) (ha v) (ha v')
      (uπ v) (uπ v') (sπ v) (sπ v') nπ h₁ h₂ (uτ v) (uτ v') (sτ v) (sτ v') nτ h₃ (hC i)
      fun j hj => by_contra fun hj' => hj (hG j i hj' hi)
  · exact h₀ _ (property_of_productArrow (isOperatorCategory_homotopyIndex C) (ha v) (ha v')
      (uπ v) (uπ v') (sπ v) (sπ v') nπ h₁ h₂ (uτ v) (uτ v') (sτ v) (sτ v') nτ
      fun i => by_contra fun h => hi ⟨i, h⟩)

end SatakeTheory

end
