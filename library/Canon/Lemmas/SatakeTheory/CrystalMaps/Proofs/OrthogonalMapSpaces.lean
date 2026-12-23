import Canon.InfinityCat.LeftOrthogonal
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DiscreteFunctors

/-!
# Functors on mapping spaces into a coconnective part

Let a functor of stable infinity-categories preserve suspensions and be bijective on the morphisms
from an object `M` to a class of objects that is closed under loops and whose loops receive no
morphisms from `M`.  Then the mapping spaces from `M` to the class and those of the images are
discrete, so the functor is a homotopy equivalence on them.

## Main results

* `SatakeTheory.isHomotopyEquivalence_mapSpaceMap_of_leftOrthogonal`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- Mapping spaces to an object are discrete when a class of loops receives no morphisms. -/
theorem exists_filler_mapSpace_of_orthogonal {C : SSet.{u}} (hC : IsStableCategory C)
    {𝒦 : Set (C _⦋0⦌)} (hloop : ∀ y ∈ 𝒦, ∀ w, InfinityCat.IsSuspension C w y → w ∈ 𝒦)
    {M N w : C _⦋0⦌} (hM : ∀ y ∈ 𝒦, Subsingleton (hoObj M ⟶ hoObj y)) (hw : w ∈ 𝒦)
    (hN : InfinityCat.IsSuspension C w N) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ C.mapSpace M N) :
    ∃ σ : Δ[n + 2] ⟶ C.mapSpace M N, ∂Δ[n + 2].ι ≫ σ = β :=
  LanglandsTheory.exists_filler_mapSpace_of_loop hC hN
    (fun m => arrowsFill_of_orthogonal hC hloop (exists_isSuspension_to hC) hM hw m) n β

variable {C D : SSet.{u}} (hC : IsStableCategory C) (hD : IsStableCategory D) {F : C ⟶ D}
  (hF : ∀ {x y}, InfinityCat.IsSuspension C x y →
    InfinityCat.IsSuspension D (F.app _ x) (F.app _ y))
  {𝒩 : Set (C _⦋0⦌)} (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension C N' N → N' ∈ 𝒩)
  {M : C _⦋0⦌} (hM : M ∈ leftOrthogonal C 𝒩)
  (h : ∀ N ∈ 𝒩, Function.Bijective ((mapHomotopyCategory ((truncation 2).map F)).map :
    (HomotopyCategory.mk (V := (truncation 2).obj C) M ⟶ HomotopyCategory.mk N) → _))

include hC hD hF hloop hM h in
/-- **Functors that are bijective on the morphisms to a coconnective part** are homotopy
equivalences on the mapping spaces. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_leftOrthogonal {N : C _⦋0⦌} (hN : N ∈ 𝒩) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F M N) := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨w, hw⟩ := exists_isSuspension_to hC N
  refine isHomotopyEquivalence_mapSpaceMap_of_discrete F
    (exists_filler_mapSpace_of_orthogonal hC (𝒦 := {w | ∃ y ∈ 𝒩, InfinityCat.IsSuspension C w y})
      (fun y ⟨z, hz, hy⟩ w hw => ⟨y, hloop _ _ hz hy, hw⟩) (fun y ⟨z, hz, hy⟩ => hM z hz y hy)
        ⟨N, hN, hw⟩ hw)
    (exists_filler_mapSpace_of_orthogonal hD (𝒦 := {w | ∃ z ∈ 𝒩, ∃ y,
      InfinityCat.IsSuspension C y z ∧ Nonempty (hoObj w ≅ hoObj (F.app _ y))}) ?_ ?_
        ⟨N, hN, w, hw, ⟨Iso.refl _⟩⟩ (hF hw)) (h N hN)
  · rintro v ⟨z, hz, y, hy, hv⟩ v' hv'
    obtain ⟨y', hy'⟩ := exists_isSuspension_to hC y
    exact ⟨y, hloop _ _ hz hy, y', hy',
      (nonempty_iso_iff_of_isSuspension hD hv' (hF hy')).2 hv⟩
  · rintro v ⟨z, hz, y, hy, ⟨i⟩⟩
    have : Subsingleton (HomotopyCategory.mk (V := (truncation 2).obj C) M ⟶ .mk y) := hM z hz y hy
    have : Subsingleton (hoObj (F.app _ M) ⟶ hoObj (F.app _ y)) :=
      (Equiv.ofBijective _ (h y (hloop _ _ hz hy))).symm.subsingleton
    exact ((Iso.refl _).homCongr i).subsingleton

end SatakeTheory
