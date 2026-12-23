import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal
import Canon.Lemmas.SatakeTheory.Existence.FinalHomotopy

/-!
# Final arrows and universal arrows of fibres

Let `F` be a map over the nerve of a category.  In the homotopy categories an arrow over an identity
from a value of `F` is final exactly when it is universal for the map of fibres.  So final arrows
exist where the map of fibres has a right adjoint.

## Main results

* `SatakeTheory.isFinalFrom_iff_isHomUniversal`
* `SatakeTheory.exists_isFinalFrom_of_adjunction`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {D : Type u} [Category.{v} D] {M N : SSet.{max u v}} {q : N ⟶ nerve D} {F : M ⟶ N}
  {p : M ⟶ nerve D} (hF : F ≫ q = p) [InnerFibration q] [InnerFibration p]

/-- **Final arrows over an identity are universal arrows of the fibre.** -/
theorem isFinalFrom_iff_isHomUniversal {s : (nerve D) _⦋0⦌}
    {a : (fibre p s : SSet.{max u v}) _⦋0⦌} {y : (fibre q s : SSet.{max u v}) _⦋0⦌}
    (c : Edge ((fibreMap F hF s).app _ a) y) :
    IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map F))
        (nerveEquiv s) (a := HomotopyCategory.mk a.1) (y := HomotopyCategory.mk y.1)
        (HomotopyCategory.homMk (c.map (fibre q s).ι).toTruncated) ↔
      IsHomUniversal (fibreMap F hF s) c := by
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre q s
  have := quasicategory_fibre p s
  have := isEquivalence_fibreToFiber q s
  have := isEquivalence_fibreToFiber p s
  let I := mapHomotopyCategory ((truncation 2).map (fibre q s).ι)
  let J := mapHomotopyCategory ((truncation 2).map (fibre p s).ι)
  have key : ∀ {x : (fibre p s : SSet.{max u v}) _⦋0⦌} (f : HomotopyCategory.mk
      (V := (truncation 2).obj (fibre p s : SSet.{max u v})) x ⟶ HomotopyCategory.mk a)
      (δ : HomotopyCategory.mk (V := (truncation 2).obj (fibre q s : SSet.{max u v}))
        ((fibreMap F hF s).app _ x) ⟶ HomotopyCategory.mk y),
      (mapHomotopyCategory ((truncation 2).map (fibreMap F hF s))).map f ≫
          HomotopyCategory.homMk c.toTruncated = δ ↔
        (mapHomotopyCategory ((truncation 2).map F)).map (J.map f) ≫
          HomotopyCategory.homMk (c.map (fibre q s).ι).toTruncated = I.map δ := fun f δ => by
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    exact ⟨fun h => (I.map_comp _ _).symm.trans (congrArg I.map h), fun h =>
      (fibreToFiber q s).map_injective (Functor.Fiber.hom_ext ((I.map_comp
        (HomotopyCategory.homMk (f.map (fibreMap F hF s)).toTruncated)
        (HomotopyCategory.homMk c.toTruncated)).trans h))⟩
  have hJ : ∀ {x : (fibre p s : SSet.{max u v}) _⦋0⦌} (f : HomotopyCategory.mk
      (V := (truncation 2).obj (fibre p s : SSet.{max u v})) x ⟶ HomotopyCategory.mk a),
      (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) (J.map f) := fun f =>
    ((fibreToFiber p s).map f).2
  have hI : ∀ {x : (fibre q s : SSet.{max u v}) _⦋0⦌} (f : HomotopyCategory.mk
      (V := (truncation 2).obj (fibre q s : SSet.{max u v})) x ⟶ HomotopyCategory.mk y),
      (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s)) (I.map f) := fun f =>
    ((fibreToFiber q s).map f).2
  refine ⟨fun hc x => ⟨fun f f' h => ?_, fun δ => ?_⟩, fun hc =>
    ⟨hI (HomotopyCategory.homMk c.toTruncated), fun b d hd => ?_⟩⟩
  · refine (fibreToFiber p s).map_injective (Functor.Fiber.hom_ext ?_)
    exact (hc.existsUnique _ (hI _)).unique ⟨hJ f, (key f _).1 rfl⟩ ⟨hJ f', (key f' _).1 h.symm⟩
  · obtain ⟨ψ, ⟨hψ, hψc⟩, -⟩ := hc.existsUnique (b := HomotopyCategory.mk x.1) _ (hI δ)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ψ
    obtain ⟨f, rfl⟩ := exists_fibre_edge p s e
    exact ⟨HomotopyCategory.homMk f.toTruncated, (key _ δ).2 hψc⟩
  · obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq d
    have hb : b ∈ (fibre p s).obj _ := (vertex_mem_fibre_iff _ _ _).2 (by
      subst hF
      exact nerveEquiv.injective (@IsHomLift.domain_eq _ _ _ _ (indexFunctor q) _ _ _ _
        (𝟙 (nerveEquiv s)) (HomotopyCategory.homMk d.toTruncated) hd))
    obtain ⟨d', hd'⟩ := @exists_fibre_edge _ _ _ q s ((fibreMap F hF s).app _ ⟨b, hb⟩) y d hd
    obtain rfl := hd'
    obtain ⟨f, hf⟩ := (hc ⟨b, hb⟩).2 (HomotopyCategory.homMk d'.toTruncated)
    refine ⟨J.map f, ⟨hJ f, (key f _).1 hf⟩, fun ψ ⟨hψ, hψc⟩ => ?_⟩
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ψ
    obtain ⟨e', rfl⟩ := @exists_fibre_edge _ _ _ p s ⟨b, hb⟩ a e hψ
    exact congrArg J.map ((hc ⟨b, hb⟩).1 (a₁ := HomotopyCategory.homMk e'.toTruncated)
      (((key (HomotopyCategory.homMk e'.toTruncated)
        (HomotopyCategory.homMk d'.toTruncated)).2 hψc).trans hf.symm))

/-- **Right adjoints on a fibre give final arrows** to all objects over it. -/
theorem exists_isFinalFrom_of_adjunction {s : (nerve D) _⦋0⦌}
    [hM : Quasicategory (fibre p s : SSet.{max u v})]
    [hN : Quasicategory (fibre q s : SSet.{max u v})]
    {R : (⟨fibre q s, hN⟩ : SSet.QCat.{max u v}) ⟶ ⟨fibre p s, hM⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F hF s)) R)
    {y : ((truncation 2).obj N).HomotopyCategory} (hy : (indexFunctor q).obj y = nerveEquiv s) :
    ∃ (a : ((truncation 2).obj M).HomotopyCategory)
      (c : (mapHomotopyCategory ((truncation 2).map F)).obj a ⟶ y),
      IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHomotopyCategory ((truncation 2).map F))
        (nerveEquiv s) c := by
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  let y' : (fibre q s : SSet.{max u v}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective hy)⟩
  refine ⟨_, _, (isFinalFrom_iff_isHomUniversal hF (y := y')
    (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y')).2 fun x => ?_⟩
  have h := (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x)
    (HomotopyCategory.mk y')).symm.bijective
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_)) h
  exact (adj.homotopyCategoryAdjunction.homEquiv_counit (X := HomotopyCategory.mk x)
    (Y := HomotopyCategory.mk y') (g := g)).symm

end SatakeTheory
end
