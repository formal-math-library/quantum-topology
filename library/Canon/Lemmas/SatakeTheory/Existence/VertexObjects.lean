import Canon.Lemmas.InfinityCat.ActiveArrows
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.SatakeTheory.GivenTransport.TupleObjects

/-!
# Objects of a correspondence family over a tuple

The objects of a correspondence family over a tuple are the sections on the points over it, and
equivalent sections are isomorphic objects over the identity.

## Main results

* `SatakeTheory.exists_toFamily_eq`: objects are sections.
* `SatakeTheory.exists_iso_of_areNaturallyEquivalent`: equivalent objects are isomorphic.
-/

universe u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Equivalent objects over an object** of the base are isomorphic over its identity. -/
theorem exists_iso_of_areNaturallyEquivalent {O : Type u} [Category.{0} O] {E K L : SSet.{u}}
    [Quasicategory E] {p : E ⟶ nerve O} {c : O} {F : L ⟶ E}
    (hF : F ≫ p = SSet.const (nerveEquiv.symm c)) {s t : K ⟶ L} (h : AreNaturallyEquivalent s t)
    (x : K _⦋0⦌) {y z : E _⦋0⦌} (hy : F.app _ (s.app _ x) = y) (hz : F.app _ (t.app _ x) = z) :
    ∃ e : HomotopyCategory.mk y ≅ HomotopyCategory.mk z,
      (indexFunctor p).IsHomLift (𝟙 c) e.hom := by
  subst hy hz
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hF' : ∀ k, InfinityCat.IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ F))) := fun k =>
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map F)
      (SSet.yonedaEquiv_comp _ _).symm ((hH k).map F)
  have h₀' : ι₀ ≫ H ≫ F = s ≫ F := by rw [← Category.assoc, h₀]
  have h₁' : ι₁ ≫ H ≫ F = t ≫ F := by rw [← Category.assoc, h₁]
  have := (MapEdge.isInvertibleTransformation_iff_at (H ≫ F) h₀' h₁' x).1 (hF' x)
  refine ⟨@asIso _ _ _ _ _ this, isHomLift_homMk p _ (𝟙 c) ?_⟩
  have e : (H ≫ F) ≫ p = SSet.const (nerveEquiv.symm c) :=
    (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) hF).trans (SSet.comp_const _ _))
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·) e))).trans (component_const_nerve c x))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- **Objects over a tuple are sections over it.** -/
theorem exists_toFamily_eq {x : (correspondenceFamily ω β p) _⦋0⦌}
    (hx : (correspondenceFamily.proj ω β p).app _ x = (σ₀ : (nerve O) _⦋0⦌)) :
    ∃ v, (toFamily ω β p σ₀).app _ v = x := by
  obtain ⟨σ, s, hs⟩ := x
  obtain rfl : σ = σ₀ := hx
  let g : Fin (0 + 1) →o LevelTriple 0 :=
    OrderHom.const _ ⟨(0, 0, OrderDual.toDual 0), le_rfl, le_rfl⟩
  have hs' := hs.restrict ω β p (OrderHom.const (Fin 1) 0)
  have e : partsMap ω σ (g.comp ⟨fun t => t.1.2.1, fun _ _ h => h.2.1⟩) = 𝟙 _ :=
    (congrArg (partsMap ω σ) (OrderHom.ext _ _ (funext fun _ => Subtype.ext
      (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        (Subsingleton.elim (α := Fin 1) _ _)))))).trans partsMap_id
  refine ⟨SSet.yonedaEquiv (valueSimplex ω β p σ hs' g), ?_⟩
  rw [object_eq_constantChain hs]
  refine (toFamily_valueSimplex ω β p σ hs' g (by rwa [e, Category.id_comp])).trans ?_
  refine CorrespondenceSimplex.ext ω β p rfl ?_
  exact (congrArg (· ≫ _) e).trans rfl

variable (ω β p σ₀) in
/-- The sections over a tuple are objects over it. -/
theorem toFamily_proj : toFamily ω β p σ₀ ≫ correspondenceFamily.proj ω β p =
    SSet.const (σ₀ : (nerve O) _⦋0⦌) :=
  (congrArg (· ≫ _) (Subcomplex.lift_ι (toFamily ω β p σ₀) range_toFamily_le)).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (toFibre ω β p σ₀ ≫ ·) (fibre_ι_comp _ _)).trans
      (SSet.comp_const _ _)))

end SatakeTheory

end
