import Canon.Lemmas.LanglandsTheory.Hecke.KeepsUniversal
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Existence
import Canon.Lemmas.SatakeTheory.Existence.OperationSquares
import Canon.Lemmas.SatakeTheory.Existence.PairedUniversal

/-!
# Universal values of tensor products of sections

Let two sections on the points over the parts of a chain of operators be given, the first one
coCartesian along a map of parts and the second one with a universal value there.  By the projection
formula their tensor product position by position has a universal value there.

## Main result

* `SatakeTheory.isUniversalOver_valueHom_tensor`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory InfinityCat.PointwiseTensor

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hq : IsCoCartesianFamily p) (τ : PointwiseTensor p)
  {z : partPoints ω σ ⟶ Limits.pullback p p}
  (h₁ : IsCorrespondenceSection ω β p σ (z ≫ pullback.fst p p))
  (h₂ : IsCorrespondenceSection ω β p σ (z ≫ pullback.snd p p))
  (ht : IsCorrespondenceSection ω β p σ (z ≫ τ.map))
  {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)

include hq h₁ h₂ in
/-- **Tensor products have universal values** where one factor is coCartesian and the other one has
a universal value, by the projection formula. -/
theorem isUniversalOver_valueHom_tensor [Quasicategory (B ⊗ NFin.{w})]
    (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
    (hP : Hecke.KeepsProjection hq h.target h.target_base)
    (hflat : IsUniversalArrow (PartSections.index ω β p x) (h.valueHom h₁))
    (hu : IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y)
      (h.pullFunctor p) ((SubOperation.toFinPtd σ).map f) (𝟙 _) (h.valueHom h₂)) :
    IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y)
      (h.pullFunctor p) ((SubOperation.toFinPtd σ).map f) (𝟙 _) (h.valueHom ht) := by
  have hb : z ≫ pairsProj p = partPoints.base ω β σ := (Category.assoc _ _ _).symm.trans h₁.1
  have op : ∀ {α d₁ d}, IsOperation p (pairsProj p) α τ.pair d₁ d →
      IsOperation p (partPoints.base ω β σ) α (z ≫ τ.pair) (z ≫ d₁) (z ▷ Δ[1] ≫ d) := fun hd =>
    hb ▸ hd.precomp z
  have hd₀ := (op τ.isOperation_first).start_comp
  have hc₀ : ∀ e : (partPoints ω σ) _⦋1⦌, SubOperation.IsLevelEdge
      ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e) →
        IsCoCartesianEdge p ((z ≫ τ.pair).app _ e) := fun e he =>
    τ.isCoCartesianEdge_pair _ (h₁.2 e he) (h₂.2 e he)
  have su : ∀ {α d₁ d} (hd : IsOperation p (pairsProj p) α τ.pair d₁ d)
      (hs : IsCorrespondenceSection ω β p σ (z ≫ d₁)) (x : SubOperation π σ),
      (PartSections.index ω β p x).IsStronglyCocartesian (α.app ((SubOperation.toFinPtd σ).obj x))
        (operationHom hd₀ hc₀ (op hd) hs x) := fun hd hs x =>
    (isUniversalArrow_operationHom hd₀ hc₀ (op hd) hs hq x).isStronglyCocartesian
      (isHomLift_operationHom hd₀ hc₀ (op hd) hs x)
  exact isUniversalOver_tensor (isOperatorCategory_sectionsIndex hq _)
    (isOperatorCategory_sectionsIndex hq _) (sectionsOperatorMap hq h.target h.target_base)
    (fun u hu W => hP u hu W) hy (su τ.isOperation_first h₁ x) (su τ.isOperation_second h₂ x)
    (su τ.isOperation_product ht x) (su τ.isOperation_first h₁ y) (su τ.isOperation_second h₂ y)
    (su τ.isOperation_product ht y) (isHomLift_startHom h hd₀ hc₀)
    (startHom_comp h hd₀ hc₀ (op τ.isOperation_first) h₁)
    (startHom_comp h hd₀ hc₀ (op τ.isOperation_second) h₂)
    (startHom_comp h hd₀ hc₀ (op τ.isOperation_product) ht) hflat (h.isHomLift_valueHom h₂) hu
    (h.isHomLift_valueHom ht)

end SatakeTheory

end
