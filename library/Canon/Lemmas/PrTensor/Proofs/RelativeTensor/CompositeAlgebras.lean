/-
Composite algebras in presentable categories that are written by Morita collages.
-/
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Restrict
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows
import Canon.Lemmas.PrTensor.Proofs.RelativeTensor.EndUniversal

/-!
# Composite algebras that are written by collages

An algebra in the finite families of locally presentable categories is composite if its restrictions
along all lines are written by Morita collages, because the relative tensor products of these are
colimits of bar constructions.

* `PrTensor.isUnderlyingBicategory_onePseudofunctor`: the locally presentable categories are the
  families with one member.
* `PrTensor.isComposite_of_lineReadings`: the result.
* `PrTensor.PointReading.isComposite`: algebras of shape `[N]` that are written by a Morita collage.
-/

universe w

open CategoryTheory Simplicial Published2.DuskinNerve InfinityCat
open ComparisonTheorems.TCPresentation hiding spine
open SSet hiding spine
open ComparisonTheorems.CompositeAlgebra (lineShape)
open BraidedDualizability.TensModel (Collage CollagePoint)

namespace PrTensor

variable {k : Type w} [Field k]

/-- The bicategory of locally presentable categories is that of the families with one member. -/
theorem isUnderlyingBicategory_onePseudofunctor :
    IsUnderlyingBicategory (PrOp2.proj k) PrOp2.onePseudofunctor where
  exists_iso := PrOp2.exists_underlying_iso k
  exists_obj_eq {Z} hZ := by
    obtain ⟨n, C⟩ := Z
    obtain rfl : n = 1 := hZ
    exact ⟨C 0, congrArg (Sigma.mk 1) (funext fun j => congrArg C (Subsingleton.elim _ _))⟩
  exists_map_eq {c d g} hg := PrOp2.exists_oneFunctor_obj_eq g <| funext fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg.2 i)
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  isActiveToOne _ := ⟨rfl, fun _ h => Option.some_ne_none _ h⟩
  bijective := PrOp2.map₂Iso_onePseudofunctor_bijective

variable {n : ℕ} {E : SSet.{w + 2}} {t : E ⟶ duskinNerve (Chains (PrOp2.{w} k) ⦋0⦌)}
  {p : E ⟶ NDelta.{w + 2} n}

/-- **Composite algebras and Morita collages.** An algebra is composite if its restrictions along
all lines are written by Morita collages. -/
theorem isComposite_of_lineReadings (hn : 1 ≤ n)
    (sq : IsPullback t p (pointedRow (PrOp2.proj k)) (NDelta.cut.{w + 2} n))
    {I : Fin n → SimplexCategory} {M : NDelta.over.{w + 2} I ⟶ E}
    (hM : IsDeltaAlg (NDelta.overProj I) p M) {X : Diagram (NDelta.over.{w + 2} I) (PrOp2.{w} k)}
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : ∀ (j : Fin n) (g : DeltaN.of.{w + 2} (lineShape j) ⟶ DeltaN.of I),
      ∃ B : Collage k (Fin 3), B.IsMoritaDiagram ∧
        Nonempty (PointReading B (X.comap (lineMap g)))) :
    DeltaAlg.IsComposite p I M :=
  isComposite_of_lineCocones hn isUnderlyingBicategory_onePseudofunctor
    (PrOp2.isSymmetricMonoidal_rowsProj k _)
    (fun _ _ => PrOp2.hasGoodRelativeTensorProducts k) sq hM hX fun j g hg =>
    let ⟨_, hB, ⟨ρ⟩⟩ := h j g
    isUniversalWithin_endCocone (X := ⟨X.comap (lineMap g)⟩) ρ hB (hg _).2

/-- **Composite algebras that are written by a collage.** An algebra of shape `[N]` that is written
by a Morita collage is composite. -/
theorem PointReading.isComposite {p : E ⟶ NDelta.{w + 2} 1}
    (sq : IsPullback t p (pointedRow (PrOp2.proj k)) (NDelta.cut.{w + 2} 1)) {N : ℕ}
    {B : Collage k (Fin (N + 1))} (hB : B.IsMoritaDiagram)
    {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)} (ρ : PointReading B X)
    {M : chainShape.{w + 2} N ⟶ E} (hM : IsDeltaAlg (NDelta.overProj _) p M)
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _) :
    DeltaAlg.IsComposite p (fun _ => ⦋N⦌) M :=
  isComposite_of_triangleCocones isUnderlyingBicategory_onePseudofunctor
    (PrOp2.isSymmetricMonoidal_rowsProj k _)
    (fun _ _ => PrOp2.hasGoodRelativeTensorProducts k) sq hM hX fun g hg => by
    obtain ⟨g, rfl⟩ : ∃ g₀ : ⦋2⦌ ⟶ ⦋N⦌, g = fun _ => g₀ :=
      ⟨g 0, funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl⟩
    exact isUniversalWithin_endCocone (X := ⟨X.comap (chainShapeMap g)⟩) (ρ.restrict g)
      (Collage.IsMoritaDiagram.restrict B hB _) (hg _).2

end PrTensor
