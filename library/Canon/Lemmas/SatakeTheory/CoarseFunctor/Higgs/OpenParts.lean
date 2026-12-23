import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.CoweightHensel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveOpens

/-!
# Open parts of a curve over a field

A non-empty open part of a curve over an algebraically closed field contains the complement of
finitely many points.  It contains the disc around a point if it contains the point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_graphsComplement_lift`
* `SatakeTheory.CoarseFunctor.left_disc_mem`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HopfAlgebra ClassicalLanglands
open LanglandsStatement
open scoped PowerSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- An open set that contains the centre of the disc contains the disc. -/
theorem left_disc_mem {F : Type u} [Field F] [Algebra k F] {Y : Over (Spec (CommRingCat.of k))}
    {W : Y.left.Opens} (e : discOver k F ⟶ Y) (h : ∀ p, (testHom (R := .of k F⟦X⟧) (R' := .of k F)
      (CommAlgCat.ofHom (constantAlgHom k F)) ≫ e).left p ∈ W) (q : (discOver k F).left) :
    e.left q ∈ W := by
  let U : TopologicalSpace.Opens (PrimeSpectrum F⟦X⟧) := e.left ⁻¹ᵁ W
  have : IsLocalHom (PowerSeries.constantCoeff (R := F)) :=
    ⟨fun f hf ↦ PowerSeries.isUnit_iff_constantCoeff.2 hf⟩
  have h1 : IsLocalRing.closedPoint F⟦X⟧ ∈ U := by
    rw [← IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff (R := F))]
    exact h (IsLocalRing.closedPoint F)
  exact ((IsLocalRing.closedPoint_mem_iff U).1 h1).ge trivial

/-- The image of a localisation is open. -/
theorem isOpenImmersion_localization {B : CommAlgCat.{u} k} (a : B) :
    IsOpenImmersion (testHom (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k B (Localization.Away a)))).left :=
  inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away a)))))

variable {X : Over (Spec (CommRingCat.of k))} {F : Type u} [Field F] [Algebra k F]

/-- There are finitely many points on the graphs over a field. -/
theorem finite_setOf_notMem_graphsComplementOpens {J : Type u} [Fintype J] [IsSeparated X.hom]
    (z : J → (testScheme (.of k F) ⟶ X)) : {p | p ∉ graphsComplementOpens z}.Finite := by
  have : Finite (testScheme (.of k F)).left := inferInstanceAs (Finite (PrimeSpectrum F))
  refine (Set.finite_iUnion fun i ↦ Set.finite_range (pullback.lift (z i).left (𝟙 _)
    ((Over.w (z i)).trans (Category.id_comp _).symm) : (testScheme (.of k F)).left ⟶
      pullback X.hom (testScheme (.of k F)).hom)).subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq, mem_graphsComplementOpens] at hp
  push Not at hp
  exact Set.mem_iUnion.2 hp

/-- A non-empty open part of the curve over an algebraically closed field contains the complement of
finitely many points. -/
theorem exists_graphsComplement_lift [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [IsAlgClosed F]
    {T : Over (Spec (CommRingCat.of k))} [Nonempty T.left] (i : T ⟶ X ⊗ testScheme (.of k F))
    [IsOpenImmersion i.left] :
    ∃ (J : Type u) (_ : Fintype J) (z : J → (testScheme (.of k F) ⟶ X))
      (l : graphsComplement z ⟶ T), l ≫ i = graphsComplementι z := by
  obtain ⟨J, _, z, hz⟩ : ∃ (J : Type u) (_ : Fintype J) (z : J → (testScheme (.of k F) ⟶ X)),
      graphsComplementOpens z ≤ i.left.opensRange :=
    exists_graphsComplementOpens_le i.left.opensRange ⟨i.left (Classical.arbitrary _), ⟨_, rfl⟩⟩
  have hr : Set.range (graphsComplementι z).left ⊆ Set.range i.left := by
    rintro _ ⟨y, rfl⟩
    exact hz y.2
  exact ⟨J, _, z, Over.homMk (IsOpenImmersion.lift i.left (graphsComplementι z).left hr) (by
    rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

end SatakeTheory.CoarseFunctor

end
