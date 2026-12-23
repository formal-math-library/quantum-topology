import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TupleCharts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SectionCharts
import Canon.Lemmas.MainEquivalence.Levels.ProductLifting

/-!
# Charts with versal sections at fixed and at moving points

Through each bundle over an algebraically closed field with a square root of a given line there is a
chart with a versal section on the disc at a given point of the curve, and one for the bundle with
a point of the curve that moves.

## Main results

* `SatakeTheory.MainEquivalence.PointSection.IsVersal.staysVersal`: charts changed by loops.
* `SatakeTheory.MainEquivalence.exists_fixedChart`: the point fixed.
* `SatakeTheory.MainEquivalence.exists_movingChart`: the point moving.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.PuncturedDiscData (testHom_comp)
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {ρ : MatrixRealisation k H} {N m : ℕ}

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- An affine open lies in itself. -/
theorem le_preimage_openPoint : ⊤ ≤ (openPoint hV).left ⁻¹ᵁ V :=
  fun (y : Spec Γ(X.left, V)) _ => hV.range_fromSpec.le ⟨y, rfl⟩

omit [CharZero k] in
variable {hV hs} in
/-- **Charts with a versal section** stay versal if they are changed by loops. -/
theorem PointSection.IsVersal.staysVersal [Algebra.Smooth k H]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {C : CommAlgCat.{u} k} [Algebra.FormallySmooth k C] {ν : testScheme C ⟶ X}
    {hν : ⊤ ≤ ν.left ⁻¹ᵁ V} {P : SquareRootPoint L} {η : C ⟶ P.point.algebra}
    {σ : PointSection P.point (pointUnder ν (Under.mk η))} (hσ : σ.IsVersal hν hV hs m)
    (hm : 2 * N ≤ m) : StaysVersal ρ N σ hV hs fun _ _ => hν trivial :=
  fun _ hg _ _ _ h hc => (hσ.hasRelativeLifting hm hg h.formallySmooth hc).of_productMap

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) (hm : m ≠ 0)
  {w₀ : SquareRootPoint L} {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  (e : w₀.point.algebra ≅ .of k K)

include hG hm e

/-- **Charts with a versal section at a fixed point.** -/
theorem exists_fixedChart {p : testScheme (.of k k) ⟶ X} (hp : ⊤ ≤ p.left ⁻¹ᵁ V) :
    ∃ (P : SquareRootPoint L) (_ : P ⟶ w₀) (σ : PointSection P.point
      (pointUnder p (Under.mk (CommAlgCat.ofHom (Algebra.ofId k P.point.algebra))))),
      Algebra.Smooth k P.point.algebra ∧ (squareRootGerbe L).HasInfinitesimalLifting P ∧
        σ.IsVersal hp hV hs m := by
  obtain ⟨P, u, η, σ, -, h₁, h₂, hσ⟩ := exists_versalChart hV hs hG hp hm e
    (CommAlgCat.ofHom (Algebra.ofId k w₀.point.algebra))
  obtain rfl : η = CommAlgCat.ofHom (Algebra.ofId k P.point.algebra) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact ⟨P, u, σ, h₁, HasRelativeLifting.hasInfinitesimalLifting (W := squareRootGerbe L) h₂, hσ⟩

/-- **Charts with a versal section at a moving point.** -/
theorem exists_movingChart {x : testScheme w₀.point.algebra ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V) :
    ∃ (P : SquareRootPoint L) (u : P ⟶ w₀) (η : .of k Γ(X.left, V) ⟶ P.point.algebra)
      (σ : PointSection P.point (pointUnder (openPoint hV) (Under.mk η))),
      testHom u.point.map ≫ pointUnder (openPoint hV) (Under.mk η) = x ∧
        Algebra.Smooth k P.point.algebra ∧
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting
          (rootWithPoint P (pointUnder (openPoint hV) (Under.mk η))) ∧
        σ.IsVersal (le_preimage_openPoint hV) hV hs m := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have : IsOpenImmersion (openPoint hV).left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := smooth_of_isOpenImmersion (openPoint hV)
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨c, rfl⟩ := exists_factor_of_isOpenImmersion (openPoint hV) x (by
    rintro _ ⟨y, rfl⟩
    exact hV.range_fromSpec.ge (hx trivial))
  obtain ⟨c, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective c
  obtain ⟨P, u, η, σ, h, h₁, h₂, hσ⟩ := exists_versalChart hV hs hG (le_preimage_openPoint hV) hm e
    c.unop
  let v : (pointsStack X (Labels.{u} 0)).obj := ⟨.of k Γ(X.left, V), fun _ => openPoint hV⟩
  have hv : (pointsStack X (Labels.{u} 0)).HasInfinitesimalLifting v :=
    (hasInfinitesimalLifting_of_isOpenImmersion (openPoint hV)).of_iso (pointsIso X (Labels.{u} 0))
  let n : v ⟶ (rootWithPoint P (pointUnder (openPoint hV) (Under.mk η))).snd :=
    CategoryOfElements.homMk _ _ η rfl
  refine ⟨P, u, η, σ, ?_, h₁, ?_, hσ⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ openPoint hV)
      ((testHom_comp η u.point.map).symm.trans (congrArg testHom h)))
  · exact HasRelativeLifting.hasInfinitesimalLifting_prod (n := n)
      ((Category.comp_id η).symm ▸ h₂ : HasRelativeLifting (W := squareRootGerbe L) (η ≫ 𝟙 _)) hv

end SatakeTheory.MainEquivalence

end
