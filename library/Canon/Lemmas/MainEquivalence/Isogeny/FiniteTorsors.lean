import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleGroups
import Canon.Lemmas.MainEquivalence.Isogeny.FiniteDiagonalisable
import Canon.Lemmas.MainEquivalence.Isogeny.FiniteOrderLines
import Canon.Lemmas.MainEquivalence.Isogeny.IsolatedPoints

/-!
# Torsors under a finite diagonalisable group

A finite diagonalisable group has only finitely many torsors on a curve, up to isomorphism: they are
isolated points of the stack of bundles and come from one chart.

## Main results

* `SatakeTheory.MainEquivalence.exists_finite_torsors`: finitely many torsors.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement DerivedGeometry
open SatakeTheory.CoarseFunctor.Presentation
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

/-- The stack of bundles on a curve has affine diagonal. -/
theorem hasAffineDiagonal_bunStack {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasAffineDiagonal := by
  intro a b
  obtain ⟨c, m, n, h, hft⟩ := BunPoint.exists_coproduct a b
  refine ⟨c, m, n, fun f g ↦ h f g, fun ha hb ↦ ?_⟩
  have : Algebra.FiniteType k a.algebra := ha
  have : Algebra.FiniteType k b.algebra := hb
  exact BunPoint.finiteType_of_productMap hft

/-- Torsors on `X` are isomorphic if the points of the stack of bundles are. -/
theorem nonempty_hom_of_pullback {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]
    {E E' : SchemeTorsor G X} {R : CommAlgCat.{u} k} {s : X ⟶ X ⊗ (algSpec k).obj (.op R)}
    (hs : s ≫ fst X _ = 𝟙 X)
    (m : (⟨R, E'.pullback (fst X _)⟩ : BunPoint X G) ⟶ ⟨R, E.pullback (fst X _)⟩) :
    Nonempty (E ⟶ E') := by
  let a := (MapOver.ofPullback E (fst X _)).lift (MapOver.idMap E rfl) s hs
  have h : s ≫ X ◁ (algSpec k).map m.map.op ≫ fst X _ = 𝟙 X := by
    rw [whiskerLeft_fst, hs]
  exact ⟨((a.comp (m.torsor.comp (.ofPullback E' (fst X _)))).toIso h).hom⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A finite diagonalisable group has finitely many torsors** on a curve. -/
theorem exists_finite_torsors (A : Type u) [AddCommGroup A] [Finite A] :
    ∃ (n : ℕ) (ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X),
      ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X, ∃! i, Nonempty (E.Hom (ξ i)) := by
  let H := AddMonoidAlgebra k A
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := formallyUnramified_addMonoidAlgebra k A
  obtain ⟨n, c, σ, N, hc, hσ, hdet, htop, hd, hN⟩ := exists_diagonal_comatrix k A
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_addMonoidAlgebra (k := k) (A := A)
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨m, hm⟩ := TwoChartTorsor.exists_surjective_cech_of_pow_eq_one (C := C.toTwoChartCurve)
    hc hd hN
  obtain ⟨w, -, hw, -, -, hx⟩ :=
    _root_.MainEquivalence.exists_smooth_chart_of_isNormalizedIntegral hμ C hc hσ hdet htop m
  let b (E : SchemeTorsor (hopfGroup k H) X) : BunPoint X (hopfGroup k H) :=
    ⟨.of k k, E.pullback (fst X _)⟩
  have hb (E) : Nonempty (w ⟶ b E) :=
    hx (b E) (restriction C (b E)) (inferInstanceAs (IsLocalRing k))
      ((TwoChartTorsor.cohomologyLE_zero_iff hc _ _).2 (hm (restriction C (b E)).family))
  let s : X ⟶ (algSpec (.of k)).obj (.op (.of k k)) := Over.homMk X.hom
  have hs : lift (𝟙 X) s ≫ fst X _ = 𝟙 X := lift_fst _ _
  have : Algebra.FiniteType k ((bunStack X (hopfGroup k H)).p.obj w) :=
    have := hw.finitePresentation
    inferInstanceAs (Algebra.FiniteType k w.algebra)
  let Ξ := Quotient (isIsomorphicSetoid (SchemeTorsor (hopfGroup k H) X))
  have hΞ (i : Ξ) {E : SchemeTorsor (hopfGroup k H) X} (f : E ⟶ i.out) : i = ⟦E⟧ := by
    rw [← i.out_eq]
    exact Quotient.sound ⟨(asIso f).symm⟩
  have : Finite Ξ := ClassicalPrestack.finite_of_hasInfinitesimalLifting (b := fun i ↦ b i.out)
    hasAffineDiagonal_bunStack (fun _ ↦ Function.bijective_id)
    (fun i ↦ hasInfinitesimalLifting_of_formallyUnramified (b i.out)) (fun i ↦ hb i.out)
    fun i j ⟨m⟩ ↦ by
      obtain ⟨f⟩ := nonempty_hom_of_pullback hs m
      exact (hΞ i f).trans j.out_eq
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Ξ
  refine ⟨n, fun i ↦ (e.symm i).out, fun E ↦ ⟨e ⟦E⟧, ?_, fun i ⟨f⟩ ↦ ?_⟩⟩
  · obtain ⟨f⟩ := Quotient.exact (Quotient.out_eq (⟦E⟧ : Ξ))
    exact ⟨f.inv ≫ eqToHom (congrArg Quotient.out (e.symm_apply_apply _).symm)⟩
  · exact e.symm_apply_eq.1 (hΞ _ f)

end SatakeTheory.MainEquivalence

end
