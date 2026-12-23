import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ExtendedForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SingledOut
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.EqualForms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.InverseLattices

/-!
# Isolated loops

A covector of the parameters of a versal bundle may have the values of a covector at the source of a
modification.  If the Higgs field of the latter singles out the loop of the modification, then this
is the only modification, in the closure of an orbit, with the covector of the parameters.

## Main results

* `SatakeTheory.HeckeSlices.exists_eq_of_range_windowPoint_subset`
* `SatakeTheory.HeckeSlices.HasModifiedValues.exists_eq_mul`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open LanglandsTheory (loopTranslation)
open SatakeTheory.Transforms (schemePoints)
open scoped LaurentSeries

namespace SatakeTheory.HeckeSlices

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N : ℕ} {l m : Λ →+ ℤ}

/-- **The loops over a field in the closure of an orbit.** -/
theorem exists_eq_of_range_windowPoint_subset [Algebra.FiniteType k H] (hH : IsReductive k H)
    {F : Type u} [i : CommRing F] [Algebra k F] (hF : IsField F) {g : LoopGroup k H F}
    (hg : HasLevel ρ N g) (hl : T.IsDominant l) (hm : T.grassmannianPoint m ∈ T.arcOrbit l)
    (h : Set.range (windowPoint hg) ⊆ ρ.schubertVariety T N m) :
    ∃ n, T.IsDominant n ∧ T.DominanceLE n l ∧ ∃ a b : ArcGroup k H F,
      g = ArcGroup.toLoopGroup k H F a * loopTranslation T n F * ArcGroup.toLoopGroup k H F b := by
  obtain ⟨i, rfl⟩ : ∃ i' : Field F, i'.toCommRing = i := ⟨hF.toField, rfl⟩
  have h₁ : ρ.schubertVariety T N m = ρ.schubertVariety T N l := by
    simp only [MatrixRealisation.schubertVariety, MatrixRealisation.schubertPoints,
      LanglandsSatake.arcOrbit_eq_of_mem T hm]
  rw [h₁, range_subset_iff_of_field] at h
  have hne : (ρ.schubertPoints T N l).Nonempty := closure_nonempty_iff.1 ⟨_, h⟩
  obtain ⟨s, hs, h₂⟩ := ρ.exists_finset_schubertVariety_eq hH T hl hne
  obtain ⟨n, hn, h₃⟩ := Set.mem_iUnion₂.1 (h₂.subset h)
  exact ⟨n, ((hs n).1 hn).1, ((hs n).1 hn).2, (range_windowPoint_subset_cell_iff T hg hH).1
    ((range_subset_iff_of_field _).2 h₃)⟩

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {L : StackLine (bunStack X (hopfGroup k H))}
  {c : FramedPoint hV hs (squareRootGerbeProj L)} {T}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **Isolated loops**: a modification has the covector of the parameters of one that is singled out
by its Higgs field only if the loops differ by an arc. -/
theorem HasModifiedValues.exists_eq_mul (hc : c.IsVersal (2 * N)) {K : Type u} [CommRing K]
    [Algebra k K] {θ : tangentSpace k H K⸨X⸩ →+ K} {g : LoopGroup k H K} (hθ : T.SinglesOut l θ g)
    {y : (schemePoints (testScheme (BunPoint.algebra
      ((squareRootGerbeProj L).obj c.point)))).obj} (hy : IsField y.1) (j : K →ₐ[k] y.1)
    {ξ : Covector y} {M₁ M₂ : Modification y.1 (oneTuple c.position)
      (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
    {η₁ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₁.source)}
    {η₂ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₂.source)}
    (H₁ : HasModifiedValues c.frame ξ η₁) (H₂ : HasModifiedValues c.frame ξ η₂)
    (h₁ : testHom (CommAlgCat.ofHom M₁.map) = y.2) (h₂ : testHom (CommAlgCat.ofHom M₂.map) = y.2)
    (hg : HasLevel ρ N (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g))
    {τ₁ : discOver k y.1 ⟶ M₁.source.tot}
    (hτ₁ : IsLoopFrame c.frame M₁ (pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g) τ₁)
    (hj : ∀ v : tangentSpace k H K⸨X⸩, pointForm hV hs (le_preimage_paramTuple c.le_preimage M₁.map)
      hτ₁.comp_proj η₁ (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v))
    {γ : LoopGroup k H y.1} (hγ : HasLevel ρ N γ) {τ₂ : discOver k y.1 ⟶ M₂.source.tot}
    (hτ₂ : IsLoopFrame c.frame M₂ γ τ₂) (hm : T.IsDominant m) (hml : T.DominanceLE m l)
    {a b : ArcGroup k H y.1} (h : γ = ArcGroup.toLoopGroup k H y.1 a * loopTranslation T m y.1 *
      ArcGroup.toLoopGroup k H y.1 b) :
    ∃ z, γ = pointsMap k H (LaurentSeries.mapCoeffAlgHom j) g * ArcGroup.toLoopGroup k H y.1 z := by
  exact hθ.exists_eq_mul_of_forall hy j (isHiggsForm_pointForm _ _ _ hτ₁.comp_proj η₁)
    (isHiggsForm_pointForm _ _ _ hτ₂.comp_proj η₂) hj hm hml h (CoarseFunctor.laurentConst y.1).hom
    (H₁.pointForm_eq hc H₂ h₁ h₂ hg hγ hτ₁ hτ₂)

end SatakeTheory.HeckeSlices

end
