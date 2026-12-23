import Canon.Lemmas.SatakeTheory.HeckeSlices.DominantLifts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.MovedPoints

/-!
# Modifications with the same covector of the parameters

If a covector of the parameters of a versal bundle has the values of covectors at the sources of two
modifications, then the residue forms of these agree, in the frame of the bundle, on the
deformations of the frame and of the point of the curve.

## Main results

* `SatakeTheory.HeckeSlices.HasModifiedValues.pointForm_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms (schemePoints universalHom)
open scoped LaurentSeries

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s}

omit [IsAlgClosed k] in
/-- The map of algebras of a point of an affine scheme. -/
theorem universalHom_fst {R : CommAlgCat.{u} k} {y : (schemePoints (testScheme R)).obj}
    {q : R ⟶ y.1} (h : testHom q = y.2) : (universalHom y).1 = q :=
  testHom_injective (((Category.comp_id _).symm.trans (universalHom y).2).trans h.symm)

section Class

variable {R K : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {σ : DiscFrame hV hs hx P}

/-- Modifications of constant class along a deformation of the parameters. -/
theorem exists_constant_modification {M : Modification K (oneTuple x) P} {g : LoopGroup k H K}
    (hg : modificationClass σ M = loopTorsorClass k H K g) {d : R ⟶ dual K}
    (hd : d ≫ dualπ K = CommAlgCat.ofHom M.map) :
    ∃ M' : Modification (dual K) (oneTuple x) P, CommAlgCat.ofHom M'.map = d ∧
      modificationClass σ M' = loopTorsorClass k H (dual K)
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g) ∧
      ∃ (hp : (dualπ K).hom.comp M'.map = M.map)
        (n : MapOver (X ◁ testHom (dualπ K)) M.source M'.source),
        M.off.hom ≫ n.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom := by
  obtain ⟨M', hM', h⟩ := exists_modificationClass_eq σ d.hom
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g)
  refine ⟨M', CommAlgCat.hom_ext hM', h, ?_⟩
  obtain ⟨hp, n, hn⟩ := isPush_of_map_modificationClass σ (M := M') (M' := M) (dualπ K)
    (by rw [hM']; exact congrArg CommAlgCat.Hom.hom hd) (by
      rw [h, ← OneLabel.map_loopTorsorClass, ← hg, ← comp_apply, ← Functor.map_comp, dualι_dualπ,
        CategoryTheory.Functor.map_id]
      rfl)
  exact ⟨hp, n, hn⟩

/-- Modifications with the same covector of the parameters have the same values on a deformation of
the parameters, which may be given by residue forms. -/
theorem HasModifiedValues.eq_of_deformation {y : (schemePoints (testScheme R)).obj}
    {ξ : Covector y} {M₁ M₂ : Modification y.1 (oneTuple x) P}
    {η₁ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₁.source)}
    {η₂ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₂.source)}
    (H₁ : HasModifiedValues σ ξ η₁) (H₂ : HasModifiedValues σ ξ η₂)
    (h₁ : testHom (CommAlgCat.ofHom M₁.map) = y.2) (h₂ : testHom (CommAlgCat.ofHom M₂.map) = y.2)
    {g₁ g₂ : LoopGroup k H y.1} (hg₁ : modificationClass σ M₁ = loopTorsorClass k H y.1 g₁)
    (hg₂ : modificationClass σ M₂ = loopTorsorClass k H y.1 g₂) {d : R ⟶ dual y.1}
    (hd : d ≫ dualπ y.1 = (universalHom y).1) {a₁ a₂ : y.1}
    (key₁ : ∀ {M' : Modification (dual y.1) (oneTuple x) P}, CommAlgCat.ofHom M'.map = d →
      modificationClass σ M' = loopTorsorClass k H (dual y.1)
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι y.1).hom) g₁) →
      ∀ (hp : (dualπ y.1).hom.comp M'.map = M₁.map)
        (n : MapOver (X ◁ testHom (dualπ y.1)) M₁.source M'.source),
        M₁.off.hom ≫ n.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom →
          deformationValue η₁ n = a₁)
    (key₂ : ∀ {M' : Modification (dual y.1) (oneTuple x) P}, CommAlgCat.ofHom M'.map = d →
      modificationClass σ M' = loopTorsorClass k H (dual y.1)
        (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι y.1).hom) g₂) →
      ∀ (hp : (dualπ y.1).hom.comp M'.map = M₂.map)
        (n : MapOver (X ◁ testHom (dualπ y.1)) M₂.source M'.source),
        M₂.off.hom ≫ n.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom →
          deformationValue η₂ n = a₂) : a₁ = a₂ := by
  obtain ⟨M₁', hM₁, hc₁, hp₁, n₁, hn₁⟩ :=
    exists_constant_modification hg₁ (hd.trans (universalHom_fst h₁))
  obtain ⟨M₂', hM₂, hc₂, hp₂, n₂, hn₂⟩ :=
    exists_constant_modification hg₂ (hd.trans (universalHom_fst h₂))
  rw [← key₁ hM₁ hc₁ hp₁ n₁ hn₁, ← key₂ hM₂ hc₂ hp₂ n₂ hn₂]
  exact (H₁ (universalHom y) hd hM₁ (by rw [hc₁, hg₁, OneLabel.map_loopTorsorClass]) hp₁ n₁
    hn₁).symm.trans (H₂ (universalHom y) hd hM₂
      (by rw [hc₂, hg₂, OneLabel.map_loopTorsorClass]) hp₂ n₂ hn₂)

end Class

variable [CharZero k] {L : StackLine (bunStack X (hopfGroup k H))}
  {c : FramedPoint hV hs (squareRootGerbeProj L)} {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Modifications with the same covector of the parameters** have the same residue form in the
frame of the versal bundle. -/
theorem HasModifiedValues.pointForm_eq (hc : c.IsVersal (2 * N))
    {y : (schemePoints (testScheme (BunPoint.algebra
      ((squareRootGerbeProj L).obj c.point)))).obj} {ξ : Covector y}
    {M₁ M₂ : Modification y.1 (oneTuple c.position)
      (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
    {η₁ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₁.source)}
    {η₂ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M₂.source)}
    (H₁ : HasModifiedValues c.frame ξ η₁) (H₂ : HasModifiedValues c.frame ξ η₂)
    (h₁ : testHom (CommAlgCat.ofHom M₁.map) = y.2) (h₂ : testHom (CommAlgCat.ofHom M₂.map) = y.2)
    {g₁ g₂ : LoopGroup k H y.1} (hg₁ : HasLevel ρ N g₁) (hg₂ : HasLevel ρ N g₂)
    {τ₁ : discOver k y.1 ⟶ M₁.source.tot} {τ₂ : discOver k y.1 ⟶ M₂.source.tot}
    (hτ₁ : IsLoopFrame c.frame M₁ g₁ τ₁) (hτ₂ : IsLoopFrame c.frame M₂ g₂ τ₂)
    (v : tangentSpace k H (y.1 : Type u)⸨X⸩) (a : y.1) :
    pointForm hV hs (le_preimage_paramTuple c.le_preimage M₁.map) hτ₁.comp_proj η₁
        (tangentAdjoint g₁⁻¹ (v - (CoarseFunctor.laurentConst y.1).hom a •
          velocity (LaurentSeries.derivationT k y.1) g₁)) =
      pointForm hV hs (le_preimage_paramTuple c.le_preimage M₂.map) hτ₂.comp_proj η₂
        (tangentAdjoint g₂⁻¹ (v - (CoarseFunctor.laurentConst y.1).hom a •
          velocity (LaurentSeries.derivationT k y.1) g₂)) := by
  have key := hc.exists_moved (ρ := ρ) (K := y.1) (universalHom y).1 v a
  obtain ⟨d, hd, h⟩ := key
  exact H₁.eq_of_deformation H₂ h₁ h₂ ((exists_isLoopFrame_iff _ _).1 ⟨τ₁, hτ₁⟩)
    ((exists_isLoopFrame_iff _ _).1 ⟨τ₂, hτ₂⟩) hd
    (fun h₃ h₄ hp n hn ↦ h (universalHom_fst h₁).symm hg₁ hτ₁ h₃ h₄ hp n hn η₁)
    (fun h₃ h₄ hp n hn ↦ h (universalHom_fst h₂).symm hg₂ hτ₂ h₃ h₄ hp n hn η₂)

end SatakeTheory.HeckeSlices

end
