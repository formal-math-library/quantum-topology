import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ExtendedModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IsolatedLoops

/-!
# Isolated modifications

A covector of the parameters of a versal bundle may have the values of a covector at the source of a
modification, over all larger fields.  If the Higgs field of the latter singles out the loop of the
modification, then this is the only modification, in the closure of an orbit, with the covector of
the parameters.

## Main definitions and results

* `SatakeTheory.HeckeSlices.HasExtendedValues`: a covector of the parameters has the values of one at
  the source of a modification, over all larger fields.
* `SatakeTheory.HeckeSlices.HasExtendedValues.map_modificationClass_eq`: the uniqueness.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms (schemePoints)
open scoped LaurentSeries

namespace SatakeTheory.HeckeSlices

section Definition

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  (σ : DiscFrame hV hs hx P)

/-- A covector of the parameters has the values of a covector at the source of a modification,
**over all larger algebras**. -/
def HasExtendedValues {y : (schemePoints (testScheme R)).obj} (ξ : Covector y)
    {M : Modification y.1 (oneTuple x) P}
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)) : Prop :=
  ∀ ⦃z⦄ (e : y ⟶ z) ⦃ξ' : Covector z⦄, ξ.IsExtension e ξ' →
    ∀ ⦃M' : Modification z.1 (oneTuple x) P⦄ (h : e.1.hom.comp M.map = M'.map)
      (m : MapOver (X ◁ testHom e.1) M'.source M.source),
      M'.off.hom ≫ m.hom = (offMap (oneTuple x) P h).hom ≫ M.off.hom →
      ∀ ⦃η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint z.1 M'.source)⦄,
        η.IsExtension (bunHom _ m) η' → HasModifiedValues σ ξ' η'

omit [IsAlgClosed k] in
/-- The parameters of modifications over larger algebras. -/
theorem testHom_eq_of_hom {y z : (schemePoints (testScheme R)).obj} (e : y ⟶ z) {f : R →ₐ[k] y.1}
    (hf : testHom (CommAlgCat.ofHom f) = y.2) {f' : R →ₐ[k] z.1} (h : e.1.hom.comp f = f') :
    testHom (CommAlgCat.ofHom f') = z.2 := by
  subst h
  exact (testHom_comp (CommAlgCat.ofHom f) e.1).trans ((congrArg (testHom e.1 ≫ ·) hf).trans e.2)

end Definition

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l m : Λ →+ ℤ}
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {L : StackLine (bunStack X (hopfGroup k H))}
  {c : FramedPoint hV hs (squareRootGerbeProj L)}

/-- **Isolated modifications**: a modification with the covector of the parameters of one that is
singled out by its Higgs field has the same class. -/
theorem HasExtendedValues.map_modificationClass_eq (hH : IsReductive k H) (hc : c.IsVersal (2 * N))
    {y z : (schemePoints (testScheme (BunPoint.algebra
      ((squareRootGerbeProj L).obj c.point)))).obj} (hy : IsField y.1)
    (hy' : letI := hy.toField; IsAlgClosed y.1) (hz : IsField z.1) (e : y ⟶ z) {ξ : Covector y}
    {M : Modification y.1 (oneTuple c.position)
      (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)}
    (hξ : HasExtendedValues c.frame ξ η) (hM : testHom (CommAlgCat.ofHom M.map) = y.2)
    {g : LoopGroup k H y.1} (hg : HasLevel ρ N g) {τ : discOver k y.1 ⟶ M.source.tot}
    (hτ : IsLoopFrame c.frame M g τ)
    (hθ : T.SinglesOut l (pointForm hV hs (le_preimage_paramTuple c.le_preimage M.map)
      hτ.comp_proj η) g)
    (hl : T.IsDominant l) (hm : T.grassmannianPoint m ∈ T.arcOrbit l) {ξ' : Covector z}
    (he : ξ.IsExtension e ξ') {M' : Modification z.1 (oneTuple c.position)
      (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
    (hM' : testHom (CommAlgCat.ofHom M'.map) = z.2)
    {η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint z.1 M'.source)}
    (h' : HasModifiedValues c.frame ξ' η') {γ : LoopGroup k H z.1} (hγ : HasLevel ρ N γ)
    (hγ' : modificationClass c.frame M' = loopTorsorClass k H z.1 γ)
    (h : Set.range (windowPoint hγ) ⊆ ρ.schubertVariety T N m) :
    (torsorGrassmannian (hopfGroup k H)).map e.1 (modificationClass c.frame M) =
      modificationClass c.frame M' := by
  obtain ⟨M₁, hp, n, τ₁, hτ₁, η₁, hn, hη₁, hform⟩ := hτ.exists_extension hH hy hy' η e.1
  obtain ⟨τ', hτ'⟩ := (exists_isLoopFrame_iff _ _).2 hγ'
  obtain ⟨r, hr, hle, a, b, hab⟩ := exists_eq_of_range_windowPoint_subset T hH hz hγ hl hm h
  obtain ⟨w, hw⟩ := (hξ e he hp n hn hη₁).exists_eq_mul hc hθ hz e.1.hom h'
    (testHom_eq_of_hom e hM hp) hM' (hg.map e.1.hom) hτ₁ hform hγ hτ' hr hle hab
  rw [hγ', hw, loopTorsorClass_mul, (exists_isLoopFrame_iff _ _).1 ⟨τ, hτ⟩]
  exact OneLabel.map_loopTorsorClass e.1 g

end SatakeTheory.HeckeSlices

end
