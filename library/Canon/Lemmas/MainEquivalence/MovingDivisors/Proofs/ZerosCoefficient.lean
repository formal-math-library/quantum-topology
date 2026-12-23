import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Push.HasUniversalPush
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.TupleSheaves
import Canon.MainEquivalence.OrderedZeros

/-!
# Coefficients at the zeros of sections of lines

Let `V₀` be a bundle for `M`. A section of a line has a type, the bundle for `M` whose push along
the section is `V₀`. A symmetric sheaf on tuples of points is the coefficient of a crystal if it is,
at the zeros of such a section, the coefficient for its type. It depends on the order of the zeros
and the coefficient does not, so this means a universal invariant arrow. The coefficient is known up
to a line. Once the zeros are ordered, a power of it is that of a product of lines at the zeros.

## Main definition

* `MainEquivalence.IsZerosCoefficient`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement SatakeTheory
open SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass)
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j) {V₀ : BunPoint X M} {ι : Type u}
  [Fintype ι]

/-- A symmetric sheaf on tuples of points is **the coefficient of `F` at the zeros of sections**,
shifted by `n`: over the ordered zeros of a section for which `V₀` is the push of `V`, it has a
universal invariant arrow to the coefficient for the bundles of type `V`, times a line that is the
product of `l₀` at the zeros, up to a class of finite order. The push of `V` by `c₁` has a universal
bundle. -/
def IsZerosCoefficient (c : Contraction P) (c' c₁ : Contraction M)
    (ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra) (N : TupleSheaf X ι)
    (F : StableHomotopy (isStableCategory_halfTwisted L)) (n : ℤ)
    (l₀ : SheafClasses ((schemeDeRham k).obj X)) : Prop :=
  ∀ {V : BunPoint X M} [IsDomain V.algebra] [Algebra.Smooth k V.algebra] (t : TypePush c' V V₀)
    (_ : t.HasUniversalPush π c₁) {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (_ : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X π V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (_ : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {d : ℕ} {x : Fin d → b.right.algebra}
    (_ : BunUnipotent.IsFreeExtension b.hom.map x)
    {T : Over (Spec (.of k))} [Smooth T.hom] {p : T ⟶ (algSpec (.of k)).obj (op V.algebra)}
    {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)} (h : t.sec.IsOrderedZeros p y a),
    ∃ (l : (SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op V.algebra))))ˣ)
      (e : (N.restrict h.comp_mul h.comp_zero).obj ⟶
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((hoTensor l.val).obj ((moduleCrystal k V.algebra).obj
            ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦n⟧)))),
      (∃ m ≠ 0, pullbackClass ((schemeDeRham k).map p) l.val ^ m =
          (∏ i, pullbackClass ((schemeDeRham k).map (y i)) l₀) ^ m) ∧
        IsUniversalInvariant
          (fun _ : Unit => quotientArrows h.comp_proj (N.restrict h.comp_mul h.comp_zero))
          fun _ => e

end MainEquivalence

end
