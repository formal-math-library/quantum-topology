import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientBound
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.PuncturedBundle
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SectionHomology
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# The coefficients along the sections that are not zero

The sections of a line of large degree form a vector bundle of large rank. If the coefficient of a
crystal at the section zero vanishes, its coefficients along all other sections have no maps to
complexes from the base, in low degrees.

## Main results

* `MainEquivalence.isLE_coefficient`: upper bounds of coefficients.
* `MainEquivalence.TypePush.eq_zero_of_isZero_zero`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Bound

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X P M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {j : P ⟶ (Spec (.of H)).asOver (Spec (.of k))} [IsMonHom j]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **The coefficients of a crystal** that is bounded above are bounded by the dimension of the
atlas. -/
theorem isLE_coefficient (hG : HopfAlgebra.IsReductive k H) (D : CoefficientDatum π j L)
    [Algebra.Smooth k D.type.algebra] {b : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))] {n : ℕ}
    {y : Fin n → b.right.algebra} (h : BunUnipotent.IsFreeExtension b.hom.map y)
    {F : StableHomotopy (isStableCategory_halfTwisted L)} {a : ℤ}
    (hF : (halfTwistedTStructure hG L).le a F) : ((D.coefficient b).obj F).IsLE (a + n) := by
  let τ : b.right.algebra ≅ (squareRootGerbe L).p.obj (D.point.obj b) :=
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.mapIso (D.iso.app b).symm
  exact isLE_directImage (p := b.hom.map ≫ D.toPoint b)
    (h.of_iso (Iso.refl _) τ (Category.id_comp _))
    (isLE_exponentialTwist _ (isLE_chartComplex hG L hF (D.point.obj b)))

end Bound

/-- Complexes on a vector bundle that vanish at zero and whose homology is their value at zero. -/
theorem eq_zero_of_isZero_derivedPullback {R A : CommAlgCat.{u} k} [Algebra.Smooth k R]
    [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ} {x : Fin n → A} (hx : BunUnipotent.IsFreeExtension p x)
    {z : A ⟶ R} {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : ∀ N : DerivedCategory (ModuleCat.{u} (differentialOperators k R)),
      Function.Bijective ((derivedPullback z.hom).map : (K ⟶ (derivedPullback p.hom).obj N) → _))
    (h₀ : Limits.IsZero ((derivedPullback z.hom).obj K)) {a l : ℤ} (ha : K.IsLE a)
    {N : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (hN : N.IsGE 0)
    (hl : a + l < n - 1)
    (φ : (derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))).obj K ⟶
      (derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))).obj
        (((derivedPullback p.hom).obj N)⟦l⟧)) : φ = 0 := by
  obtain ⟨f, rfl⟩ := (bijective_map_unimodularCover_of_isFreeExtension hx hN ha hl).surjective φ
  suffices f = 0 by rw [this]; exact Functor.map_zero _ _ _
  rw [← cancel_mono (((derivedPullback p.hom).commShiftIso l).inv.app N), Limits.zero_comp]
  exact (hK (N⟦l⟧)).injective (h₀.eq_of_src _ _)

variable {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {c : Contraction P} {c' : Contraction M} (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
  {V V₀ : BunPoint X M} (t : TypePush c' V V₀)
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')

include hc' hc hψ₀ in
/-- **Coefficients that vanish at the section zero** have no maps to complexes from the base where
the section is not zero, in low degrees. -/
theorem TypePush.eq_zero_of_isZero_zero (h : t.IsPullbackFunction c ψ ψ₀)
    [Algebra.Smooth k V.algebra] {b : BundlesOfType X π V} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {m : ℓ ⟶ ⟨V.algebra, t.line⟩} (hm : IsUniversalSection m t.sec)
    {f₀ : V₀.algebra ⟶ ℓ.algebra} (hf₀ : f₀ ≫ m.map = t.base)
    {z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ} (hmz : m ≫ z = 𝟙 ℓ)
    {s₀ : SectionOfLine ℓ.torsor} (hz : z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun)
    {n : ℕ} {x : Fin n → V.algebra} (hx : BunUnipotent.IsFreeExtension m.map x)
    {F : StableHomotopy (isStableCategory_halfTwisted L)} {a l : ℤ}
    (ha : (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F).IsLE a)
    (h₀ : Limits.IsZero ((derivedPullback z.map.hom).obj
      (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)))
    {N : DerivedCategory (ModuleCat.{u} (differentialOperators k ℓ.algebra))} (hN : N.IsGE 0)
    (hl : a + l < n - 1)
    (φ : (derivedPullback (IsScalarTower.toAlgHom k V.algebra (UnimodularCover x))).obj
        (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F) ⟶
      (derivedPullback (IsScalarTower.toAlgHom k V.algebra (UnimodularCover x))).obj
        (((derivedPullback m.map.hom).obj N)⟦l⟧)) : φ = 0 :=
  eq_zero_of_isZero_derivedPullback hx
    (t.bijective_map_zero i hc' hc hψ₀ hψ h hb hs hm hf₀ hmz hz F) h₀ ha hN hl φ

end MainEquivalence

end
