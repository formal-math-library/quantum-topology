import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.MemberCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ValueActions
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice

/-!
# Isolated covectors of a family along the curve

Let the covectors of a half-twisted crystal with a point of the curve as a parameter be constant
along the curve.  If a chart isolates the covectors over the constants of its restrictions to points
of the curve, it isolates all covectors of the family.

## Main result

* `SatakeTheory.MainEquivalence.exists_isolates_of_atConstant`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.Transforms LanglandsSpectral
  SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {a : (squareRootGerbe L).obj} {n : ℕ}
  (S : SliceChart (squareRootGerbe L) a n) (c : Fin n → k) (I : Finset (Fin n))
  {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))} {K : Type u} [CommRing K]
  [IsNoetherianRing K] [Algebra k K]
  {β : K →ₐ[k] End ((onGerbeProd L _).obj N)}

/-- **A chart isolates the covectors of a family** along the curve if it isolates those of its
members. -/
theorem exists_isolates_of_atConstant
    (hβ : ∀ ⦃x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (ζ : Covector x),
      IsCovectorOf β ζ → ζ.IsIsotropic ∧ ∃ ξ : Covector x.fst,
        ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
          (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
            ζ.toFun g D = ξ.toFun g.fst D)
    (h : ∀ (p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
      {γ : K →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L p)).obj N))},
      (∀ s, ∃ f : N ⟶ N, (onGerbeProd L _).map f = β s ∧ (onGerbe L).map ((StableHomotopy.map
        (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
          (atConstant L p)).map f) = γ s) →
        ∀ ⦃x : (squareRootGerbe L).obj⦄ (ξ : Covector x), IsConstantCovectorOf γ ξ →
          S.Isolates c I ξ)
    ⦃x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (ζ : Covector x)
    (hζ : IsCovectorOf β ζ) : ∃ ξ : Covector x.fst, S.Isolates c I ξ ∧
      ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
        (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
          ζ.toFun g D = ξ.toFun g.fst D := by
  obtain ⟨-, ξ, hξ⟩ := hβ ζ hζ
  refine ⟨ξ, fun g h₁ h₂ h₃ l => ?_, hξ⟩
  let G := squareRootGerbe L
  have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have := S.smooth
  have hG : G.HasFibreProducts := hasFibreProducts_squareRootGerbe_bunStack L
  have key (P : MvPolynomial (Fin n) (G.p.obj S.point))
      (hP : ∀ (y : G.obj) (m : S.point ⟶ y) (ξ' : Covector y), S.Isolates c I ξ' →
        (∀ P : MvPolynomial (Fin n) (G.p.obj S.point),
          P.eval₂ (G.p.map g).hom.toRingHom (ξ.coordinates S.coordinates g) = 0 →
            P.eval₂ (G.p.map m).hom.toRingHom (ξ'.coordinates S.coordinates m) = 0) →
          P.eval₂ (G.p.map m).hom.toRingHom (ξ'.coordinates S.coordinates m) = 0) :
      P.eval₂ (G.p.map g).hom.toRingHom (ξ.coordinates S.coordinates g) = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_isConstantCovectorOf_member hG S.hasInfinitesimalLifting
      (ULift.up 0) hβ hζ hξ S.coordinates g hne
    obtain ⟨γ, hγ⟩ := exists_atConstantAction p β
    obtain ⟨e, he⟩ := exists_iso_atConstant hγ
    obtain ⟨y, m, ξ', hξ', h₄, h₅⟩ := hp e he
    exact h₄ (hP y m ξ' (h p hγ ξ' hξ') h₅)
  have h₆ (y : G.obj) (m : S.point ⟶ y) (ξ' : Covector y) (hi : S.Isolates c I ξ')
      (hr : ∀ P : MvPolynomial (Fin n) (G.p.obj S.point),
        P.eval₂ (G.p.map g).hom.toRingHom (ξ.coordinates S.coordinates g) = 0 →
          P.eval₂ (G.p.map m).hom.toRingHom (ξ'.coordinates S.coordinates m) = 0) :=
    hi m (fun l hl => by simpa using hr (.C (S.coordinates.coord l)) (by simpa using h₁ l hl))
      (fun l hl => by
        simpa [sub_eq_zero] using hr (.X l - .C (algebraMap k _ (c l)))
          (by simpa [sub_eq_zero] using h₂ l hl))
      (fun l hl hl' => by simpa using hr (.X l) (by simpa using h₃ l hl hl')) l
  refine ⟨?_, fun hl => ?_⟩
  · simpa using key (.C (S.coordinates.coord l)) fun y m ξ' hi hr => by
      simpa using (h₆ y m ξ' hi hr).1
  · simpa using key (.X l) fun y m ξ' hi hr => by simpa using (h₆ y m ξ' hi hr).2 hl

end SatakeTheory.MainEquivalence

end
