import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetLevels
import Canon.Lemmas.SatakeTheory.Existence.QuotientGroups

/-!
# The quotients of the lattice ambients by jets of higher order

The jets of every order from `2 * N` on act on the lattice ambient of level `N` through their
truncations.  Truncation and the inclusions of the levels give maps between the quotients.

## Main definitions

* `SatakeTheory.OneLabel.jetsOnWindows`: the actions.
* `SatakeTheory.OneLabel.truncateQuotient`, `SatakeTheory.OneLabel.includeQuotient`: the maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {l m n : ℕ}

theorem TruncatedDisc.truncate_truncate {R : Type u} [CommRing R] (h : l ≤ m) (h' : m ≤ n)
    (a : TruncatedDisc R n) : truncate h (truncate h' a) = truncate (h.trans h') a :=
  ext_coeff fun i hi => by
    rw [coeff_truncate h hi, coeff_truncate h' (hi.trans_le h), coeff_truncate _ hi]

namespace DiscJet

theorem truncate_truncate {R : Type u} [CommRing R] [Algebra k R] (h : l ≤ m) (h' : m ≤ n)
    (g : DiscJet k H R n) : truncate h (truncate h' g) = truncate (h.trans h') g :=
  DiscJet.ext (Units.ext (TruncatedDisc.truncate_truncate h h' _))
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
      TruncatedDisc.truncate_truncate h h' _)))

variable (k H) in
/-- The truncation of jets, naturally in the algebra. -/
def truncation (h : m ≤ n) : functor k H n ⟶ functor k H m where
  app _ := GrpCat.ofHom (truncate h)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun g => truncate_map h f.hom g)

end DiscJet

variable (ρ : MatrixRealisation k H) (N : ℕ)

/-- The action of the jets of an order at least `2 * N` on the lattice ambient of level `N`. -/
abbrev jetsOnWindows (hm : 2 * N ≤ m) : ActedFunctor (DiscJet.functor k H m) :=
  (ρ.discJetPoints N).comap (DiscJet.truncation k H hm)

/-- The map from the quotient by jets of higher order. -/
def truncateQuotient (hm : 2 * N ≤ m) (h : m ≤ n) :
    (ClassicalPrestack.quotient (jetsOnWindows ρ N (hm.trans h))).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (jetsOnWindows ρ N hm)).toBasedCategory :=
  ClassicalPrestack.quotientMapOver (DiscJet.truncation k H h) (𝟙 _) fun R g x =>
    congrArg (fun g => (ρ.discJetPoints N).act R g x) (DiscJet.truncate_truncate hm h g).symm

/-- The map of the quotients of one level and the next. -/
def includeQuotient (hm : 2 * (N + 1) ≤ m) :
    (ClassicalPrestack.quotient (jetsOnWindows ρ N (m := m) (by omega))).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (jetsOnWindows ρ (N + 1) hm)).toBasedCategory :=
  ClassicalPrestack.quotientMapOver (𝟙 _)
    ((Scheme.schemePoints (.of k)).map (ρ.ambientInclusion N k)) fun R g x =>
      ((ρ.discJetPoints_act_ambientInclusion N (DiscJet.truncate hm g) x).trans
        (congrArg (fun g => (ρ.discJetPoints N).act R g x ≫ ρ.ambientInclusion N k)
          (DiscJet.truncate_truncate _ hm g))).symm

end SatakeTheory.OneLabel

end
