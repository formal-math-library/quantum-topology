import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TupleBounds
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleDimension
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TuplePower
import Canon.Lemmas.SatakeTheory.Values.Proofs.ChartBounds
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts

/-!
# The dimension of charts of the tuples of a colour

A smooth variety that maps to a smooth scheme with finitely many rational points over each rational
point has at most the dimension of the scheme.  So the charts of the tuples of points of a curve
have at most one dimension for each label, and a crystal on the tuples without homology in positive
degrees at the points over fields has the bound at charts.

## Main results

* `SatakeTheory.le_of_hasFiniteRationalFibres`: charts of smooth schemes.
* `SatakeTheory.hasChartBound_of_fieldPoints`: crystals on tuples.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- **Smooth varieties that map quasi-finitely to a smooth scheme** have at most its dimension. -/
theorem le_of_hasFiniteRationalFibres {V : Over (Spec (CommRingCat.of k))} {d : ℕ}
    [SmoothOfRelativeDimension d V.hom] {z : CrystalPoint (schemePrestack V)}
    [Algebra.Smooth k z.alg] [IsDomain z.alg]
    (hfin : HasFiniteRationalFibres (schemePrestack V) z.pt) {e : ℕ}
    (he : ringKrullDim z.alg = e) : e ≤ d := by
  have := SmoothOfRelativeDimension.smooth d V.hom
  obtain ⟨z, rfl⟩ := exists_ofReductionPoint_eq z inferInstance
  let A : CommAlgCat.{u} k := z.1.obj
  have hA : Algebra.Smooth k A := ‹_›
  have hA' : IsDomain A := ‹_›
  obtain ⟨g, w, c, f, hg, hloc, hs, hd, ho, -, ⟨φ⟩⟩ := exists_localisation_domain_chart (U := ⊤)
    (z := z) (fun _ _ => trivial) ⟨⊥, (Ideal.isPrime_bot : (⊥ : Ideal A).IsPrime)⟩
  let L : CommAlgCat.{u} k := w.1.obj
  let _ : Algebra A L := f.1.hom.hom.toRingHom.toAlgebra
  have : IsLocalization.Away g L := hloc
  have hg0 : g ≠ 0 := fun h => hg (h ▸ zero_mem _)
  have hL : ringKrullDim L = e := (ringKrullDim_eq_of_ringEquiv (IsLocalization.algEquiv
    (Submonoid.powers g) (Localization.Away g) L).toRingEquiv).symm.trans
      ((ringKrullDim_away (k := k) A hg0).trans he)
  have : Epi ((ofReductionPoint V).map f).alg := epi_of_isLocalization_away _ g hloc
  have : Algebra.FiniteType k ((ofReductionPoint V).obj w).alg := w.1.2
  have : Algebra.FiniteType k ((ofReductionPoint V).obj c).alg := c.1.2
  have h := ringKrullDim_le_of_finite_rationalFibres ((ofReductionPoint V).map φ).alg.hom
    (finite_rationalFibre ((ofReductionPoint V).map f) ((ofReductionPoint V).map φ) hfin)
  have h' : (e : WithBot ℕ∞) ≤ d :=
    hL.symm.trans_le (h.trans_eq (ringKrullDim_eq_of_isOpenImmersion c))
  exact_mod_cast h'

variable {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] {c : FactorisationColour.{u + 1}}

instance smoothOfRelativeDimension_clusterScheme :
    SmoothOfRelativeDimension (c.size + 1) (clusterScheme X c).hom := by
  have h := smoothOfRelativeDimension_power (X := X) (ULift.{u} c.Label)
  rw [show Nat.card (ULift.{u} c.Label) = c.size + 1 by simp] at h
  exact smoothOfRelativeDimension_comp _ _

/-- **Charts of the tuples of a colour** have at most one dimension for each label. -/
theorem le_size_of_hasFiniteRationalFibres {w : CrystalPoint (ofFunctor (colourTuples X c))}
    [Algebra.Smooth k w.alg] [IsDomain w.alg] (hfin : HasFiniteRationalFibres _ w.pt) {e : ℕ}
    (he : ringKrullDim w.alg = e) : e ≤ c.size + 1 := by
  have := isIso_clusterTuple X c
  let z := (mapPoints (ofFunctorMap (inv (clusterTuple X c)))).obj w
  have : Algebra.Smooth k z.alg := ‹_›
  have : IsDomain z.alg := ‹_›
  have e' : (ofFunctorMap (clusterTuple X c)).obj z.pt = w.pt := Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (clusterTuple X c)) _) _))
  exact le_of_hasFiniteRationalFibres (z := z)
    (hasFiniteRationalFibres_of_obj (ofFunctorMap (clusterTuple X c)) (e' ▸ hfin)) he

/-- **A crystal on the tuples of a colour** without homology in positive degrees at the points over
fields has the bound at charts by the number of labels. -/
theorem hasChartBound_of_fieldPoints
    {F : (QCoh (ofFunctor (colourTuples X c)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ w : CrystalPoint (ofFunctor (colourTuples X c)), IsField w.alg → ∀ n : ℤ, 0 < n → ∀ i,
      ((valueTuple _ F (dgPoint w)).obj i).toDGModule.HomologyVanishes n) :
    HasChartBound (ofFunctor (colourTuples X c)) (c.size + 1) F := fun d y hy n hn => by
  obtain ⟨w, -, hs, hd, hfin, hdim, hv⟩ := exists_point_of_chart hy
  have h := le_size_of_hasFiniteRationalFibres hfin hdim
  have := Algebra.FiniteType.isNoetherianRing k w.alg
  exact hv F n (homologyVanishes_of_fieldPoints F (fun v _ => hF v) (by lia : (0 : ℤ) < n))

end SatakeTheory

end
