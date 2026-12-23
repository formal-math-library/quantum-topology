import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionCharts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.LanglandsTheory.UnitSection.LocusDimension
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.PositionBounds
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SimpleCharts

/-!
# Perverse crystals attain their bounds at a position

A crystal on the local Hecke space of one point that is perverse on the Grassmannian of one point
and on the affine Grassmannian at every rational point vanishes above `-⟨2ρ, l⟩` at the points of
position `l`.  If it is not zero, it does not vanish in this degree for some `l` at the points over
the generic point of the curve: with values strictly below the bound it has no maps to itself.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.homologyVanishes_of_strictBound`: strictly bounded values vanish;
* `SatakeTheory.exists_topPosition`: the bound is attained.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat CommDGAlgCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.UnitAssociative

namespace SatakeTheory

/-- The empty locus and the whole are cut out by the unit. -/
theorem cutOut_univ {k : Type u} [Field k] (W : ClassicalPrestack k) :
    Kashiwara.CutOut W {b | Subsingleton (W.p.obj b)} Set.univ := fun a _ =>
  ⟨{1}, fun b φ _ => ⟨by
    simp only [Finset.mem_singleton, forall_eq, map_one, Set.mem_ofPred_eq]
    exact subsingleton_iff_zero_eq_one.symm.trans eq_comm, by simp⟩⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **A crystal perverse on the Grassmannian whose values lie strictly below the bound of
perversity is zero.** -/
theorem homologyVanishes_of_strictBound [IsAlgClosed k] (hp : IsShiftedPerverse M hM)
    (hbound : ∀ (a : (grassmannianGerbe k H X 0).obj),
      IsDomain ((grassmannianGerbe k H X 0).p.obj a) →
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a) →
      HasFiniteRationalFibres _ a → ∀ (e : ℕ),
      ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e →
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
          ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
            SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
              ∀ φ : a ⟶ ClassicalPrestack.classicalPointAt y,
                Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom →
                ∀ n : ℤ, -(e : ℤ) < n → ∀ i,
                  ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
                    ).toDGModule.HomologyVanishes n)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨N, hN, hperv⟩ := hp
  have hshift : ∀ z m, (∀ i, ((Prestack.valueTuple _ N z).obj i).toDGModule.HomologyVanishes m) ↔
      ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) z).obj i
        ).toDGModule.HomologyVanishes (m + 1) := fun z m => by
    have h := valueVanishes_iff_of_isShift _ (perverseShift 0) hN z m
    unfold ValueVanishes at h
    rw [tupleOf_sectionValue, tupleOf_sectionValue] at h
    rwa [show m - perverseShift 0 = m + 1 by simp [perverseShift]] at h
  have hall := Kashiwara.CutOut.homologyVanishes_of_leftOrthogonal (cutOut_univ _) N hperv.1
    (fun a ha hft hfin e he R hR z hz _ φ hφ j hj => (hshift z j).2
      (hbound a ha hft hfin e he R hR z hz φ hφ (j + 1) (by omega))) y trivial (n - 1)
  simpa using (hshift y (n - 1)).1 hall

/-- **At the points over a rational point of the curve the values lie strictly below the bound of
perversity on the curve.** -/
theorem homologyVanishes_of_model_isAt [IsAlgClosed k] {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hF : fibreRestriction M hM x ∈ perverseCoconnective (grassmannianGerbeAt x))
    {a : (grassmannianGerbe k H X 0).obj} [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (hfin : HasFiniteRationalFibres _ a) {e : ℕ}
    (he : ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (φ : a ⟶ ClassicalPrestack.classicalPointAt y)
    (hφ : Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom)
    (hx : RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y)) {n : ℤ}
    (hn : -(e : ℤ) < n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  have ha := UnitSection.isAt_of_injective φ hφ hx
  let A : (grassmannianGerbeAt (H := H) x).obj := ⟨a, ha⟩
  let b : (grassmannianGerbeAt (H := H) x).obj := ⟨ClassicalPrestack.classicalPointAt y, hx⟩
  let Φ : A ⟶ b := ObjectProperty.homMk φ
  have hb : IsField ((grassmannianGerbeAt x).p.obj b) := isField_classicalPointAt hR hy
  have : IsDomain ((grassmannianGerbeAt x).p.obj A) :=
    inferInstanceAs (IsDomain ((grassmannianGerbe k H X 0).p.obj a))
  have : Algebra.FiniteType k ((grassmannianGerbeAt x).p.obj A) :=
    inferInstanceAs (Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a))
  have hfin' : HasFiniteRationalFibres (grassmannianGerbeAt x) A := fun c hc => by
    have := hfin c.obj hc
    exact Finite.of_injective (β := {f // ∃ φ : a ⟶ c.obj, (grassmannianGerbe k H X 0).p.map φ = f})
      (fun f => ⟨f.1, let ⟨ψ, hψ⟩ := f.2; ⟨ψ.hom, hψ⟩⟩)
      fun f g h => Subtype.ext (Subtype.mk.inj h)
  obtain ⟨S, z, ψ, χ, hS, hz, hψ⟩ := exists_fieldDGPoint hb
  have hv := forall_homologyVanishes_of_model (fibreRestriction M hM x) 0
    (fun d z hz n hn => hF d z hz n (by simpa [excludedDegrees] using hn)) hfin' he hS hz (Φ ≫ ψ)
    (by rw [(grassmannianGerbeAt x).p.map_comp]; exact hψ.comp hφ) (n := n) (by omega)
  have hv' := (valueVanishes_fibreRestriction_iff M hM x z n).1 (by
    unfold ValueVanishes
    rwa [tupleOf_sectionValue])
  unfold ValueVanishes at hv'
  rw [tupleOf_sectionValue] at hv'
  exact (forall_homologyVanishes_iff_of_classicalHom (grassmannianRestriction M hM) hS hR
    ((algebra_dgPointsMap _ z).trans hz) hy
    (eqToHom (classicalPointAt_dgPointsMap (grassmannianGerbeAt.inclusion x) z) ≫ χ.hom) n).1 hv'

/-- A crystal that is simple perverse at a rational point has a value that is not zero. -/
theorem exists_value_of_isSimplePerverse [IsAlgClosed k] {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (h : IsSimplePerverse _ (fibreRestriction M hM x)) :
    ∃ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌) (n : ℤ),
      ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
        ).toDGModule.HomologyVanishes n := by
  obtain ⟨d, y, -, hy⟩ := Tori.exists_not_valueVanishes _ h
  rw [valueVanishes_fibreRestriction_iff] at hy
  unfold ValueVanishes at hy
  rw [tupleOf_sectionValue] at hy
  exact ⟨_, _, hy⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}

/-- **A non-zero perverse crystal attains the bound at a position**: at the points of some dominant
position `l` over the generic point of the curve it has a value in degree `-⟨2ρ, l⟩`. -/
theorem exists_topPosition (hH : HopfAlgebra.IsReductive k H)
    (hperverse : IsShiftedPerverse M hM)
    (hF : ∀ x, fibreRestriction M hM x ∈ perverseCoconnective (grassmannianGerbeAt x))
    {y₀ : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌} {n₀ : ℤ}
    (hy₀ : ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y₀).obj i
      ).toDGModule.HomologyVanishes n₀) :
    ∃ l, P.IsDominant l ∧ ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ (c : (grassmannianGerbe k H X 0).obj) (_ : ClassicalPrestack.classicalPointAt y ⟶ c),
          IsField ((grassmannianGerbe k H X 0).p.obj c) →
          (∀ x, ¬ RootedGrassmannianPoint.IsAt x c) → HasPositionShape c.obj P l →
          ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes (-(l P.twoRho)) := by
  by_contra hcon
  push Not at hcon
  refine hy₀ (homologyVanishes_of_strictBound hperverse
    (fun a ha hft hfin e he R hR y hy φ hφ n hn => ?_) y₀ n₀)
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y)
  · obtain ⟨x, hx⟩ := hx
    exact homologyVanishes_of_model_isAt (hF x) hfin he hR hy φ hφ hx hn
  have hb := isField_classicalPointAt hR hy
  obtain ⟨c, m, l, hl, hc, hs, hle⟩ := exists_position_of_model P hH a _ hfin he φ hφ hb
    fun x h => hx ⟨x, h⟩
  have := hc.nontrivial
  have hlc : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c := fun x h => hx ⟨x, isAt_of_hom hb m h⟩
  rcases eq_or_lt_of_le (show -(l P.twoRho) ≤ n by omega) with h | h
  · obtain ⟨R', hR', y', hy', c', m', hc', hlc', hs', hv⟩ := hcon l hl
    rw [← h]
    exact (forall_homologyVanishes_iff_of_hasPositionShape hH M hM hR hR' hy hy' m m' hc hc' hlc
      hlc' hs hs' _).2 hv
  · exact hasPositionBound_of_isPerverse hH hperverse hF hR hy m hc hl hs h

end SatakeTheory
