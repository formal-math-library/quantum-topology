import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransformLinear
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Exterior products under maps of families

Let the modules of two families over the operators of Hecke actions be sheaves on local systems,
with tuples of points, and let crystals on the tuples act on them by exterior products.  A map of
the parts without scalars that keeps what is carried and colours gives functors of these sheaves,
which commute with pullback to tuples and with exterior products with crystals.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.areNaturallyEquivalent_pullback_of_plain`: pullback to the tuples.
* `SatakeTheory.areNaturallyEquivalent_exterior_of_plain`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A B : SSet.{u + 1}} {QA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {QB : B ⟶ nerve HeckeActionOperad.{u + 1}}
  (hA : IsCoCartesianFibration QA) (hB : IsCoCartesianFibration QB)
  -- the map of the parts without scalars
  {Φ : plainPart QA ⟶ plainPart QB} {hΦ : Φ ≫ plainProj QB = plainProj QA}
  (hc : ∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Φ.app _ e))
  -- the modules without labels
  {LA : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre QA (nerveEquiv.symm (moduleObject 0))}
  {LB : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre QB (nerveEquiv.symm (moduleObject 0))}
  {Φ₀ : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ QCoh (localSystems X W)}
  (h₀ : AreNaturallyEquivalent (LA ≫ plainFibreMap hΦ (PlainOperator.moduleObject 0)) (Φ₀ ≫ LB))
  -- the modules with labels
  {n : ℕ} {DA : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre QA (nerveEquiv.symm (moduleObject (n + 1)))}
  (hLA : Carries QA (ModuleFibre.relabelModule _ Fin.elim0) LA
    (underlyingPullback (forgetTuple X W (Labels n)) ≫ DA))
  {DB : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre QB (nerveEquiv.symm (moduleObject (n + 1)))} (hDB : InfinityCat.IsEquivalence DB)
  (hLB : Carries QB (ModuleFibre.relabelModule _ Fin.elim0) LB
    (underlyingPullback (forgetTuple X W (Labels n)) ≫ DB))
  {Φ₁ : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X W (Labels.{u} n))}
  (h₁ : AreNaturallyEquivalent (DA ≫ plainFibreMap hΦ (PlainOperator.moduleObject (n + 1)))
    (Φ₁ ≫ DB))

include hA hB hc h₀ hLA hDB hLB h₁

/-- **The functors commute with pullback to the tuples.** -/
theorem areNaturallyEquivalent_pullback_of_plain :
    AreNaturallyEquivalent (underlyingPullback (forgetTuple X W (Labels.{u} n)) ≫ Φ₁)
      (Φ₀ ≫ underlyingPullback (forgetTuple X W (Labels.{u} n))) := by
  have := hB.1
  have := hDB.1
  have (P : HeckeActionOperad.{u + 1}) : Quasicategory (fibre QB (nerveEquiv.symm P) : SSet) :=
    InfinityCat.quasicategory_fibre _ _
  have h := ((hLA.plainFibreMap (P := PlainOperator.moduleObject 0)
    (P' := PlainOperator.moduleObject (n + 1)) hΦ hA hB hc).of_source h₀.symm).unique hB
    (hLB.precomp Φ₀)
  exact hDB.cancel_right ((h₁.comp_left _).symm.trans h)

variable [Quasicategory (DGAlgebra k)]
  {cA : A ⟶ representationFamily X W} {cB : B ⟶ representationFamily X W}
  {hcA : cA ≫ representationFamily.proj X W = QA ≫ nerveMap algebraPart}
  {hcB : cB ≫ representationFamily.proj X W = QB ≫ nerveMap algebraPart}

/-- **The functors commute with exterior products**, naturally in the crystal on the tuples and in
the sheaf on local systems. -/
theorem areNaturallyEquivalent_exterior_of_plain
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X W) (Φ ≫ pullback.fst _ _ ≫ cB)
      (pullback.fst _ _ ≫ cA))
    (hid : LanglandsTheory.IdentifiesFibre hcA (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
    (hEA : ActsByExteriorProducts hcA DA) (hEB : ActsByExteriorProducts hcB DB)
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T)
    {K : SSet.{u + 1}} (V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}))
    (M : K ⟶ (QCoh (localSystems X W) : SSet.{u + 1})) :
    AreNaturallyEquivalent
      ((lift (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
        (M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T) ≫ Φ₁)
      (lift (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
        ((M ≫ Φ₀) ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T) := by
  have := hB.1
  have := hDB.1
  have := hcol.innerFibration
  have (P : HeckeActionOperad.{u + 1}) : Quasicategory (fibre QB (nerveEquiv.symm P) : SSet) :=
    InfinityCat.quasicategory_fibre _ _
  -- products that are values of the actions of one crystal
  have key {φ : (⟨wholeObj n, n + 1⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject (n + 1)}
      {g N N'} (h : Carries (K := K) QA (PlainOperator.toHecke.map φ) g (N ≫ DA))
      (h' : Carries QB (PlainOperator.toHecke.map φ) (g ≫ plainFibreMap hΦ _) (N' ≫ DB)) :
      AreNaturallyEquivalent (N ≫ Φ₁) N' := by
    have h₂ := (h.plainFibreMap hΦ hA hB hc).unique hB h'
    have e₂ := Category.assoc N DA (plainFibreMap hΦ (PlainOperator.moduleObject (n + 1)))
    have h₃ := (h₁.comp_left N).symm.trans (e₂ ▸ h₂)
    have e₃ := Category.assoc N Φ₁ DB
    exact hDB.cancel_right (e₃ ▸ h₃)
  obtain ⟨g, hg, hg₁⟩ := hEA.exists_isPair hA hid V M hT
  have hg' := hg.plainFibreMap (P := ⟨wholeObj n, n + 1⟩)
    (P' := PlainOperator.moduleObject (n + 1)) hΦ (hcB := hcB) hA hB hc hcol
  have e {p} (h : AreNaturallyEquivalent (p ≫ Φ₁) (Φ₀ ≫ p)) : AreNaturallyEquivalent
      (((M ≫ p) ≫ DA) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (n + 1)))
      (((M ≫ Φ₀) ≫ p) ≫ DB) :=
    (h₁.comp_left (M ≫ p)).trans ((h.comp_left M).comp_right DB)
  exact key (φ := ModuleFibre.colourAction n id) hg₁ (hEB V (M ≫ Φ₀)
    ⟨hg'.1, hg'.2.of_target (e (areNaturallyEquivalent_pullback_of_plain hA hB hc h₀ hLA hDB hLB
      h₁))⟩ hT)

end SatakeTheory

end
