import Canon.Lemmas.MainEquivalence.Contraction.SmallerCharts
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.CommonRoots

/-!
# Square roots at the bundles that loops with coordinates make

Let loops with parameters in an affine space over a smooth base change a bundle.  A line on the
stack of bundles is trivial at the result near each point of the base, as invertible modules over
polynomials are.  So it has a square root there.

## Main results

* `SatakeTheory.MainEquivalence.exists_generator_of_polynomials`: generators of lines.
* `SatakeTheory.MainEquivalence.exists_regluedRoot_of_polynomials`: **square roots.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement Opposite

namespace SatakeTheory.MainEquivalence

/-- **A line has a generator at points over an affine space**, near each point of the base. -/
theorem exists_generator_of_polynomials {k : Type u} [Field k] {Y : ClassicalPrestack k}
    (L : StackLine Y) {S : Type u} [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S]
    {σ : Type u} {a : Y.obj} (e : MvPolynomial σ S ≃ₐ[k] Y.p.obj a) (p : Ideal S) [p.IsPrime] :
    ∃ ω : L.module a, ∃ s ∉ p, ∀ {y : Y.obj} (m : a ⟶ y),
      IsUnit ((Y.p.map m).hom (e (.C s))) → Submodule.span (Y.p.obj y) {L.map m ω} = ⊤ := by
  obtain ⟨ω, s, hs, h⟩ := e.symm.exists_smul_mem_span_singleton p (L.module a)
  refine ⟨ω, s, hs, fun {y} m hu => ?_⟩
  rw [eq_top_iff, ← L.span_range_map m, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h x)
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 (Submodule.mem_span_singleton.2
    ⟨(Y.p.map m).hom b, ?_⟩)
  rw [← L.map_smul, hb, L.map_smul]
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}

/-- The bundles that loops with coordinates make, over further bases. -/
theorem exists_hom_of_polynomials {P : OffPoint (hopfGroup k H) C} {σ : Type u}
    {B B' : CommAlgCat.{u} k} {j : P.algebra ⟶ B} {i : B ⟶ B'}
    {g : C.meet.obj (op (CommAlgCat.of k (MvPolynomial σ P.algebra))) ⟶ hopfGroup k H}
    (E : Glueing (((P.push j).push (toPolynomial σ B)).move
      (C.meet.map (mapPolynomial σ j).op ≫ g)))
    (E' : Glueing (((P.push (j ≫ i)).push (toPolynomial σ B')).move
      (C.meet.map (mapPolynomial σ (j ≫ i)).op ≫ g))) :
    ∃ m : E.toBun ⟶ E'.toBun, m.map = mapPolynomial σ i := by
  let n : P ⟶ (P.push j).push (toPolynomial σ B) := P.toPush j ≫ (P.push j).toPush _
  let n' : P ⟶ (P.push (j ≫ i)).push (toPolynomial σ B') := P.toPush _ ≫ (P.push _).toPush _
  have h : n'.map = n.map ≫ mapPolynomial σ i :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => (MvPolynomial.map_C i.hom.toRingHom (j.hom r)).symm)
  have h' : mapPolynomial σ (j ≫ i) = mapPolynomial σ j ≫ mapPolynomial σ i :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => (MvPolynomial.map_map _ _ r).symm)
  refine ⟨E.hom E' (OffPoint.moveHom (OffPoint.factor n n' _ h) ?_), rfl⟩
  rw [h', op_comp, Functor.map_comp, Category.assoc]
  rfl

variable [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Square roots at the bundles that loops with coordinates make**, near each point of the
base. -/
theorem exists_regluedRoot_of_polynomials (P : OffPoint (hopfGroup k H) C)
    [Algebra.Smooth k P.algebra] {σ : Type u}
    (g : C.meet.obj (op (CommAlgCat.of k (MvPolynomial σ P.algebra))) ⟶ hopfGroup k H)
    (p : PrimeSpectrum P.algebra) :
    ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (j : P.algebra ⟶ B),
      p ∈ Set.range (PrimeSpectrum.comap j.hom.toRingHom) ∧
        Nonempty (RegluedRoot L (P.push j) (toPolynomial σ B)
          (C.meet.map (mapPolynomial σ j).op ≫ g)) := by
  have : IsRegularRing P.algebra := Algebra.Smooth.isRegularRing k _
  have : IsDomain (Localization.AtPrime p.asIdeal) := IsRegularLocalRing.isDomain _
  obtain ⟨f₁, hf₁, hd⟩ := exists_away_isDomain p.asIdeal
  let S := CommAlgCat.of k (Localization.Away f₁)
  let j : P.algebra ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k P.algebra _)
  have : IsDomain S := hd (Localization.Away f₁)
  have : Algebra.Smooth P.algebra (Localization.Away f₁) := .of_isLocalization_Away f₁
  have : Algebra.Smooth k S := .comp k P.algebra _
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap j.hom.toRingHom) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f₁) f₁).ge hf₁
  obtain ⟨E⟩ := Glueing.nonempty (((P.push j).push (toPolynomial σ S)).move
    (C.meet.map (mapPolynomial σ j).op ≫ g))
  obtain ⟨ω, f, hf, hω⟩ := exists_generator_of_polynomials L (a := E.toBun)
    (AlgEquiv.refl (R := k) (A₁ := MvPolynomial σ S)) q.asIdeal
  let B := CommAlgCat.of k (Localization.Away f)
  let i : S ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)
  have : Algebra.Smooth S (Localization.Away f) := .of_isLocalization_Away f
  have : Algebra.Smooth k B := .comp k S _
  obtain ⟨q', rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap i.hom.toRingHom) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
  obtain ⟨E'⟩ := Glueing.nonempty (((P.push (j ≫ i)).push (toPolynomial σ B)).move
    (C.meet.map (mapPolynomial σ (j ≫ i)).op ≫ g))
  obtain ⟨m, hm⟩ := exists_hom_of_polynomials E E'
  refine ⟨B, ‹_›, j ≫ i, ⟨q', hq⟩, ⟨.ofGenerator E'.toBun (L.map m ω) (hω m ?_), E', 𝟙 _, ?_⟩⟩
  · have h : IsUnit (i.hom f) := IsLocalization.Away.algebraMap_isUnit f
    have h' : IsUnit ((mapPolynomial σ i).hom (.C f)) := by
      rw [show (mapPolynomial σ i).hom (.C f) = .C (i.hom f) from MvPolynomial.map_C _ _]
      exact h.map MvPolynomial.C
    exact hm.symm.rec (motive := fun φ _ => IsUnit (φ.hom (MvPolynomial.C f))) h'
  · exact inferInstanceAs (IsIso (𝟙 _))

end SatakeTheory.MainEquivalence
