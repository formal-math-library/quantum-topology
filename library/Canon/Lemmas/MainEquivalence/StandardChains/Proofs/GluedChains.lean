import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.StandardChains.GluedMaps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WeightValues

/-!
# Chains that are glued by a cocharacter smooth locally

A Hecke colour acts by chains.  A chain may be glued by a cocharacter at its labels after smooth
base changes.  A crystal on discs that has the values of a sheaf on the curve at glued chains has
them, smooth locally, at such chains.

## Main definition and results

* `MainEquivalence.IsGluedLocally`: the chains.
* `MainEquivalence.agreeLocally_of_isGluedLocally`: values at such chains.
* `MainEquivalence.agreeLocally_of_eq_of_isUnit`: crystals with one value at glued chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry LanglandsStatement
  LanglandsTheory.Hecke LanglandsSpectral SSet
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory SatakeTheory.LocalHecke SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
open SatakeTheory.OneLabel

namespace MainEquivalence

section Local

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n q : ℕ} {e : Fin (n + 1) → Fin q}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A chain by which a colour acts is *glued by* a cocharacter **smooth locally** if its inverse
images under smooth maps that cover its algebra are glued by it. -/
def IsGluedLocally (T : BorelTorus k H Λ) (κ : Λ →+ ℤ) (a : (labelsActionFibre L e).obj) : Prop :=
  ∀ p : PrimeSpectrum ((labelsActionFibre L e).p.obj a), ∃ (b : (labelsActionFibre L e).obj)
    (m : a ⟶ b), ((labelsActionFibre L e).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((labelsActionFibre L e).p.map m).hom.toRingHom) ∧
        IsGluedBy T κ ((labelsModification L e).obj b)

end Local

section Smooth

variable {k : Type u} [Field k] {Z Z' : ClassicalPrestack k}

/-- Images of maps whose maps of algebras are smooth. -/
theorem smooth_map_obj {ψ : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {a b : Z.obj} {m : a ⟶ b}
    (hm : (Z.p.map m).hom.toRingHom.Smooth) {p : PrimeSpectrum (Z'.p.obj (ψ.obj a))}
    (hp : PrimeSpectrum.comap (eqToHom (ψ.w_obj a).symm).hom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap (Z.p.map m).hom.toRingHom)) :
    (Z'.p.map (ψ.map m)).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (Z'.p.map (ψ.map m)).hom.toRingHom) := by
  have h : Z'.p.map (ψ.map m) = eqToHom (ψ.w_obj a) ≫ Z.p.map m ≫ eqToHom (ψ.w_obj b).symm :=
    Functor.congr_hom ψ.w m
  exact h ▸ SatakeTheory.smooth_eqToHom_comp (ψ.w_obj a) (ψ.w_obj b).symm hm hp

end Smooth

section Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Products of values of a weight at the labels of a chain are natural. -/
theorem alongMap_prod_weightValue {n : ℕ} (l : SheafClasses (LanglandsStatement.schemeDeRham X))
    {a b : (localFibre hL (identity (heckeColour.{u} n))).obj} (m : a ⟶ b) :
    alongMap ((localFibre hL (identity (heckeColour.{u} n))).p.map m)
      (∏ i : Fin (n + 1), weightValue T κ l (labelPoint hL i a)) =
        ∏ i : Fin (n + 1), weightValue T κ l (labelPoint hL i b) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => (alongMap_weightValue T κ l _ _).trans
    (congrArg (weightValue T κ l) (labelPoint_map hL (ρ := identity (heckeColour.{u} n)) j m))

/-- Crystals on discs with the values of a sheaf on the curve at glued chains have them at chains
that are glued smooth locally. -/
theorem agreeLocally_of_isGluedLocally {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {c : SheafClasses (localFibre hL (identity (heckeColour.{u} n))).deRham}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hc : ∀ {b : (labelsActionFibre L e).obj} [Algebra.Smooth k ((labelsActionFibre L e).p.obj b)],
      IsGluedBy T κ ((labelsModification L e).obj b) →
        AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj b))) c)
          (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj b))))
    {a : (labelsActionFibre L e).obj} (ha : IsGluedLocally T κ a)
    [Algebra.Smooth k ((labelsActionFibre L e).p.obj a)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) c)
      (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj a))) := by
  refine .of_smooth fun p => ?_
  obtain ⟨b, m, hm, hp, hb⟩ := ha _
  obtain ⟨hs, hp⟩ := smooth_map_obj (ψ := labelsChainDisc hL hG e) (p := p) hm hp
  have := ClassicalPrestack.smooth_of_smooth_map (X := labelsActionFibre L e) (m := m) hm
  exact ⟨_, _, hs, hp, (congrArg₂ AgreeLocally (alongMap_map _ _)
    (alongMap_prod_weightValue l _)).mpr (hc hb)⟩

/-- **Crystals with one value at glued chains**: if a crystal on discs has the values of a sheaf on
the curve at chains that are glued by a cocharacter, so has every crystal that agrees with it at
such chains where it is invertible. -/
theorem agreeLocally_of_eq_of_isUnit {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {c c' : SheafClasses (localFibre hL (identity (heckeColour.{u} n))).deRham}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)} (hl : IsUnit l)
    (hc : ∀ {b : (labelsActionFibre L e).obj} [Algebra.Smooth k ((labelsActionFibre L e).p.obj b)],
      IsGluedBy T κ ((labelsModification L e).obj b) →
        AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj b))) c)
          (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj b))))
    (hc' : ∀ {b : (labelsActionFibre L e).obj} [Algebra.Smooth k ((labelsActionFibre L e).p.obj b)],
      IsGluedBy T κ ((labelsModification L e).obj b) →
        IsUnit (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj b))) c) →
          pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj b))) c =
            pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj b))) c')
    {a : (labelsActionFibre L e).obj} (ha : IsGluedLocally T κ a)
    [Algebra.Smooth k ((labelsActionFibre L e).p.obj a)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a))) c')
      (∏ i, weightValue T κ l (labelPoint hL i ((labelsChainDisc hL hG e).obj a))) := by
  refine agreeLocally_of_isGluedLocally hG (fun {b} _ hb p => ?_) ha
  let ψ := labelsChainDisc hL hG e
  obtain ⟨A, f, hf, ⟨q, rfl⟩, h⟩ := hc hb p
  have e₀ : (localFibre hL (identity (heckeColour.{u} n))).p.obj (ψ.obj b) =
    (labelsActionFibre L e).p.obj b := ψ.w_obj b
  have hf' : (eqToHom e₀.symm ≫ f).hom.toRingHom.Smooth :=
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (eqToHom e₀.symm))).comp hf
  obtain ⟨b', m, e', hm, hs, hp⟩ := exists_smooth_map (X := labelsActionFibre L e) b
    (eqToHom e₀.symm ≫ f) hf' q
  have hp' : PrimeSpectrum.comap (eqToHom e₀.symm).hom.toRingHom
      (PrimeSpectrum.comap f.hom.toRingHom q) ∈
        Set.range (PrimeSpectrum.comap ((labelsActionFibre L e).p.map m).hom.toRingHom) := hp
  obtain ⟨hs', hp'⟩ := smooth_map_obj (ψ := ψ) hs hp'
  have hψ : (localFibre hL (identity (heckeColour.{u} n))).p.map (ψ.map m) =
      f ≫ eqToHom (e'.trans (ψ.w_obj b').symm) := by
    rw [show (localFibre hL (identity (heckeColour.{u} n))).p.map (ψ.map m) = eqToHom e₀ ≫
      (labelsActionFibre L e).p.map m ≫ eqToHom (ψ.w_obj b').symm from Functor.congr_hom ψ.w m, hm]
    simp
  have h₁ : pullbackClass (deRhamMap (pointsTo (ψ.obj b'))) c =
      ∏ i : Fin (n + 1), weightValue T κ l (labelPoint hL i (ψ.obj b')) := by
    refine (alongMap_map (ψ.map m) c).symm.trans
      (Eq.trans ?_ (alongMap_prod_weightValue l (ψ.map m)))
    rw [hψ, alongMap_comp, alongMap_comp, h]
    rfl
  have := ClassicalPrestack.smooth_of_smooth_map (X := labelsActionFibre L e) (m := m) hs
  have h₂ := hc' (hb.of_hom ((labelsModification L e).map m))
    (h₁ ▸ IsUnit.prod_univ_iff.2 fun i => isUnit_weightValue T κ hl _)
  exact ⟨_, _, hs', hp', (alongMap_map _ _).trans
    (h₂.symm.trans (h₁.trans (alongMap_prod_weightValue l _).symm))⟩

end Values

end MainEquivalence

end
