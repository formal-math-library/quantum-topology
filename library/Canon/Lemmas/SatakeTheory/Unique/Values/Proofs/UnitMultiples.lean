import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Scalars.FamilyScalars
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenUnits

/-!
# Endomorphisms of the value of a Satake functor at the trivial representation

Let one of two maps from the families of representations to half-twisted sheaves that are the
identity on tuples be fully faithful over one step, and let both have the same value at the trivial
representation.  Then the endomorphisms of this representation are those of the value of the other
one, also over an affine open of the curve.

## Main results

* `SatakeTheory.LocalHecke.bijective_crystalsIn_map_unit`
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet
open SSet.Truncated (mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Functors with isomorphic values at an object are bijective on the same of its endomorphisms. -/
theorem bijective_map_of_conj {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {V : C}
    (e : F.obj V ≅ G.obj V) (h : ∀ f : V ⟶ V, F.map f ≫ e.hom = e.hom ≫ G.map f)
    (hG : Function.Bijective (G.map : (V ⟶ V) → _)) :
    Function.Bijective (F.map : (V ⟶ V) → _) := by
  have hF : (F.map : (V ⟶ V) → _) = (e.symm.homCongr e.symm) ∘ G.map := by
    funext f
    exact ((Iso.eq_comp_inv e).2 (h f)).trans (Category.assoc _ _ _)
  exact hF ▸ (e.symm.homCongr e.symm).bijective.comp hG

namespace LocalHecke

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {hH : HopfAlgebra.IsReductive k H} [InnerFibration (automorphicFamily.proj k H X)]
  {BG : Prestack k}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  {S S₀ : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hS₀ : S₀ ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hSt : IsIdentityOnTuples S) (hSt₀ : IsIdentityOnTuples S₀)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}
  {hT₀ : mapHomotopyCategory ((truncation 2).map S₀) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk₀ hP₀ hQ₀}

include hR hS hS₀ hSt hSt₀

/-- **Endomorphisms of the trivial representation** are those of its value over an affine open. -/
theorem bijective_crystalsIn_map_unit
    (hF : IsChainUnit hL hH
      ((stepCrystals hL).obj ((R.map hT hk hP hQ).toFiber.obj (𝟙_ _))).as.as)
    (hG : (R.map hT₀ hk₀ hP₀ hQ₀).IsFullyFaithful)
    (e : (R.map hT hk hP hQ).toFiber.obj (𝟙_ _) ≅ (R.map hT₀ hk₀ hP₀ hQ₀).toFiber.obj (𝟙_ _))
    {U : X.left.Opens} (hU : IsAffineOpen U) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hx : Set.range x.left ⊆ U) :
    Function.Bijective fun f : 𝟙_ (FDComod.{u, u} k A) ⟶ 𝟙_ _ =>
      (crystalsIn hL U).map ((R.map hT hk hP hQ).toFiber.map f) := by
  have := hG.full_toFiber
  have := hG.faithful_toFiber
  have h := bijective_map_of_conj e (fun f => ?_)
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  · exact (bijective_hoPullback_chainsInι hF hU hx).comp (Function.Bijective.comp
      ⟨(stepCrystals hL).map_injective, (stepCrystals hL).map_surjective⟩ h)
  · have : FiniteDimensional k (𝟙_ (FDComod.{u, u} k A) ⟶ 𝟙_ _) :=
      inferInstanceAs (Module.Finite k (FDComod.homSubmodule _ _))
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k f
    have h := (cancel_mono (automorphicFamily k H X).ι).1
      ((Category.assoc _ _ _).trans (hSt.trans (hSt₀.symm.trans (Category.assoc _ _ _).symm)))
    let g : (mapHomotopyCategory ((truncation 2).map S)).obj (R.toFunctor.obj (𝟙_ _)) ⟶
      (mapHomotopyCategory ((truncation 2).map S₀)).obj (R.toFunctor.obj (𝟙_ _)) := e.hom.1
    have : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift (𝟙 (steps 1)) g := e.hom.2
    have hc := map_scalarMap_comp hQ hS hS₀ hk hk₀ h (R.obj_toFunctor _) (R.obj_toFunctor _) c g
    rw [← hR] at hc
    exact Subtype.ext hc

end LocalHecke

end SatakeTheory

end
