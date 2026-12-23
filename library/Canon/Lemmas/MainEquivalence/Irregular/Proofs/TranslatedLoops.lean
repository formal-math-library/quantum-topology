import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.RestrictedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.MainEquivalence.FramedLoops

/-!
# Translated crystals on the affine Grassmannian with parameters

A loop over `S` translates the affine Grassmannian with parameters in `Spec S`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.translateLoops`: the translation, with a change of the parameters.
* `SatakeTheory.MainEquivalence.exists_hom_framedLoop`: points are points of loops.
* `SatakeTheory.MainEquivalence.nonempty_chartRestriction_translateLoops`: restrictions of translated
  crystals to the points of loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry Opposite
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap prodLift)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R S A : CommAlgCat.{u} k}

/-- The homomorphism of a point of an affine scheme. -/
def parameter (z : testScheme A ⟶ testScheme S) : S ⟶ A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage z).unop

theorem testHom_parameter (z : testScheme A ⟶ testScheme S) : testHom (parameter z) = z :=
  (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage z

theorem parameter_testHom (f : S ⟶ A) : parameter (testHom f) = f :=
  congrArg Quiver.Hom.unop ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage_map f.op)

theorem parameter_comp {B : CommAlgCat.{u} k} (f : A ⟶ B) (z : testScheme A ⟶ testScheme S) :
    parameter (testHom f ≫ z) = parameter z ≫ f := by
  rw [← testHom_parameter z, ← PuncturedDiscData.testHom_comp, parameter_testHom, parameter_testHom]

/-- The images of a loop over `S` at the points of `Spec S`. -/
def parameterLoops (u : LoopGroup k H S) :
    LoopFamily H (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S))) where
  loop z := (DiscChange.ofUnit (parameter z.2) 1).loops H u
  loops_loop {z z'} f := by
    have h : parameter z'.2 = parameter z.2 ≫ f.1 :=
      (congrArg parameter f.2).symm.trans (parameter_comp f.1 z.2)
    rw [h, DiscChange.ofUnit_comp_one]
    rfl

/-- **Translation by a loop**, with a change of the parameters. -/
def translateLoops (u : LoopGroup k H S) (φ : R ⟶ S) :
    (framedLoops H S).toBasedCategory ⥤ᵇ (framedLoops H R).toBasedCategory :=
  prodLift ((prodLift (prodSnd _ _) (prodFst _ _)).comp ((parameterLoops u).translate 1))
    ((prodSnd _ _).comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map (testHom φ))))

/-- Points of the affine Grassmannian with parameters are points of loops. -/
theorem exists_hom_framedLoop {P : (framedLoops H R).obj} {l : Fin 1 → LoopGroup k H A}
    {z : testScheme A ⟶ testScheme R} (h : P.fst = (⟨A, l⟩ : FramedChain k H 1))
    (h' : P.snd = ⟨A, z⟩) {φ : R ⟶ A} {g : LoopGroup k H A} (hg : l 0 = g) (hφ : testHom φ = z) :
    ∃ m : framedLoop φ g ⟶ P, (framedLoops H R).p.IsHomLift (𝟙 A) m := by
  obtain ⟨_, _, i, hi⟩ := P
  subst h h' hg hφ
  let P : (framedLoops H R).obj := framedLoop φ (l 0)
  let Q : (framedLoops H R).obj := ⟨(⟨A, l⟩ : FramedChain k H 1), ⟨A, testHom φ⟩, i, hi⟩
  let m₁ : FramedChain.Hom P.fst Q.fst := ⟨𝟙 A, fun i => by
    have h : (DiscChange.ofUnit (𝟙 A) 1).loops H (l 0) = l i := by
      rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, Subsingleton.elim i 0]
    exact (congrArg ((l i)⁻¹ * ·) h).trans (inv_mul_cancel _) ▸ one_mem _⟩
  let m₂ : P.snd ⟶ Q.snd := 𝟙 P.snd
  have h₁ : (framedChains k H 1).p.IsHomLift (𝟙 A) m₁ := IsHomLift.map (framedChains k H 1).p m₁
  obtain ⟨m, hm, -⟩ := exists_prod_hom_of_isHomLift (P := P) (Q := Q) (𝟙 A) m₁ m₂ h₁
    (IsHomLift.id rfl)
  have h : (framedLoops H R).p.map m = 𝟙 A := congrArg (framedChains k H 1).p.map hm
  exact ⟨m, h ▸ IsHomLift.map (framedLoops H R).p m⟩

variable (u : LoopGroup k H S) (φ : R ⟶ S) (s : S ⟶ A) (g : LoopGroup k H A)

/-- The translation of the point of a loop. -/
theorem exists_hom_translateLoops :
    ∃ m : framedLoop (φ ≫ s) (pointsMap k H (mapCoeffAlgHom s.hom) u * g) ⟶
      (translateLoops u φ).obj (framedLoop s g), (framedLoops H R).p.IsHomLift (𝟙 A) m := by
  refine exists_hom_framedLoop (A := A) (P := (translateLoops u φ).obj (framedLoop s g))
    (φ := φ ≫ s) (g := pointsMap k H (mapCoeffAlgHom s.hom) u * g) rfl rfl ?_
    (PuncturedDiscData.testHom_comp φ s)
  change (DiscChange.ofUnit (parameter (testHom s)) 1).loops H u *
    (DiscChange.ofUnit (eqToHom (rfl : A = A)) 1).loops H g = _
  rw [parameter_testHom, eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id,
    DiscChange.loops_ofUnit_one]

variable [CharZero k]

/-- The restriction of a translated crystal to the point of a loop. -/
theorem nonempty_chartRestriction_translateLoops :
    Nonempty (hoPull (deRhamMap (translateLoops u φ)) ⋙ chartRestriction (framedLoop s g) ≅
      chartRestriction (framedLoop (φ ≫ s) (pointsMap k H (mapCoeffAlgHom s.hom) u * g))) := by
  obtain ⟨m, hm⟩ := exists_hom_translateLoops u φ s g
  obtain ⟨i⟩ := nonempty_hoPull_chartRestriction_iso (translateLoops u φ)
    (x := framedLoop s g) m (φ := 𝟙 A) (hφ := hm)
  obtain ⟨j⟩ := nonempty_comp_hoPull_iso (C := A)
    (chartRestriction (framedLoop (φ ≫ s) (pointsMap k H (mapCoeffAlgHom s.hom) u * g)))
  exact ⟨i ≪≫ j⟩

end SatakeTheory.MainEquivalence

end
