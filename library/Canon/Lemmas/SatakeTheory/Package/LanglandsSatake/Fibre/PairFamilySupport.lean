import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLatticeSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwappedBox
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFamilyConstant

/-!
# The supported sections of the family of pairs at a box

For a holonomic module `A` of level `N` supported on the closure of the points of loops and a
holonomic module `M` of level `a` the sections with support over the torsor of `q^! e_* fst^!` of
`(A ⊠ M)[-1]`, in the family with roots `0` and `X`, are the module `K_S` of the family of pairs
shifted by the dimension of the jets.

## Main results

* `LanglandsSatake.nonempty_familyPairTorsor_sections_iso`
-/

noncomputable section

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

open scoped Polynomial

open Polynomial (X)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line smooth_coordinates
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient standardDModuleDerived smooth_smoothVariety smooth_prodObj
  quasiCompact_prodObj

/-- The value of a composite of six functors. -/
theorem obj_eq_of_eq_comp₆ {C₀ C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category* C₀] [Category* C₁]
    [Category* C₂] [Category* C₃] [Category* C₄] [Category* C₅] [Category* C₆] {F₁ : C₀ ⥤ C₁}
    {F₂ : C₁ ⥤ C₂} {F₃ : C₂ ⥤ C₃} {F₄ : C₃ ⥤ C₄} {F₅ : C₄ ⥤ C₅} {F₆ : C₅ ⥤ C₆} {T : C₀ ⥤ C₆}
    (hT : T = F₁ ⋙ F₂ ⋙ F₃ ⋙ F₄ ⋙ F₅ ⋙ F₆) (A : C₀) :
    F₆.obj (F₅.obj (F₄.obj (F₃.obj (F₂.obj (F₁.obj A))))) = T.obj A := by
  subst hT
  rfl

/-- The value of a composite of a functor, a bifunctor and a functor, the last two read at equal
categories. -/
theorem obj_obj_heq_of_eq_comp {A : Type*} [Category* A] {B B' : Type u₁} {C C' : Type u₂}
    {D D' : Type u₃} {E E' : Type u₄} {iB : Category.{v₁} B} {iB' : Category.{v₁} B'}
    {iC : Category.{v₂} C} {iC' : Category.{v₂} C'} {iD : Category.{v₃} D} {iD' : Category.{v₃} D'}
    {iE : Category.{v₄} E} {iE' : Category.{v₄} E'} {F : A ⥤ B} {G : B ⥤ C ⥤ D} {S : D ⥤ E}
    {G' : B' ⥤ C' ⥤ D'} {S' : D' ⥤ E'} {T : A ⥤ C ⥤ E}
    (hT : T = F ⋙ G ⋙ (Functor.whiskeringRight C D E).obj S) (a : A) {b : B'} {c : C} {c' : C'}
    (hB : B = B') (hC : C = C') (hD : D = D') (hE : E = E') (hiB : iB ≍ iB') (hiC : iC ≍ iC')
    (hiD : iD ≍ iD') (hiE : iE ≍ iE') (hG : G ≍ G') (hS : S ≍ S') (hb : F.obj a ≍ b) (hc : c ≍ c') :
    S'.obj ((G'.obj b).obj c') ≍ (T.obj a).obj c := by
  subst hB hC hD hE
  cases hiB
  cases hiC
  cases hiD
  cases hiE
  cases hG
  cases hS
  cases hb
  cases hc
  subst hT
  rfl

section Core

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {W Y X A₀ : SmoothVariety k}
  (q : W ⟶ Y) (e : X ⟶ Y) (p : X ⟶ A₀) [IsClosedImmersion (toSchemeHom e)] [Smooth p.hom.left]
  {A : SheafOfModules.{u} (differentialOperatorSheaf A₀.obj)} (hA : IsHolonomicDModule A)
  (E : Closeds W.obj.left.toTopCat)

include hA in
/-- When the supported sections of `q^! e_* p^* A` have one cohomology module, they are that module
placed in its degree. The spaces and the maps are given up to equalities. -/
theorem exists_holSupportedSections_iso_single {d : ℤ}
    {W' Y' X' A₀' : Over (Spec (CommRingCat.of k))} {_ : Smooth W'.hom} {_ : Smooth Y'.hom}
    {_ : Smooth X'.hom} {_ : QuasiCompact W'.hom}
    {q' : W' ⟶ Y'} {e' : X' ⟶ Y'} {p' : X' ⟶ A₀'}
    {A' : SheafOfModules.{u} (differentialOperatorSheaf A₀')} {E' : Closeds W'.left}
    (hz : ∀ m, m ≠ d → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E' (differentialOperatorSheaf W')).obj
        ((shriekPullback q').obj ((singleFunctor _ 0).obj
          ((pushforwardDModule e').obj ((modulePullback p').obj A')))))))
    (hW : W' = W.obj) (hY : Y' = Y.obj) (hX : X' = X.obj) (hA₀ : A₀' = A₀.obj) (hq : q' ≍ q.hom)
    (he : e' ≍ e.hom) (hp : p' ≍ p.hom) (hA' : A' ≍ A) (hE : E' ≍ E)
    {L : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (hL : (homologyFunctor _ d).obj
      ((derivedSupportedSections E' (differentialOperatorSheaf W')).obj
        ((shriekPullback q').obj ((singleFunctor _ 0).obj
          ((pushforwardDModule e').obj ((modulePullback p').obj A'))))) ≍ L) :
    ∃ N₀ : Hol.{u + 1} W, Nonempty (N₀.obj ≅ (shriekPullback q.hom).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule e.hom).obj ((modulePullback p.hom).obj A)))) ∧
      Nonempty ((holSupportedSections E N₀).obj ≅ (singleFunctor _ d).obj L) := by
  subst hW hY hX hA₀
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hA'
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hL
  let N₀ : Hol.{u + 1} W := ⟨_, holonomicPreservation.pull q _ (holonomicComplexes_single _
    (isHolonomicDModule_pushforward e (isHolonomicDModule_transferPullback p.hom hA)))⟩
  have : (holSupportedSections E' N₀).obj.IsGE d := (isGE_iff _ _).2 fun m hm => hz m (by omega)
  have : (holSupportedSections E' N₀).obj.IsLE d := (isLE_iff _ _).2 fun m hm => hz m (by omega)
  exact ⟨N₀, ⟨Iso.refl _⟩, nonempty_iso_single_homology (holSupportedSections E' N₀).obj d⟩

omit [IsAlgClosed k] [CharZero k] in
/-- An isomorphism with a shifted module, read at an equal space and module. -/
theorem nonempty_iso_single_shift_of_heq {T T' : Over (Spec (CommRingCat.of k))}
    {K : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf T')}
    {X : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
    {X' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'))} {d : ℤ}
    (h : Nonempty (X ≅ ((singleFunctor _ 0).obj K)⟦d⟧)) (hT : T = T') (hK : K ≍ K') (hX : X ≍ X') :
    Nonempty (X' ≅ ((singleFunctor _ 0).obj K')⟦d⟧) := by
  subst hT
  cases hK
  cases hX
  exact h

end Core

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ N).obj)}
  (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ a).obj)}
  (hM : IsHolonomicDModule M)
  {X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (eX : X₀.obj ≅ ((singleFunctor _ 0).obj (((externalProduct (ambientVariety ρ N).obj
    (ambientVariety ρ a).obj).obj A).obj M))⟦-((1 : ℕ) : ℤ)⟧)

include hG F I hA hoff hM eX in
/-- **The supported sections of the family of pairs at a box** are the module of the family,
shifted by the dimension of the jets. -/
theorem nonempty_familyPairTorsor_sections_iso :
    Nonempty ((holSupportedSections
        ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
          (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))).continuous)
        (familyTransfer holonomicPreservation
          (q := familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
          (e := familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)) X₀)).obj ≅
      ((singleFunctor _ 0).obj (((pairFamilyModule ρ ((X : (k[X])[X]) ^ N)
        (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
        (familyTorsor ρ a (N + a) N (X : k[X]))
        (externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
          (ambientVariety ρ a).obj)).obj A).obj M))⟦(jetsDimension k H (2 * a) : ℤ)⟧) := by
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  have hqs : Smooth
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa).hom.left :=
    smooth_familyLattice_rootPolynomial ρ (X : k[X]) (N + a) hf hfa
  have : Smooth (prodVarietyMap
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)
      (ambientVariety ρ a)).hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth.{u}) (isPullback_prodVarietyFst _ _ _
      (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)) hqs
  have := smoothOfRelativeDimension_prodVarietyFst (S := parameterVariety k k[X]) 1
    (ambientVariety ρ N)
  have : Smooth (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])).hom.left :=
    SmoothOfRelativeDimension.smooth 1
      (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])).hom.left
  have := (prodVariety (ambientVariety ρ N) (parameterVariety k k[X])).property.1
  have := (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).property.1
  let E : Closeds
      (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.toTopCat :=
    familyTorsor ρ a (N + a) N (X : k[X])
  obtain ⟨N₀, ⟨eN⟩, ⟨eL⟩⟩ := exists_holSupportedSections_iso_single
    (familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)
    (familyInclusionMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
    (prodVarietyFst (ambientVariety ρ N) (parameterVariety k k[X])) hA E
    (isZero_homology_torsorLift hG ρ F a hf hfa I E rfl hA hoff)
    rfl rfl rfl rfl .rfl .rfl .rfl .rfl .rfl (by
      refine heq_of_eq (obj_eq_of_eq_comp₆ (T := familyLift ρ ((X : (k[X])[X]) ^ N)
        (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf
        hfa rfl (familyTorsor ρ a (N + a) N (X : k[X]))) ?_ A)
      rfl)
  refine nonempty_iso_single_shift_of_heq (nonempty_supportedSections_familyTransfer_box_single_iso
    holonomicPreservation I hM
    (q := familyLatticeMap ρ (B := N + a) (rootPolynomial (X : k[X]) a) hf hfa)
    (e := familyInclusionMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
    (q' := familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
    (e' := familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
    (ObjectProperty.hom_ext _ (prod.lift_snd _ _))
    (ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)) rfl rfl 1 hA eX N₀ eN E eL) rfl ?_ .rfl
  exact obj_obj_heq_of_eq_comp rfl A rfl rfl rfl rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl

end SatakePackage.LanglandsSatake

end
