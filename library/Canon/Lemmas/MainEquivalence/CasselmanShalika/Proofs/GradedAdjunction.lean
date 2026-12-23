import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedComposites
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedUnits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeUniversal

/-!
# Convolution with dual objects

A map from the convolution of a crystal on the affine Grassmannian with an object of the Satake
category is a map with a degree.  Composition with the universal map whose degree is the dual object
keeps such maps apart, by the laws of the dual pair.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_exactPairing`
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory additiveColours

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  (hLM : ∀ U V, HasUniversalProduct L U V) [∀ U V : ρ.SatakeCategory P, Module.Finite k (U ⟶ V)]
  (M : LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _))
  (h₁ : IsUnitCrystal ρ 0 1 ((satakeCrystal L).obj (𝟙_ (ρ.SatakeCategory P))))
  {A K : sheafColours (framedChains k H 1).deRham}
  {Φ Φ' : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}

include hH hE hLE hLM M h₁

/-- **Convolution with dual objects.** If a crystal `A` has no two maps to the convolution of `K`
with an object, then the convolution of `A` with its dual has no two maps to `K`. -/
theorem subsingleton_hom_of_exactPairing {V V' : ρ.SatakeCategory P} [ExactPairing V' V]
    (hΦ : IsConvolution L V 1 Φ) (hΦ' : IsConvolution L V' 1 Φ')
    (h : Subsingleton (A ⟶ Φ'.obj K)) : Subsingleton (Φ.obj A ⟶ K) := by
  let U := satakeCrystal L ⋙ toSheafColours (loopPrestack k H (Fin 2)).deRham
  obtain ⟨η, hη⟩ := hΦ
  obtain ⟨ζ, hζ⟩ := hΦ'
  let u : GradedMap (U.obj V') K (Φ'.obj K) := (β_ _ _).hom ≫ ζ.app K
  have hu : (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).IsUniversalArrowTo u :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (hζ K)
  let g (f : Φ.obj A ⟶ K) : GradedMap (U.obj V) A K := ((β_ _ _).hom ≫ η.app A) ≫
    (colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))).map f
  have hg : Function.Injective g := ((Functor.IsUniversalArrowTo.precomp_iff
    (β_ ((colourPullback (deRhamMap (lastPair k H))).obj (U.obj V)) _).hom _).2 (hη A) K).1
  obtain ⟨n₀, h₀⟩ := M.assoc V V' V
  choose n hn using exists_isUniversalArrowTo_mul hH hE hLE hLM M
  obtain ⟨i, hi⟩ := exists_gradedMap_unit h₁ K
  let N := n₀ + n V V' + n (V ⊗ V') V + n V' V + n V (V' ⊗ V) + n (𝟙_ _) V + n V (𝟙_ _)
  -- the composites with the universal map and with the identity
  obtain ⟨w, hw, -⟩ := existsUnique_isComposite_of_isUniversalArrowTo hH hu
    (M.mul N (2 * N) (3 * N) V V') (i.comap (U.map (ε_ V' V)))
  have hr (f) : ∃ r, IsComposite (M.mul 0 N (2 * N) V' V) (g f) u r :=
    (existsUnique_isComposite hH (hn _ _ _ _ _ ⟨by omega, by omega⟩) _ _).exists
  choose r hr using hr
  have ht (f) : ∃ t, IsComposite (M.mul 0 (2 * N) (3 * N) V (V' ⊗ V)) (r f) w t :=
    (existsUnique_isComposite hH (hn _ _ _ _ _ ⟨by omega, by omega⟩) _ _).exists
  choose t ht using ht
  have hs (f) : ∃ s, IsComposite (M.mul 0 N (3 * N) (𝟙_ _) V) (g f) i s :=
    (existsUnique_isComposite hH (hn _ _ _ _ _ ⟨by omega, by omega⟩) _ _).exists
  choose s hs using hs
  have hid (X : ρ.SatakeCategory P) {A K} (x : GradedMap (U.obj X) A K) :
      x.comap (U.map (𝟙 X)) = x := by
    rw [U.map_id]
    exact x.comap_id
  have hcomp {X Y Z : ρ.SatakeCategory P} (p : X ⟶ Y) (q : Y ⟶ Z) {A K}
      (x : GradedMap (U.obj Z) A K) :
      (x.comap (U.map q)).comap (U.map p) = x.comap (U.map (p ≫ q)) := by
    rw [U.map_comp]
    exact x.comap_comap _ _
  have key (f) := IsComposite.assoc hH (hn _ _ _ _ _ ⟨by omega, by omega⟩)
    (hn _ _ _ _ _ ⟨by omega, by omega⟩)
    (DegreeProduct.pull_assoc (h₀ 0 N (2 * N) (3 * N) ⟨by omega, by omega, by omega⟩))
    hw (hid V (g f) ▸ (hs f).comap (M.naturality 0 N (3 * N) (ε_ V' V) (𝟙 V))) (hr f) (ht f)
  have hs₁ : Subsingleton (GradedMap (U.obj (𝟙_ _)) A (Φ'.obj K)) :=
    subsingleton_gradedMap_unit h₁ h
  have h₂ (f f') : (t f).comap (U.map (𝟙 V ⊗ₘ η_ V' V)) =
      (t f').comap (U.map (𝟙 V ⊗ₘ η_ V' V)) := by
    have ha (f) : IsComposite _ ((r f).comap (U.map (η_ V' V))) _ _ :=
      (ht f).comap (M.naturality 0 (2 * N) (3 * N) (𝟙 V) (η_ V' V))
    have ha' := ha f'
    rw [hs₁.elim ((r f').comap (U.map (η_ V' V))) ((r f).comap (U.map (η_ V' V)))] at ha'
    exact (existsUnique_isComposite hH (hn _ _ _ _ _ ⟨by omega, by omega⟩) _ _).unique (ha f) ha'
  let c := M.unit 0 N (2 * N) (3 * N)
  let j : V ⊗ 𝟙_ _ ⟶ (V ⊗ V') ⊗ V := (𝟙 V ⊗ₘ η_ V' V) ≫ (((c⁻¹ : kˣ) : k) • (α_ V V' V).inv)
  have hj : j ≫ ((c : k) • (α_ V V' V).hom) = 𝟙 V ⊗ₘ η_ V' V := by simp [j, smul_smul]
  have hj' : j ≫ (ε_ V' V ⊗ₘ 𝟙 V) = ((c⁻¹ : kˣ) : k) • ((ρ_ V).hom ≫ (λ_ V).inv) := by
    rw [← ExactPairing.coevaluation_evaluation V' V]
    simp [j]
  let q := (c : k) • ((λ_ V).hom ≫ (ρ_ V).inv)
  have hq : q ≫ j ≫ (ε_ V' V ⊗ₘ 𝟙 V) = 𝟙 _ := by
    rw [hj']
    simp [q, smul_smul]
  refine ⟨fun f f' => hg (hi (hs f) ?_)⟩
  have h₃ (f) : s f = ((t f).comap (U.map (𝟙 V ⊗ₘ η_ V' V))).comap (U.map q) := by
    rw [← hj, ← hcomp, key, hcomp, hcomp, Category.assoc, hq, hid]
  rw [h₃ f, h₂ f f', ← h₃]
  exact hs f'

end SatakeTheory.MainEquivalence

end
