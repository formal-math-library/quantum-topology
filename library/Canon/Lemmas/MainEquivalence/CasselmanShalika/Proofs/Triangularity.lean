import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitBounds
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitOrigin
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GroundValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerEquivariance
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Convolutions of the Whittaker crystal are triangular

The convolution of the Whittaker crystal of `1` with an intersection cohomology object vanishes at
the translations that are not below its weight: the kernel at such a translation is zero on the
orbit of `1`.

## Main results

* `SatakeTheory.MainEquivalence.isZero_loopValue_of_not_dominanceLE`: the values.
* `SatakeTheory.MainEquivalence.dominanceLE_of_nonempty`: the degrees.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.Tori (hasZeroObject_sheafColours)
open Multiplicative (ofAdd)
open scoped ZeroObject

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {e : sheafColours (affineLine k).deRham}
  {W : sheafColours (framedChains k H 1).deRham}
  (hW : IsWhittakerCrystal D b b.height e 0 W) {κ κ' : X →+ ℤ} {V : ρ.SatakeCategory P}
  (hκ : P.IsDominant κ) (hV : ρ.IsIntersectionCohomologySystem P κ' V) {i : Fin 2}
  {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  (hΦ : IsConvolution L V i Φ)
  (hκ' : ∃ a c : ArcGroup k H k, D.tpow (ofAdd (![1, -1] i • κ)) =
    ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd κ') * ArcGroup.toLoopGroup k H k c)

include hH hE hLE hroot hev htor hpos hlpos hV hΦ hW hκ hκ'

/-- **The convolution of the Whittaker crystal of `1`** vanishes at the translations that are not
below the weight. -/
theorem isZero_loopValue_of_not_dominanceLE {ν : X →+ ℤ} (hν : ¬ P.DominanceLE ν κ) :
    IsZero (loopValue (Φ.obj W) (D.tpow (ofAdd ν))) := by
  have := hH.1
  have := hasZeroObject_sheafColours (ClassicalPrestack.base k).deRham
  have := hasZeroObject_sheafColours (framedChains k H 1).deRham
  obtain ⟨Ψ, ⟨η, hη⟩, hΨ⟩ := HasKernel.exists_loopValue_iso hH hΦ (D.tpow (ofAdd ν))
  obtain ⟨j⟩ := hΨ W
  refine (LanglandsTheory.isZero_of_isUniversalArrowTo (hη W) ?_ (isZero_zero _)).of_iso j
  let K := (colourPullback (deRhamMap (groundPair (D.tpow (ofAdd ν)) i))).obj (satakeKernel L V)
  let G := orbitPoint D b b.height (0 : X →+ ℤ)
  have hK : zeroColours Set.univ ((colourPullback (deRhamMap G)).obj K) := by
    refine zeroColours_anti (fun _ _ => Set.subset_univ _)
      (zeroColours_pullback_groundPair hE hLE hV hH _ _ i isOpen_univ fun f _ hf => hν ?_)
    have hu : pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b b.height (0 : X →+ ℤ) k *
        constantLoop k H (.of k _) (D.tpow (ofAdd 0))) ∈ D.loopUnipotent b := by
      rw [D.constantLoop_tpow_zero, mul_one, CellDatum.map_orbitLoop]
      exact mul_mem (D.rootProduct_mem b fun i => D.x_mem_loopUnipotent b i.2 _)
        (D.rootProduct_mem b fun i => D.x_mem_loopUnipotent b i.2 _)
    have h₀ := BorelTorus.mem_arcOrbit_of_tpow_eq hev htor hκ'
    fin_cases i
    · exact BorelTorus.dominanceLE_of_mem_closure hH hκ (by simpa using h₀)
        (BorelTorus.mem_closure_of_unipotent_mul hH R hev htor hlpos hpos (inv_mem hu) hf)
    · refine BorelTorus.dominanceLE_of_neg_mem_closure hH hκ (by simpa using h₀)
        (BorelTorus.mem_closure_of_unipotent_mul hH R hev htor hlpos hpos
          (D.tpow_loopUnipotent b (ofAdd (-ν)) hu) ?_)
      rw [inv_mul_cancel_right, ofAdd_neg, map_inv]
      exact hf
  have hO {a b : (framedChains k H 1).obj} (f : a ⟶ b)
      (ha : a ∈ {a | ∃ z ∈ Set.univ, Nonempty (G.obj z ⟶ a)}) :
      b ∈ {a | ∃ z ∈ Set.univ, Nonempty (G.obj z ⟶ a)} :=
    ha.imp fun z hz => ⟨hz.1, hz.2.map (· ≫ f)⟩
  have h₁ := zeroColours_tensor_right hO (zeroColours_reached G (fun _ _ => trivial) hK)
    ((colourPullback (𝟙 _)).obj W)
  have h₂ := (isZero_colourPullback_iff G).2 (zeroColours_anti
    (Set.range_subset_iff.2 fun z => Exists.intro z ⟨trivial, ⟨𝟙 _⟩⟩) h₁)
  have h₃ := (isZero_colourPullback_iff G).2 (zeroColours_of_isZero (isZero_zero _) _)
  obtain ⟨t⟩ := (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos 0).nonempty_iso
    (zeroColours_tensor_left mem_avoiding_of_hom (by
      rw [colourPullback_id_obj]
      exact hW.zeroColours) K) (zeroColours_of_isZero (isZero_zero _) _) (h₂.iso h₃)
  exact (isZero_zero _).of_iso t

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The degrees of the convolution** are those at translations below the weight. -/
theorem dominanceLE_of_nonempty {ν : X →+ ℤ} (hν : (orbitDegrees P D (Φ.obj W) ν).Nonempty) :
    P.DominanceLE ν κ := by
  by_contra h
  obtain ⟨n, hn⟩ := hν
  have := pointDegrees_eq_empty_iff.2 (isZero_loopValue_of_not_dominanceLE hE hLE hH R hroot hev
    htor hpos hlpos hW hκ hV hΦ hκ' h)
  simp [orbitDegrees, this] at hn

end SatakeTheory.MainEquivalence

end
