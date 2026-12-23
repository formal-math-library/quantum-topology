import Canon.Lemmas.LanglandsSatake.Semisimple.UnitExtensions
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Multiplicities
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.HighestValue
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PositiveDegrees
import Canon.Lemmas.SatakeTheory.Unique.Values.ComoduleDuals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.SatakeWeights

/-!
# Convolutions of Whittaker crystals live on one orbit

The convolution of the Whittaker crystal of `1` on the affine Grassmannian with the object of the
Satake category of an irreducible representation of the dual group has values on the orbit of one
translation only.  This follows by doubling from the pairing of convolutions on both sides.

## Main results

* `SatakeTheory.MainEquivalence.exists_tpow_neg_eq`: the translations of dual representations.
* `SatakeTheory.MainEquivalence.orbitDegrees_eq_empty`: doubling.
* `SatakeTheory.MainEquivalence.isZero_loopValue_of_ne`: the values of convolutions.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap toFinal)
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)
open Multiplicative (ofAdd)
open SSet (hoObj)
open scoped Pointwise Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance high] ClassicalLanglands.containsZero_isQuasicoherentDModule

/-- Other names of the pieces. -/
theorem IsFilteredBy.comp {T : Set ℤ} {I J : Type*} {Q : J → Set ℤ} (h : IsFilteredBy T Q)
    (f : I ≃ J) : IsFilteredBy T (Q ∘ f) where
  exists_mem n hn := (h.exists_mem n hn).elim fun j hj => ⟨f.symm j, by simpa using hj⟩
  mem_or i n hn := (h.mem_or (f i) n hn).imp_right fun ⟨j, hj, hn⟩ =>
    ⟨f.symm j, fun hi => hj (by rw [← hi, f.apply_symm_apply]), by simpa using hn⟩

section Weights

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {ι : Type u}
  {D : CellDatum k H ι X (X →+ ℤ)} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  (hA : IsReductive k A) {Pd : Pinning k A (Module.Dual ℤ X)} (hd : P.IsDual Pd)

include hH hA hd hev htor in
/-- **Translations of dual representations**: the highest weights of an irreducible representation
of the dual group and of its dual give opposite translations, up to arcs. -/
theorem exists_tpow_neg_eq {M M' : FDComod.{u, u} k A} [Simple M] [Simple M'] [ExactPairing M M']
    {l l' : Module.Dual ℤ X} (hl : Pd.IsHighestWeight M l) (hl' : Pd.IsHighestWeight M' l') :
    ∃ a c : ArcGroup k H k, D.tpow (ofAdd (-l.toAddMonoidHom)) = ArcGroup.toLoopGroup k H k a *
      D.tpow (ofAdd l'.toAddMonoidHom) * ArcGroup.toLoopGroup k H k c := by
  obtain ⟨a, ha⟩ := hd.exists_loopPoint_neg_eq hH hA hl hl'
  rw [BorelTorus.loopPoint_eq_tpow hev htor, BorelTorus.loopPoint_eq_tpow hev htor] at ha
  exact ⟨a, a⁻¹, by rw [ha, map_inv]⟩

end Weights

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory smooth_base
  pointShifts

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : Pinning k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M →
      ρ.IsSatakeModule P.toBorelTorus (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P.toBorelTorus E)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hbrd : P.HasBasedRootDatum D.P b)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  (hLM : ∀ U V, HasUniversalProduct L U V) {A : Type u} [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A) {Pd : Pinning k A (Module.Dual ℤ X)}
  (hd : P.IsDual Pd) (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Monoidal]
  [S.Additive]
  (hS : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V, Simple V →
    Pd.IsHighestWeight V l → ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom
      (S.obj V))

variable {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
  {e' : sheafColours (affineLine k).deRham} (he' : IsCharacterSheaf e')
  (hee' : Nonempty ((toSheafColours _).obj (hoObj e₀) ⊗ e' ≅ 𝟙_ _))
  {W W' : sheafColours (framedChains k H 1).deRham}
  (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) 0 W)
  (hW' : IsWhittakerCrystal D b b.height e' 0 W')

include hH hE hloc hpull hE₀ hρ hLE hroot hev htor hpos hlpos hLM hA hd hS hbrd he₀ he' hee' hW hW'

/-- **Doubling**: the convolutions of Whittaker crystals of `1` with objects that belong to dual
irreducible representations have values on one orbit only. -/
theorem orbitDegrees_eq_empty {V V' : Subtype Pd.IsDominantWeight → FDComod.{u, u} k A}
    (hV : ∀ κ, Simple (V κ) ∧ Pd.IsHighestWeight (V κ) κ) [∀ κ, ExactPairing (V κ) (V' κ)]
    {Φ Φ' : Subtype Pd.IsDominantWeight →
      sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : ∀ κ, IsConvolution L (S.obj (V κ)) 0 (Φ κ))
    (hΦ' : ∀ κ, IsConvolution L (S.obj (V' κ)) 1 (Φ' κ)) {ν κ : Subtype Pd.IsDominantWeight}
    (hνκ : ν ≠ κ) : orbitDegrees P.toBorelTorus D ((Φ κ).obj W') ν.1.toAddMonoidHom = ∅ ∧
      orbitDegrees P.toBorelTorus D ((Φ' κ).obj W) ν.1.toAddMonoidHom = ∅ := by
  have := hH.1
  have := hA.1
  have he := isCharacterSheaf he₀
  obtain ⟨F, hF⟩ := exists_hasKernel (𝟙 (framedChains k H 1).deRham)
    (isUniversallyLeftAdjointable_toFinal hH) W'
  obtain ⟨G, hG, hGΦ⟩ := exists_additive_pairing hH hE hLE (W := W) hF
  -- representations of the dual group
  obtain ⟨ιA, _, RA, -, _, ⟨FA⟩⟩ := hA.exists_rootDecomposition Pd.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero Pd.torus_surjective Pd.isMaximalTorus
      hA hξ
  obtain ⟨hss, hall, hiso, -, -⟩ := BorelTorus.representations_of_rootDecomposition FA hA
  let c (κ : Subtype Pd.IsDominantWeight) : X →+ ℤ := κ.1.toAddMonoidHom
  have hc (κ) : P.IsDominant (c κ) := (hd.isDominantWeight_iff hH hA).1 κ.2
  let f : Subtype Pd.IsDominantWeight ≃ {κ // P.IsDominant κ} :=
    { toFun := fun κ => ⟨c κ, hc κ⟩
      invFun := fun κ => ⟨κ.1.toIntLinearMap, (hd.isDominantWeight_iff hH hA).2 κ.2⟩
      left_inv := fun κ => Subtype.ext (LinearMap.toAddMonoidHom_injective rfl)
      right_inv := fun κ => rfl }
  let s (ν κ : Subtype Pd.IsDominantWeight) : Set ℤ :=
    orbitDegrees P.toBorelTorus D ((Φ κ).obj W') (c ν)
  let T (M : FDComod.{u, u} k A) : Set ℤ :=
    {n | n - 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) ∈
      degrees pointModule (G.obj (S.obj M))}
  have hT {M N : FDComod.{u, u} k A} (i : M ≅ N) : T M = T N := by
    simp only [T, degrees_congr (F := pointModule (k := k)) (G.mapIso (S.mapIso i))]
  have hT' {n : ℕ} {N : Fin n → FDComod.{u, u} k A} {B : Bicone N} (hB : B.IsBilimit) :
      T B.pt = ⋃ i, T (N i) := by
    have : (pointModule (k := k)).IsHomological :=
      CoarseFunctor.Joint.isHomological_chartModule (X := ClassicalPrestack.base k)
        (CommAlgCat.of k k)
    ext n
    have := Set.ext_iff.1 (degrees_pt (F := pointModule (k := k))
      (isBilimitOfPreserves (S ⋙ G) hB)) (n - 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)))
    simpa [T] using this
  -- the degrees of the convolutions on the left
  have hIC (κ) : ρ.IsIntersectionCohomologySystem P.toBorelTorus (c κ) (S.obj (V κ)) :=
    hS κ.1 (hc κ) _ (hV κ).1 (hV κ).2
  have hs (ν κ) (h : (s ν κ).Nonempty) : P.DominanceLE (c ν) (c κ) :=
    dominanceLE_of_nonempty hE hLE hH R hroot hev htor hpos hlpos hW' (hc κ) (hIC κ) (hΦ κ)
      ⟨1, 1, by simp⟩ h
  have hs₀ (κ) : s κ κ = {0} := by
    ext n
    simp [s, orbitDegrees, IsUnitIn.pointDegrees_eq (isUnitIn_loopValue hE hLE hH R hroot hev htor
      hpos hlpos (hc κ) (hIC κ) ⟨1, 1, by simp⟩ hloc hpull hE₀ hρ he' hW' (hΦ κ)), c]
  -- those of the convolutions on the right
  have ht {M₀ M : FDComod.{u, u} k A} (hM : Simple M₀ ∧ Simple M) [ExactPairing M₀ M]
      {μ : Subtype Pd.IsDominantWeight} (hμ : Pd.IsHighestWeight M₀ μ)
      {Ψ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
      (hΨ : IsConvolution L (S.obj M) 1 Ψ) :
      (∀ {ν}, (orbitDegrees P.toBorelTorus D (Ψ.obj W) (c ν)).Nonempty →
        P.DominanceLE (c ν) (c μ)) ∧ orbitDegrees P.toBorelTorus D (Ψ.obj W) (c μ) = {0} ∧
      ∀ κ, IsFilteredBy (T (V κ ⊗ M)) fun ν => s ν κ +
        orbitDegrees P.toBorelTorus D (Ψ.obj W) (c ν) := by
    have := hM.1
    have := hM.2
    obtain ⟨-, ⟨μ', hμ', -⟩, h₁⟩ := hall M hM.2
    have hM' := hS μ' ((hd.isDominantWeight_iff hH hA).1 (h₁ μ' hμ')) M hM.2 hμ'
    have h := exists_tpow_neg_eq hH hev htor hA hd hμ hμ'
    refine ⟨fun hν => dominanceLE_of_nonempty hE hLE hH R hroot hev htor hpos hlpos hW (hc μ) hM'
      hΨ (by simpa using h) hν, ?_, fun κ => ?_⟩
    · ext n
      simp [orbitDegrees, IsUnitIn.pointDegrees_eq (isUnitIn_loopValue hE hLE hH R hroot hev htor
        hpos hlpos (hc μ) hM' (by simpa using h) hloc hpull hE₀ hρ he hW hΨ)]
    · obtain ⟨Θ, hΘ⟩ := exists_isConvolution hH L (S.obj (V κ) ⊗ S.obj M) 1
      obtain ⟨g⟩ := hGΦ _ _ hΘ
      have key := isFilteredBy_pairing hH R hroot hev htor hlpos hE hLE hpos hbrd he he' hee' hW hW'
        (hLM _ _) hΨ (hΦ κ) hΘ hF (hc μ) hM' h
      have h₂ : pointDegrees (F.obj (Θ.obj W)) =
          degrees pointModule (G.obj (S.obj (V κ ⊗ M))) :=
        (pointDegrees_congr g.symm).trans ((pointDegrees_obj _).trans
          (degrees_congr (G.mapIso (Functor.Monoidal.μIso S _ _))))
      rw [h₂] at key
      exact cast (congrArg (IsFilteredBy _) (funext fun ν => add_comm _ _)) (key.comp f)
  -- dominance
  have hlow {κ μ} (h : P.DominanceLE (c κ) (c μ)) :
      κ = μ ∨ (c κ P.twoRho).toNat < (c μ P.twoRho).toNat := by
    obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hH h
    have h₁ := twoRho_nonneg_of_isDominant P.toBorelTorus (hc κ)
    have h₂ := twoRho_nonneg_of_isDominant P.toBorelTorus (hc μ)
    rw [AddMonoidHom.sub_apply] at hn
    obtain rfl | h₀ := eq_or_ne n 0
    · exact .inl (Subtype.ext (LinearMap.toAddMonoidHom_injective (sub_eq_zero.1 (hn' rfl)).symm))
    · exact .inr (by omega)
  let o : Subtype Pd.IsDominantWeight := ⟨0, fun l _ => (map_zero l).ge⟩
  have hlow₀ {κ} (h : P.DominanceLE (c κ) (c o)) : κ = o := (hlow h).resolve_right (by
    have : c o P.twoRho = 0 := rfl
    omega)
  -- the trivial representation
  have hone := FDComod.simple_of_finrank_eq_one _ (FDComod.finrank_tensorUnit (k := k) (A := A))
  have hone₀ : Pd.IsHighestWeight (𝟙_ (FDComod.{u, u} k A)) o := by
    obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ := hall _ hone
    obtain rfl := eq_zero_of_isHighestWeight_unit hμ
    exact hμ
  obtain ⟨i₀⟩ := (hiso _ _ (hV o).1 hone _ _ (hV o).2 hone₀).2 rfl
  have hV' (κ) : Simple (V' κ) := by
    have := (hV κ).1
    let _ : HasRightDual (V κ) := ⟨V' κ⟩
    exact simple_rightDual hss (V := V κ)
  have hcone {κ} {n : ℤ} (hn : n ∈ T (V κ)) : n ∈ s o κ := by
    obtain ⟨Ψ, hΨ⟩ := exists_isConvolution hH L (S.obj (𝟙_ _)) 1
    obtain ⟨h₁, h₂, h₃⟩ := ht ⟨hone, hone⟩ hone₀ hΨ
    rw [← hT (ρ_ (V κ))] at hn
    obtain ⟨ν, a, ha, a', ha', rfl⟩ := (h₃ κ).exists_mem n hn
    obtain rfl := hlow₀ (h₁ ⟨a', ha'⟩)
    rw [h₂, Set.mem_singleton_iff] at ha'
    simpa [ha'] using ha
  have hpos' {κ} {n : ℤ} (hn : n ∈ T (V κ)) (hκ₀ : κ.1 ≠ 0) : 1 ≤ n := by
    obtain ⟨Ψ, hΨ⟩ := exists_isConvolution hH L (S.obj (V κ)) 1
    obtain ⟨-, ⟨μ, hμ, -⟩, h⟩ := hall (V' κ) (hV' κ)
    have : ExactPairing (V' κ) (V κ) := BraidedCategory.exactPairing_swap (V κ) (V' κ)
    obtain ⟨h₁, -, h₃⟩ := ht ⟨hV' κ, (hV κ).1⟩ (μ := ⟨μ, h μ hμ⟩) hμ hΨ
    rw [← hT (λ_ (V κ)), ← hT (whiskerRightIso i₀ (V κ))] at hn
    obtain ⟨ν, a, ha, a', ha', rfl⟩ := (h₃ o).exists_mem n hn
    obtain rfl := hlow₀ (hs _ _ ⟨a, ha⟩)
    rw [hs₀, Set.mem_singleton_iff] at ha
    simp only [ha, zero_add]
    exact one_le_of_mem_orbitDegrees hH hE hLE R hroot hev htor hpos hlpos hE₀ he₀ hW (hc κ)
      (hIC κ) (fun h => hκ₀ (LinearMap.toAddMonoidHom_injective h)) hΨ ha'
  have hr (κ) := ht ⟨(hV κ).1, hV' κ⟩ (hV κ).2 (hΦ' κ)
  exact eq_empty_of_isFilteredBy_tensor (P := Pd.toBorelTorus) hA hT hT' (D := V') hV
    (fun κ => ⟨inferInstance⟩)
    (fun κ ⟨n, hn⟩ => hd.mem_closure_positiveRoots hH (hs o κ ⟨n, hcone hn⟩))
    (fun κ n hn => hpos' hn) (s := s)
    (t := fun ν κ => orbitDegrees P.toBorelTorus D ((Φ' κ).obj W) (c ν))
    (d := fun κ => (c κ P.twoRho).toNat) (fun ν κ h => hlow (hs ν κ h))
    (fun ν κ h => hlow ((hr κ).1 h)) hs₀ (fun κ => (hr κ).2.1) (fun κ μ => (hr μ).2.2 κ) hνκ

/-- **Convolutions of Whittaker crystals live on one orbit**: at the translations by other dominant
weights the values vanish, for convolution on both sides. -/
theorem isZero_loopValue_of_ne {κ ν : X →+ ℤ} (hκ : P.IsDominant κ) (hν : P.IsDominant ν)
    (hνκ : ν ≠ κ) :
    (∀ (V : ρ.SatakeCategory P.toBorelTorus),
      ρ.IsIntersectionCohomologySystem P.toBorelTorus κ V → ∀ Φ, IsConvolution L V 0 Φ →
        IsZero (loopValue (Φ.obj W') (D.tpow (ofAdd ν)))) ∧
    ∀ (κ' : X →+ ℤ) (V : ρ.SatakeCategory P.toBorelTorus), P.IsDominant κ' →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus κ' V →
        (∃ a c : ArcGroup k H k, D.tpow (ofAdd (-κ)) = ArcGroup.toLoopGroup k H k a *
          D.tpow (ofAdd κ') * ArcGroup.toLoopGroup k H k c) → ∀ Φ, IsConvolution L V 1 Φ →
            IsZero (loopValue (Φ.obj W) (D.tpow (ofAdd ν))) := by
  have := hH.1
  have := hA.1
  obtain ⟨ιA, _, RA, -, _, ⟨FA⟩⟩ := hA.exists_rootDecomposition Pd.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero Pd.torus_surjective Pd.isMaximalTorus
      hA hξ
  obtain ⟨hss, hall, -, hex, -⟩ := BorelTorus.representations_of_rootDecomposition FA hA
  choose V₀ hV₀ using fun κ : Subtype Pd.IsDominantWeight => hex κ κ.2
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  choose Φl hΦl using fun κ => exists_isConvolution hH L (S.obj (V₀ κ)) 0
  choose Φr hΦr using fun κ => exists_isConvolution hH L (S.obj (V₀ κ)ᘁ) 1
  let f (κ : X →+ ℤ) (hκ : P.IsDominant κ) : Subtype Pd.IsDominantWeight :=
    ⟨κ.toIntLinearMap, (hd.isDominantWeight_iff hH hA).2 hκ⟩
  have h₀ := orbitDegrees_eq_empty hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos hlpos hbrd hLM
    hA hd S hS he₀ he' hee' hW hW' hV₀ (V' := fun κ => (V₀ κ)ᘁ) hΦl hΦr (ν := f ν hν) (κ := f κ hκ)
    fun h => hνκ (congrArg (fun κ => κ.1.toAddMonoidHom) h)
  have hz {B B' : sheafColours (framedChains k H 1).deRham} (i : B' ≅ B)
      (h : orbitDegrees P.toBorelTorus D B ν = ∅) : IsZero (loopValue B' (D.tpow (ofAdd ν))) := by
    refine (pointDegrees_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun n hn => ?_)).of_iso
      ((colourPullback _).mapIso i)
    exact (Set.ext_iff.1 h (n - ν P.twoRho)).1 (show n - ν P.twoRho + ν P.twoRho ∈
      pointDegrees (loopValue B (D.tpow (ofAdd ν))) by rwa [sub_add_cancel])
  have hΦ {U V : ρ.SatakeCategory P.toBorelTorus} (i : U ≅ V) {j : Fin 2} {Φ Φ'}
      (h : IsConvolution L U j Φ) (h' : IsConvolution L V j Φ') : Nonempty (Φ ≅ Φ') :=
    h.nonempty_iso ((colourPullback _).mapIso ((toSheafColours _).mapIso
      ((satakeCrystal L).mapIso i))) h'
  refine ⟨fun V hV Φ h => ?_, fun κ' V hκd hV hκ' Φ h => ?_⟩
  · obtain ⟨i⟩ := (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hH P.toBorelTorus
      ρ hκ hκ hV (hS (f κ hκ).1 hκ _ (hV₀ _).1 (hV₀ _).2)).2 rfl
    obtain ⟨j⟩ := hΦ i h (hΦl (f κ hκ))
    exact hz (j.app W') h₀.1
  · have := (hV₀ (f κ hκ)).1
    have hs := simple_rightDual hss (V := V₀ (f κ hκ))
    obtain ⟨-, ⟨μ, hμ, -⟩, h₁⟩ := hall _ hs
    have hμ' := (hd.isDominantWeight_iff hH hA).1 (h₁ μ hμ)
    obtain ⟨i⟩ := (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hH P.toBorelTorus
      ρ hκd hμ' hV (hS μ hμ' _ hs hμ)).2 (by
        obtain ⟨a, a', h⟩ := hκ'
        obtain ⟨a₁, a₁', h₁⟩ := exists_tpow_neg_eq hH hev htor hA hd (hV₀ (f κ hκ)).2 hμ
        have hb {l : X →+ ℤ} := BorelTorus.isDominant_iff (l := l) hev hpos
        exact D.arcCell_unique b (htor ▸ P.torus_surjective) (hb.1 hκd) (hb.1 hμ')
          ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, h⟩ ⟨_, ⟨a₁, rfl⟩, _, ⟨a₁', rfl⟩, h₁⟩)
    obtain ⟨j⟩ := hΦ i h (hΦr (f κ hκ))
    exact hz (j.app W) h₀.2

end SatakeTheory.MainEquivalence

end
