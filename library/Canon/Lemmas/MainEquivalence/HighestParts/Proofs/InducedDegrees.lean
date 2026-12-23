import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.LargestDegree
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.SatakePoles

/-!
# Crystals of intersection cohomology on induced bundles of large degree

Let `M` be a Levi subgroup of a reductive group `G`, and let `μ` be a dominant coweight of `G`.  On
the pairs of bundles induced from `M` whose degree is that of `μ`, the crystal of the intersection
cohomology object of `μ` is that of `M`, up to a shift.  On those of larger degree it is zero.

## Main results

* `MainEquivalence.zeroOver_induceDegree_satakeCrystal`: degrees larger than that of `μ`.
* `MainEquivalence.isShift_induceDegree`: all degrees that are at least that of `μ`.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry SatakeTheory
open LanglandsStatement.MatrixRealisation PositiveGradedBialgebra SatakeTheory.Parabolic
open SatakeTheory.OneLabel InfinityCat
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (QCoh underlyingPullback schemeDeRham)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory (exists_cartan_extension loopTranslation)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Zero is a shift of zero. -/
theorem isShift_of_zeroOver_univ {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {M N : Crystals P} (hM : ZeroOver Set.univ M) (hN : ZeroOver Set.univ N) (n : ℤ) :
    IsShift (QCoh P.deRham : SSet.{u + 1}) n M.as.as N.as.as := by
  obtain ⟨K, hK⟩ := exists_crystal_isShift n M
  have h₁ := SatakeTheory.MainEquivalence.isZero_iff_zeroOver_univ.2
    (zeroOver_of_isShift ((hK K).2 ⟨Iso.refl _⟩) hM)
  have h₂ := SatakeTheory.MainEquivalence.isZero_iff_zeroOver_univ.2 hN
  exact (hK N).2 ⟨h₁.iso h₂⟩

/-- The lattice of a loop at a point of its base is that of the loop over the residue field. -/
theorem windowPoint_eq_loopPoint_residueField {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {σ : MatrixRealisation k H} {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    {N : ℕ} (h : OneLabel.HasLevel σ N g) (p : PrimeSpectrum R) :
    windowPoint h p = (σ.loopPoint N (pointsMap k H (mapCoeffAlgHom
      (IsScalarTower.toAlgHom k R p.asIdeal.ResidueField)) g)).left
        (IsLocalRing.closedPoint p.asIdeal.ResidueField) := by
  let K := p.asIdeal.ResidueField
  let f : R ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R K)
  have hq : Spec.map (CommRingCat.ofHom f.hom.toRingHom) (IsLocalRing.closedPoint K) = p :=
    PrimeSpectrum.ext ((congrArg (Ideal.comap (algebraMap R K))
      (Ideal.eq_bot_of_prime (K := K) (IsLocalRing.closedPoint K).asIdeal)).trans
        (Ideal.ker_algebraMap_residueField _))
  change _ = (σ.loopPoint N (pointsMap k H (mapCoeffAlgHom f.hom) g)).left
    (IsLocalRing.closedPoint K)
  rw [← windowPoint_eq_loopPoint_of_field (h.map f.hom), ← map_windowPoint h f.hom]
  exact congrArg (windowPoint h) hq.symm

section Degrees

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus) {σ : MatrixRealisation k H}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) {χ : Λ}
  (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → 0 ≤ c χ)
  {x : L} (hx : IsGroupLikeElem k x) (hxχ : T'.torus x = .single χ 1)

include hH hM hT hμ hχ hx hxχ

/-- **Lattices of chains of bundles of a Levi subgroup** in a Schubert variety have bounded
degrees. -/
theorem le_of_windowPoint_mem_schubertVariety {N : ℕ} (hN : σ.IsBounded N (T.loopPoint μ))
    {c : LoopChain k L (Fin 2)} (h : OneLabel.HasLevel σ N ((LoopChain.mapLoops φ c).between 0 1))
    {p : PrimeSpectrum c.base} (hp : windowPoint h p ∈ σ.schubertVariety T N μ) {d : ℤ}
    (hd : LoopChain.hasDegree x d (1 : Fin 2) 0 c) : d ≤ μ χ := by
  let K := p.asIdeal.ResidueField
  let f : c.base ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.base K)
  let g : LoopGroup k L K := pointsMap k L (mapCoeffAlgHom f.hom) (c.between 0 1)
  have eg : pointsMap k H (mapCoeffAlgHom f.hom) ((LoopChain.mapLoops φ c).between 0 1) =
      Points.comap φ g := by
    have h : (LoopChain.mapLoops φ c).between 0 1 = Points.comap φ (c.between 0 1) := by
      rw [LoopChain.between, LoopChain.between, map_mul, map_inv]
      rfl
    rw [h]
    rfl
  have hg := h.map f.hom
  have hw := windowPoint_eq_loopPoint_residueField h p
  have e : (LoopChain.push c f).between 1 0 = g⁻¹ := by
    have h' : (c.between 0 1)⁻¹ = (c.loop 1)⁻¹ * c.loop 0 := by
      rw [LoopChain.between, mul_inv_rev, inv_inv]
    rw [← map_inv, h', map_mul, map_inv]
    exact congrArg₂ (fun x y => x⁻¹ * y) (DiscChange.loops_ofUnit_one f _)
      (DiscChange.loops_ofUnit_one f _)
  obtain ⟨v, hv, hv'⟩ := LoopChain.hasDegree.map hx (LoopChain.toPush c f) hd
  obtain ⟨κ, hκ, a, b, eκ⟩ := exists_cartan_extension T' K hM g
  obtain ⟨u, hu, hu'⟩ := exists_pointHom_inv_eq hx hxχ eκ
  have e' : Points.comap φ g = ArcGroup.toLoopGroup k H K (Points.comap φ a) *
      loopTranslation T κ K * ArcGroup.toLoopGroup k H K (Points.comap φ b) := by
    rw [eκ, map_mul, map_mul, FurtherNotions.SchubertVariety.loopTranslation_eq_map,
      FurtherNotions.SchubertVariety.loopTranslation_eq_map, ← comap_loopPoint hT]
    rfl
  rw [hw] at hp
  have hle : T.DominanceLE κ μ :=
    dominanceLE_of_loopPoint_mem hH hμ hN hg.isBounded (eg.trans e') hp
  have hκ' : κ χ = d := neg_injective (eq_of_single_mul_eq hu hv (hu'.symm.trans (e ▸ hv')))
  have h₀ : 0 ≤ (μ - κ) χ := AddSubmonoid.closure_induction (motive := fun c _ => 0 ≤ c χ)
    (fun c hc => by
      obtain ⟨α, hα, hc⟩ := hc
      exact hχ α hα c hc) le_rfl (fun c d _ _ hc hd => add_nonneg hc hd) hle
  rw [AddMonoidHom.sub_apply, hκ'] at h₀
  omega

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, σ.IsSatakeModule T N M →
      σ.IsSatakeModule T (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  {S : LatticeCrystals σ (P := σ.IsSatakeModule T)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k)) hP}
  (hS : S.crystal = levelCrystal σ T E) {A : σ.SatakeCategory T}
  (hA : σ.IsIntersectionCohomologySystem T μ A)

include hE hS hA

/-- **The crystal of intersection cohomology** of `μ` vanishes on induced bundles of degree larger
than that of `μ`. -/
theorem zeroOver_induceDegree_satakeCrystal {d : ℤ} (hd : μ χ < d) :
    ZeroOver Set.univ ((crystalPullback (induceDegree hx d φ (1 : Fin 2) 0)).obj
      ((satakeCrystal S).obj A)) := by
  obtain ⟨m, hm⟩ := id hA
  have h₀ := SatakeTheory.MainEquivalence.zeroOver_satakeCrystal hE hS hA
  refine zeroOver_crystalPullback (fun b _ => ?_) h₀
  refine ⟨m, fun N hN h => ?_⟩
  rintro _ ⟨p, rfl⟩ hp
  have hb := (hm N hN).1
  refine absurd (le_of_windowPoint_mem_schubertVariety hH hM hT hμ hχ hx hxχ hb (c := b.obj) h
    (p := p) ?_ b.property) (not_le.2 hd)
  exact closure_minimal (fun x hx => ((σ.schubertVariety_inter_closedPoints hH T
    ⟨_, T.loopPoint μ, ⟨hb, 1, by simp⟩, rfl⟩).ge hx).1) isClosed_closure hp

end Degrees

section Parts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H)
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ)
  (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c →
    0 ≤ c (T.twoRho - T'.twoRho) ∧ (c (T.twoRho - T'.twoRho) = 0 ↔ l α = 0))
  {x : L} (hx : IsGroupLikeElem k x) (hxχ : T'.torus x = .single (T.twoRho - T'.twoRho) 1)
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
  {hP : ∀ N M, σ.IsSatakeModule T N M →
      σ.IsSatakeModule T (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  {S : LatticeCrystals σ (P := σ.IsSatakeModule T)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k)) hP}
  (hS : S.crystal = levelCrystal σ T E)
  {hP' : ∀ N M, (σ.restrict hφ).IsSatakeModule T' N M → (σ.restrict hφ).IsSatakeModule T' (N + 1)
      ((pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)).obj M)}
  {S' : LatticeCrystals (σ.restrict hφ) (P := (σ.restrict hφ).IsSatakeModule T')
    (F := fun N => pushforwardDModule ((σ.restrict hφ).ambientInclusion N k)) hP'}
  (hS' : S'.crystal = levelCrystal (σ.restrict hφ) T' E)
  {A : σ.SatakeCategory T} (hA : σ.IsIntersectionCohomologySystem T μ A)
  {A' : (σ.restrict hφ).SatakeCategory T'} {d : ℕ} (hd : μ (T.twoRho - T'.twoRho) ≤ d)
  (hA' : μ (T.twoRho - T'.twoRho) = d → (σ.restrict hφ).IsIntersectionCohomologySystem T' μ A')
  (hA₀ : μ (T.twoRho - T'.twoRho) < d → ZeroOver Set.univ ((satakeCrystal S').obj A'))

include hH hl hM hker hT hpos hμ hE hloc hpull hS hS' hA hd hA' hA₀ hχ hxχ

/-- On bundles induced from `M` of one degree the crystal of intersection cohomology of `G` is that
of `M`, shifted by the degree. -/
theorem isShift_induceDegree : IsShift
    (QCoh (degreeChains hx d (1 : Fin 2) 0).deRham : SSet.{u + 1}) d
    ((crystalPullback (induceDegree hx d φ (1 : Fin 2) 0)).obj ((satakeCrystal S).obj A)).as.as
    ((crystalPullback (restrictPointsι _ _ (LoopChain.hasDegree.map hx))).obj
      ((satakeCrystal S').obj A')).as.as := by
  obtain hlt | heq := hd.lt_or_eq
  · exact isShift_of_zeroOver_univ (zeroOver_induceDegree_satakeCrystal hH hM hT hμ
      (fun α hα c hc => (hχ α hα c hc).1) hx hxχ hE hS hA hlt)
        (zeroOver_crystalPullback (fun _ _ => Set.mem_univ _) (hA₀ hlt)) _
  · obtain ⟨Θ, hΘ, ⟨e⟩⟩ := exists_inducedPart hx (μ (T.twoRho - T'.twoRho)) φ
    have hD : IsInducedPart hx (μ (T.twoRho - T'.twoRho)) φ ((satakeCrystal S).obj A)
        (Θ.obj ((satakeCrystal S).obj A)) := ⟨hΘ _, ⟨e.app _⟩⟩
    have h := isShift_inducedPart hH hl hM hφ hker hT hpos σ hμ hχ hx hxχ hE hloc hpull hS hS' hA
      (hA' heq) (a := d) (by rw [← heq, map_sub]) hD
    rw [← heq]
    rw [← heq] at h
    exact .of_iso (Prestack.isStableCategory_qcoh _) (e.app _) (Iso.refl _)
      (isShift_crystalPullback _ h)

end Parts

end MainEquivalence

end
