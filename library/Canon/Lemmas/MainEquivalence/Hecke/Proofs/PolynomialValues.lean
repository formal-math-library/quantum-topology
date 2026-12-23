import Canon.Lemmas.MainEquivalence.Hecke.PolynomialPoints
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WindowValues
import Canon.Lemmas.MainEquivalence.Kernels.CommonExtensions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantChainRoots

/-!
# Values of a kernel over polynomial rings

A crystal on the affine Grassmannian over an open of the curve may come, at the loops of a level,
from a crystal on the lattice ambient.  Its values at these loops come from the lattice ambient
smooth locally.  Over a polynomial ring over a smooth domain they do so after an extension of the
ring of coefficients alone, if the point has a chart with spinors where one coefficient is
invertible: square roots over an affine space are those at zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_domain_of_comap_eq_bot`: smooth domains over a prime.
* `SatakeTheory.MainEquivalence.exists_hasWindowValue_of_isChartedIn`: values over polynomial rings.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke InfinityCat SSet
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.MainEquivalence

/-- **Smooth domains over a prime**: an algebra of finite type with a prime over zero maps to a
smooth domain into which the ring below embeds. -/
theorem exists_smooth_domain_of_comap_eq_bot {k S G : Type u} [Field k] [PerfectField k]
    [CommRing S] [Algebra k S] [CommRing G] [Algebra k G] [Algebra.FiniteType k G] (φ : S →ₐ[k] G)
    (p : PrimeSpectrum G) (hp : ∀ s, φ s ∈ p.asIdeal → s = 0) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : IsDomain S') (_ : Algebra k S') (_ : Algebra.Smooth k S')
      (j : G →ₐ[k] S'), Function.Injective (j.comp φ) := by
  let i : G →ₐ[k] p.asIdeal.ResidueField := IsScalarTower.toAlgHom k G _
  obtain ⟨S', _, _, _, _, _, κ, -, -, j, -, hj, -⟩ :=
    _root_.MainEquivalence.exists_smooth_domain i i (g := 1) (by simp)
  refine ⟨S', _, ‹_›, _, ‹_›, j, (injective_iff_map_eq_zero _).2 fun s hs => hp s ?_⟩
  have : i (φ s) = 0 := (AlgHom.congr_fun hj (φ s)).symm.trans ((congrArg κ hs).trans (map_zero κ))
  exact Ideal.algebraMap_residueField_eq_zero.1 this

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H]
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {ρ : MatrixRealisation k H} {N : ℕ}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  (K : SchemeCrystals (ρ.latticeAmbient N k)) (hρ : IsSelfDual ρ)

/-- **Values over polynomial rings** come from the lattice ambient, after an extension of the ring
of coefficients. -/
theorem exists_hasWindowValue_of_isChartedIn
    (i : (hoPullback (windowChains hV ht hH 𝒜 F P hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F P hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    {S σ : Type u} [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] [Finite σ]
    {a : (openGrassmannian H V).obj} (e : MvPolynomial σ S ≃ₐ[k] (openGrassmannian H V).p.obj a)
    (ha : IsLoopClass ρ N ((movingClass hV ht).cls a)) {r : S} (hr : r ≠ 0)
    (h : ∀ {b : (openGrassmannian H V).obj} (m : a ⟶ b),
      IsUnit (((openGrassmannian H V).p.map m).hom (e (.C r))) → isChartedIn V 𝒜 F b) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : IsDomain S') (_ : Algebra k S') (_ : Algebra.Smooth k S')
      (q : S →ₐ[k] S') (_ : Function.Injective q), ∀ {b : (openGrassmannian H V).obj} (m : a ⟶ b)
        (f : S' →ₐ[k] (openGrassmannian H V).p.obj b),
        (∀ s, ((openGrassmannian H V).p.map m).hom (e (.C s)) = f (q s)) →
          HasWindowValue hV ht hL J K b := by
  let Y := openGrassmannian H V
  -- the point at zero
  let S₁ := Localization.Away r
  have hr' := powers_le_nonZeroDivisors_of_noZeroDivisors hr
  have : IsDomain S₁ := IsLocalization.isDomain_localization hr'
  let φ₀ : MvPolynomial σ S →ₐ[k] S₁ := (IsScalarTower.toAlgHom k S S₁).comp
    ((MvPolynomial.aeval fun _ => (0 : S)).restrictScalars k)
  obtain ⟨a₀, m₀, e₀, hm₀⟩ := Y.exists_lift_iso a (S := .of k S₁)
    (CommAlgCat.ofHom (φ₀.comp e.symm.toAlgHom))
  let E₀ : S₁ ≃ₐ[k] Y.p.obj a₀ := CommAlgCat.algEquivOfIso e₀
  replace hm₀ z : (Y.p.map m₀).hom (e z) = E₀ (φ₀ z) := by
    rw [hm₀]
    exact congrArg (fun z => E₀ (φ₀ z)) (e.symm_apply_apply z)
  have hC s : φ₀ (.C s) = algebraMap S S₁ s := congrArg (algebraMap S S₁) (MvPolynomial.aeval_C _ s)
  have hX i : φ₀ (.X i) = 0 :=
    (congrArg (algebraMap S S₁) (MvPolynomial.aeval_X _ i)).trans (map_zero _)
  have hr₀ : IsUnit ((Y.p.map m₀).hom (e (.C r))) := by
    rw [hm₀, hC]
    exact (IsLocalization.Away.algebraMap_isUnit r).map E₀
  have : IsDomain (Y.p.obj a₀) := E₀.symm.toMulEquiv.isDomain
  let a₀' : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).obj :=
    ⟨⟨a₀, h m₀ hr₀⟩, (movingClass hV ht).level_of_hom m₀ ha⟩
  obtain ⟨c, n, ⟨s⟩, hn, p, hp⟩ :=
    (openSchemeWindow hV ht hH 𝒜 F P hρ N).isDoubleCover.exists_smooth a₀'
      (⊥ : PrimeSpectrum (Y.p.obj a₀)) (inferInstanceAs (_root_.IsReduced (Y.p.obj a₀)))
  let n₀ : a₀ ⟶ c.obj.obj := n.hom.hom
  replace hn : (Y.p.map n₀).hom.toRingHom.Smooth := hn
  replace hp z (hz : (Y.p.map n₀).hom z ∈ p.asIdeal) : z = 0 := by
    have : z ∈ (PrimeSpectrum.comap (Y.p.map n₀).hom.toRingHom p).asIdeal := hz
    exact (congrArg (z ∈ PrimeSpectrum.asIdeal ·) hp).mp this
  have : Algebra.FiniteType k (Y.p.obj c.obj.obj) := by
    have : Algebra.FiniteType k S₁ := .trans (S := S) inferInstance inferInstance
    have h := (RingHom.FiniteType.of_finitePresentation hn.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 (.equiv this E₀))
    rwa [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, RingHom.finiteType_algebraMap] at h
  -- an extension of the coefficients
  let φ : S →ₐ[k] Y.p.obj c.obj.obj :=
    (Y.p.map n₀).hom.comp (E₀.toAlgHom.comp (IsScalarTower.toAlgHom k S S₁))
  obtain ⟨S', _, _, _, _, j, hj⟩ := exists_smooth_domain_of_comap_eq_bot φ p fun s hs =>
    IsLocalization.injective S₁ hr' (((map_eq_zero_iff E₀ E₀.injective).1 (hp _ hs)).trans
      (map_zero (algebraMap S S₁)).symm)
  obtain ⟨c', n', e', hn'⟩ := ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).exists_lift_iso c
    (S := .of k S') (CommAlgCat.ofHom j)
  let n₁ : c.obj.obj ⟶ c'.obj.obj := n'.hom.hom
  let ε : S' ≃ₐ[k] Y.p.obj c'.obj.obj := CommAlgCat.algEquivOfIso e'
  replace hn' z : (Y.p.map n₁).hom z = ε (j z) := congrArg (fun f => f.hom z) hn'
  -- the point over the polynomial ring
  obtain ⟨b, m, E, hm, hfactor⟩ := Y.exists_mvPolynomial_point (j.comp φ) e
  have hb : IsUnit ((Y.p.map m).hom (e (.C r))) := by
    rw [hm, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
    exact (((((IsLocalization.Away.algebraMap_isUnit r).map E₀).map (Y.p.map n₀).hom).map j).map
      MvPolynomial.C).map E
  let b' : ((chartedMovingClass hV ht hH 𝒜 F).levelPart ρ N).obj :=
    ⟨⟨b, h m hb⟩, (movingClass hV ht).level_of_hom m ha⟩
  have key z : (Y.p.map (m₀ ≫ n₀ ≫ n₁)).hom (e z) = ε (j ((Y.p.map n₀).hom (E₀ (φ₀ z)))) := by
    rw [Functor.map_comp, Functor.map_comp, CommAlgCat.comp_apply, CommAlgCat.comp_apply, hn', hm₀]
  obtain ⟨χ, hχ, hχ'⟩ := hfactor (m₀ ≫ n₀ ≫ n₁) ε.toAlgHom fun s =>
    (key _).trans (congrArg (fun z => ε (j ((Y.p.map n₀).hom (E₀ z)))) (hC s))
  have hE z : (Y.p.map χ).hom (E z) = ε (MvPolynomial.constantCoeff z) := by
    induction z using MvPolynomial.induction_on with
    | C s => exact (hχ s).trans (congrArg ε (MvPolynomial.constantCoeff_C _ s).symm)
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul_X x i hx =>
      simp only [map_mul, hχ', key, hX, MvPolynomial.constantCoeff_X, mul_zero, map_zero]
  obtain ⟨s'⟩ := nonempty_openLevelRoots_of_constantCoeff hH hV ht 𝒜 F (ρ := ρ) (N := N)
    (a := b') (a₀ := c') (ObjectProperty.homMk (ObjectProperty.homMk χ)) E.symm.toRingEquiv
      (fun z => ⟨E (.C (ε.symm z)), (hE _).trans
        ((congrArg ε (MvPolynomial.constantCoeff_C _ _)).trans (ε.apply_symm_apply z))⟩)
      (fun z hz => ε.injective ((hE _).symm.trans
        ((congrArg (Y.p.map χ).hom (E.apply_symm_apply z)).trans (hz.trans (map_one ε).symm))))
      ⟨(openLevelRoots hV ht hH 𝒜 F ρ N).map n' s⟩
  refine ⟨S', _, ‹_›, _, ‹_›, j.comp φ, hj, fun m' f hf => ?_⟩
  obtain ⟨χ', -⟩ := hfactor m' f hf
  exact hasWindowValue_of_hom hV ht hL J K χ'
    (hasWindowValue_of_source hV ht hL J K hH 𝒜 F P hρ i b' s')

end SatakeTheory.MainEquivalence

end
