import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Centre.Proofs.GerbeCharacters
import Canon.Lemmas.MainEquivalence.Centre.Proofs.SelfCoproduct
import Canon.Lemmas.MainEquivalence.Chart.CharacterValue
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.Chart.GluedBaseChange
import Canon.Lemmas.MainEquivalence.Chart.RootCocycles
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Degeneration
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.CoefficientValues
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.EulerExponents
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.IsolatedCharts
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleCocycles
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleCoordinates

/-!
# The vacuum coefficient as a value

On half-twisted crystals on which the centre of a simply connected group of type `A` acts by a
faithful character, the vacuum coefficient is the value at one bundle. This bundle has no
automorphisms with a torus part other than those from the centre.

## Main results

* `SatakeTheory.MainEquivalence.exists_isolated_value`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands MonoidalCategory HopfAlgebra AlgebraicGeometry.SchemeTorsor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (unitObject)
open _root_.MainEquivalence (IsTypeA exists_embedding_index exists_equiv_castLE bijective_aeval_smul
  exists_derivation_smul exists_isolated_chart nonempty_hom_of_simple_coordinates
  exists_selfCoproduct)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {L : StackLine (bunStack X (hopfGroup k H))}
  (hG : HopfAlgebra.IsReductive k H) (hL : IsDetLine L) (hZ : IsCentralPoint (centreMap P))
  {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
  {χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ} (hχ : Function.Injective χ)

variable {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)

open scoped Classical in
include hG hα hP hχ hθ hθω hcoeff in
/-- **The vacuum coefficient is a value** on half-twisted crystals on which the centre acts by a
faithful character. -/
theorem exists_isolated_value (hX : 1 ≤ curveGenus X) :
    ∃ x : (squareRootGerbe L).obj,
      Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x)) ∧
      (∃ (r : ℕ) (d : (squareRootGerbe L).obj) (m m' : x ⟶ d)
        (φ : (squareRootGerbe L).p.obj d ≃ₐ[k]
          ((𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) × ℤˣ → MvPolynomial (Fin r) k)),
        (∀ {z : (squareRootGerbe L).obj} (f g : x ⟶ z), ∃! t : d ⟶ z, m ≫ t = f ∧ m' ≫ t = g) ∧
        ∀ g (i : d ⟶ x), m ≫ i = 𝟙 x → m' ≫ i = (gerbeAction hZ
          (fun z => bunCentre_mem_lineStabiliser hZ z hL) g).1.app x →
            ((squareRootGerbe L).p.map i).hom (φ.symm (Pi.single g 1)) = 1) ∧
      (∃ (a : (squareRootGerbe L).obj) (s : a ⟶ x),
        IsNoetherianRing ((squareRootGerbe L).p.obj a) ∧
        (∀ y : (squareRootGerbe L).obj, ∃ (d : (squareRootGerbe L).obj) (m : y ⟶ d) (n : a ⟶ d),
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
            ∀ {z : (squareRootGerbe L).obj} (f : y ⟶ z) (g : a ⟶ z),
              ∃! t : d ⟶ z, m ≫ t = f ∧ n ≫ t = g) ∧
        ∀ {z : (squareRootGerbe L).obj} (_ : x ⟶ z) (g : a ⟶ z), ∃ h : x ⟶ z, s ≫ h = g) ∧
      ∃ n d : ℤ, ∀ N : StableHomotopy (isStableCategory_halfTwisted L),
        (∀ z, (centralAction hZ (fun z => bunCentre_mem_lineStabiliser hZ z hL) z).app N =
          (χ z : k) • 𝟙 N) → ∀ i : ℤ,
        Nonempty ((unitObject (Prestack.point k) ⟶ ((StableHomotopy.map
          (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj (N⟦i⟧))⟦d⟧) ≃ₗ[k]
            ((unitObject _ : crystalsAt x) ⟶
              ((valuesAt x).obj ((ofHalfTwisted L).obj N))⟦i + n⟧)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let _ : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨F, ψ, e, δ, M, _, i, hF, hψ, he, -, hcoeff⟩ := hcoeff
  obtain ⟨κ, _, C, b, U, hC, -, -, -, -, -, -, -, -, hpos⟩ := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨w⟩ := nonempty_torusFrame F
  obtain ⟨c⟩ := w.nonempty_rootCocycles C
  obtain ⟨r, a, y, hy, ha, hfree⟩ := c.exists_atlasPoint hG hC
  obtain ⟨l, hl, hl₀, hlψ⟩ := TorusFrame.exists_lineValue_eq hψ.isRootCharacter hG hC w
  -- the coordinates of the simple roots come first
  obtain ⟨v, hv, hv', hlv⟩ := exists_embedding_index w hG hθω hF hα
    (hpos.trans_subset (Set.image_subset_range _ _)) c
  obtain ⟨s, σ, hσ⟩ := exists_equiv_castLE v
  replace hσ (q : Fin m) : σ (first s q) = v q := hσ q
  have hs (q : Fin m) : C.P.root (c.index (v q)) ∈ P.simpleRoots :=
    hv q ▸ hα.range_eq ▸ Set.mem_range_self q
  let u (q : Fin c.number) : k :=
    if C.P.root (c.index q) ∈ P.simpleRoots then l (c.index q) (c.value q) else 1
  have huv (q : Fin m) : u (v q) = l (c.index (v q)) (c.value (v q)) := if_pos (hs q)
  have hu (q) : u q ≠ 0 := by
    by_cases h : C.P.root (c.index q) ∈ P.simpleRoots
    · obtain ⟨q, rfl⟩ := hv' q h
      rw [huv]
      exact hlv q _ (hv q ▸ hl _) ((hl₀ _).2 h)
    · exact (if_neg h).trans_ne one_ne_zero
  let t (q : Fin (s + m)) : a.borel.algebra := u (σ q) • y (σ q)
  have ht := bijective_aeval_smul σ hy fun q => hu (σ q)
  have hψt : lineValue ψ a = ∑ q : Fin m, t (first s q) := by
    rw [hlψ a _ _ _ c.root_mem ha]
    refine (Fintype.sum_of_injective v v.injective _ _ (fun q hq => ?_) fun q => ?_).symm
    · have h : l (c.index q) = 0 := not_not.1 fun h => hq (hv' q ((hl₀ _).1 h))
      rw [h, LinearMap.zero_apply, zero_smul]
      rfl
    · rw [← huv, ← hσ]
  -- the bundles whose simple coordinates of the character are one, and one of them
  let ε : MvPolynomial (Fin c.number) k ≃ₐ[k] a.borel.algebra := .ofBijective _ hy
  have hε (q) : ε.symm (y q) = MvPolynomial.X q :=
    ε.symm_apply_eq.2 (MvPolynomial.aeval_X y q).symm
  let z (q : Fin (s + m)) : MvPolynomial (Fin s) k :=
    if h : m ≤ q.1 then MvPolynomial.X ⟨q.1 - m, by omega⟩ else 1
  have hz₁ (q : Fin m) : z (first s q) = 1 := dif_neg (not_le.2 q.2)
  have hz₂ (q : Fin s) : z (q.addNat m) = MvPolynomial.X q :=
    (dif_pos (Nat.le_add_left m q.1)).trans (congrArg _ (Fin.ext (Nat.add_sub_cancel q.1 m)))
  let ζ (q : Fin c.number) : MvPolynomial (Fin s) k := (u q)⁻¹ • z (σ.symm q)
  let ξ (q : Fin c.number) : k :=
    if C.P.root (c.index q) ∈ P.simpleRoots then (u q)⁻¹ else 0
  have hξ (q : Fin m) : ξ (v q) = (u (v q))⁻¹ := if_pos (hs q)
  have hζ (q : Fin m) : ζ (v q) = algebraMap k _ (ξ (v q)) := by
    rw [hξ, Algebra.algebraMap_eq_smul_one, ← hz₁ q, ← hσ]
    exact congrArg (fun q => _ • z q) (σ.symm_apply_apply _)
  obtain ⟨b₀, mb, eb, hmb⟩ := ClassicalPrestack.exists_image
    (X := bunUnipotentStack P.toBorelTorus X F) a ((MvPolynomial.aeval ζ).comp ε.symm.toAlgHom)
  obtain ⟨x₀, mx, ex, hmx⟩ := ClassicalPrestack.exists_image
    (X := bunUnipotentStack P.toBorelTorus X F) a ((MvPolynomial.aeval ξ).comp ε.symm.toAlgHom)
  have hbq (q) : mb.borel.map.hom (y q) = eb (ζ q) := by
    refine (hmb (y q)).trans (congrArg eb ?_)
    exact (congrArg (MvPolynomial.aeval ζ) (hε q)).trans (MvPolynomial.aeval_X ζ q)
  have hxq (q) : mx.borel.map.hom (y q) = algebraMap k _ (ξ q) := by
    refine (hmx (y q)).trans ((congrArg ex ?_).trans (ex.commutes (ξ q)))
    exact (congrArg (MvPolynomial.aeval ξ) (hε q)).trans (MvPolynomial.aeval_X ξ q)
  have hb₀ := ha.of_hom mb
  have hx₀ := ha.of_hom mx
  rw [TorusFrame.pointsMap_gluing] at hb₀ hx₀
  rw [show mx.borel.map.hom ∘ y = fun q => algebraMap k _ (ξ q) from funext hxq] at hx₀
  have hxk : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj (unipotentRoot i x₀))) :=
    ⟨fun p q h => ex.injective ((ex.commutes p).trans (h.trans (ex.commutes q).symm)),
      fun q => ⟨ex.symm q, (ex.commutes _).symm.trans (ex.apply_symm_apply q)⟩⟩
  have hξ' (q : Fin m) : ∃ l, C.P.root (c.index l) = α q ∧ ξ l ≠ 0 :=
    ⟨v q, hv q, (hξ q).trans_ne (inv_ne_zero (hu _))⟩
  obtain ⟨j⟩ := nonempty_hom_of_simple_coordinates w hG hθω hF hX hα hP U hC c hξ'
    (x := unipotentRoot i x₀) (b := unipotentRoot i b₀) hx₀ rfl hxk ⟨eb.symm⟩ rfl hb₀
    fun q hq => by
      obtain ⟨q, rfl⟩ := hv' q hq
      exact (hbq _).trans ((congrArg eb (hζ q)).trans (eb.commutes _))
  -- the exponents
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a)) := .of_equiv ε
  obtain ⟨c', hc', hc''⟩ := hα.exists_coefficients hG c.root_mem
  choose E hE using fun l => exists_derivation_smul hy (c' l)
  obtain ⟨β, hβ, hexp⟩ :=
    exists_exponents w hG hZ hL hθ hθω hC c.root_mem hy ha i hα hP hχ hc' hE
  have hbt (q) : mb.borel.map.hom (t q) = eb (z q) := by
    refine (map_smul mb.borel.map.hom _ _).trans ((congrArg _ (hbq _)).trans
      ((eb.toLinearEquiv.map_smul _ _).symm.trans (congrArg eb ?_)))
    rw [smul_smul, mul_inv_cancel₀ (hu _), one_smul]
    exact congrArg z (σ.symm_apply_apply q)
  have hbs : Function.Bijective (MvPolynomial.aeval (R := k)
      fun q : Fin s => mb.borel.map.hom (t (q.addNat m))) := by
    have h : MvPolynomial.aeval (fun q : Fin s => mb.borel.map.hom (t (q.addNat m))) =
        eb.toAlgHom := MvPolynomial.algHom_ext fun q =>
      (MvPolynomial.aeval_X _ q).trans ((hbt _).trans (congrArg eb (hz₂ q)))
    exact h ▸ eb.bijective
  have hmb (q) : ((squareRootGerbe L).p.map ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X
      F) i).map mb)).hom q = mb.borel.map.hom q :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom mb.group_map) q
  obtain ⟨n, hn⟩ := exists_coefficient_equiv_value (X := squareRootGerbe L)
    (a := unipotentRoot i a) (b := unipotentRoot i b₀) (x := unipotentRoot i x₀) (t := t) ht hxk
    (m := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).map mb)
    (fun q => (hmb _).trans ((hbt _).trans ((congrArg eb (hz₁ q)).trans (map_one eb))))
    ((congrArg (fun x => Function.Bijective (MvPolynomial.aeval (R := k) x))
      (funext fun q => hmb _)).mpr hbs)
    j (c := fun l q => c' l (σ q)) (fun l q => by rw [hσ, hc'' l q (v q) (hv q)]) (E := E)
    (fun l q => ((E l).map_smul _ _).trans ((congrArg _ (hE l _)).trans (smul_comm _ _ _))) hβ
  refine ⟨unipotentRoot i x₀, hxk, exists_selfCoproduct w hZ hL hG hα hP hθω hF hX U hC c hξ' hx₀
    rfl hxk, exists_isolated_chart hG hP w.cover hxk, n, -(2 * δ), fun N hN q => ?_⟩
  obtain ⟨e₁⟩ := nonempty_linearEquiv_vacuum i he hcoeff hfree N q
  obtain ⟨e₂⟩ := hn ((ofHalfTwisted L).obj N) (hexp _ fun z =>
    (crystalAction_ofHalfTwisted hZ _ hN (z, 1)).trans (by simp [signedCharacter])) q
  rw [hψt] at e₁
  exact ⟨e₁.trans e₂⟩

end SatakeTheory.MainEquivalence
