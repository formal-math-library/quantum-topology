/-
Vector bundles on which the blocks of a quantum group near a commuting pair act.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockBundle
import Canon.Lemmas.StatementNotions.GenusOne.CoveringPairTwist

/-!
# The bundles of the blocks that the twist fixes

Near a commuting pair in a reductive group, the twist permutes the blocks of the quantum group of a
covering group.  Each block that it fixes acts on a vector bundle on the scheme of the flags, and
the twist lifts to the bundle.

## Main result

* `StatementNotions.GenusOne.exists_hasFlagBundle`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open CategoryTheory Multiplicative FurtherTheory.CharacterVariety StatementNotions.SmallHopf
open ShortProofs ShortProofs.GoodLocus TensorProduct StatementNotions.CommutingPairs SatakeCategory
open FurtherNotions.QuantumGroup.ReductiveDatum IsLocalRing Uq
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

attribute [local instance] TensorProduct.Algebra.module

variable {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  [hq' : Fact (G'.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {P' : HalfRMatrix G' q}
  {D : RibbonDatum G ℂ q} {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {j₀ : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
  {j' : ClassicalFunctions G' →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}

/-- **The bundles of the blocks that the twist fixes**, near a commuting pair.  Torsion modulo the
moment ideal is seen in the twisted cocentres of these blocks. -/
theorem exists_hasFlagBundle (hGq : SatisfiesRootOfUnityAssumption G q)
    -- the covering group
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {N : ℕ} (hN : N.Coprime (orderOf q))
    (hM : ∀ y, N • y ∈ f.range) {ι₀ : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G'}
    {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hιE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
    (hιF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
    (hιK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))
    -- the R-matrices and the classical maps
    (hP : P.IsQuasi) (hP' : P'.IsQuasi) (hj₀ : P.IsClassicalMap hq.1 j₀)
    (hj₀' : Function.Injective j₀) (hj' : P'.IsClassicalMap hq'.1 j')
    (hj'' : Function.Injective j') (hjι : ∀ a, j' (ι₀ a) = ι (j₀ a))
    (hmat : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) ι (P.matrix V) =
      P'.matrix (coveringRep hC hroot hcoroot hf V))
    (htr : ∀ V : FreeLusztigRep G ℂ q, ∃ V' : FreeLusztigRep G' ℂ q,
      repCharacter V' = AddMonoidAlgebra.mapDomain f (repCharacter V) ∧
      entriesOf (P'.matrix V') (quantumTrace G'.twoRhoCoweight V') =
        ι (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)))
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    -- the commuting pair
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ) {t : Multiplicative M →* ℂˣ}
    (ht : ∀ a x, φ₀ a = AddMonoidAlgebra.single x 1 →
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom a) =
        ((t (ofAdd (f x)))⁻¹ ^ 2 : ℂˣ))
    -- the functions near the pair, and their twist
    {S : Type} [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Algebra ℂ S] [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S] {εS : S →ₐ[ℂ] ℂ}
    (hεS : ∀ a, εS (algebraMap _ S a) = χ a) {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : IsLowerFactor (maximalIdeal S) (x * y * x⁻¹ * y⁻¹) u) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun a => ψ (x.hom a) - x.hom a))
    -- the base ring
    {w : List I} (hw : G'.cartan.IsLongestWord w) {W : Subgroup (M ≃ₗ[ℤ] M)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection)) {m n : ℕ} (hm : m ≠ 0)
    (hn : n = orderOf q * m) {s : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x)
    {R : Type} [CommRing R] [IsRegularLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G') R] [IsScalarTower ℂ (ClassicalFunctions G') R]
    [Algebra.FormallyEtale (ClassicalFunctions G') R]
    [Algebra.EssFiniteType (ClassicalFunctions G') R] [Algebra (stableGerms W s) R]
    (hκ : Function.Injective (algebraMap (stableGerms W s) R)) {ε : R →ₐ[ℂ] ℂ} [IsLocalHom ε]
    {e₀ : latticeSpecialization ℂ G'.weightDatum q}
    (hbase : P'.HasBase j' hw (isGoodValue (q := q)) W m s t e₀ ε) [Algebra R S]
    [IsScalarTower ℂ R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)]
    (hRS : ∀ r, εS (algebraMap R S r) = ε r)
    (hxS : ∀ a, algebraMap R S (algebraMap _ R (ι₀ a)) = x.hom a)
    -- the points of the blocks
    {B : Type} [Finite B] [DecidableEq B] {c : B → Multiplicative M →* ℂˣ}
    (hcs : ∀ i, c i ^ orderOf q = s) (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the block of small defect
    {b₀ : B} {c₀ : Multiplicative M →* ℂˣ} (hc₀ : ∀ x, c₀ x ^ orderOf q = t x)
    (hb₀ : ∀ x, c b₀ x = (c₀ x ^ 2 * q ^ G'.twoRhoCoweight x.toAdd)⁻¹)
    (he₀ : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ e₀)
    -- the element of the Weyl group
    {v : Λ ≃ₗ[ℤ] Λ} (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v)
    {v' : M ≃ₗ[ℤ] M} (hv'W : v' ∈ W) (hv' : ∀ x, v' (f x) = f (v x))
    (hvb₀ : ∀ x, c b₀ (ofAdd (f (v x))) = c b₀ (ofAdd (f x)))
    (hvc : ∀ i, ∀ u ∈ pointStabiliser W s,
      (∀ x, movePoint (v' * u) (c i) (ofAdd (f x)) = c i (ofAdd (f x))) →
        ∀ x, c i (ofAdd (f (v x))) = c i (ofAdd (f x)))
    (hψv : ∀ b b' : stableGerms W s, (b' : torusGerm ℂ M) = v' • (b : torusGerm ℂ M) →
      ψ (algebraMap R S (algebraMap _ R b)) = algebraMap R S (algebraMap _ R b'))
    -- the functions on the pairs of a point and an eigenvalue
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Module.Finite R H]
    [Algebra (torusGerm ℂ M) H] [IsScalarTower ℂ (torusGerm ℂ M) H]
    (hsH : ∀ y : stableGerms W s,
      algebraMap R H (algebraMap _ R y) = algebraMap (torusGerm ℂ M) H y)
    [IsLocalRing (S ⊗[R] H)] {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hκψ : ∀ s, κ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκv : ∀ y : torusGerm ℂ M,
      κ (1 ⊗ₜ algebraMap _ H y) = 1 ⊗ₜ algebraMap (torusGerm ℂ M) H (v' • y))
    (hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ M) H)) = ⊤)
    -- the torus of the covering group, and a representation with its highest weight
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M} (hφ' : IsWeightTorus G' φ')
    (hε : ∀ a, ε (algebraMap (ClassicalFunctions G') R a) = torusValue s (φ' a))
    (hcl : ∀ b : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G'), φ' a = b →
      algebraMap (stableGerms W s) R (expandInvariants W s n b) =
        algebraMap (ClassicalFunctions G') R a)
    [Finite G'.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G')]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G'))]
    (Φ : RootDecomposition φ' (rootDatum G')) {r : Module.Dual ℤ M}
    (hr : ∀ i, (base G').IsPos i → 0 < (rootDatum G').root' i r)
    (hr' : r ∈ AddSubgroup.closure (Set.range (rootDatum G').coroot)) {n₀ : ℕ}
    {k : Fin n₀ → Fin n₀ → ClassicalFunctions G'} (hk : FDComod.IsComatrix (k := ℂ) k)
    {ν : Fin n₀ → M}
    (hν : ∀ i j, φ' (k i j) = if i = j then AddMonoidAlgebra.single (ν i) 1 else 0) {i₀ : Fin n₀}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G').toLinearMap (ν i) r < (rootDatum G').toLinearMap (ν i₀) r)
    (hνs : ∀ β, s (ofAdd ((rootDatum G').root β)) = 1 → (rootDatum G').coroot' β (ν i₀) ≠ 0)
    -- the scheme of the flags
    {L : Type} [Field L] [Algebra ℂ L] [Algebra (ClassicalFunctions G') L]
    [IsScalarTower ℂ (ClassicalFunctions G') L] [FaithfulSMul (ClassicalFunctions G') L]
    [Algebra R L] [IsScalarTower ℂ R L]
    [IsScalarTower (ClassicalFunctions G') R L] [FaithfulSMul R L] [Algebra.IsAlgebraic R L]
    [Algebra (torusGerm ℂ M) L] [IsScalarTower ℂ (torusGerm ℂ M) L]
    [FaithfulSMul (torusGerm ℂ M) L] [MulSemiringAction (pointStabiliser W s) L]
    [Algebra H L] [IsScalarTower R H L] [IsScalarTower (torusGerm ℂ M) H L] [IsFractionRing H L]
    (hWL : ∀ (w : pointStabiliser W s) (x : torusGerm ℂ M),
      w • algebraMap _ L x = algebraMap _ L (w • x))
    (hWR : ∀ (w : pointStabiliser W s) (r : R), w • algebraMap R L r = algebraMap R L r)
    (hLR : ∀ u : L, (∀ w : pointStabiliser W s, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r)
    (hint : ∀ u : L, IsIntegral R u → ∃ (n : ℕ) (c : Fin n → R) (e : Fin n → torusGerm ℂ M),
      u = ∑ i, algebraMap R L (c i) * algebraMap _ L (e i))
    {a : G'.cartan.roots → L}
    (ha : ∀ f, ((Φ.cellDatum (base G')).flagPt ((algebraMap (torusGerm ℂ M) L : _ →* L).comp
      (torusGerm.point s n)) a).toAlgHom f = algebraMap (ClassicalFunctions G') L f)
    {h : Fin n₀ → H} (h0 : ∀ i, h i ≠ 0) {z : L}
    (hz : ∀ i, algebraMap H L (h i) = z * ((Φ.cellDatum (base G')).lowerPt a).toAlgHom (k i i₀))
    (hsmall : HasSmallFibres R fun i => algebraMap _ L (h i))
    (hchart : ∀ i, IsRegularRing (chartRing R (fun i => algebraMap _ L (h i)) i) ∧
      IsIntegrallyClosedIn (chartRing R (fun i => algebraMap _ L (h i)) i) L ∧
      ∀ f : H, algebraMap _ L f ∈ chartRing R (fun i => algebraMap _ L (h i)) i)
    {x' : Fin n₀ → S ⊗[R] H}
    (hx' : Ideal.span (Set.range x') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i))
    (hκx : ∀ i j, κ (1 ⊗ₜ h i) * x' j = κ (1 ⊗ₜ h j) * x' i)
    -- a dominant weight that `v` fixes
    {μ : Λ} (hμ : v μ = μ) (hμ0 : ∀ i, 0 ≤ G.coroot i μ)
    (hμ1 : ∀ i, G.coroot i μ = 0 → ∀ m, v m = m → G.coroot i m = 0) :
    ∃ (F : B → Type) (_ : ∀ i, Ring (F i)) (_ : ∀ i, Algebra ℂ (F i)) (_ : ∀ i, Algebra R (F i))
      (_ : ∀ i, IsScalarTower ℂ R (F i)) (_ : ∀ i, Algebra (stableGerms W (c i)) (F i))
      (_ : ∀ i, IsScalarTower ℂ (stableGerms W (c i)) (F i))
      (η : ∀ i, S ⊗[R] F i ≃+* S ⊗[R] F i),
      (∀ i, Module.Finite R (F i) ∧ Module.Projective R (F i) ∧
        (∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
          ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d)) ∧
        (∀ N : ModuleCat.{0} (F i), HasProjectiveDimensionLT N (2 * w.length + finrank ℤ M + 1)) ∧
        HasProjectiveDimensionLT (ModuleCat.of (F i ⊗[ℂ] (F i)ᵐᵒᵖ) (F i))
          (2 * w.length + finrank ℤ M + 1) ∧
        ∃ n, ∀ N : ModuleCat.{0} (F i ⊗[ℂ] (F i)ᵐᵒᵖ), HasProjectiveDimensionLT N (n + 1)) ∧
      (∀ i, (∀ x, c i (ofAdd (f (v x))) = c i (ofAdd (f x))) →
        (∀ s, η i (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
        (∀ z z' : stableGerms W (c i), (z' : torusGerm ℂ M) = v' • (z : torusGerm ℂ M) →
          η i (1 ⊗ₜ algebraMap _ (F i) z) = 1 ⊗ₜ algebraMap _ (F i) z') ∧
        HasFlagBundle W (c i) L h κ (η i)) ∧
      ∀ g a, (∀ i, (∀ x, c i (ofAdd (f (v x))) = c i (ofAdd (f x))) → ∀ b : S ⊗[R] F i,
        algebraMap _ S g • b ∈ twistedCommutators S (η i : S ⊗[R] F i →+* S ⊗[R] F i) →
          b ∈ twistedCommutators S (η i : S ⊗[R] F i →+* S ⊗[R] F i)) →
        Fr g * a ∈ momentIdeal D 1 → ∃ s, χ s ≠ 0 ∧ Fr s * a ∈ momentIdeal D 1 := by
  subst hn
  obtain ⟨Z, _, _, _, _, _, _, ξ, h', ⟨_, _, _⟩, hZ, hZ', hcomm, hh, hξ, hκξ, hix, hit, hE, hF,
    g₀, hg₀, hg₀0, hg₀1⟩ := hbase
  obtain ⟨F, i1, i2, i3, i4, i5, p, γ, n₁, e, p₀, l, i₁, τ, θ, π, η, ⟨hp, hpγ, hγ, hγκ, hγh, hF'⟩,
    ⟨-, -, -, hθψ, hi₁, hθτ, -, hΘ⟩, -, hη, hend⟩ := hP.isRMatrix.exists_twist_blocks
    (t := t.comp (AddMonoidHom.toMultiplicative f)) (hP.isRMatrixLeg D) hD hFr hc hφ₀ hχ ht hεS
    hx hy hu hψ hJ hj₀ hj₀' hC hf hroot hcoroot hN hM hιE hιF hιK hw isGoodValue hZ hZ'
    (fun z a hza => by rw [hix z (ι₀ a) (hza.trans (hjι a).symm), hxS])
    (fun z y hzy => (hRS _).trans (hit z _ hzy)) hW hm hcs hinj hsurj hκ hκξ hcomm hξ
    (fun V b hb => by
      obtain ⟨V', hV', hV''⟩ := htr V
      exact (hh V' b (hb.trans hV'.symm)).trans hV'') (v := v) hv.apply_point hv'W hv' hvc hψv
  have hR (a : ℂ) : algebraMap (stableGerms W s) R (algebraMap ℂ _ a) = algebraMap ℂ R a := by
    have h1 := hκξ (algebraMap ℂ _ a)
    rw [AlgHom.commutes, AlgHom.commutes] at h1
    exact h1.trans (IsScalarTower.algebraMap_apply ℂ Z R a).symm
  have hFℂ (i) : IsScalarTower ℂ (stableGerms W (c i)) (F i) := .of_algebraMap_eq fun a => by
    have h1 := congrArg (p i) (hγκ (algebraMap ℂ _ a))
    refine Eq.trans ?_ (h1.symm.trans (hγ i _))
    rw [hR, ← Algebra.TensorProduct.algebraMap_apply]
    exact (((p i).restrictScalars ℂ).commutes a).symm
  refine ⟨F, i1, i2, i3, i4, i5, hFℂ, η, hF', fun i hi => ⟨(hη i hi).2.1, (hη i hi).2.2, ?_⟩, hend⟩
  have hF₁ (i) : Module.Finite R (F i) := (hF' i).1
  have hF₂ (i) : Projective R (F i) := (hF' i).2.1
  exact hasFlagBundle hGq hD hC hf hroot hcoroot hG' hN hM hιE hιF hιK hP' hj' hj''
    hmat hw hZ hZ'
    hix hE hF hit hW hts hm hcs hinj hsurj hcomm hh hp hpγ hγ hγκ hγh (fun i => (hF' i).2.2.1)
    (ψ := ψ.toRingEquiv) hθψ hi₁ hθτ hΘ hv hv'W hv' hη hsH hκψ hκv hWL hWR hLR hint hH hφ' hε hcl Φ
    hr hr' hk hν hi₀ hνs ha h0 hz hsmall hchart hx' hκx hvb₀ hc₀ hb₀ he₀ hg₀ hg₀0 hg₀1 hμ hμ0 hμ1 hi

end StatementNotions.GenusOne
