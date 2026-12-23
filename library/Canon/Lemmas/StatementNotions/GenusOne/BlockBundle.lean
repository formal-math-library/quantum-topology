/-
The bundle of a block on the scheme of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseRing
import Canon.Lemmas.StatementNotions.GenusOne.BlockFlagLattice
import Canon.Lemmas.StatementNotions.GenusOne.BlockTorsion
import Canon.Lemmas.StatementNotions.GenusOne.CoveringCoaction
import Canon.Lemmas.StatementNotions.GenusOne.CoveringDatum
import Canon.Lemmas.StatementNotions.GenusOne.FixedWeights
import Canon.Lemmas.StatementNotions.GenusOne.FlagAlgebra
import Canon.Lemmas.StatementNotions.GenusOne.FlagEndomorphisms
import Canon.Lemmas.StatementNotions.GenusOne.FlagIdempotent
import Canon.Lemmas.StatementNotions.GenusOne.LowestBasis
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearLattice

/-!
# The bundle of a block on the scheme of flags

A block of the quantum group of a covering group, near a commuting pair whose twist fixes it.  The
block of small defect has an idempotent of rank one, which is equivalent to its twist.  A
representation whose lowest weight the twist fixes carries the lattice of this idempotent to a
lattice of the given block, and the twist with it.

## Main results

* `StatementNotions.GenusOne.hasFlagBundle`: the block acts on a vector bundle on the scheme of flags,
  with all its endomorphisms, and the twist lifts to the bundle.
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open CategoryTheory Multiplicative FurtherTheory.CharacterVariety StatementNotions.SmallHopf
open ShortProofs ShortProofs.GoodLocus TensorProduct StatementNotions.CommutingPairs SatakeCategory
open FurtherNotions.QuantumGroup.ReductiveDatum IsLocalRing Uq
open HopfAlgebra hiding Points
open scoped Matrix MonoidalCategory Polynomial

noncomputable section

namespace StatementNotions.GenusOne

attribute [local instance] TensorProduct.Algebra.module

variable {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  [hq' : Fact (G'.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {P' : HalfRMatrix G' q}
  {D : RibbonDatum G ℂ q}

omit [DecidableEq I] hq hq' in
/-- Characters of the torus of the covering group that differ by a character of order `l` differ by
the double braiding with a weight, if they do so on the smaller group. -/
private theorem eq_mul_bicharacter {N : ℕ} (hN : N.Coprime (orderOf q)) {f : Λ →+ M}
    (hM : ∀ y, N • y ∈ f.range) {D' : RibbonDatum G' ℂ q}
    (hDD : ∀ x y, D'.bicharacter (f x) (f y) = D.bicharacter x y)
    (hD' : ∀ x y, D'.bicharacter (orderOf q • x) y = 1) {c c' : Multiplicative M →* ℂˣ}
    (hc : ∀ x, (c / c') x ^ orderOf q = 1) {μ : Λ}
    (hμ : ∀ x, D.bicharacter (2 • x) μ = (c / c') (ofAdd (f x))) (x : M) :
    c (ofAdd x) = c' (ofAdd x) * D'.bicharacter (-(2 • x)) (-(f μ)) := by
  have hn (n : ℕ) (x y) : D'.bicharacter (n • x) y = D'.bicharacter x y ^ n := by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, ← zpow_natCast, ← zpow_mul, map_nsmul,
      AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]
  have h1 : D'.bicharacter (-(2 • x)) (-(f μ)) = D'.bicharacter (2 • x) (f μ) := by
    rw [RibbonDatum.bicharacter, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg]
    rfl
  obtain ⟨y, hy⟩ := hM x
  have h2 : (c / c') (ofAdd x) ^ N = D'.bicharacter (2 • x) (f μ) ^ N := by
    rw [← hn, smul_comm N, ← hy, ← map_nsmul, hDD, hμ, ← map_pow, ← ofAdd_nsmul, ← hy]
  have h3 : D'.bicharacter (2 • x) (f μ) ^ orderOf q = 1 := by rw [← hn, hD']
  rw [h1, ← div_eq_iff_eq_mul', ← div_eq_one]
  exact (pow_eq_one_iff_of_coprime hN).1
    ⟨(div_pow ..).trans (div_eq_one.2 h2), (div_pow ..).trans (by rw [h3, div_one]; exact hc _)⟩

private theorem basisMatrix_one {k V C ι : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Ring C] [Algebra k C] [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    basisMatrix b (1 : End k V ⊗[k] C) = 1 :=
  map_one _

/-- **The bundle of a block that the twist fixes.** -/
theorem hasFlagBundle
    -- the covering group
    (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D)
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {N : ℕ} (hN : N.Coprime (orderOf q))
    (hM : ∀ y, N • y ∈ f.range)
    {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hιE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
    (hιF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
    (hιK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))
    -- the R-matrices
    (hP' : P'.IsQuasi)
    {j' : ClassicalFunctions G' →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hj' : P'.IsClassicalMap hq'.1 j') (hj'' : Function.Injective j')
    (hmat : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) ι (P.matrix V) =
      P'.matrix (coveringRep hC hroot hcoroot hf V))
    -- the `l`-centre and the base ring
    {w : List I} (hw : G'.cartan.IsLongestWord w) {Z : Type}
    [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G'.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G'.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G'.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G'.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G'.weightDatum G'.isFiniteType
          (SmallHopf.isGoodValue (q := q)) hw (orderOf q • p)))
    {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G') R] [IsScalarTower ℂ (ClassicalFunctions G') R]
    [Algebra.FormallyEtale (ClassicalFunctions G') R]
    [Algebra.EssFiniteType (ClassicalFunctions G') R] [Algebra Z R] [IsScalarTower ℂ Z R]
    [Module.Flat Z R]
    (hix : ∀ z a, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z = j' a →
      algebraMap Z R z = algebraMap (ClassicalFunctions G') R a)
    (hE : ∀ z r, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.posRootVector ℂ G'.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R)
    (hF : ∀ z r, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.negRootVector ℂ G'.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R)
    {t : Multiplicative M →* ℂˣ} {ε : R →ₐ[ℂ] ℂ}
    (hit : ∀ z x, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) → ε (algebraMap Z R z) = t (ofAdd x))
    -- the points of the blocks
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    {s : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x) {m : ℕ} (hm : m ≠ 0) {B : Type}
    [Finite B] [DecidableEq B] {c : B → Multiplicative M →* ℂˣ} (hcs : ∀ i, c i ^ orderOf q = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the blocks
    [Algebra (stableGerms W s) R]
    {h' : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hcomm : ∀ b u, h' b * u = u * h' b)
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ M) = repCharacter V →
      h' f = entriesOf (P'.matrix V) (quantumTrace G'.twoRhoCoweight V))
    {F : B → Type} [∀ i, Ring (F i)] [∀ i, Algebra R (F i)]
    [∀ i, Algebra (stableGerms W (c i)) (F i)]
    {p : ∀ i, R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q →ₐ[R] F i}
    {γ : (∀ i, stableGerms W (c i)) →+*
      Subring.center (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)}
    (hp : ∀ i, Function.Surjective (p i))
    (hpγ : ∀ i a, p i a = 0 ↔
      (γ (Pi.single i 1) : R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) * a = 0)
    (hγ : ∀ i z, p i (γ z) = algebraMap (stableGerms W (c i)) (F i) (z i))
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hcs i)) y :
      R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) = algebraMap _ R y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants W (c i) m f :
      R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) = 1 ⊗ₜ h' f)
    [∀ i, Module.Finite R (F i)] [∀ i, Module.Projective R (F i)]
    (hβ : ∀ i, ∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
      ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d))
    -- the twist
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra ℂ S] [Algebra R S]
    [IsScalarTower ℂ R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    {ψ : S ≃+* S}
    {θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) ≃+*
      S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)} (hθψ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    {i' τ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)} (hi' : ∀ u, i' u = 1 ⊗ₜ (1 ⊗ₜ ι u))
    (hτ : ∀ u, θ (i' u) = τ u)
    (hΘ : ∀ (V : FreeLusztigRep G ℂ q)
      (Δ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) →ₐ[ℂ]
        End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q))),
      (∀ s, Δ (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1)) →
      (∀ u, Δ (i' u) = secondLeg _ i' (firstLeg (weightAction D V.obj) u)) →
      ∃ Θ : (End ℂ V.obj.V ⊗[ℂ]
          (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)))ˣ,
        (∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg (weightAction D V.obj) u) * Θ) ∧
        Θ * secondLeg _ i' (P.matrix V) = secondLeg _ τ (P.matrix V) * Θ)
    -- the element of the Weyl group
    {v : Λ ≃ₗ[ℤ] Λ} (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v)
    {v' : M ≃ₗ[ℤ] M} (hv'W : v' ∈ W) (hv' : ∀ x, v' (f x) = f (v x))
    {η : ∀ i, S ⊗[R] F i ≃+* S ⊗[R] F i}
    (hη : ∀ i, (∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) →
      (∀ a, η i (Algebra.TensorProduct.map (.id S S) (p i) a) =
        Algebra.TensorProduct.map (.id S S) (p i) (θ a)) ∧
      (∀ s, η i (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
      ∀ z z' : stableGerms W (c i), (z' : torusGerm ℂ M) = v' • (z : torusGerm ℂ M) →
        η i (1 ⊗ₜ algebraMap _ (F i) z) = 1 ⊗ₜ algebraMap _ (F i) z')
    -- the functions on the pairs, and the field of the flags
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Module.Finite R H]
    [Algebra (torusGerm ℂ M) H] [IsScalarTower ℂ (torusGerm ℂ M) H]
    (hsH : ∀ y : stableGerms W s,
      algebraMap R H (algebraMap _ R y) = algebraMap (torusGerm ℂ M) H y)
    {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hκ : ∀ s, κ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκv : ∀ y : torusGerm ℂ M,
      κ (1 ⊗ₜ algebraMap _ H y) = 1 ⊗ₜ algebraMap (torusGerm ℂ M) H (v' • y)) {L : Type} [Field L]
    [Algebra ℂ L] [Algebra (ClassicalFunctions G') L] [IsScalarTower ℂ (ClassicalFunctions G') L]
    [FaithfulSMul (ClassicalFunctions G') L] [Algebra R L] [IsScalarTower ℂ R L]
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
    (hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ M) H)) = ⊤)
    -- the flags
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M} (hφ' : IsWeightTorus G' φ')
    (hε : ∀ a, ε (algebraMap (ClassicalFunctions G') R a) = torusValue s (φ' a))
    (hcl : ∀ b : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G'), φ' a = b →
      algebraMap (stableGerms W s) R (expandInvariants W s (orderOf q * m) b) =
        algebraMap (ClassicalFunctions G') R a)
    [Finite G'.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G')]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G'))]
    (Φ : RootDecomposition φ' (rootDatum G')) {r : Module.Dual ℤ M}
    (hr : ∀ i, (base G').IsPos i → 0 < (rootDatum G').root' i r)
    (hr' : r ∈ AddSubgroup.closure (Set.range (rootDatum G').coroot)) {n₀ : ℕ}
    {k : Fin n₀ → Fin n₀ → ClassicalFunctions G'} (hk : FDComod.IsComatrix (k := ℂ) k)
    {χ : Fin n₀ → M}
    (hχ : ∀ i j, φ' (k i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin n₀}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G').toLinearMap (χ i) r < (rootDatum G').toLinearMap (χ i₀) r)
    (hχs : ∀ β, s (ofAdd ((rootDatum G').root β)) = 1 → (rootDatum G').coroot' β (χ i₀) ≠ 0)
    {a : G'.cartan.roots → L}
    (ha : ∀ f, ((Φ.cellDatum (base G')).flagPt ((algebraMap (torusGerm ℂ M) L : _ →* L).comp
      (torusGerm.point s (orderOf q * m))) a).toAlgHom f = algebraMap (ClassicalFunctions G') L f)
    {h : Fin n₀ → H} (h0 : ∀ i, h i ≠ 0) {z : L}
    (hz : ∀ i, algebraMap H L (h i) =
      z * ((Φ.cellDatum (base G')).lowerPt a).toAlgHom (k i i₀))
    (hsmall : HasSmallFibres R fun i => algebraMap H L (h i))
    (hchart : ∀ i, IsRegularRing (chartRing R (fun i => algebraMap H L (h i)) i) ∧
      IsIntegrallyClosedIn (chartRing R (fun i => algebraMap H L (h i)) i) L ∧
      ∀ f : H, algebraMap H L f ∈ chartRing R (fun i => algebraMap H L (h i)) i)
    [IsLocalRing (S ⊗[R] H)] {x' : Fin n₀ → S ⊗[R] H}
    (hx' : Ideal.span (Set.range x') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] h i))
    (hκx' : ∀ i j, κ (1 ⊗ₜ h i) * x' j = κ (1 ⊗ₜ h j) * x' i)
    -- the block of small defect, and its idempotent
    {b₀ : B} (hb₀ : ∀ x, c b₀ (ofAdd (f (v x))) = c b₀ (ofAdd (f x))) {c₀ : Multiplicative M →* ℂˣ}
    (hc₀ : ∀ x, c₀ x ^ orderOf q = t x)
    (hb₀c : ∀ x, c b₀ x = (c₀ x ^ 2 * q ^ G'.twoRhoCoweight x.toAdd)⁻¹)
    {e₀ : latticeSpecialization ℂ G'.weightDatum q}
    (he₀ : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ e₀) {g₀ : R[X]}
    (hg₀ : IsIdempotentElem (Polynomial.aeval ((1 : R) ⊗ₜ[Z] e₀) g₀)) (hg₀0 : ε (g₀.eval 0) = 0)
    (hg₀1 : ε (g₀.eval 1) = 1)
    -- the weight
    {y : Λ} (hy : v y = y) (hy0 : ∀ i, 0 ≤ G.coroot i y)
    (hy' : ∀ i, G.coroot i y = 0 → ∀ m, v m = m → G.coroot i m = 0)
    -- the block
    {i : B} (hi : ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) :
    HasFlagBundle W (c i) L h κ (η i) := by
  have hl : orderOf q ≠ 0 := (zero_lt_one.trans hq.1.one_lt).ne'
  have : Finite W := hW ▸ finite_closure_reflection
  have hWf : ∀ w ∈ W, ∀ x, w x - x ∈ f.range := fun w hw =>
    (exists_forall_apply_eq_of_covering hC hroot hcoroot (c := 1) (by
      rwa [pointWeylGroup_one, ← hW])).2
  obtain ⟨D', hDD', hD'⟩ := exists_ribbonDatum_covering hC hf hroot hcoroot hq.1.one_lt hN hM D
    (hD.bicharacter_nsmul_left hq.1)
  let _ : Algebra Z H := ((algebraMap R H).comp (algebraMap Z R)).toAlgebra
  have : IsScalarTower Z R H := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ Z H := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply ℂ R H, IsScalarTower.algebraMap_apply ℂ Z R]
    rfl
  -- the extension of the block
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, aA, φ, haA, hadj, hφ, hφγ, hφ0⟩ :=
    exists_flagAlgebra hl hm hcs hinj hsurj hcomm hγκ hγh (hp b₀) (hpγ b₀) (hγ b₀) hsH
  have hφH (d) : d ∈ Submodule.span H (Set.range φ) := by
    induction d using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul a u =>
      have h1 : a ⊗ₜ[A] u = a • φ (p b₀ (1 ⊗ₜ u)) := by
        rw [hφ, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨θ', hθ'ψ, hθ', hθκ⟩ := exists_twist_extension hWf hv'W (c := c b₀)
    (by rintro _ ⟨x, rfl⟩; rw [hv', hb₀]) (φ := φ) hφH hφγ hφ0 (hη b₀ hb₀).1 (hη b₀ hb₀).2.1
    (hη b₀ hb₀).2.2 hκ hκv
  -- the idempotent
  let e : H ⊗[A] latticeSpecialization ℂ G'.weightDatum q := Polynomial.aeval (1 ⊗ₜ e₀) g₀
  have he : e * e = e := by
    have h1 := hg₀.map (φ.comp (p b₀))
    rwa [← Polynomial.aeval_algHom_apply, AlgHom.comp_apply, hφ, map_one] at h1
  have hsL (y : stableGerms W s) :
      algebraMap R L (algebraMap _ R y) = algebraMap (torusGerm ℂ M) L y := by
    rw [IsScalarTower.algebraMap_apply R H L, hsH, ← IsScalarTower.algebraMap_apply]
  have : NeZero n₀ := ⟨i₀.pos.ne'⟩
  have := (hchart i₀).1
  have hcl' (f) (hf : f ∈ classFunctions ℂ (ClassicalFunctions G')) :
      algebraMap R H (algebraMap (ClassicalFunctions G') R f) =
        algebraMap (torusGerm ℂ M) H (torusGerm.expand s (orderOf q * m) (φ' f)) := by
    rw [← hcl ⟨φ' f, (hφ'.map_classFunctions hW).le ⟨f, hf, rfl⟩⟩ f hf rfl, hsH]
    rfl
  have hbc (x) : c b₀ (ofAdd x) = q ^ (-G'.twoRhoCoweight x) * c₀ (ofAdd (-(2 • x))) := by
    rw [hb₀c, mul_inv_rev, ofAdd_neg, ofAdd_nsmul, map_inv, map_pow, zpow_neg]
    rfl
  -- the lattice of the trivial representation
  obtain ⟨h1, h2, h3⟩ : Module.Finite H (Ideal.span {e}) ∧
      finrank L (L ⊗[H] Ideal.span {e}) = orderOf q ^ w.length ∧
        ∀ i, Projective (chartRing R (fun i => algebraMap _ L (h i)) i)
          (Submodule.span (chartRing R (fun i => algebraMap _ L (h i)) i)
            (Set.range (TensorProduct.mk H L (Ideal.span {e}) 1))) := by
    let b : Basis PUnit ℂ (𝟙_ (FreeLusztigRep G' ℂ q)).obj.V :=
      (Basis.singleton PUnit ℂ : Basis PUnit ℂ ℂ)
    obtain ⟨a', key⟩ := hP'.exists_flagLattice hD' hj' hj'' hw (SmallHopf.isGoodValue (q := q)) hZ
      hZ' hW hh hG' hφ' Φ hr hr' hk hχ hi₀ hχs hm hix hε (c₀ := c₀)
      (fun z x hx => by rw [hc₀, hit z x hx]) hH hcl' ha
      (fun i => (map_ne_zero_iff _ (IsFractionRing.injective H L)).2 (h0 i)) hz
      (fun i => (hchart i).2.2) (hcs b₀) hbc haA hadj he₀ hg₀ hg₀0 hg₀1 rfl (𝟙_ _) b (μ := 0)
      (ν := 0) (fun i => by
        rw [Pi.zero_apply, map_zero, add_zero]
        exact (singleDegree_self ℂ ℂ (0 : M)).ge trivial) (j₀ := PUnit.unit) (by simp)
      (b₁ := c b₀) (fun x => by rw [RibbonDatum.bicharacter, map_zero, zpow_zero, mul_one])
    have hX : (basisMatrix b (P'.matrix (𝟙_ _))).map (fun u => (1 : H) ⊗ₜ[A] u) = 1 := by
      have h1 : P'.matrix (𝟙_ _) = 1 := by
        rw [HalfRMatrix.matrix, hP'.isRMatrix.upper_unit, hP'.isRMatrix.lower_unit, mul_one]
      rw [h1]
      exact (congrArg (Matrix.map · fun u => (1 : H) ⊗ₜ[A] u) (basisMatrix_one b)).trans
        (Matrix.map_one _ (tmul_zero _ _) rfl)
    have hχ0 : algebraMap (torusGerm ℂ M) H (a' • torusGerm.point (c b₀) m (ofAdd 0)) =
        algebraMap ℂ H a' := by
      rw [ofAdd_zero, map_one, ← Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_apply]
    rw [hX, hχ0] at key
    obtain rfl | ha' := eq_or_ne a' 1
    · have h1 := key (i := TensorProduct.mk H L (Ideal.span {e}) 1)
        (p := LinearMap.proj PUnit.unit) (TensorProduct.isBaseChange H (Ideal.span {e}) L)
        (fun x => ⟨fun _ => x, rfl⟩) fun w => by
          refine ⟨fun h => ⟨0, funext fun i => h.trans (by
            rw [map_one (algebraMap ℂ H), one_smul, one_smul, sub_self]
            rfl)⟩, ?_⟩
          rintro ⟨u, rfl⟩
          rw [map_one (algebraMap ℂ H), one_smul, one_smul, sub_self, map_zero]
      exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
    · have h2 : (1 : H) =
          algebraMap ℂ H (1 - a')⁻¹ - algebraMap ℂ H a' * algebraMap ℂ H (1 - a')⁻¹ := by
        rw [← map_mul, ← map_sub, ← one_sub_mul, mul_inv_cancel₀ (sub_ne_zero.2 ha'.symm), map_one]
      have h1 := key (M := PUnit) (N := PUnit) (i := 0) (p := 0)
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, rfl⟩⟩ (fun x => ⟨0, rfl⟩) fun w =>
          ⟨fun _ => ⟨algebraMap ℂ H (1 - a')⁻¹ • w, by
            rw [one_smul]
            refine funext fun i => Subtype.ext ?_
            have h3 := congrArg (· • (w i : H ⊗[A] latticeSpecialization ℂ G'.weightDatum q)) h2
            rw [one_smul, sub_smul, mul_smul] at h3
            exact h3⟩, fun _ => rfl⟩
      exact absurd (h1.2.1.symm.trans (finrank_zero_of_subsingleton (R := L))) (pow_ne_zero _ hl)
  obtain ⟨a₁, a₂, ha₁, ha₂, d₀, hd₀, hd₁, hd₂⟩ := hP'.isRMatrix.exists_mul_eq_twist hG' hw
    (SmallHopf.isGoodValue (q := q)) hZ hZ' hE hF hit hW hts hm hcs hinj hsurj hh hp hpγ hγ hγκ hγh
    hβ hsL hWL hWR hLR hint h0 hsmall (fun i => (hchart i).2.1) (Submodule.eq_top_iff'.2 hφH) hφγ
    he (TensorProduct.isBaseChange H (Ideal.span {e}) L) h2 h3 hθ'ψ hθκ hx' hκx'
  -- the weight
  have hcb (x) : (c i / c b₀) x ^ orderOf q = 1 := by
    have h1 := (hcs i).trans (hcs b₀).symm
    rw [← MonoidHom.pow_apply, div_pow, h1, div_self', MonoidHom.one_apply]
  obtain ⟨μ, hμv, hμ0, hμ⟩ := hv.exists_weight hD hGq hq.1.odd hy hy0 hy'
    (ε := (c i / c b₀).comp (AddMonoidHom.toMultiplicative f)) (fun x => hcb _)
    (fun x => congrArg₂ (· / ·) (hi x) (hb₀ x))
  have hμM := eq_mul_bicharacter hN hM hDD' hD' hcb hμ
  obtain ⟨V, d, b, ν, j₀, hν, hb⟩ := exists_lowest_basis G q hμ0
  -- the coaction
  let j : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q :=
    ((Algebra.TensorProduct.includeRight : latticeSpecialization ℂ G'.weightDatum q →ₐ[Z]
      R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q).restrictScalars ℂ).comp ι
  have hj : Submodule.span R (Set.range j) = ⊤ :=
    span_range_covering hιE hιF hιK hw (SmallHopf.isGoodValue (q := q)) hZ' R hN hM
  obtain ⟨δ₀, δ, hδ₀, hδR, hδ', hδ⟩ := exists_coaction_covering hιE hιF hιK hw
    (SmallHopf.isGoodValue (q := q)) hZ' R hC hroot hcoroot hf hDD' hD' hj' hj'' hP' V b
    (φ.comp (p b₀))
  -- the lattice
  have hδ'' (u) : δ (1 ⊗ₜ u) = (basisMatrix (V := (coveringRep hC hroot hcoroot hf V).obj.V) b
      (firstLeg (weightAction D' (coveringRep hC hroot hcoroot hf V).obj) u)).map
        fun u => (1 : H) ⊗ₜ[A] u :=
    (hδ' u).trans (congrArg _ (funext fun u => (hφ 1 u).trans (by rw [map_one])))
  have hb' (x) : b x ∈ (coveringRep hC hroot hcoroot hf V).obj.weight
      (-(f μ) + Finsupp.linearCombination ℕ G'.root (ν x)) := by
    have h1 : f (-μ + Finsupp.linearCombination ℕ G.root (ν x)) =
        -(f μ) + Finsupp.linearCombination ℕ G'.root (ν x) := by
      rw [map_add, map_neg, ← AddMonoidHom.coe_toNatLinearMap, Finsupp.apply_linearCombination]
      exact congrArg _ (congrArg (Finsupp.linearCombination ℕ · (ν x)) (funext hroot))
    rw [← h1]
    exact (hf.extend_apply V.obj.weight ⊥ _).ge (hb x)
  obtain ⟨a', V', _, _, _, _, _, _, _, Q, _, _, _, _, _, _, _, i₁, π, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, hπ, hπF, hπH, hπ0⟩ := hP'.exists_blockLattice hD' hj' hj'' hw
    (SmallHopf.isGoodValue (q := q)) hZ hZ' hW hh hG' hφ' Φ hr hr' hk hχ hi₀ hχs hm hix hε
    (c₀ := c₀) (fun z x hx => by rw [hc₀, hit z x hx]) hH hcl' ha
    (fun i => (map_ne_zero_iff _ (IsFractionRing.injective H L)).2 (h0 i)) hz
    (fun i => (hchart i).2.2) (hcs b₀) hbc haA hadj he₀ hg₀ hg₀0 hg₀1 rfl
    (coveringRep hC hroot hcoroot hf V) b (μ := -(f μ)) hb' hν hδ'' hcs hinj hsurj hsH hγκ hγh
    (hp i) (hpγ i) (hγ i) hμM
  -- the twist of the lattice
  have hX : (basisMatrix (V := (coveringRep hC hroot hcoroot hf V).obj.V) b
      (P'.matrix (coveringRep hC hroot hcoroot hf V))).map (fun u => (1 : H) ⊗ₜ[A] u) =
        (basisMatrix b (P.matrix V)).map fun u => φ.comp (p b₀) (j u) :=
    (map_basisMatrix_covering hC hroot hcoroot hf (hmat V) b _).trans (congrArg _ (funext fun u =>
      ((hφ 1 (ι u)).trans (by rw [map_one])).symm))
  have hv'μ : v' (-(f μ)) = -(f μ) := by rw [map_neg, hv', hμv]
  have hκχ (a : ℂ) :
      κ (1 ⊗ₜ algebraMap (torusGerm ℂ M) H (a • torusGerm.point (c b₀) m (ofAdd (-(f μ))))) =
        1 ⊗ₜ algebraMap (torusGerm ℂ M) H (a • torusGerm.point (c b₀) m (ofAdd (-(f μ)))) := by
    have h1 := torusGerm.expand_single (c b₀) m (-(f μ)) (1 : ℂ)
    change torusGerm.point (c b₀) m (ofAdd (-(f μ))) = _ at h1
    rw [hκv, Algebra.smul_def, smul_mul', h1, smul_mul', smul_pow', torusGerm.smul_char, hv'μ,
      torusGerm.smul_algebraMap_self, torusGerm.smul_algebraMap_self]
  obtain ⟨σ, hσF, hσH⟩ := exists_semilinear_lattice hj hδ₀ hδR hθψ hi' hτ (hΘ V) hθ' hθκ he ha₁ ha₂
    hd₀ hd₁ hd₂ (hp i) (hη i hi).1 hδ hX (hκχ a') hπ hπF hπH hπ0
  have hV' : 0 < finrank L V' := h1 ▸ pow_pos (Nat.pos_of_ne_zero hl) _
  have : FiniteDimensional L V' := .of_finrank_pos hV'
  have := SMulCommClass.symm L (F i) V'
  refine ⟨V', Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, i₁, σ, nontrivial_of_finrank_pos hV', h2, h4, h5,
    h6, h7, h8, h9, fun e g hg => ?_, hσF, hσH⟩
  exact hP'.isRMatrix.existsUnique_eq_sum_smul hG' hw (SmallHopf.isGoodValue (q := q)) hZ hZ' hE hF
    hit hW hts hm hcs hinj hsurj hh hp hpγ hγ hγκ hγh hβ hsL hWL hWR hLR hint
    (fun h => h0 i₀ (IsFractionRing.injective H L ((congrFun h i₀).trans (map_zero _).symm))) h1 h9
    h5 h6 h7 e hg

end StatementNotions.GenusOne
