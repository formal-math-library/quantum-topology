/-
The idempotent of a block of a reductive quantum group and its twist.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockIdempotent
import Canon.Lemmas.StatementNotions.GenusOne.FlagEndomorphisms

/-!
# The idempotent of a block of a reductive group and its twist

The quantum group of a reductive group becomes an order `D` over the functions on the pairs of a
point of the group and an eigenvalue.  An idempotent of `D` that generates a vector bundle of the
rank of a Verma module on the scheme of the flags is equivalent to its twist.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_mul_eq_twist`
-/

open ChainFactorization IsLocalRing Module Multiplicative QuantumGroup StatementNotions.SmallHopf
open FurtherNotions.QuantumGroup.ReductiveDatum TensorProduct Uq

noncomputable section

namespace StatementNotions.GenusOne

variable {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {G : ReductiveDatum I M} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q}

/-- **The idempotent of a block** of the quantum group of `G` is equivalent to its twist. -/
theorem HalfRMatrix.IsRMatrix.exists_mul_eq_twist (hP : P.IsRMatrix)
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    -- the `l`-centre and the base ring
    {w : List I} (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q) {Z : Type}
    [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R] [Algebra ℂ R] [Algebra Z R]
    [IsScalarTower ℂ Z R] [Module.Flat Z R]
    (hE : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R)
    (hF : ∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ orderOf q →
      algebraMap Z R z ∈ maximalIdeal R)
    {t : Multiplicative M →* ℂˣ} {ε : R →ₐ[ℂ] ℂ}
    (hit : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) → ε (algebraMap Z R z) = t (ofAdd x))
    -- the points of the blocks
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {s : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x) {m : ℕ} (hm : m ≠ 0) {B : Type}
    [Finite B] [DecidableEq B] {c : B → Multiplicative M →* ℂˣ} (hcs : ∀ i, c i ^ orderOf q = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the blocks
    [Algebra (stableGerms W s) R]
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ M) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    {F : B → Type} [∀ i, Ring (F i)] [∀ i, Algebra R (F i)]
    [∀ i, Algebra (stableGerms W (c i)) (F i)]
    {p : ∀ i, R ⊗[Z] latticeSpecialization ℂ G.weightDatum q →ₐ[R] F i}
    {γ : (∀ i, stableGerms W (c i)) →+*
      Subring.center (R ⊗[Z] latticeSpecialization ℂ G.weightDatum q)}
    (hp : ∀ i, Function.Surjective (p i))
    (hpγ : ∀ i a, p i a = 0 ↔
      (γ (Pi.single i 1) : R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) * a = 0)
    (hγ : ∀ i z, p i (γ z) = algebraMap (stableGerms W (c i)) (F i) (z i))
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hcs i)) y :
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) = algebraMap _ R y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants W (c i) m f :
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) = 1 ⊗ₜ h f)
    [∀ i, Module.Finite R (F i)] [∀ i, Module.Projective R (F i)]
    (hβ : ∀ i, ∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
      ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d))
    -- the scheme of the flags
    {L : Type} [Field L] [Algebra R L] [FaithfulSMul R L] [Algebra.IsAlgebraic R L]
    [Algebra (torusGerm ℂ M) L] [FaithfulSMul (torusGerm ℂ M) L]
    (hsL : ∀ y : stableGerms W s,
      algebraMap R L (algebraMap _ R y) = algebraMap (torusGerm ℂ M) L y)
    [MulSemiringAction (pointStabiliser W s) L]
    (hWL : ∀ (w : pointStabiliser W s) (x : torusGerm ℂ M),
      w • algebraMap _ L x = algebraMap _ L (w • x))
    (hWR : ∀ (w : pointStabiliser W s) (r : R), w • algebraMap R L r = algebraMap R L r)
    (hLR : ∀ u : L, (∀ w : pointStabiliser W s, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r)
    (hint : ∀ u : L, IsIntegral R u → ∃ (n : ℕ) (c : Fin n → R) (e : Fin n → torusGerm ℂ M),
      u = ∑ i, algebraMap R L (c i) * algebraMap _ L (e i))
    {H : Type} [CommRing H] [Algebra R H] [Module.Finite R H] [Algebra (torusGerm ℂ M) H]
    [Algebra H L] [IsScalarTower R H L] [IsScalarTower (torusGerm ℂ M) H L] [IsFractionRing H L]
    {N : ℕ} [NeZero N] {x : Fin N → H} (h0 : ∀ i, x i ≠ 0)
    (hsmall : HasSmallFibres R fun i => algebraMap _ L (x i))
    (hO : ∀ i, IsIntegrallyClosedIn (chartRing R (fun i => algebraMap _ L (x i)) i) L)
    -- the block over the functions on the pairs, and the bundle of its idempotent
    {i : B} {D : Type} [Ring D] [Algebra R D] [Algebra H D] [IsScalarTower R H D]
    {φ : F i →ₐ[R] D} (hφ : Submodule.span H (Set.range φ) = ⊤)
    (hφc : ∀ z, φ (algebraMap (stableGerms W (c i)) (F i) z) =
      algebraMap H D (algebraMap (torusGerm ℂ M) H z))
    {e : D} (he : IsIdempotentElem e) [Module.Finite H (Ideal.span {e})] {V : Type}
    [AddCommGroup V] [Module R V] [Module H V] [Module L V] [IsScalarTower R L V]
    [IsScalarTower H L V]
    {k : Ideal.span {e} →ₗ[H] V} (hk : IsBaseChange L k) (hV : finrank L V = orderOf q ^ w.length)
    (hQ : ∀ i, Projective (chartRing R (fun i => algebraMap _ L (x i)) i)
      (Submodule.span (chartRing R (fun i => algebraMap _ L (x i)) i) (Set.range k)))
    -- the flat extension and its automorphisms
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [IsLocalRing (S ⊗[R] H)] {ψ : S ≃+* S}
    {θ : S ⊗[R] D ≃+* S ⊗[R] D} {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκ : ∀ c, θ (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c))
    {x' : Fin N → S ⊗[R] H}
    (hs : Ideal.span (Set.range x') = Ideal.span (Set.range fun i => (1 : S) ⊗ₜ[R] x i))
    (hκx : ∀ i j, κ (1 ⊗ₜ x i) * x' j = κ (1 ⊗ₜ x j) * x' i) :
    ∃ a a' : S ⊗[R] D, θ (1 ⊗ₜ e) * a = a * (1 ⊗ₜ e) ∧ (1 ⊗ₜ e) * a' = a' * θ (1 ⊗ₜ e) ∧
      ∃ r : R, r ≠ 0 ∧ r • (a * a' - θ (1 ⊗ₜ e)) = 0 ∧ r • (a' * a - 1 ⊗ₜ e) = 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection
  have hHL := IsFractionRing.injective H L
  have : FaithfulSMul H L := (faithfulSMul_iff_algebraMap_injective H L).2 hHL
  have : IsDomain H := hHL.isDomain
  have hV0 : 0 < finrank L V := hV ▸ pow_pos (zero_lt_one.trans hq.1.one_lt) _
  have : FiniteDimensional L V := .of_finrank_pos hV0
  have : Nontrivial V := nontrivial_of_finrank_pos hV0
  have : IsScalarTower R H V := .of_algebraMap_smul fun r v => by
    rw [← algebraMap_smul L, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have : Module.Finite R (Ideal.span {e}) := .trans H _
  -- the block acts on the bundle
  let _ : Module (F i) (Ideal.span {e}) := Module.compHom _ (φ : F i →+* D)
  have hφe (a : F i) (m : Ideal.span {e}) : a • m = φ a • m := rfl
  have : IsScalarTower R (F i) (Ideal.span {e}) := .of_algebraMap_smul fun r m => by
    rw [hφe, φ.commutes, algebraMap_smul]
  have : SMulCommClass (F i) H (Ideal.span {e}) := ⟨fun a y m => smul_comm (φ a) y m⟩
  obtain ⟨_, _, _, -, -, hd, -⟩ := exists_module_range (p := AlgHom.id R (F i))
    Function.surjective_id hk fun a ha m =>
      ⟨1, one_ne_zero, by rw [show a = 0 from ha, zero_smul, smul_zero]⟩
  replace hd (a : F i) (m) : a • k m = k (φ a • m) := hd a m
  have : SMulCommClass (F i) L V := .symm _ _ _
  have : Module.Free (stableGerms W (c i)) (torusGerm ℂ M) :=
    (torusGerm.exists_dual_basis (rootDatum G) (c i)
      (hW ▸ pointStabiliser_eq_pointWeylGroup hG (c i))).1
  have hA (a : stableGerms W (c i)) (v : V) :
      algebraMap _ (F i) a • v = algebraMap (torusGerm ℂ M) L a • v :=
    LinearMap.congr_fun (hk.algHom_ext (toModuleEnd L V (algebraMap _ (F i) a))
      (algebraMap (torusGerm ℂ M) L a • 1) fun m => (hd _ m).trans (by
        rw [hφc, algebraMap_smul, map_smul, ← algebraMap_smul L, ← IsScalarTower.algebraMap_apply]
        rfl)) v
  have hk' : Submodule.span L (Set.range k) = ⊤ := top_unique fun w _ =>
    hk.inductionOn w _ (zero_mem _) (fun m => Submodule.subset_span ⟨m, rfl⟩)
      (fun c _ => Submodule.smul_mem _ c) fun _ _ => add_mem
  exact exists_mul_eq_twist_of_block hint h0 hsmall hO hφ hφc he hk hQ hd
    (finBasis (stableGerms W (c i)) (torusGerm ℂ M)) (fun g hg' =>
      hP.existsUnique_eq_sum_smul hG hw hg hZ hZ' hE hF hit hW hts hm hcs hinj hsurj hh hp hpγ hγ
        hγκ hγh hβ hsL hWL hWR hLR hint (H := H)
        (fun h => (map_ne_zero_iff _ hHL).2 (h0 0) (congrFun h 0)) hV hA
        (j := k.restrictScalars R) hk' (fun a m => (hd a m).symm)
        (fun a m => by
          rw [algebraMap_smul, LinearMap.restrictScalars_apply, map_smul]
          rfl) _ hg') hθ hκ hs hκx

end StatementNotions.GenusOne
