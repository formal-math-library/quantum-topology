/-
The endomorphisms of the bundles of the blocks of a reductive quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockEndomorphisms
import Canon.Lemmas.StatementNotions.GenusOne.HighestVector
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser

/-!
# The endomorphisms of the bundles of the blocks of a reductive group

The bundle of a block of the quantum group of a reductive group, over a point of its torus, on the
scheme of the flags: its endomorphisms are the combinations of elements of the block with germs on
the torus, in one way.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.existsUnique_eq_sum_smul`
-/

open ChainFactorization IsLocalRing Module Multiplicative QuantumGroup StatementNotions.SmallHopf
open FurtherNotions.QuantumGroup.ReductiveDatum TensorProduct Uq

noncomputable section

namespace StatementNotions.GenusOne

variable {I M : Type} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {G : ReductiveDatum I M} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {P : HalfRMatrix G q}

/-- **The endomorphisms of the bundle of a block** of the quantum group of `G`. -/
theorem HalfRMatrix.IsRMatrix.existsUnique_eq_sum_smul (hP : P.IsRMatrix)
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    -- the `l`-centre and the base ring
    {w : List I} (hw : G.cartan.IsLongestWord w) (hg : IsGoodValue G.cartan q) {Z : Type}
    [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra ℂ R] [Algebra Z R]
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
    {H : Type} [CommRing H] [Algebra (torusGerm ℂ M) H] [Algebra H L]
    [IsScalarTower (torusGerm ℂ M) H L] {ν : Type} [Finite ν] {x : ν → L} (hx : x ≠ 0)
    -- the bundle
    {i : B} {V Q : Type} [AddCommGroup V] [Module R V] [Module L V] [IsScalarTower R L V]
    [FiniteDimensional L V] [Module (F i) V] [IsScalarTower R (F i) V] [SMulCommClass (F i) L V]
    (hV : finrank L V = orderOf q ^ w.length)
    (hA : ∀ (a : stableGerms W (c i)) (v : V),
      algebraMap _ (F i) a • v = algebraMap (torusGerm ℂ M) L a • v)
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module (F i) Q] [Module H Q] {j : Q →ₗ[R] V}
    (hj : Submodule.span L (Set.range j) = ⊤) (hjF : ∀ (b : F i) q, j (b • q) = b • j q)
    (hjH : ∀ (a : H) q, j (a • q) = algebraMap H L a • j q) {n : ℕ}
    (e : Basis (Fin n) (stableGerms W (c i)) (torusGerm ℂ M)) {g : End L V}
    (hg' : ∀ l, ∀ v ∈ Submodule.span (chartRing R x l) (Set.range j),
      g v ∈ Submodule.span (chartRing R x l) (Set.range j)) :
    ∃! a : Fin n → F i, ∀ v, g v = ∑ l, algebraMap (torusGerm ℂ M) L (e l) • a l • v := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection
  have hε : maximalIdeal R = RingHom.ker ε := (eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective ε fun a => ⟨algebraMap ℂ R a, ε.commutes a⟩)).symm
  have hs : s * t ^ 2 = 1 := MonoidHom.ext fun x => by
    rw [MonoidHom.mul_apply, ← hts]
    exact inv_mul_cancel _
  have (i : B) : Nontrivial (F i) := by
    subst hW
    have h1 := hP.tmul_single_notMem (R := R) (S := R) (ε := ε) hq.1.one_lt hq.1.odd hq.1.coprime
      hζ hg hw hZ hZ' (fun z r hz => hε.le (hE z r hz)) hit hm hs hcs hinj hsurj
      (fun V => hh V _ rfl) hγκ hγh i
    refine ⟨1, 0, fun h2 => h1 ?_⟩
    rw [← map_one (p i), hpγ, mul_one] at h2
    rw [h2, tmul_zero]
    exact zero_mem _
  have := Fintype.ofFinite B
  have h1 := existsUnique_eq_sum_smul_of_blocks G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime
    hζ hg hw (injective_rootSum_weightDatum G) hZ hZ' hE hF (rootDatum G) le_rfl hcs hsurj
    (fun i => hW ▸ pointStabiliser_eq_pointWeylGroup hG (c i)) hWL hWR hLR hint (H := H) hp hpγ hγ
    hsL hγκ hβ hV hA j hj hjF hjH hx e hg'
  simpa only [← IsScalarTower.algebraMap_apply] using h1

end StatementNotions.GenusOne
