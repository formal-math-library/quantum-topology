/-
The lattice of a representation over a block of the quantum group, on the scheme of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlagLattice

/-!
# The lattice of a representation over a block

A representation gives the cokernel of its doubled `R`-matrix on an idempotent of the quantum group.
Over the scheme of flags this is a lattice in a vector space over the field of flags, and a block of
the quantum group acts on both.

## Main results

* `StatementNotions.GenusOne.exists_isBaseChange_coker`: the cokernel and its generic fibre.
* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_blockLattice`: the lattice, with its
  presentation.
-/

noncomputable section

open AffineGroup ChainFactorization HopfAlgebra IsLocalRing Module QuantumGroup SatakeCategory
open TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus
open Multiplicative (ofAdd)
open StatementNotions.SmallHopf (quantumTrace)
open scoped Matrix Matrix.Module Polynomial

universe u

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {w : List I}

/-- **The cokernel** of `X - χ` on columns over a module, and its generic fibre. -/
theorem exists_isBaseChange_coker (R L : Type u) {H D Q ι : Type u} [CommRing R] [CommRing H]
    [Algebra R H] [Field L] [Algebra R L] [Algebra H L] [IsScalarTower R H L] [Ring D]
    [Algebra H D] [AddCommGroup Q] [Module R Q] [Module H Q] [IsScalarTower R H Q] [Module D Q]
    [IsScalarTower H D Q] [Fintype ι] [DecidableEq ι] (X : Matrix ι ι D) (χ : H) :
    ∃ (M V : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module H M)
      (_ : IsScalarTower R H M) (_ : AddCommGroup V) (_ : Module R V) (_ : Module H V)
      (_ : Module L V) (_ : IsScalarTower R L V) (_ : IsScalarTower H L V) (_ : IsScalarTower R H V)
      (q : (ι → Q) →ₗ[H] M) (j : M →ₗ[H] V), IsBaseChange L j ∧ Function.Surjective q ∧
        ∀ w, q w = 0 ↔ ∃ u : ι → Q, w = X • u - χ • u := by
  let T : (ι → Q) →ₗ[H] ι → Q :=
    { toFun u := X • u - χ • u
      map_add' u v := by rw [smul_add, smul_add, add_sub_add_comm]
      map_smul' c u := by
        have h : X • c • u = c • X • u := by
          ext i
          simp only [Matrix.Module.smul_apply, Pi.smul_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => smul_algebra_smul_comm _ _ _
        rw [h, smul_comm χ c, RingHom.id_apply, smul_sub] }
  refine ⟨(ι → Q) ⧸ LinearMap.range T, L ⊗[H] ((ι → Q) ⧸ LinearMap.range T), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, (LinearMap.range T).mkQ,
    TensorProduct.mk H L _ 1, TensorProduct.isBaseChange H _ L, Submodule.mkQ_surjective _,
    fun w => ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩

/-- **The lattice of a representation over a block** on the scheme of flags. -/
theorem HalfRMatrix.IsQuasi.exists_blockLattice (hP : P.IsQuasi)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the two parts of the centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the torus, and a representation with its highest weight
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (F : RootDecomposition φ (rootDatum G))
    {r : Module.Dual ℤ Λ} (hr : ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r)
    (hr' : r ∈ AddSubgroup.closure (Set.range (rootDatum G).coroot)) {N : ℕ}
    {c : Fin N → Fin N → ClassicalFunctions G} (hc : FDComod.IsComatrix (k := ℂ) c)
    {χ : Fin N → Λ}
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin N}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G).toLinearMap (χ i) r < (rootDatum G).toLinearMap (χ i₀) r)
    -- the base ring
    {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β (χ i₀) ≠ 0)
    {m : ℕ} (hm : m ≠ 0) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G) R] [IsScalarTower ℂ (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R]
    [Algebra.EssFiniteType (ClassicalFunctions G) R] [Algebra Z R] [IsScalarTower ℂ Z R]
    (hZR : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      algebraMap Z R z = algebraMap (ClassicalFunctions G) R a) {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (algebraMap (ClassicalFunctions G) R a) = torusValue s (φ a))
    {c₀ : Multiplicative Λ →* ℂˣ}
    (ht : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) →
        ε (algebraMap Z R z) = (c₀ (ofAdd x) ^ orderOf q : ℂˣ))
    -- the functions on the pairs
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Module.Finite R H]
    [Algebra Z H] [IsScalarTower Z R H] [Algebra (torusGerm ℂ Λ) H]
    [IsScalarTower ℂ (torusGerm ℂ Λ) H]
    (hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ Λ) H)) = ⊤)
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G),
      algebraMap R H (algebraMap (ClassicalFunctions G) R f) =
        algebraMap (torusGerm ℂ Λ) H (torusGerm.expand s (orderOf q * m) (φ f)))
    -- the field of flags
    {L : Type} [Field L] [Algebra ℂ L] [Algebra (ClassicalFunctions G) L]
    [IsScalarTower ℂ (ClassicalFunctions G) L] [FaithfulSMul (ClassicalFunctions G) L]
    [Algebra R L] [IsScalarTower ℂ R L] [IsScalarTower (ClassicalFunctions G) R L]
    [FaithfulSMul R L] [Algebra.IsAlgebraic R L]
    [Algebra (torusGerm ℂ Λ) L] [IsScalarTower ℂ (torusGerm ℂ Λ) L] [FaithfulSMul (torusGerm ℂ Λ) L]
    [Algebra H L] [IsScalarTower R H L] [IsScalarTower (torusGerm ℂ Λ) H L] [IsFractionRing H L]
    {a : G.cartan.roots → L}
    (ha : ∀ f, ((F.cellDatum (base G)).flagPt ((algebraMap (torusGerm ℂ Λ) L : _ →* L).comp
      (torusGerm.point s (orderOf q * m))) a).toAlgHom f = algebraMap (ClassicalFunctions G) L f)
    {x : Fin N → L} (hx0 : ∀ i, x i ≠ 0) {u : L}
    (hx : ∀ i, x i = u * ((F.cellDatum (base G)).lowerPt a).toAlgHom (c i i₀))
    (hxH : ∀ i (f : H), algebraMap H L f ∈ chartRing R x i) [IsRegularRing (chartRing R x i₀)]
    -- the quantum group over the pairs
    {A : Type} [CommRing A] [Algebra Z A] [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A H]
    [IsScalarTower Z A H] {b₀ : Multiplicative Λ →* ℂˣ} (hb₀ : b₀ ^ orderOf q = s)
    (hbc : ∀ x, b₀ (ofAdd x) = q ^ (-G.twoRhoCoweight x) * c₀ (ofAdd (-(2 • x))))
    {a' : torusInvariants ℂ W → A}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A H (a' f) = algebraMap (torusGerm ℂ Λ) H (expandInvariants W b₀ m f))
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    -- the idempotent
    {y : latticeSpecialization ℂ G.weightDatum q}
    (hy : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ y) {g : R[X]}
    (hg' : IsIdempotentElem (Polynomial.aeval ((1 : R) ⊗ₜ[Z] y) g)) (hg0 : ε (g.eval 0) = 0)
    (hg1 : ε (g.eval 1) = 1) {e : H ⊗[A] latticeSpecialization ℂ G.weightDatum q}
    (he : e = Polynomial.aeval (1 ⊗ₜ y) g)
    -- the representation with its lowest weight
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀)
    {δ : R ⊗[Z] latticeSpecialization ℂ G.weightDatum q →ₐ[R]
      Matrix ι ι (H ⊗[A] latticeSpecialization ℂ G.weightDatum q)}
    (hδ : ∀ u, δ (1 ⊗ₜ u) = (basisMatrix b (firstLeg (weightAction D V.obj) u)).map
      fun u => (1 : H) ⊗ₜ[A] u)
    -- the block
    {B : Type} [DecidableEq B] {d : B → Multiplicative Λ →* ℂˣ} (hds : ∀ i, d i ^ orderOf q = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (d i) = d j → i = j)
    (hsurj : ∀ c, c ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (d i) = c)
    [Algebra (stableGerms W s) R]
    (hsH : ∀ y : stableGerms W s,
      algebraMap R H (algebraMap _ R y) = algebraMap (torusGerm ℂ Λ) H y)
    {γ : (∀ i, stableGerms W (d i)) →+*
      Subring.center (R ⊗[Z] latticeSpecialization ℂ G.weightDatum q)}
    (hγs : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hds i)) y :
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) = algebraMap _ R y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants W (d i) m f :
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) = 1 ⊗ₜ h f) {i : B} {E : Type} [Ring E]
    [Algebra R E] [Algebra (stableGerms W (d i)) E]
    {p : R ⊗[Z] latticeSpecialization ℂ G.weightDatum q →ₐ[R] E} (hp : Function.Surjective p)
    (hpγ : ∀ a, p a = 0 ↔ (γ (Pi.single i 1) :
      R ⊗[Z] latticeSpecialization ℂ G.weightDatum q) * a = 0)
    (hγ : ∀ z, p (γ z) = algebraMap (stableGerms W (d i)) E (z i))
    (hdi : ∀ x, d i (ofAdd x) = b₀ (ofAdd x) * D.bicharacter (-(2 • x)) μ) :
    ∃ (a : ℂ) (V' : Type) (_ : AddCommGroup V') (_ : Module R V') (_ : Module L V')
      (_ : IsScalarTower R L V') (_ : Module E V') (_ : IsScalarTower R E V')
      (_ : SMulCommClass L E V') (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module E Q)
      (_ : IsScalarTower R E Q) (_ : Module H Q) (_ : IsScalarTower R H Q) (_ : SMulCommClass E H Q)
      (k : Q →ₗ[R] V') (π : (ι → H ⊗[A] latticeSpecialization ℂ G.weightDatum q) →ₗ[R] Q),
      -- the bundle
      finrank L V' = orderOf q ^ w.length ∧ Module.Finite R Q ∧ IsTorsionFree R Q ∧
      Function.Injective k ∧ Submodule.span L (Set.range k) = ⊤ ∧
      (∀ (a : E) x, k (a • x) = a • k x) ∧ (∀ (a : H) x, k (a • x) = algebraMap _ L a • k x) ∧
      (∀ l, Projective (chartRing R x l) (Submodule.span (chartRing R x l) (Set.range k))) ∧
      (∀ (z : stableGerms W (d i)) (v : V'),
        algebraMap _ E z • v = algebraMap (torusGerm ℂ Λ) L z • v) ∧
      -- the presentation of the lattice
      Function.Surjective π ∧ (∀ a w, π (δ a *ᵥ w) = p a • π w) ∧
      (∀ (a : H) w, π (a • w) = a • π w) ∧
      ∀ w, π w = 0 ↔ ∃ r : R, r ≠ 0 ∧ ∃ u : ι → H ⊗[A] latticeSpecialization ℂ G.weightDatum q,
        ∀ i, r • (w i * e) =
          (((basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) *ᵥ u) i -
            algebraMap (torusGerm ℂ Λ) H (a • torusGerm.point b₀ m (ofAdd μ)) • u i) * e := by
  have : Finite W := hW ▸ finite_closure_reflection (P := rootDatum G)
  obtain ⟨a₁, key⟩ := hP.exists_flagLattice hD hj hj' hw hg hZ hZ' hW hh hG hφ F hr hr' hc hχ hi₀ hs
    hm hZR hε ht hH hcl ha hx0 hx hxH hb₀ hbc ha' hA hy hg' hg0 hg1 he V b hb hν hdi
  let X : Matrix ι ι (H ⊗[A] latticeSpecialization ℂ G.weightDatum q) :=
    (basisMatrix b (P.matrix V)).map fun u => (1 : H) ⊗ₜ[A] u
  have hX (a) : δ a * X = X * δ a := by
    induction a using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_mul, mul_zero]
    | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
    | tmul r u =>
      have h1 : r ⊗ₜ[Z] u = r • 1 ⊗ₜ u := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      let ψ : latticeSpecialization ℂ G.weightDatum q →ₐ[A]
        H ⊗[A] latticeSpecialization ℂ G.weightDatum q := Algebra.TensorProduct.includeRight
      have h2 := (((((hP.isRMatrixLeg D).isRMatrixOn V).commute_firstLeg u).map
        (basisMatrix b)).map ψ.toRingHom.mapMatrix).eq
      rw [h1, map_smul, smul_mul_assoc, mul_smul_comm, hδ]
      exact congrArg (r • ·) h2.symm
  obtain ⟨M, V', _, _, _, _, _, _, _, _, _, _, _, q', i₁, hi₁, hq', hM⟩ :=
    exists_isBaseChange_coker (Q := Ideal.span {e}) R L X
      (algebraMap (torusGerm ℂ Λ) H (a₁ • torusGerm.point b₀ m (ofAdd μ)))
  obtain ⟨h1, h2, h3, h4⟩ := key hi₁ hq' hM
  obtain ⟨_, _, _, _, _, π, h5, h6, h7, h8, h9, h10⟩ := GenusOne.exists_blockLattice
    (zero_lt_one.trans hq.1.one_lt).ne' hm hds hinj hsurj
    (γ := (Subring.center _).subtype.comp γ) hp hpγ hγ hi₁ (ψ := algebraMap (stableGerms W s) R)
    hγs hsH hX hq' hM fun f w => by
      obtain ⟨r, hr, h⟩ := h3 f w
      refine ⟨r, hr, ?_⟩
      rw [← h, ← hδ, ← hγh]
      rfl
  have := h1
  have : SMulCommClass E L V' := .symm _ _ _
  have h11 : Set.range ((LinearMap.range i₁).subtype.restrictScalars R) = Set.range i₁ :=
    Subtype.range_val
  have : IsTorsionFree R V' := .trans_faithfulSMul R L V'
  refine ⟨a₁, V', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LinearMap.range i₁, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨fun a x y => Subtype.ext ?_⟩,
    (LinearMap.range i₁).subtype.restrictScalars R, π, h2, .trans H _,
    Subtype.val_injective.moduleIsTorsionFree _ fun _ _ => rfl, Subtype.val_injective,
    top_unique fun v _ => ?_, h5, fun a x => ?_, fun l => ?_, h6, h7, h8, h9, h10⟩
  · change ((a • x • y : LinearMap.range i₁) : V') = x • ((a • y : LinearMap.range i₁) : V')
    rw [h5, Submodule.coe_smul, h5, ← algebraMap_smul L x, ← algebraMap_smul L x, smul_comm]
  · rw [h11]
    induction v using hi₁.inductionOn with
    | zero => exact zero_mem _
    | tmul m => exact Submodule.subset_span ⟨m, rfl⟩
    | smul a v hv => exact Submodule.smul_mem _ a (hv trivial)
    | add v w hv hw => exact add_mem (hv trivial) (hw trivial)
  · exact (algebraMap_smul L a (x : V')).symm
  · rw [h11]
    exact h4 l

end StatementNotions.GenusOne
