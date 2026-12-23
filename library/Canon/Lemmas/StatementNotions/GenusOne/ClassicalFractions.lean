/-
The l-centre of the quantum group of a reductive group as fractions of functions on the group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CentralProducts
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalLowest
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalValues
import Canon.Lemmas.StatementNotions.GenusOne.DifferentialGenerators
import Canon.Lemmas.StatementNotions.GenusOne.EvenCentre
import Canon.Lemmas.StatementNotions.GenusOne.PullbackEntries
import Canon.Lemmas.StatementNotions.GenusOne.SmallFaithful
import Canon.Lemmas.StatementNotions.GenusOne.TriangularPoints

/-!
# The `l`-centre as fractions of functions on the group

The functions on `G` have values in the quantum group `U` of `G` at a root of unity of order `l`.
The torus elements `K_(2 l x)` for dominant `x` are values, and the products of the `l`-th powers of
the root vectors are fractions of values with these denominators.  So the even part of the
`l`-centre of `U` is a localisation of the functions on `G`: the functions on the big cell.

## Main definition

* `StatementNotions.GenusOne.loweringIdeal`: the ideal of the coefficients that lower the weights.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_eq_K`: the torus elements.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_eq_K_mul_lowerPower` and
  `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_eq_K_mul_raisePower`: the products of
  the powers of root vectors.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.exists_eq_K_mul`: the even part of the
  `l`-centre.
-/

open ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open ChainFactorization.IsFrobeniusMap (pullFree)
open QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
open Uq.latticeSpecialization (K K_mul_K K_zero)

noncomputable section

namespace StatementNotions.GenusOne

/-- A product of powers of fractions with their numerators in an ideal. -/
theorem prod_mem_fractionsOf_of_ne_zero {k O U R : Type*} [Field k] [CommRing O] [Algebra k O]
    [CommRing U] [Algebra k U] {j : O →ₐ[k] U} {T : Submonoid O} {J : Ideal O} [Fintype R]
    {z : R → U} (h : ∀ s, z s ∈ fractionsOf j T J) {n : R → ℕ} (hn : n ≠ 0) :
    ∏ s, z s ^ n s ∈ fractionsOf j T J := by
  classical
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hn
  have h1 := prod_pow_mem_fractionsOf (z := z) (Finsupp.equivFunOnFinite.symm
    (Function.update n r (n r - 1))) fun s _ => fractionsOf_mono le_top (h s)
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _] at h1
  have h2 : ∏ s, z s ^ n s = z r * ∏ s, z s ^ Function.update n r (n r - 1) s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ (fun s => z s ^ Function.update n r (n r - 1) s)
        (Finset.mem_univ r), ← mul_assoc, Function.update_self, mul_pow_sub_one hr]
    refine congrArg _ (Finset.prod_congr rfl fun s hs => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [h2]
  exact fractionsOf_mono Ideal.mul_le_left (mul_mem_fractionsOf (h r) h1)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {hq : G.IsFrobeniusOrder q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
  {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- The restriction of a coefficient to the torus. -/
theorem IsWeightTorus.apply_coeff (hφ₀ : IsWeightTorus G φ₀) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] {x : Λ} {v : V.V} (hv : v ∈ weightSpace G ℂ V.ρ x)
    (ψ : Module.Dual ℂ V.V) :
    φ₀ (ClassicalFunctions.coeff V v ψ) = AddMonoidAlgebra.single x (ψ v) :=
  hφ₀ _ (isGroupRep_of_classicalRep G V) ψ x v hv

variable (G) in
/-- The ideal that the coefficients from a weight to a lower one generate. -/
def loweringIdeal : Ideal (ClassicalFunctions G) :=
  Ideal.span {f | ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) (x : Λ) (ν : I →₀ ℕ),
    x + Finsupp.linearCombination ℕ G.root ν ≠ x ∧
      ∃ v ∈ weightSpace G ℂ V.ρ (x + Finsupp.linearCombination ℕ G.root ν),
        ∃ ψ : Module.Dual ℂ V.V, (∀ y ≠ x, ∀ u ∈ weightSpace G ℂ V.ρ y, ψ u = 0) ∧
          ClassicalFunctions.coeff V v ψ = f}

/-- These coefficients vanish on the torus. -/
theorem IsWeightTorus.loweringIdeal_le_ker (hφ₀ : IsWeightTorus G φ₀) :
    loweringIdeal G ≤ RingHom.ker φ₀ := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨V, _, x, ν, hν, v, hv, ψ, hψ, rfl⟩
  refine (hφ₀.apply_coeff V hv ψ).trans ?_
  rw [hψ _ hν v hv, AddMonoidAlgebra.single_zero]

variable (j φ₀) in
/-- The functions whose values are torus elements, as denominators. -/
def torusDenominators : Submonoid (ClassicalFunctions G) where
  carrier := {t | ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ j t = K ℂ G.weightDatum q (2 • orderOf q • x) ∧
    φ₀ t = AddMonoidAlgebra.single (-x) 1}
  one_mem' := ⟨0, fun i => by rw [map_zero], by simp [K_zero], by
    rw [map_one, neg_zero]
    rfl⟩
  mul_mem' := by
    rintro s t ⟨x, hx, hs, hs'⟩ ⟨y, hy, ht, ht'⟩
    refine ⟨x + y, fun i => ?_, ?_, ?_⟩
    · rw [map_add]
      exact add_nonneg (hx i) (hy i)
    · rw [map_mul, hs, ht, K_mul_K, smul_add, smul_add]
    · rw [map_mul, hs', ht', AddMonoidAlgebra.single_mul_single, mul_one, neg_add]

variable {w : List I}

variable (j φ₀) in
/-- For the positive root `r` some combination of the elements `N n` of its weight is a fraction of
values, and the numerator lies in the ideal `J` but has a differential. -/
def HasDifferential (J : Ideal (ClassicalFunctions G))
    (N : (Fin w.length → ℕ) → Uq.latticeSpecialization ℂ G.weightDatum q) (r : Fin w.length) :
    Prop :=
  ∃ t ∈ torusDenominators j φ₀, ∃ f ∈ J,
    (∃ a ∈ Submodule.span ℂ (N '' {n | G.cartan.wordWeight w n = G.cartan.wordRoot w r}),
      j f = j t * a) ∧
    ∃ D : ClassicalFunctions G →ₗ[ℂ] ℂ, (∀ a b, D (a * b) =
      Coalgebra.counit (R := ℂ) a * D b + Coalgebra.counit (R := ℂ) b * D a) ∧ D f ≠ 0

/-- The degree of a positive root. -/
theorem exists_mapRange_eq_wordRoot (hw : G.cartan.IsReducedWord w) (r : Fin w.length) :
    ∃ ν : I →₀ ℕ, ν ≠ 0 ∧ ν.mapRange (↑) Nat.cast_zero = G.cartan.wordRoot w r ∧
      Finsupp.linearCombination ℕ G.root ν =
        Uq.rootSum G.weightDatum (G.cartan.wordWeight w (Pi.single r 1)) := by
  have h1 : G.cartan.wordWeight w (Pi.single r 1) = G.cartan.wordRoot w r := by
    rw [CartanDatum.wordWeight_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
    simp
  let ν : I →₀ ℕ := (G.cartan.wordRoot w r).mapRange Int.toNat rfl
  have h2 : ν.mapRange (↑) Nat.cast_zero = G.cartan.wordRoot w r := Finsupp.ext fun i =>
    Int.toNat_of_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg _ hw r i)
  refine ⟨ν, fun h => CartanDatum.wordRoot_ne_zero _ w r (by rw [← h2, h, Finsupp.mapRange_zero]),
    h2, ?_⟩
  rw [h1, ← h2, rootSum_weightDatum]
  clear_value ν
  clear h1 h2
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapRange_add Nat.cast_add, map_add, map_add, ha, hb]
  | single i n => simp

namespace HalfRMatrix.IsClassicalMap

variable (hj : P.IsClassicalMap hq j)
include hj

/-- Central elements with differentials for all positive roots are fractions of values. -/
theorem exists_eq_mul (hj' : Function.Injective j) (hw : G.cartan.IsReducedWord w)
    {N : (Fin w.length → ℕ) → Uq.latticeSpecialization ℂ G.weightDatum q}
    {z : Fin w.length → Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)}
    (hz : ∀ n, N n = ((∏ r, z r ^ n r : Subalgebra.center ℂ _) : _))
    {J : Ideal (ClassicalFunctions G)} (hJ : J ≤ RingHom.ker φ₀)
    (h : ∀ r, HasDifferential j φ₀ J N r) {n : Fin w.length → ℕ} (hn : n ≠ 0) :
    ∃ t ∈ torusDenominators j φ₀, ∃ f ∈ J, j f = j t * N n := by
  let C := Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)
  let j' : ClassicalFunctions G →ₐ[ℂ] C :=
    j.codRestrict C fun f => powerPart_le_center (hj.mem f).1
  have hj'' : Function.Injective j' := (AlgHom.injective_codRestrict j C _).2 hj'
  let ε : ClassicalFunctions G →ₐ[ℂ] ℂ := Bialgebra.counitAlgHom ℂ _
  have hε (f) : ε f = Coalgebra.counit (R := ℂ) (φ₀ f) :=
    (CoalgHomClass.counit_comp_apply φ₀ f).symm
  let β (r : Fin w.length) : I →₀ ℕ := (G.cartan.wordRoot w r).mapRange Int.toNat rfl
  let κ := Finsupp.mapRange.addMonoidHom (ι := I) (Nat.castAddMonoidHom ℤ)
  have hκ : Function.Injective κ := Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective
  have hβ (r) : κ (β r) = G.cartan.wordRoot w r := Finsupp.ext fun i =>
    Int.toNat_of_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg _ hw r i)
  have hβi : Function.Injective β := fun r s h =>
    CartanDatum.IsReducedWord.wordRoot_injective _ hw (by rw [← hβ r, ← hβ s, h])
  have hβ0 (r) : β r ≠ 0 := fun h => CartanDatum.wordRoot_ne_zero _ w r (by
    rw [← hβ r, h, map_zero])
  have hJ' : J ≤ RingHom.ker ε := fun f hf => by
    rw [RingHom.mem_ker, hε, RingHom.mem_ker.1 (hJ hf), map_zero]
  have hT : ∀ t ∈ torusDenominators j φ₀, ε t ≠ 0 := by
    rintro t ⟨x, -, -, ht⟩
    rw [hε, ht]
    simp
  have h1 (r) : z r ∈ fractionsOf j' (torusDenominators j φ₀) J := by
    refine exists_eq_mul_of_derivations hj'' ε hJ' hT hβi hβ0 (fun r => ?_) r
    obtain ⟨t, ht, f, hf, ⟨a, ha, hfa⟩, D, hD, hDf⟩ := h r
    have h2 : Submodule.span ℂ (N '' {n | G.cartan.wordWeight w n = G.cartan.wordRoot w r}) ≤
        (Submodule.span ℂ {u | ∃ n : Fin w.length →₀ ℕ, (n.sum fun s m => m • β s) = β r ∧
          (n.prod fun s m => z s ^ m) = u}).map C.val.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      refine ⟨_, Submodule.subset_span ⟨Finsupp.equivFunOnFinite.symm n, hκ ?_, rfl⟩, ?_⟩
      · rw [Finsupp.sum_fintype _ _ fun s => zero_smul ℕ (β s), map_sum, hβ, ← hn]
        simp_rw [map_nsmul, hβ]
        rfl
      · rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, hz]
        rfl
    obtain ⟨a, ha', rfl⟩ := h2 ha
    exact ⟨t, ht, f, hf, a, ha', Subtype.ext hfa, D, hD, hDf⟩
  obtain ⟨t, ht, f, hf, h3⟩ := prod_mem_fractionsOf_of_ne_zero h1 hn
  exact ⟨t, ht, f, hf, (congrArg C.val h3).trans (by rw [map_mul, hz]; rfl)⟩

end HalfRMatrix.IsClassicalMap

/-- A coefficient whose value is a torus element. -/
theorem apply_coeff_eq_K (hj : P.IsClassicalMap hq j) (hP : P.IsRMatrix) {V : ClassicalRep G ℂ}
    [Module.Finite ℂ V.V] {x : Λ} {v : V.V} {ψ : Module.Dual ℂ V.V}
    (hv : v ∈ weightSpace G ℂ V.ρ (-x)) (hF : ∀ i, V.ρ (ι G ℂ (lieAlgebra.f G ℂ i)) v = 0)
    (hE : ∀ i, ψ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.e G ℂ i)) = 0) (hψv : ψ v = 1) :
    j (ClassicalFunctions.coeff V v ψ) = K ℂ _ q (2 • orderOf q • x) := by
  have h1 : v ∈ (pullFree hq V).obj.weight (-(orderOf q • x)) := by
    rw [← smul_neg, weight_pullFree]
    exact hv
  exact (hj V v ψ).trans ((hP.entriesOf_matrix_lowest_lowest h1 (rho_F_pullFree_eq_zero hF)
    (comp_rho_E_pullFree_eq_zero hE)).trans ((congrArg (· • _) hψv).trans (one_smul ℂ _)))

/-- **The torus elements are values**: for dominant `x` a function with value `K_(2 l x)` is the
character `-x` on the torus. -/
theorem HalfRMatrix.IsClassicalMap.exists_eq_K (hφ₀ : IsWeightTorus G φ₀)
    (hj : P.IsClassicalMap hq j) (hP : P.IsRMatrix) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ f, j f = K ℂ _ q (2 • orderOf q • x) ∧ φ₀ f = AddMonoidAlgebra.single (-x) 1 := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨V, _, v, ψ, hv, hF, hE, -, hψv, -⟩ := exists_lowest_classical hw hx
  exact ⟨_, apply_coeff_eq_K hj hP hv hF hE hψv, by rw [hφ₀.apply_coeff V hv, hψv]⟩

/-- The torus elements of dominant weights are values. -/
theorem HalfRMatrix.IsClassicalMap.exists_eq_K' (hj : P.IsClassicalMap hq j) (hP : P.IsRMatrix)
    {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) : ∃ f, j f = K ℂ _ q (2 • orderOf q • x) := by
  classical
  obtain ⟨φ₀, hφ₀, -⟩ := CommutingPairs.exists_triangularFrame G
  exact (hj.exists_eq_K hφ₀ hP hx).imp fun _ h => h.1

variable [DecidableEq I]

/-- The products of the powers of the root vectors have differentials. -/
theorem hasDifferential (hφ₀ : IsWeightTorus G φ₀) (hj : P.IsClassicalMap hq j) (hP : P.IsRMatrix)
    (hw : G.cartan.IsLongestWord w) (r : Fin w.length) :
    HasDifferential j φ₀ (RingHom.ker φ₀) (lowerPower G q w) r ∧
      HasDifferential j φ₀ (loweringIdeal G) (raisePower G q w) r := by
  let x := ∑ i, G.cartan.twoRho i • G.root i
  have hx (i) : 0 < G.coroot i x := by
    rw [G.coroot_sum_twoRho_smul_root]
    exact two_pos
  obtain ⟨V, _, v, ψ, hv, hF, hE, hψ, hψv, h⟩ := exists_lowest_classical hw fun i => (hx i).le
  obtain ⟨D, D', hD, hD', u, hu, hDu, hDu'⟩ := h hx r
  have ht : ClassicalFunctions.coeff V v ψ ∈ torusDenominators j φ₀ :=
    ⟨x, fun i => (hx i).le, apply_coeff_eq_K hj hP hv hF hE hψv, by
      rw [hφ₀.apply_coeff V hv, hψv]⟩
  have hK := apply_coeff_eq_K hj hP hv hF hE hψv
  obtain ⟨ν, hν0, hν, hν'⟩ := exists_mapRange_eq_wordRoot (G := G) hw.1 r
  rw [← hν', sub_eq_neg_add] at hu
  have hν0' : -x ≠ -x + Finsupp.linearCombination ℕ G.root ν := fun h =>
    hν0 (linearCombination_root_injective G ((left_eq_add.1 h).trans (map_zero _).symm))
  constructor
  · obtain ⟨χ, hχ, hχu⟩ := exists_dual_apply_ne_zero hq hu (by
      rintro rfl
      exact hDu' ((congrArg D' (map_zero (ShortProofs.GoodLocus.coeffAt
        (isGroupRep_of_classicalRep G V) ψ))).trans (map_zero D')))
    refine ⟨_, ht, ClassicalFunctions.coeff V v χ, ?_, ?_, D, hD, by rwa [hDu]⟩
    · rw [RingHom.mem_ker, hφ₀.apply_coeff V hv, hχ _ hν0' v hv]
      exact AddMonoidAlgebra.single_zero _
    · have h1 : v ∈ (pullFree hq V).obj.weight (-(orderOf q • x)) := by
        rw [← smul_neg, weight_pullFree]
        exact hv
      obtain ⟨a, ha, h2⟩ := hP.exists_span_lowerPower hq hw (fun m => P.mem_powers_of_raise V) h1
        (rho_F_pullFree_eq_zero hF) (comp_proj_pullFree hχ)
      rw [← hν, hK]
      exact ⟨a, ha, (hj V v χ).trans h2⟩
  · refine ⟨_, ht, ClassicalFunctions.coeff V u ψ,
      Ideal.subset_span ⟨V, _, -x, ν, hν0'.symm, u, hu, ψ, hψ, rfl⟩, ?_, D', hD', hDu'⟩
    have h1 : u ∈ (pullFree hq V).obj.weight
        (orderOf q • (-x + Finsupp.linearCombination ℕ G.root ν)) := (weight_pullFree _).ge hu
    have h3 : ψ ∘ₗ (pullFree hq V).obj.proj (-(orderOf q • x)) = ψ := by
      rw [← smul_neg]
      exact comp_proj_pullFree hψ
    obtain ⟨a, ha, h2⟩ := hP.exists_span_raisePower hq hw (fun m => P.mem_powers_of_lower V) h3
      (comp_rho_E_pullFree_eq_zero hE) h1
    rw [← hν, hK]
    exact ⟨a, ha, (hj V u ψ).trans h2⟩

/-- **The products of the `F_β ^ l` are fractions of values** of functions, and the numerators
vanish on the torus. -/
theorem HalfRMatrix.IsClassicalMap.exists_eq_K_mul_lowerPower (hφ₀ : IsWeightTorus G φ₀)
    (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    (hw : G.cartan.IsLongestWord w) {n : Fin w.length → ℕ} (hn : n ≠ 0) :
    ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ ∃ f,
      j f = K ℂ _ q (2 • orderOf q • x) * lowerPower G q w n ∧ φ₀ f = 0 := by
  obtain ⟨z, hz⟩ := exists_lowerPower_eq hq hw
  obtain ⟨t, ⟨x, hx, ht, -⟩, f, hf, h⟩ :=
    hj.exists_eq_mul hj' hw.1 hz le_rfl (fun r => (hasDifferential hφ₀ hj hP hw r).1) hn
  exact ⟨x, hx, f, by rw [h, ht], hf⟩

/-- **The products of the `E_β ^ l K_(-l β)` are fractions of values** of functions, and the
numerators lie in the ideal of the coefficients that lower the weights. -/
theorem HalfRMatrix.IsClassicalMap.exists_eq_K_mul_raisePower (hφ₀ : IsWeightTorus G φ₀)
    (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    (hw : G.cartan.IsLongestWord w) {n : Fin w.length → ℕ} (hn : n ≠ 0) :
    ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ ∃ f,
      j f = K ℂ _ q (2 • orderOf q • x) * raisePower G q w n ∧ f ∈ loweringIdeal G := by
  obtain ⟨z, hz⟩ := exists_raisePower_eq hq hw
  obtain ⟨t, ⟨x, hx, ht, -⟩, f, hf, h⟩ := hj.exists_eq_mul hj' hw.1 hz hφ₀.loweringIdeal_le_ker
    (fun r => (hasDifferential hφ₀ hj hP hw r).2) hn
  exact ⟨x, hx, f, by rw [h, ht], hf⟩

omit [DecidableEq I] in
/-- **The even part of the `l`-centre** consists of the fractions of values of functions with the
denominators `K_(2 l x)`. -/
theorem HalfRMatrix.IsClassicalMap.exists_eq_K_mul (hj : P.IsClassicalMap hq j)
    (hj' : Function.Injective j) (hP : P.IsRMatrix) {u : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hu : u ∈ powerPart G q ⊓ evenPart G q) :
    ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧ ∃ f, j f = K ℂ _ q (2 • orderOf q • x) * u := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨φ₀, hφ₀, -⟩ := CommutingPairs.exists_triangularFrame G
  have hc (t) (u : Uq.latticeSpecialization ℂ G.weightDatum q) : u * j t = j t * u :=
    Subalgebra.mem_center_iff.1 (powerPart_le_center (hj.mem t).1) u
  have h : ∃ t ∈ torusDenominators j φ₀, ∃ f, j f = j t * u := by
    have hu' := powerPart_inf_evenPart_le hq hw hu
    clear hu
    induction hu' using Algebra.adjoin_induction with
    | mem u hu =>
      obtain (⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨x, rfl⟩ := hu
      · obtain ⟨z, hz⟩ := exists_lowerPower_eq hq hw
        by_cases hn : n = 0
        · exact ⟨1, one_mem _, 1, by simp [hz, hn]⟩
        · obtain ⟨t, ht, f, -, h⟩ :=
            hj.exists_eq_mul hj' hw.1 hz le_rfl (fun r => (hasDifferential hφ₀ hj hP hw r).1) hn
          exact ⟨t, ht, f, h⟩
      · obtain ⟨z, hz⟩ := exists_raisePower_eq hq hw
        by_cases hn : n = 0
        · exact ⟨1, one_mem _, 1, by simp [hz, hn]⟩
        · obtain ⟨t, ht, f, -, h⟩ :=
            hj.exists_eq_mul hj' hw.1 hz (IsWeightTorus.loweringIdeal_le_ker hφ₀)
              (fun r => (hasDifferential hφ₀ hj hP hw r).2) hn
          exact ⟨t, ht, f, h⟩
      · obtain ⟨y, hy, hy'⟩ := exists_dominant_add (G := G) x
        obtain ⟨t, ht, ht'⟩ := hj.exists_eq_K hφ₀ hP hy
        obtain ⟨f, hf, -⟩ := hj.exists_eq_K hφ₀ hP hy'
        exact ⟨t, ⟨y, hy, ht, ht'⟩, f, by rw [hf, ht, K_mul_K, smul_add, smul_add]⟩
    | algebraMap r => exact ⟨1, one_mem _, algebraMap ℂ _ r, by rw [map_one, one_mul, j.commutes]⟩
    | add u v _ _ hu hv =>
      obtain ⟨t, ht, f, hf⟩ := hu
      obtain ⟨s, hs, g, hg⟩ := hv
      refine ⟨t * s, mul_mem ht hs, s * f + t * g, ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, hf, hg, mul_add, ← mul_assoc, hc, mul_assoc,
        mul_assoc]
    | mul u v _ _ hu hv =>
      obtain ⟨t, ht, f, hf⟩ := hu
      obtain ⟨s, hs, g, hg⟩ := hv
      refine ⟨t * s, mul_mem ht hs, f * g, ?_⟩
      rw [map_mul, map_mul, hf, hg, mul_assoc, ← mul_assoc u, hc]
      simp only [mul_assoc]
  obtain ⟨t, ⟨x, hx, ht, -⟩, f, hf⟩ := h
  exact ⟨x, hx, f, by rw [hf, ht]⟩

end StatementNotions.GenusOne

end
