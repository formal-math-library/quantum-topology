/-
The invariants of the Weyl module of the highest root in a simply laced datum.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.RootSystem.SimplyLaced
import Canon.Lemmas.Tilting.HighestRootWeights
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The invariants of the Weyl module of the highest root

Let `C` be a symmetric Cartan datum of finite type, `a` its Cartan matrix, and let `U` be its
restricted quantum group at a unit `ζ` of a field.

* `QuantumGroup.RestrictedUq.finrank_invariants_eq_finrank_ker_of_adjoint`: in a representation
  with the weights of the adjoint representation (the nonzero weights are roots, the simple roots
  have multiplicity one, the weight zero has multiplicity the rank and its vectors are sums of
  the `F_i w` with `w` of weight `α_i`), the vectors of weight zero killed by all `E_i^(r)`,
  `r ≠ 0`, form a space of the dimension of the kernel of `(ζ + ζ⁻¹) + (2 - a)`.
* `Tilting.WeylModule.weightSpace_zero_le_iSup_map_F`: the spanning hypothesis for Weyl modules.
* `Tilting.finrank_invariants_weylModule_highestRoot_of_isSymmetric`: the Weyl module of the
  highest root of an indecomposable `C` is such a representation, its formal character being the
  sum of the roots and the rank times the zero weight.

For the proof let `y_i` span the line of weight `α_i`.  The vectors `F_i y_i` span the weight
space of zero, hence are a basis of it, and `E_j F_i y_i` is `(ζ + ζ⁻¹) y_i` for `j = i`, is `0`
when `i ≠ j` are not joined, and is `F_i E_j y_i`, a multiple `c j i • y_j`, when they are
joined.  The round trip `F_j E_i F_i E_j` is the identity on the line of `α_i`, so
`c i j * c j i = 1`; as the Dynkin diagram is a forest the `y_i` can be rescaled so that all
`c j i` are `1`, and then the matrix of the `E_j` on the basis `F_i y_i` is `(ζ + ζ⁻¹) + (2 - a)`.
-/

namespace QuantumGroup

namespace RestrictedUq

section Shift

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ} {V : Type*}
  [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- `E_j` raises the weight by the simple root `α_j`. -/
theorem E_one_apply_mem_weightSpace_add {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (j : I) :
    ρ (E (RootDatum.rootLattice C) k ζ j 1) v ∈ weightSpace ρ (x + C.simpleRoot j) := by
  have h := E_apply_mem_weightSpace_add hv j 1
  have e : (fun l => x l + C.cartan l j * ((1 : ℕ) : ℤ)) = x + C.simpleRoot j := by
    funext l
    simp [CartanDatum.simpleRoot]
  rwa [e] at h

/-- `F_j` lowers the weight by the simple root `α_j`. -/
theorem F_one_apply_mem_weightSpace_sub {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (j : I) :
    ρ (F (RootDatum.rootLattice C) k ζ j 1) v ∈ weightSpace ρ (x - C.simpleRoot j) := by
  have h := F_apply_mem_weightSpace_sub hv j 1
  have e : (fun l => x l - C.cartan l j * ((1 : ℕ) : ℤ)) = x - C.simpleRoot j := by
    funext l
    simp [CartanDatum.simpleRoot]
  rwa [e] at h

/-- On a vector of weight `x`: `E_i F_i v = F_i E_i v + [x i] v`, the quantum integer taken at
`ζ_i = ζ ^ d i`. -/
theorem E_one_apply_F_one_apply {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (i : I) :
    ρ (E (RootDatum.rootLattice C) k ζ i 1) (ρ (F (RootDatum.rootLattice C) k ζ i 1) v) =
      ρ (F (RootDatum.rootLattice C) k ζ i 1) (ρ (E (RootDatum.rootLattice C) k ζ i 1) v) +
        qInt (ζ ^ C.d i) (x i) • v := by
  have h := congrArg (fun u => ρ u v) (E_mul_F_sub (RootDatum.rootLattice C) k ζ i)
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [kBinomial_apply_of_mem_weightSpace hv, add_zero, (qBinomialInt_zero_and_one _ _).2] at h
  rw [← h, add_sub_cancel]

/-- `E_i` and `F_j` commute on every vector when `i ≠ j`. -/
theorem E_one_apply_F_one_apply_of_ne {i j : I} (hij : i ≠ j) (v : V) :
    ρ (E (RootDatum.rootLattice C) k ζ i 1) (ρ (F (RootDatum.rootLattice C) k ζ j 1) v) =
      ρ (F (RootDatum.rootLattice C) k ζ j 1) (ρ (E (RootDatum.rootLattice C) k ζ i 1) v) := by
  have h := congrArg (fun u => ρ u v) (commute_E_F (RootDatum.rootLattice C) k ζ hij 1 1).eq
  simpa only [map_mul, Module.End.mul_apply] using h

end Shift

section Adjoint

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- A representation of the restricted quantum group of a symmetric Cartan datum of finite type
with the weights of the adjoint representation: the nonzero weights are roots, the simple roots
have multiplicity one, the weight zero has multiplicity the rank and its weight space is spanned
by the `F_i` applied to the vectors of weight `α_i`.  Then the vectors of weight zero killed by
all `E_i^(r)`, `r ≠ 0`, form a space of the dimension of the kernel of the matrix
`(ζ + ζ⁻¹) + (2 - a)`, `a` the Cartan matrix. -/
theorem finrank_invariants_eq_finrank_ker_of_adjoint (hC : C.IsFiniteType)
    (hd : C.IsSymmetric)
    (hwt : ∀ β : I → ℤ, β ≠ 0 → β ∉ C.roots → weightSpace ρ (C.toWeight β) = ⊥)
    (h0 : Module.finrank k (weightSpace ρ 0) = Fintype.card I)
    (h1 : ∀ i, Module.finrank k (weightSpace ρ (C.simpleRoot i)) = 1)
    (hspan : weightSpace ρ 0 ≤ ⨆ i, (weightSpace ρ (C.simpleRoot i)).map
      (ρ (F (RootDatum.rootLattice C) k ζ i 1))) :
    Module.finrank k
        ↥(weightSpace ρ 0 ⊓ ⨅ (i : I) (r : ℕ) (_ : r ≠ 0),
          LinearMap.ker (ρ (E (RootDatum.rootLattice C) k ζ i r))) =
      Module.finrank k (LinearMap.ker (Matrix.toLin'
        ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
          C.cartan.map (Int.cast : ℤ → k)))) := by
  classical
  -- weight spaces of combinations of two simple roots that are neither zero nor roots vanish
  have hvan : ∀ (a b : ℤ) (i j : I) (x : I → ℤ), x = a • C.simpleRoot i + b • C.simpleRoot j →
      2 * a ^ 2 + 2 * a * b * C.cartan i j + 2 * b ^ 2 ≠ 2 →
      2 * a ^ 2 + 2 * a * b * C.cartan i j + 2 * b ^ 2 ≠ 0 → ∀ v ∈ weightSpace ρ x, v = 0 := by
    intro a b i j x hx h2 h0' v hv
    have hnorm : C.rootNorm (a • (Pi.single i 1 : I → ℤ) + b • (Pi.single j 1 : I → ℤ)) =
        2 * a ^ 2 + 2 * a * b * C.cartan i j + 2 * b ^ 2 := by
      rw [CartanDatum.rootNorm_smul_single_add_smul_single, hd i, hd j]
      push_cast
      ring
    have hbot := hwt (a • (Pi.single i 1 : I → ℤ) + b • (Pi.single j 1 : I → ℤ))
      (fun h => h0' (by rw [← hnorm, h, CartanDatum.rootNorm_zero]))
      (fun h => h2 (by rw [← hnorm, C.rootNorm_eq_two_of_isSymmetric hd h]))
    rw [CartanDatum.toWeight_smul_single_add_smul_single, ← hx] at hbot
    rw [hbot] at hv
    exact (Submodule.mem_bot k).1 hv
  have hcart : ∀ i j : I, i ≠ j → C.cartan i j ≠ 0 → C.cartan i j = -1 :=
    fun i j => hC.cartan_eq_neg_one hd
  have hζ : ∀ i, ζ ^ C.d i = ζ := fun i => by rw [hd i, pow_one]
  -- `E_i F_i` on the vectors of weight `α_i`
  have hEF : ∀ i, ∀ v ∈ weightSpace ρ (C.simpleRoot i),
      ρ (E (RootDatum.rootLattice C) k ζ i 1) (ρ (F (RootDatum.rootLattice C) k ζ i 1) v) =
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • v := by
    intro i v hv
    have h1' : ρ (E (RootDatum.rootLattice C) k ζ i 1) v = 0 :=
      hvan 2 0 i i _ (by rw [zero_smul, add_zero, two_smul]) (by norm_num) (by norm_num) _
        (E_one_apply_mem_weightSpace_add hv i)
    rw [E_one_apply_F_one_apply hv i, h1', map_zero, zero_add, hζ]
    have : C.simpleRoot i i = 2 := C.cartan_diag i
    rw [this, qInt_two]
  -- `E_j F_i` on the vectors of weight `α_i`, for `i ≠ j` not joined
  have hEF0 : ∀ i j : I, i ≠ j → C.cartan j i = 0 → ∀ v ∈ weightSpace ρ (C.simpleRoot i),
      ρ (E (RootDatum.rootLattice C) k ζ j 1) (ρ (F (RootDatum.rootLattice C) k ζ i 1) v) =
        0 := by
    intro i j hij hji v hv
    have hij0 : C.cartan i j = 0 := (C.cartan_eq_zero_iff i j).2 hji
    have h1' : ρ (E (RootDatum.rootLattice C) k ζ j 1) v = 0 :=
      hvan 1 1 i j _ (by rw [one_smul, one_smul]) (by rw [hij0]; norm_num)
        (by rw [hij0]; norm_num) _ (E_one_apply_mem_weightSpace_add hv j)
    rw [E_one_apply_F_one_apply_of_ne (Ne.symm hij), h1', map_zero]
  -- the round trip `F_j E_i F_i E_j` on the vectors of weight `α_i`, for joined `i ≠ j`
  have hround : ∀ i j : I, i ≠ j → C.cartan j i ≠ 0 → ∀ v ∈ weightSpace ρ (C.simpleRoot i),
      ρ (F (RootDatum.rootLattice C) k ζ j 1) (ρ (E (RootDatum.rootLattice C) k ζ i 1)
        (ρ (F (RootDatum.rootLattice C) k ζ i 1)
          (ρ (E (RootDatum.rootLattice C) k ζ j 1) v))) = v := by
    intro i j hij hji v hv
    have hji' : C.cartan j i = -1 := hcart j i (Ne.symm hij) hji
    have hij' : C.cartan i j = -1 :=
      hcart i j hij fun h => hji ((C.cartan_eq_zero_iff i j).1 h)
    have hz := E_one_apply_mem_weightSpace_add hv j
    have h1' : ρ (E (RootDatum.rootLattice C) k ζ i 1)
        (ρ (E (RootDatum.rootLattice C) k ζ j 1) v) = 0 :=
      hvan 2 1 i j _ (by rw [one_smul, two_smul]; abel) (by rw [hij']; norm_num)
        (by rw [hij']; norm_num) _ (E_one_apply_mem_weightSpace_add hz i)
    have h2' : ρ (F (RootDatum.rootLattice C) k ζ j 1) v = 0 :=
      hvan 1 (-1) i j _ (by rw [one_smul, neg_one_smul, sub_eq_add_neg]) (by rw [hij']; norm_num)
        (by rw [hij']; norm_num) _ (F_one_apply_mem_weightSpace_sub hv j)
    have h3 : ρ (E (RootDatum.rootLattice C) k ζ i 1) (ρ (F (RootDatum.rootLattice C) k ζ i 1)
        (ρ (E (RootDatum.rootLattice C) k ζ j 1) v)) =
          ρ (E (RootDatum.rootLattice C) k ζ j 1) v := by
      rw [E_one_apply_F_one_apply hz i, h1', map_zero, zero_add, hζ]
      have : (C.simpleRoot i + C.simpleRoot j) i = 1 := by
        simp only [Pi.add_apply, CartanDatum.simpleRoot, C.cartan_diag, hij']
        norm_num
      rw [this, qInt_one, one_smul]
    rw [h3]
    have h4 := E_one_apply_F_one_apply hv j
    rw [h2', map_zero, hζ] at h4
    have : C.simpleRoot i j = -1 := hji'
    rw [this, qInt_neg_one, neg_smul, one_smul] at h4
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h4.symm)
  -- generators of the lines of weight `α_i`
  have hline : ∀ i, ∃ y : V, y ∈ weightSpace ρ (C.simpleRoot i) ∧ y ≠ 0 ∧
      ∀ w ∈ weightSpace ρ (C.simpleRoot i), ∃ c : k, c • y = w := by
    intro i
    obtain ⟨y, hy0, hy⟩ := finrank_eq_one_iff'.1 (h1 i)
    refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := hy ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose y hyw hy0 hyspan using hline
  -- the constants `c j i` with `F_i E_j y_i = c j i • y_j`
  have hmem : ∀ i j : I, ρ (F (RootDatum.rootLattice C) k ζ i 1)
      (ρ (E (RootDatum.rootLattice C) k ζ j 1) (y i)) ∈ weightSpace ρ (C.simpleRoot j) := by
    intro i j
    have h := F_one_apply_mem_weightSpace_sub (E_one_apply_mem_weightSpace_add (hyw i) j) i
    rwa [add_sub_cancel_left] at h
  choose c hc using fun j i => hyspan j _ (hmem i j)
  have hcc : ∀ i j : I, i ≠ j → C.cartan i j ≠ 0 → c i j * c j i = 1 := by
    intro i j hij h
    have hji : C.cartan j i ≠ 0 := fun h' => h ((C.cartan_eq_zero_iff i j).2 h')
    have h5 := hround i j hij hji (y i) (hyw i)
    rw [← hc j i, map_smul, map_smul, ← hc i j, smul_smul] at h5
    have h6 : (c j i * c i j - 1) • y i = 0 := by rw [sub_smul, one_smul, h5, sub_self]
    rcases smul_eq_zero.1 h6 with h7 | h7
    · rw [mul_comm]
      exact sub_eq_zero.1 h7
    · exact absurd h7 (hy0 i)
  have hc0 : ∀ i j : I, i ≠ j → C.cartan i j ≠ 0 → c i j ≠ 0 := fun i j hij h h' => by
    have := hcc i j hij h
    rw [h', zero_mul] at this
    exact zero_ne_one this
  -- the normalisation along the Dynkin diagram
  obtain ⟨t, ht⟩ := hC.exists_forall_eq_mul (G := kˣ)
    (fun i j => if h : c i j = 0 then 1 else Units.mk0 (c i j) h) (fun i j hij h => by
      have hji : C.cartan j i ≠ 0 := fun h' => h ((C.cartan_eq_zero_iff i j).2 h')
      rw [dif_neg (hc0 i j hij h), dif_neg (hc0 j i (Ne.symm hij) hji)]
      exact Units.ext (hcc i j hij h))
  have ht' : ∀ i j : I, i ≠ j → C.cartan j i ≠ 0 → (t j : k) = c j i * (t i : k) := by
    intro i j hij hji
    have hij0 : C.cartan i j ≠ 0 := fun h' => hji ((C.cartan_eq_zero_iff i j).1 h')
    have := congrArg Units.val (ht i j hij hij0)
    rwa [dif_neg (hc0 j i (Ne.symm hij) hji), Units.val_mul, Units.val_mk0] at this
  have hy'w : ∀ i, (t i : k) • y i ∈ weightSpace ρ (C.simpleRoot i) :=
    fun i => Submodule.smul_mem _ _ (hyw i)
  have hy'0 : ∀ i, (t i : k) • y i ≠ 0 := fun i => smul_ne_zero (t i).ne_zero (hy0 i)
  have hnormal : ∀ i j : I, i ≠ j → C.cartan j i ≠ 0 →
      ρ (F (RootDatum.rootLattice C) k ζ i 1) (ρ (E (RootDatum.rootLattice C) k ζ j 1)
        ((t i : k) • y i)) = (t j : k) • y j := by
    intro i j hij hji
    rw [map_smul, map_smul, ← hc j i, smul_smul, ht' i j hij hji, mul_comm]
  -- the vectors `F_i y_i` of weight zero
  let b : I → V := fun i => ρ (F (RootDatum.rootLattice C) k ζ i 1) ((t i : k) • y i)
  have hb0 : ∀ i, b i ∈ weightSpace ρ 0 := by
    intro i
    have h := F_one_apply_mem_weightSpace_sub (hy'w i) i
    rwa [sub_self] at h
  -- the matrix of the `E_j` on them
  have hEb : ∀ i j : I, ρ (E (RootDatum.rootLattice C) k ζ j 1) (b i) =
      ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
        C.cartan.map (Int.cast : ℤ → k)) j i • ((t j : k) • y j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hEF i _ (hy'w i)]
      congr 1
      simp [Matrix.sub_apply, Matrix.smul_apply, C.cartan_diag]
    · have hji : j ≠ i := Ne.symm hij
      by_cases h : C.cartan j i = 0
      · rw [hEF0 i j hij h _ (hy'w i)]
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hji, h]
      · rw [E_one_apply_F_one_apply_of_ne hji, hnormal i j hij h]
        have h' := hcart j i hji h
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hji, h']
  -- they form a basis of the weight space of zero
  have hspan' : weightSpace ρ 0 = Submodule.span k (Set.range b) := by
    refine le_antisymm (hspan.trans (iSup_le fun i => ?_))
      (Submodule.span_le.2 (Set.range_subset_iff.2 hb0))
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := hyspan i w hw
    have e : ρ (F (RootDatum.rootLattice C) k ζ i 1) (a • y i) =
        (a * (((t i)⁻¹ : kˣ) : k)) • b i := by
      show _ = (a * (((t i)⁻¹ : kˣ) : k)) •
        ρ (F (RootDatum.rootLattice C) k ζ i 1) ((t i : k) • y i)
      rw [map_smul, map_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent k b := by
    refine linearIndependent_iff_card_eq_finrank_span.2 ?_
    show Fintype.card I = Module.finrank k ↥(Submodule.span k (Set.range b))
    rw [← hspan', h0]
  have hinj : Function.Injective (Fintype.linearCombination k b) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun g hg => ?_)
    rw [Fintype.linearCombination_apply] at hg
    exact funext (Fintype.linearIndependent_iff.1 hli g hg)
  have hrange : LinearMap.range (Fintype.linearCombination k b) = weightSpace ρ 0 := by
    rw [Fintype.range_linearCombination, hspan']
  -- the operators `E_j` in this basis
  have hEΨ : ∀ (a : I → k) (j : I),
      ρ (E (RootDatum.rootLattice C) k ζ j 1) (Fintype.linearCombination k b a) =
        Matrix.toLin' ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
          C.cartan.map (Int.cast : ℤ → k)) a j • ((t j : k) • y j) := by
    intro a j
    rw [Fintype.linearCombination_apply, map_sum, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hEb, smul_smul, mul_comm]
  have key : weightSpace ρ 0 ⊓ ⨅ (i : I) (r : ℕ) (_ : r ≠ 0),
        LinearMap.ker (ρ (E (RootDatum.rootLattice C) k ζ i r)) =
      (LinearMap.ker (Matrix.toLin' ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) •
        (1 : Matrix I I k)) - C.cartan.map (Int.cast : ℤ → k)))).map
          (Fintype.linearCombination k b) := by
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_map]
    constructor
    · rintro ⟨hv0, hvE⟩
      obtain ⟨a, rfl⟩ : ∃ a, Fintype.linearCombination k b a = v := by
        have : v ∈ LinearMap.range (Fintype.linearCombination k b) := by rwa [hrange]
        exact this
      refine ⟨a, funext fun j => ?_, rfl⟩
      have h := hvE j 1 one_ne_zero
      rw [hEΨ] at h
      exact (smul_eq_zero.1 h).resolve_right (hy'0 j)
    · rintro ⟨a, ha, rfl⟩
      have hΨ0 : Fintype.linearCombination k b a ∈ weightSpace ρ 0 := by
        rw [← hrange]
        exact LinearMap.mem_range_self _ a
      refine ⟨hΨ0, fun j r hr => ?_⟩
      rcases Nat.lt_or_ge r 2 with hr2 | hr2
      · obtain rfl : r = 1 := by omega
        rw [hEΨ, ha, Pi.zero_apply, zero_smul]
      · have hr2' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
        refine hvan r 0 j j _ ?_ (fun h => by nlinarith) (fun h => by nlinarith) _
          (E_apply_mem_weightSpace_add hΨ0 j r)
        funext l
        simp [CartanDatum.simpleRoot, mul_comm]
  rw [key]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end Adjoint

end RestrictedUq

end QuantumGroup

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (ζ : kˣ)

omit [Fintype I] [DecidableEq I] in
/-- In a Weyl module whose highest weight is not zero and in which no multiple `r α_i`, `r ≥ 2`,
of a simple root is a weight, the vectors of weight zero are sums of vectors `F_i w` with `w` of
weight `α_i`. -/
theorem WeylModule.weightSpace_zero_le_iSup_map_F {x : I → ℤ} (hx : x ≠ 0)
    (h2 : ∀ (i : I) (r : ℕ), 2 ≤ r →
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) ((r : ℤ) • C.simpleRoot i) = ⊥) :
    RestrictedUq.weightSpace (WeylModule.action C k ζ x) 0 ≤
      ⨆ i, (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (C.simpleRoot i)).map
        (WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1)) := by
  classical
  have hB0 : (⨆ i, (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (C.simpleRoot i)).map
      (WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1))) ≤
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) 0 := by
    refine iSup_le fun i => ?_
    rintro _ ⟨w, hw, rfl⟩
    have h := RestrictedUq.F_one_apply_mem_weightSpace_sub hw i
    rwa [sub_self] at h
  -- the weight spaces of the nonzero weights and the vectors `F_i w` span the module
  have hS : (⨆ z : {z : I → ℤ // z ≠ 0},
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) ⊔
      (⨆ i, (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (C.simpleRoot i)).map
        (WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1))) = ⊤ := by
    refine WeylModule.eq_top_of_forall_F_apply_mem C ζ x
      (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨x, hx⟩
        (WeylModule.highestWeightVector_mem_weightSpace C k ζ x))) fun i r w hw => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    refine add_mem ?_ ?_
    · refine Submodule.iSup_induction _ (motive := fun w =>
        WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) w ∈
          (⨆ z : {z : I → ℤ // z ≠ 0},
            RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) ⊔
          (⨆ i, (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (C.simpleRoot i)).map
            (WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1))))
        ha ?_ ?_ ?_
      · rintro ⟨z, hz⟩ u hu
        have hmem := RestrictedUq.F_apply_mem_weightSpace_sub hu i r
        by_cases hzero : (fun l => z l - C.cartan l i * (r : ℤ)) = 0
        · have hz' : z = (r : ℤ) • C.simpleRoot i := by
            funext l
            have := congrFun hzero l
            simp only [Pi.zero_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul] at this ⊢
            linarith
          rcases Nat.lt_or_ge r 2 with hr | hr
          · interval_cases r
            · exact absurd (by rw [hz', Nat.cast_zero, zero_smul]) hz
            · rw [Nat.cast_one, one_smul] at hz'
              subst hz'
              exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨u, hu, rfl⟩)
          · have hu' : u ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ x) z := hu
            rw [hz', h2 i r hr, Submodule.mem_bot] at hu'
            rw [hu', map_zero]
            exact zero_mem _
        · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨_, hzero⟩ hmem)
      · rw [map_zero]
        exact zero_mem _
      · intro a b ha hb
        rw [map_add]
        exact add_mem ha hb
    · have hb0 := hB0 hb
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [RestrictedUq.F_zero, map_one, Module.End.one_apply]
        exact Submodule.mem_sup_right hb
      · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨_, ?_⟩
          (RestrictedUq.F_apply_mem_weightSpace_sub hb0 i r))
        intro h
        have := congrFun h i
        simp only [Pi.zero_apply, C.cartan_diag] at this
        have hr' : (0 : ℤ) < r := by exact_mod_cast hr
        omega
  have hdis : Disjoint (RestrictedUq.weightSpace (WeylModule.action C k ζ x) 0)
      (⨆ z : {z : I → ℤ // z ≠ 0},
        RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) := by
    have hi := RestrictedUq.iSupIndep_weightSpace (WeylModule.action C k ζ x) 0
    rwa [iSup_subtype'] at hi
  intro v hv
  have hv' : v ∈ (⨆ z : {z : I → ℤ // z ≠ 0},
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) ⊔
      (⨆ i, (RestrictedUq.weightSpace (WeylModule.action C k ζ x) (C.simpleRoot i)).map
        (WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1))) := by
    rw [hS]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv'
  have ha0 : a = 0 := by
    have ha' : a ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ x) 0 := by
      have := Submodule.sub_mem _ hv (hB0 hb)
      rwa [add_sub_cancel_right] at this
    exact (Submodule.mem_bot k).1 (hdis.le_bot ⟨ha', ha⟩)
  rw [ha0, zero_add]
  exact hb

/-- In an indecomposable datum of finite type with all symmetrizers `1`, at any unit `ζ` of a
field: the vectors of weight zero of the Weyl module of the highest root that are killed by all
`E_i^(r)`, `r ≠ 0`, form a space of the dimension of the kernel of the matrix
`(ζ + ζ⁻¹) + (2 - a)`, `a` the Cartan matrix. -/
theorem finrank_invariants_weylModule_highestRoot_of_isSymmetric (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (hd : C.IsSymmetric) :
    Module.finrank k
        ↥(RestrictedUq.weightSpace (WeylModule.action C k ζ (C.toWeight C.highestRoot)) 0 ⊓
          ⨅ (i : I) (r : ℕ) (_ : r ≠ 0), LinearMap.ker
            (WeylModule.action C k ζ (C.toWeight C.highestRoot)
              (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r))) =
      Module.finrank k (LinearMap.ker (Matrix.toLin'
        ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix I I k)) -
          C.cartan.map (Int.cast : ℤ → k)))) := by
  classical
  have hθ : C.highestRoot ∈ C.roots := (hC.isGreatest_highestRoot hI).1
  have hdom : C.IsDominant (C.toWeight C.highestRoot) := fun i =>
    CartanDatum.IsFiniteType.toWeight_nonneg_of_maximal
      (fun i β hβ => C.rootReflection_mem_roots i hβ) (hC.isGreatest_highestRoot hI).maximal i
  have := finite_weylModule C hC ζ hdom
  have hinj := hC.toWeight_injective
  -- the multiplicities of the weights, from the formal character: the sum of the roots and the
  -- rank times the zero weight
  have hcoeff := finrank_weightSpace_weylModule_highestRoot C ζ hC hI hd
  have hwt : ∀ β : I → ℤ, β ≠ 0 → β ∉ C.roots → RestrictedUq.weightSpace
      (WeylModule.action C k ζ (C.toWeight C.highestRoot)) (C.toWeight β) = ⊥ := by
    intro β hβ0 hβ
    have h := hcoeff (C.toWeight β)
    rw [Finset.sum_eq_zero, if_neg, add_zero] at h
    · exact Submodule.finrank_eq_zero.1 (by exact_mod_cast h)
    · intro h0
      exact hβ0 (hinj (h0.symm.trans C.toWeight_zero.symm))
    · intro γ hγ
      rw [if_neg]
      intro h'
      exact hβ (hinj h' ▸ (hC.finite_roots.mem_toFinset.1 hγ))
  have h0 : Module.finrank k (RestrictedUq.weightSpace
      (WeylModule.action C k ζ (C.toWeight C.highestRoot)) 0) = Fintype.card I := by
    have h := hcoeff 0
    rw [Finset.sum_eq_zero, if_pos rfl, zero_add] at h
    · exact_mod_cast h
    · intro γ hγ
      rw [if_neg]
      intro h'
      exact CartanDatum.ne_zero_of_mem_roots (hC.finite_roots.mem_toFinset.1 hγ)
        (hinj (h'.trans C.toWeight_zero.symm))
  have h1 : ∀ i, Module.finrank k (RestrictedUq.weightSpace
      (WeylModule.action C k ζ (C.toWeight C.highestRoot)) (C.simpleRoot i)) = 1 := by
    intro i
    have h := hcoeff (C.simpleRoot i)
    rw [Finset.sum_eq_single_of_mem (Pi.single i 1)
      (hC.finite_roots.mem_toFinset.2 (C.single_mem_roots i)), if_pos (C.toWeight_single i),
      if_neg, add_zero] at h
    · exact_mod_cast h
    · intro h'
      have := congrFun h' i
      simp only [Pi.zero_apply, CartanDatum.simpleRoot, C.cartan_diag] at this
      omega
    · intro γ _ hγ
      rw [if_neg]
      intro h'
      exact hγ (hinj (h'.trans (C.toWeight_single i).symm))
  refine RestrictedUq.finrank_invariants_eq_finrank_ker_of_adjoint hC hd hwt h0 h1
    (WeylModule.weightSpace_zero_le_iSup_map_F C ζ ?_ fun i r hr => ?_)
  · intro h
    exact CartanDatum.ne_zero_of_mem_roots hθ (hinj (h.trans C.toWeight_zero.symm))
  · have h := hwt ((r : ℤ) • (Pi.single i 1 : I → ℤ)) ?_ ?_
    · rwa [C.toWeight_smul, C.toWeight_single] at h
    · intro h'
      have := congrFun h' i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at this
      omega
    · intro h'
      rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots h' with h'' | h'' <;> omega

end Tilting
