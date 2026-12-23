/-
The quasi-R-matrix of two commuting actions of a quantum group: relations with the generators,
coproduct formulas, invertibility.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Coproduct
import Canon.Lemmas.QuantumGroup.RepFd.FiniteSeries
import Canon.Lemmas.QuantumGroup.RootLatticePresentation

/-!
# The quasi-R-matrix of commuting actions of a quantum group

Let `U = Uq k q R` be the quantum group of a root datum `R` of a Cartan datum of finite type, at
a parameter `q` that is not a root of unity, and let `ψ₁`, `ψ₂`, … be algebra maps from `U` to an
algebra `T` whose images commute with each other: the *legs*.  For two modules `V`, `W` of `U`
the legs are the actions `x ↦ ρ_V(x) ⊗ 1` and `x ↦ 1 ⊗ ρ_W(x)` on `V ⊗ W`.

The quasi-R-matrix of two legs is the sum `Θ = ∑ₘ Θ⁽ᵐ⁾` of the elements
`Words.quasiLevel q C (ψ₁ ∘ E) (ψ₂ ∘ F) m` of `T`; the sum is finite when the long words in the
`ψ₁ (E_i)` vanish, as they do on modules of finite dimension.

## Main definitions

* `Uq.rootSum R`, `Uq.ofRootLattice q R`: the map from the root lattice to the lattice of a root
  datum, and the map it induces from the quantum group of the root lattice datum.
* `Uq.legQuasi ψ₁ ψ₂ m`, `Uq.legQuasiSum ψ₁ ψ₂`: the parts `Θ⁽ᵐ⁾` and their sum `Θ`.
* `Words.wordFiltration a j`: the span of the products of a word of length at least `j` in a
  family `a` with an element commuting with the family.

## Main results

* `Uq.map_E_add_mul_legQuasiSum`, `Uq.map_F_add_mul_legQuasiSum`,
  `Uq.map_K_mul_map_K_mul_legQuasiSum`: `Δ(u) Θ = Θ Δ̄(u)` on the generators, where
  `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and `Δ̄` is `Δ` with `K_i`
  inverted.
* `Uq.isUnit_legQuasiSum`: `Θ` is invertible.
* `Uq.finsum_quasiLevel_comul_fst`, `Uq.finsum_quasiLevel_comul_snd`: the coproduct formulas
  `(Δ ⊗ 1) Θ = Θ₂₃ Θ₁₃'` and `(1 ⊗ Δ) Θ = Θ₁₂ Θ₁₃''` for three legs, in which `Θ₁₃'` and `Θ₁₃''`
  are `Θ₁₃` with `K_i` or `K_i⁻¹` of the middle leg inserted.
* `Words.quasiLevel_comp_of_intertwine`: a linear map that intertwines two pairs of families of
  operators intertwines the parts of their quasi-R-matrices.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

section ofRootLattice

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The additive map from the root lattice to the lattice of a root datum that sends the `i`-th
simple root to `root i`. -/
noncomputable def rootSum : (I →₀ ℤ) →+ Λ :=
  Finsupp.liftAddHom fun i => zmultiplesHom Λ (R.root i)

/-- `rootSum` sends the `i`-th simple root of the root lattice to `root i`. -/
@[simp]
theorem rootSum_root (i : I) : rootSum R ((RootDatum.rootLattice C).root i) = R.root i := by
  change rootSum R (Finsupp.single i 1) = R.root i
  simp [rootSum]

/-- The pairings of the root lattice datum are those of any root datum along `rootSum`. -/
theorem pairing_rootSum (i : I) (μ : I →₀ ℤ) :
    R.pairing i (rootSum R μ) = (RootDatum.rootLattice C).pairing i μ := by
  have h : (R.pairing i).comp (rootSum R) = (RootDatum.rootLattice C).pairing i := by
    refine Finsupp.addHom_ext' fun j => AddMonoidHom.ext_int ?_
    have h1 := rootSum_root R j
    have h2 := (RootDatum.rootLattice C).pairing_root j i
    change R.pairing i (rootSum R (Finsupp.single j 1)) =
      (RootDatum.rootLattice C).pairing i (Finsupp.single j 1)
    change rootSum R (Finsupp.single j 1) = R.root j at h1
    change (RootDatum.rootLattice C).pairing i (Finsupp.single j 1) = _ at h2
    rw [h1, h2, R.pairing_root]
  exact DFunLike.congr_fun h μ

/-- The algebra map from the quantum group of the root lattice datum to the quantum group of any
root datum of the same Cartan datum: it sends `E_i`, `F_i` to `E_i`, `F_i` and `K_μ` to
`K_(rootSum μ)`, so `K_i` to `K_i`. -/
noncomputable def ofRootLattice : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q R :=
  lift (E k q R) (F k q R) (fun μ => K k q R (rootSum R μ))
    (by rw [map_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add])
    (fun μ i => by rw [K_mul_E, pairing_rootSum])
    (fun μ i => by rw [K_mul_F, pairing_rootSum])
    (fun i => by
      rw [map_neg, rootSum_root]
      exact E_mul_F_sub i)
    (fun i j hij => E_mul_F_comm hij)
    (fun i j hij => qSerre_E hij)
    (fun i j hij => qSerre_F hij)

/-- `ofRootLattice` sends `E_i` to `E_i`. -/
@[simp]
theorem ofRootLattice_E (i : I) :
    ofRootLattice q R (E k q (RootDatum.rootLattice C) i) = E k q R i :=
  lift_E ..

/-- `ofRootLattice` sends `F_i` to `F_i`. -/
@[simp]
theorem ofRootLattice_F (i : I) :
    ofRootLattice q R (F k q (RootDatum.rootLattice C) i) = F k q R i :=
  lift_F ..

/-- `ofRootLattice` sends `K_μ` to `K_(rootSum μ)`. -/
@[simp]
theorem ofRootLattice_K (μ : I →₀ ℤ) :
    ofRootLattice q R (K k q (RootDatum.rootLattice C) μ) = K k q R (rootSum R μ) :=
  lift_K ..

end ofRootLattice

section twoLegs

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]

/-- For a datum of finite type and `q` not a root of unity, the radical of the form on words acts
by zero through the reverse evaluation at the images of the `E_i` under any algebra map out of
the quantum group of any root datum. -/
theorem evalRev_map_E_eq_zero_of_mem_radical (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ψ : Uq k q R →ₐ[k] T) {y : List I →₀ k}
    (hy : y ∈ Words.radical q C) : Words.evalRev (fun i => ψ (E k q R i)) y = 0 := by
  have h := Words.map_evalRev (ψ.comp (ofRootLattice q R)) (E k q (RootDatum.rootLattice C)) y
  rw [evalRev_E_eq_zero_of_mem_radical hC hq hy, map_zero] at h
  simpa using h.symm

/-- For a datum of finite type and `q` not a root of unity, the radical of the form on words acts
by zero through the reverse evaluation at the images of the `F_i` under any algebra map out of
the quantum group of any root datum. -/
theorem evalRev_map_F_eq_zero_of_mem_radical (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ψ : Uq k q R →ₐ[k] T) {y : List I →₀ k}
    (hy : y ∈ Words.radical q C) : Words.evalRev (fun i => ψ (F k q R i)) y = 0 := by
  have h := Words.map_evalRev (ψ.comp (ofRootLattice q R)) (F k q (RootDatum.rootLattice C)) y
  rw [evalRev_F_eq_zero_of_mem_radical hC hq hy, map_zero] at h
  simpa using h.symm

variable (ψ₁ ψ₂ : Uq k q R →ₐ[k] T)

/-- The part of degree `m` of the quasi-R-matrix of two algebra maps `ψ₁`, `ψ₂` out of a quantum
group: the quasi-R-matrix of the families `ψ₁ (E_i)` and `ψ₂ (F_i)`. -/
noncomputable def legQuasi (m : ℕ) : T :=
  Words.quasiLevel q C (fun i => ψ₁ (E k q R i)) (fun i => ψ₂ (F k q R i)) m

/-- The part of degree zero of the quasi-R-matrix of two algebra maps is `1`. -/
@[simp]
theorem legQuasi_zero : legQuasi ψ₁ ψ₂ 0 = 1 :=
  Words.quasiLevel_zero _ _

variable {ψ₁ ψ₂}

/-- **The quasi-R-matrix and the `E_i`**, for two algebra maps `ψ₁`, `ψ₂` with commuting images:
`ψ₂(E_i) Θ⁽ᵐ⁺¹⁾ - Θ⁽ᵐ⁺¹⁾ ψ₂(E_i) = Θ⁽ᵐ⁾ ψ₁(E_i) ψ₂(K_i⁻¹) - ψ₁(E_i) ψ₂(K_i) Θ⁽ᵐ⁾`. -/
theorem map_E_mul_legQuasi_succ (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (i : I) (m : ℕ) :
    ψ₂ (E k q R i) * legQuasi ψ₁ ψ₂ (m + 1) - legQuasi ψ₁ ψ₂ (m + 1) * ψ₂ (E k q R i) =
      legQuasi ψ₁ ψ₂ m * (ψ₁ (E k q R i) * ψ₂ (K k q R (-R.root i))) -
        ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)) * legQuasi ψ₁ ψ₂ m :=
  Words.e_mul_quasiLevel_succ (q := q) (C := C) (R := R)
    (Words.isPreRep_map ψ₂ isPreRep_generators)
    (fun _ _ => (hcomm _ _).symm) (fun _ _ => (hcomm _ _).symm) (fun _ _ => hcomm _ _)
    (fun _ hy => evalRev_map_E_eq_zero_of_mem_radical hC hq ψ₁ hy)
    (fun _ hy => evalRev_map_F_eq_zero_of_mem_radical hC hq ψ₂ hy) (Words.cst_ne_zero hq i) m

/-- **The quasi-R-matrix and the `F_i`**, for two algebra maps `ψ₁`, `ψ₂` with commuting images:
`Θ⁽ᵐ⁺¹⁾ ψ₁(F_i) - ψ₁(F_i) Θ⁽ᵐ⁺¹⁾ = ψ₁(K_i⁻¹) ψ₂(F_i) Θ⁽ᵐ⁾ - Θ⁽ᵐ⁾ ψ₁(K_i) ψ₂(F_i)`. -/
theorem legQuasi_succ_mul_map_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (i : I) (m : ℕ) :
    legQuasi ψ₁ ψ₂ (m + 1) * ψ₁ (F k q R i) - ψ₁ (F k q R i) * legQuasi ψ₁ ψ₂ (m + 1) =
      ψ₁ (K k q R (-R.root i)) * ψ₂ (F k q R i) * legQuasi ψ₁ ψ₂ m -
        legQuasi ψ₁ ψ₂ m * (ψ₁ (K k q R (R.root i)) * ψ₂ (F k q R i)) :=
  Words.quasiLevel_succ_mul_f (q := q) (C := C) (R := R)
    (Words.isPreRep_map ψ₁ isPreRep_generators)
    (fun _ _ => hcomm _ _) (fun _ _ => hcomm _ _) (fun _ _ => hcomm _ _)
    (fun _ hy => evalRev_map_E_eq_zero_of_mem_radical hC hq ψ₁ hy)
    (fun _ hy => evalRev_map_F_eq_zero_of_mem_radical hC hq ψ₂ hy) (Words.cst_ne_zero hq i) m

/-- The parts of the quasi-R-matrix of two algebra maps with commuting images commute with the
elements `ψ₁(K_μ) ψ₂(K_μ)`: the quasi-R-matrix has weight zero. -/
theorem map_K_mul_map_K_mul_legQuasi (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (μ : Λ) (m : ℕ) :
    ψ₁ (K k q R μ) * ψ₂ (K k q R μ) * legQuasi ψ₁ ψ₂ m =
      legQuasi ψ₁ ψ₂ m * (ψ₁ (K k q R μ) * ψ₂ (K k q R μ)) := by
  refine Words.mul_quasiLevel_of_twisted (q := q) (C := C)
    (c := fun j => ((q ^ R.pairing j μ : kˣ) : k)) (fun j => Units.ne_zero _) (fun j => ?_)
    (fun j => ?_) m
  · rw [mul_assoc, (hcomm _ _).symm.eq, ← mul_assoc, ← map_mul, K_mul_E, map_smul, map_mul,
      smul_mul_assoc, mul_assoc]
  · rw [mul_assoc, ← map_mul, K_mul_F, map_smul, map_mul, mul_smul_comm, ← mul_assoc,
      (hcomm _ _).eq, mul_assoc, zpow_neg, Units.val_inv_eq_inv_val]

end twoLegs

section threeLegs

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {T : Type*} [Ring T] [Algebra k T]

/-- The coproduct formula for the quasi-R-matrix in the first leg, for the root lattice datum and
the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`: for three algebra maps with commuting images,
`Θ(ψ₁(E) ψ₂(K) + ψ₂(E), ψ₃(F))⁽ᵐ⁾ = ∑_{p + r = m} Θ(ψ₂(E), ψ₃(F))⁽ᵖ⁾ Θ(ψ₁(E) ψ₂(K), ψ₃(F))⁽ʳ⁾`. -/
theorem quasiLevel_comul_fst_rootLattice (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C
        (fun i => ψ₂ (E k q _ i) +
          ψ₁ (E k q _ i) * ψ₂ (K k q _ ((RootDatum.rootLattice C).root i)))
        (fun i => ψ₃ (F k q _ i)) m =
      ∑ p ∈ Finset.antidiagonal m,
        Words.quasiLevel q C (fun i => ψ₂ (E k q _ i)) (fun i => ψ₃ (F k q _ i)) p.1 *
          Words.quasiLevel q C
            (fun i => ψ₁ (E k q _ i) * ψ₂ (K k q _ ((RootDatum.rootLattice C).root i)))
            (fun i => ψ₃ (F k q _ i)) p.2 := by
  classical
  let Ψ₁₂ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T :=
    Algebra.TensorProduct.lift ψ₁ ψ₂ h₁₂
  have hΨ : ∀ (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (y : Uq k q (RootDatum.rootLattice C)), Commute (Ψ₁₂ x) (ψ₃ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Commute.zero_left _
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      exact (h₁₃ a y).mul_left (h₂₃ b y)
    | add x x' hx hx' =>
      rw [map_add]
      exact hx.add_left hx'
  let Ψ : (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) ⊗[k]
      Uq k q (RootDatum.rootLattice C) →ₐ[k] T := Algebra.TensorProduct.lift Ψ₁₂ ψ₃ hΨ
  have hqc : ∀ i j : I,
      (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) =
      ((q ^ C.pairing j i : kˣ) : k) •
        (((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) *
          (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
            K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))) := by
    intro i j
    have hp : (RootDatum.rootLattice C).pairing j ((RootDatum.rootLattice C).root i) =
        C.pairing j i := by
      rw [(RootDatum.rootLattice C).pairing_root, Words.pairing_comm C j i]
      rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E, hp,
      mul_one, one_mul, TensorProduct.tmul_smul]
  have hr : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    rw [Words.evalRev_one_tmul, evalRev_E_eq_zero_of_mem_radical hC hq hy,
      TensorProduct.tmul_zero]
  have hr' : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
        K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) y = 0 := by
    intro y hy
    have h := Words.evalRev_mul_eq_zero_of_mem_radical (q := q) (C := C)
      (g := fun μ : I →₀ ℤ =>
        (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] K k q (RootDatum.rootLattice C) μ)
      (a := fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (by rw [K_zero, Algebra.TensorProduct.one_def])
      (fun μ ν => by rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, mul_one])
      (fun μ j => Words.commute_one_tmul_tmul_one _ _)
      (RootDatum.rootLattice C).root
      (fun y hy => by
        rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy,
          TensorProduct.zero_tmul]) hy
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  have hrs : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i +
        E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) y = 0 := by
    intro y hy
    have h := Words.map_evalRev (comul k q (RootDatum.rootLattice C))
      (E k q (RootDatum.rootLattice C)) y
    rw [evalRev_E_eq_zero_of_mem_radical hC hq hy, map_zero] at h
    rw [h]
    congr 2
    funext i
    rw [comul_E, add_comm]
  have key := Words.quasiLevel_add_eq_quasiConv
    (isPreRep_generators (q := q) (R := RootDatum.rootLattice C)) hqc hr hr' hrs
    (fun x hx => evalRev_F_eq_zero_of_mem_radical hC hq hx) (fun i => Words.cst_ne_zero hq i)
    (fun n hn u hu h => eq_zero_of_mem_wordSpan_F hC hq hn hu h) m
  have key' := congrArg Ψ key
  unfold Words.quasiConv at key'
  rw [Words.map_quasiLevel, map_sum] at key'
  simp only [map_mul, Words.map_quasiLevel] at key'
  simpa [Ψ, Ψ₁₂] using key'

/-- The coproduct formula for the quasi-R-matrix in the second leg, for the root lattice datum
and the coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`: for three algebra maps with commuting images,
`Θ(ψ₁(E), ψ₂(F) + ψ₂(K⁻¹) ψ₃(F))⁽ᵐ⁾ =
  ∑_{p + r = m} Θ(ψ₁(E), ψ₂(F))⁽ᵖ⁾ Θ(ψ₁(E), ψ₂(K⁻¹) ψ₃(F))⁽ʳ⁾`. -/
theorem quasiLevel_comul_snd_rootLattice (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C (fun i => ψ₁ (E k q _ i))
        (fun i => ψ₂ (F k q _ i) +
          ψ₂ (K k q _ (-(RootDatum.rootLattice C).root i)) * ψ₃ (F k q _ i)) m =
      ∑ p ∈ Finset.antidiagonal m,
        Words.quasiLevel q C (fun i => ψ₁ (E k q _ i)) (fun i => ψ₂ (F k q _ i)) p.1 *
          Words.quasiLevel q C (fun i => ψ₁ (E k q _ i))
            (fun i => ψ₂ (K k q _ (-(RootDatum.rootLattice C).root i)) * ψ₃ (F k q _ i))
            p.2 := by
  classical
  let Ψ₂₃ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T :=
    Algebra.TensorProduct.lift ψ₂ ψ₃ h₂₃
  have hΨ : ∀ (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (y : Uq k q (RootDatum.rootLattice C)), Commute (Ψ₂₃ x) (ψ₁ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Commute.zero_left _
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      exact (h₁₂ y a).symm.mul_left (h₁₃ y b).symm
    | add x x' hx hx' =>
      rw [map_add]
      exact hx.add_left hx'
  let Ψ : (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) ⊗[k]
      Uq k q (RootDatum.rootLattice C) →ₐ[k] T := Algebra.TensorProduct.lift Ψ₂₃ ψ₁ hΨ
  have hqc : ∀ i j : I,
      (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) i) *
        (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) =
      ((q ^ C.pairing j i : kˣ) : k) •
        ((F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) *
          (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) i)) := by
    intro i j
    have hp : -(RootDatum.rootLattice C).pairing j (-(RootDatum.rootLattice C).root i) =
        C.pairing j i := by
      rw [map_neg, neg_neg, (RootDatum.rootLattice C).pairing_root, Words.pairing_comm C j i]
      rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F, hp,
      mul_one, one_mul, TensorProduct.smul_tmul']
  have hr : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) y = 0 := by
    intro y hy
    rw [Words.evalRev_tmul_one, evalRev_F_eq_zero_of_mem_radical hC hq hy,
      TensorProduct.zero_tmul]
  have hr' : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) ⊗ₜ[k]
        F k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    have h := Words.evalRev_mul_eq_zero_of_mem_radical (q := q) (C := C)
      (g := fun μ : I →₀ ℤ =>
        K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (a := fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i)
      (by rw [K_zero, Algebra.TensorProduct.one_def])
      (fun μ ν => by rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, mul_one])
      (fun μ j => (Words.commute_one_tmul_tmul_one _ _).symm)
      (fun i => -(RootDatum.rootLattice C).root i)
      (fun y hy => by
        rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy,
          TensorProduct.tmul_zero]) hy
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  have hrs : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)) +
        K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    have h := Words.map_evalRev (comul k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C)) y
    rw [evalRev_F_eq_zero_of_mem_radical hC hq hy, map_zero] at h
    rw [h]
    congr 2
    funext i
    rw [comul_F]
  have key := Words.quasiLevel_add_right
    (isPreRep_generators (q := q) (R := RootDatum.rootLattice C)).swap hqc hr hr' hrs
    (fun x hx => evalRev_E_eq_zero_of_mem_radical hC hq hx) (fun i => Words.cst_ne_zero hq i)
    (fun n hn u hu h => eq_zero_of_mem_wordSpan_E hC hq hn hu h) m
  have key' := congrArg Ψ key
  rw [Words.map_quasiLevel, map_sum] at key'
  simp only [map_mul, Words.map_quasiLevel] at key'
  simpa [Ψ, Ψ₂₃] using key'

end threeLegs

end Uq

namespace Words

section intertwine

variable {I : Type*} {k : Type*} [Field k] {M M' : Type*} [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M']

/-- A linear map that intertwines two families of operators intertwines their reverse
evaluations. -/
theorem evalRev_comp_of_intertwine {a : I → Module.End k M} {b : I → Module.End k M'}
    (P : M →ₗ[k] M') (h : ∀ i, P ∘ₗ a i = b i ∘ₗ P) (x : List I →₀ k) :
    P ∘ₗ evalRev a x = evalRev b x ∘ₗ P := by
  have hw : ∀ w : List I, P ∘ₗ (w.map a).prod = (w.map b).prod ∘ₗ P := by
    intro w
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ih,
        LinearMap.comp_assoc]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | single w c =>
    rw [evalRev_single, evalRev_single, LinearMap.comp_smul, LinearMap.smul_comp, hw]

variable [DecidableEq I] [Finite I] {q : kˣ} {C : CartanDatum I}

/-- A linear map that intertwines two pairs of families of operators intertwines the parts of
their quasi-R-matrices. -/
theorem quasiLevel_comp_of_intertwine {a a' : I → Module.End k M} {b b' : I → Module.End k M'}
    (P : M →ₗ[k] M') (h : ∀ i, P ∘ₗ a i = b i ∘ₗ P) (h' : ∀ i, P ∘ₗ a' i = b' i ∘ₗ P)
    (m : ℕ) : P ∘ₗ quasiLevel q C a a' m = quasiLevel q C b b' m ∘ₗ P := by
  have e : ∀ (x : List I →₀ k) (v : M), P (evalRev a x v) = evalRev b x (P v) := fun x v =>
    LinearMap.congr_fun (evalRev_comp_of_intertwine P h x) v
  have e' : ∀ (x : List I →₀ k) (v : M), P (evalRev a' x v) = evalRev b' x (P v) := fun x v =>
    LinearMap.congr_fun (evalRev_comp_of_intertwine P h' x) v
  refine LinearMap.ext fun v => ?_
  unfold quasiLevel quasiR canonSum
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Module.End.mul_apply, e, e']

end intertwine

section filtration

variable {I : Type*} {k : Type*} [Field k] {T : Type*} [Ring T] [Algebra k T]

/-- The span of the products `(a i₁ ⋯ a iₙ) * y` of a word of length `n ≥ j` in the family `a`
with an element `y` that commutes with the family. -/
def wordFiltration (a : I → T) (j : ℕ) : Submodule k T :=
  Submodule.span k {t | ∃ w : List I, j ≤ w.length ∧ ∃ y : T, (∀ i, Commute (a i) y) ∧
    t = (w.map a).prod * y}

/-- The spans `wordFiltration a j` decrease with `j`. -/
theorem wordFiltration_antitone (a : I → T) : Antitone (wordFiltration (k := k) a) :=
  fun _ _ hij => Submodule.span_mono fun _ ⟨w, hw, y, hy, ht⟩ => ⟨w, hij.trans hw, y, hy, ht⟩

/-- The product of `wordFiltration a i` and `wordFiltration a j` lies in
`wordFiltration a (i + j)`. -/
theorem mul_mem_wordFiltration {a : I → T} {i j : ℕ} {x y : T}
    (hx : x ∈ wordFiltration (k := k) a i) (hy : y ∈ wordFiltration (k := k) a j) :
    x * y ∈ wordFiltration (k := k) a (i + j) := by
  unfold wordFiltration at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', hw', z', hz', rfl⟩ := hy
      refine Submodule.subset_span ⟨w ++ w', ?_, z * z', fun l => (hz l).mul_right (hz' l), ?_⟩
      · rw [List.length_append]
        exact add_le_add hw hw'
      · have hc : Commute z (w'.map a).prod :=
          Commute.list_prod_right _ _ fun x hx => by
            obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
            exact (hz l).symm
        rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc z, hc.eq, mul_assoc,
          mul_assoc]
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- If the words of length at least `N` in the family `a` vanish, then `wordFiltration a N` is
zero. -/
theorem wordFiltration_eq_bot {a : I → T} {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map a).prod = 0) :
    wordFiltration (k := k) a N = ⊥ := by
  refine (Submodule.span_eq_bot).mpr ?_
  rintro _ ⟨w, hw, y, -, rfl⟩
  rw [hN w hw, zero_mul]

/-- The reverse evaluation of an element of weight `ν`, times an element commuting with the
family, lies in the term `|ν|` of the filtration. -/
theorem evalRev_mul_mem_wordFiltration {a : I → T} {ν : Multiset I} {x : List I →₀ k}
    (hx : x ∈ wt k ν) {y : T} (hy : ∀ i, Commute (a i) y) :
    evalRev a x * y ∈ wordFiltration (k := k) a ν.card := by
  refine (wt_le_comap ((LinearMap.mulRight k y).comp (evalRev a))
    (wordFiltration a ν.card) ν fun w hw => ?_) hx
  rw [LinearMap.comp_apply, evalRev_single, one_smul, LinearMap.mulRight_apply]
  refine Submodule.subset_span ⟨w.reverse, ?_, y, hy, rfl⟩
  rw [List.length_reverse, ← hw]
  rfl

variable [DecidableEq I] [Finite I] {q : kˣ} {C : CartanDatum I}

/-- The part of degree `m` of the quasi-R-matrix of two families that commute with each other
lies in the term `m` of the filtration of the first family. -/
theorem quasiLevel_mem_wordFiltration {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    (m : ℕ) : quasiLevel q C a a' m ∈ wordFiltration (k := k) a m := by
  unfold quasiLevel
  refine Submodule.sum_mem _ fun ν hν => ?_
  unfold quasiR canonSum
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
  have h := evalRev_mul_mem_wordFiltration (a := a) (hb.mem s)
    (y := evalRev a' ((exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose s))
    fun i => commute_evalRev (fun j => hcomm i j) _
  rwa [mem_level.mp hν] at h

/-- If the words of length at least `N` in the first family vanish, then so do the parts of
degree at least `N` of the quasi-R-matrix of two families that commute with each other. -/
theorem quasiLevel_eq_zero_of_prod_eq_zero {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    {N : ℕ} (hN : ∀ w : List I, N ≤ w.length → (w.map a).prod = 0) {m : ℕ} (hm : N ≤ m) :
    quasiLevel q C a a' m = 0 := by
  have h := wordFiltration_antitone (k := k) a hm
    (quasiLevel_mem_wordFiltration (q := q) (C := C) hcomm m)
  rwa [wordFiltration_eq_bot hN, Submodule.mem_bot] at h

/-- If the long words in the first family vanish, the sum of the parts of the quasi-R-matrix of
two families that commute with each other is invertible. -/
theorem isUnit_finsum_quasiLevel {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    {N : ℕ} (hN : ∀ w : List I, N ≤ w.length → (w.map a).prod = 0) :
    IsUnit (∑ᶠ m, quasiLevel q C a a' m) := by
  refine isUnit_finsum_of_mem_filtration
    (J := fun j => (wordFiltration (k := k) a j).toAddSubgroup) (N := N)
    (fun i j hij => Submodule.toAddSubgroup_mono (wordFiltration_antitone a hij))
    (fun i j x hx y hy => mul_mem_wordFiltration hx hy) ?_ (quasiLevel_zero a a')
    (fun m => quasiLevel_mem_wordFiltration hcomm m)
  rw [wordFiltration_eq_bot hN]
  rfl

end filtration

end Words

namespace Uq

section legSum

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]

/-- The quasi-R-matrix `Θ = ∑ₘ Θ⁽ᵐ⁾` of two algebra maps out of a quantum group; the sum is
finite when the long words in the `ψ₁ (E_i)` vanish, and `0` if infinitely many parts are not
zero. -/
noncomputable def legQuasiSum (ψ₁ ψ₂ : Uq k q R →ₐ[k] T) : T :=
  ∑ᶠ m, legQuasi ψ₁ ψ₂ m

variable {ψ₁ ψ₂ : Uq k q R →ₐ[k] T}

/-- The parts of degree at least `N` of the quasi-R-matrix of two legs vanish, if the words of
length at least `N` in the `ψ₁ (E_i)` do. -/
theorem legQuasi_eq_zero (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) {m : ℕ}
    (hm : N ≤ m) : legQuasi ψ₁ ψ₂ m = 0 :=
  Words.quasiLevel_eq_zero_of_prod_eq_zero (fun _ _ => hcomm _ _) hN hm

/-- The quasi-R-matrix of two legs is invertible, if the long words in the `ψ₁ (E_i)` vanish. -/
theorem isUnit_legQuasiSum (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) :
    IsUnit (legQuasiSum ψ₁ ψ₂) :=
  Words.isUnit_finsum_quasiLevel (fun _ _ => hcomm _ _) hN

/-- **`Δ(E_i) Θ = Θ Δ̄(E_i)`** for the quasi-R-matrix of two legs:
`(ψ₂(E_i) + ψ₁(E_i) ψ₂(K_i)) Θ = Θ (ψ₂(E_i) + ψ₁(E_i) ψ₂(K_i⁻¹))`. -/
theorem map_E_add_mul_legQuasiSum (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) (i : I) :
    (ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) * legQuasiSum ψ₁ ψ₂ =
      legQuasiSum ψ₁ ψ₂ * (ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (-R.root i))) :=
  add_mul_finsum_eq_finsum_mul_add (fun _ hm => legQuasi_eq_zero hcomm hN hm)
    (by rw [legQuasi_zero, mul_one, one_mul]) fun m => map_E_mul_legQuasi_succ hC hq hcomm i m

/-- **`Δ(F_i) Θ = Θ Δ̄(F_i)`** for the quasi-R-matrix of two legs:
`(ψ₁(F_i) + ψ₁(K_i⁻¹) ψ₂(F_i)) Θ = Θ (ψ₁(F_i) + ψ₁(K_i) ψ₂(F_i))`. -/
theorem map_F_add_mul_legQuasiSum (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) (i : I) :
    (ψ₁ (F k q R i) + ψ₁ (K k q R (-R.root i)) * ψ₂ (F k q R i)) * legQuasiSum ψ₁ ψ₂ =
      legQuasiSum ψ₁ ψ₂ * (ψ₁ (F k q R i) + ψ₁ (K k q R (R.root i)) * ψ₂ (F k q R i)) :=
  add_mul_finsum_eq_finsum_mul_add (fun _ hm => legQuasi_eq_zero hcomm hN hm)
    (by rw [legQuasi_zero, mul_one, one_mul]) fun m => by
      rw [← neg_sub, legQuasi_succ_mul_map_F hC hq hcomm i m, neg_sub]

/-- **`Δ(K_μ) Θ = Θ Δ(K_μ)`** for the quasi-R-matrix of two legs. -/
theorem map_K_mul_map_K_mul_legQuasiSum (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) (μ : Λ) :
    ψ₁ (K k q R μ) * ψ₂ (K k q R μ) * legQuasiSum ψ₁ ψ₂ =
      legQuasiSum ψ₁ ψ₂ * (ψ₁ (K k q R μ) * ψ₂ (K k q R μ)) := by
  unfold legQuasiSum
  rw [finsum_eq_sum_range fun _ hm => legQuasi_eq_zero hcomm hN hm, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => map_K_mul_map_K_mul_legQuasi hcomm μ m

end legSum

section threeLegSums

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]

omit [Fintype I] [DecidableEq I] in
/-- A word in the products `ψ₁(x_i) ψ₂(y_i)` of the values of two algebra maps with commuting
images is the product of the word in the `ψ₁(x_i)` and the word in the `ψ₂(y_i)`. -/
theorem prod_map_mul_of_commute {U : Type*} [Ring U] [Algebra k U] {ψ₁ ψ₂ : U →ₐ[k] T}
    (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (x y : I → U) (w : List I) :
    (w.map fun i => ψ₁ (x i) * ψ₂ (y i)).prod =
      (w.map fun i => ψ₁ (x i)).prod * ψ₂ (w.map y).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hc : Commute (ψ₂ (y i)) (w.map fun i => ψ₁ (x i)).prod :=
      Commute.list_prod_right _ _ fun z hz => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hz
        exact (hcomm _ _).symm
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ψ₂ (y i)), hc.eq, mul_assoc]

/-- The coproduct formula for the parts of the quasi-R-matrix in the first leg, for three
algebra maps with commuting images out of the quantum group of any root datum. -/
theorem quasiLevel_legs_fst (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q R →ₐ[k] T) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C
        (fun i => ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)))
        (fun i => ψ₃ (F k q R i)) m =
      ∑ p ∈ Finset.antidiagonal m, legQuasi ψ₂ ψ₃ p.1 *
        Words.quasiLevel q C (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)))
          (fun i => ψ₃ (F k q R i)) p.2 := by
  have h := quasiLevel_comul_fst_rootLattice hC hq (ψ₁.comp (ofRootLattice q R))
    (ψ₂.comp (ofRootLattice q R)) (ψ₃.comp (ofRootLattice q R)) (fun _ _ => h₁₂ _ _)
    (fun _ _ => h₁₃ _ _) (fun _ _ => h₂₃ _ _) m
  simpa only [legQuasi, AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F, ofRootLattice_K,
    rootSum_root] using h

/-- The coproduct formula for the parts of the quasi-R-matrix in the second leg, for three
algebra maps with commuting images out of the quantum group of any root datum. -/
theorem quasiLevel_legs_snd (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q R →ₐ[k] T) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
        (fun i => ψ₂ (F k q R i) + ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m =
      ∑ p ∈ Finset.antidiagonal m, legQuasi ψ₁ ψ₂ p.1 *
        Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
          (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) p.2 := by
  have h := quasiLevel_comul_snd_rootLattice hC hq (ψ₁.comp (ofRootLattice q R))
    (ψ₂.comp (ofRootLattice q R)) (ψ₃.comp (ofRootLattice q R)) (fun _ _ => h₁₂ _ _)
    (fun _ _ => h₁₃ _ _) (fun _ _ => h₂₃ _ _) m
  simpa only [legQuasi, AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F, ofRootLattice_K,
    rootSum_root, map_neg] using h

/-- **The coproduct formula in the first leg**, summed: for three legs,
`Θ(ψ₂(E) + ψ₁(E) ψ₂(K), ψ₃(F)) = Θ(ψ₂(E), ψ₃(F)) Θ(ψ₁(E) ψ₂(K), ψ₃(F))`, if the long words in
the `ψ₁ (E_i)` and in the `ψ₂ (E_i)` vanish. -/
theorem finsum_quasiLevel_comul_fst (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q R →ₐ[k] T) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) {N : ℕ}
    (hN₁ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0)
    (hN₂ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₂ (E k q R i)).prod = 0) :
    ∑ᶠ m, Words.quasiLevel q C
        (fun i => ψ₂ (E k q R i) + ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i)))
        (fun i => ψ₃ (F k q R i)) m =
      legQuasiSum ψ₂ ψ₃ * ∑ᶠ m, Words.quasiLevel q C
        (fun i => ψ₁ (E k q R i) * ψ₂ (K k q R (R.root i))) (fun i => ψ₃ (F k q R i)) m := by
  refine finsum_eq_finsum_mul_finsum (N := N) (fun m hm => legQuasi_eq_zero h₂₃ hN₂ hm)
    (fun m hm => ?_) fun m => quasiLevel_legs_fst hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m
  refine Words.quasiLevel_eq_zero_of_prod_eq_zero
    (fun i j => (h₁₃ _ _).mul_left (h₂₃ _ _)) (fun w hw => ?_) hm
  rw [prod_map_mul_of_commute h₁₂, hN₁ w hw, zero_mul]

/-- **The coproduct formula in the second leg**, summed: for three legs,
`Θ(ψ₁(E), ψ₂(F) + ψ₂(K⁻¹) ψ₃(F)) = Θ(ψ₁(E), ψ₂(F)) Θ(ψ₁(E), ψ₂(K⁻¹) ψ₃(F))`, if the long words
in the `ψ₁ (E_i)` vanish. -/
theorem finsum_quasiLevel_comul_snd (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q R →ₐ[k] T) (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y))
    (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y)) (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) {N : ℕ}
    (hN₁ : ∀ w : List I, N ≤ w.length → (w.map fun i => ψ₁ (E k q R i)).prod = 0) :
    ∑ᶠ m, Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
        (fun i => ψ₂ (F k q R i) + ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m =
      legQuasiSum ψ₁ ψ₂ * ∑ᶠ m, Words.quasiLevel q C (fun i => ψ₁ (E k q R i))
        (fun i => ψ₂ (K k q R (-R.root i)) * ψ₃ (F k q R i)) m := by
  refine finsum_eq_finsum_mul_finsum (N := N) (fun m hm => legQuasi_eq_zero h₁₂ hN₁ hm)
    (fun m hm => ?_) fun m => quasiLevel_legs_snd hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m
  exact Words.quasiLevel_eq_zero_of_prod_eq_zero
    (fun i j => (h₁₂ _ _).mul_right (h₁₃ _ _)) hN₁ hm

end threeLegSums

end Uq

end QuantumGroup
