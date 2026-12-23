/-
Values of quantum Serre elements of the generators of a symmetric pair coideal subalgebra.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoproductLegs
import Canon.Lemmas.QuantumGroup.SymmetricPair.BraidWord
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealComm
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.SerreTwo

/-!
# Quantum Serre elements of the `B_i`

* `Uq.qSerre_coidealGen_eq_zero_of_mem`: the Serre element of `B_i`, `B_j` vanishes for `i ∈ X`.
* `Uq.coord_qSerre_selfDual_eq_zero`: for `B = F + c E K⁻¹ + s K⁻¹` at two vertices, with the
  exponent `1 - a i j` odd or the second `s` zero, the coordinate at `K_μ` of their Serre element
  vanishes; the odd case uses the anti-automorphism `F ↦ c E K⁻¹`, `E ↦ c⁻¹ K F`, `K ↦ K`.
* `Uq.coord_commutator_swapped_eq_zero`: the same for two orthogonal vertices exchanged by `τ`.
-/

namespace QuantumGroup

open Finsupp

section qSerre

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

theorem qSerre_add_right (v : kˣ) (n : ℕ) (x y z : A) :
    qSerre k v n x (y + z) = qSerre k v n x y + qSerre k v n x z := by
  simp [qSerre, mul_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem qSerre_smul_right (v : kˣ) (n : ℕ) (a : k) (x y : A) :
    qSerre k v n x (a • y) = a • qSerre k v n x y := by
  simpa using qSerre_smul_smul v n 1 a x y

/-- A quantum Serre element with odd exponent vanishes under a functional that is unchanged by
exchanging the powers on the two sides, if `2` is invertible. -/
theorem map_qSerre_eq_zero_of_odd {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    (v : Kˣ) {n : ℕ} (hn : Odd n) (h2 : (2 : K) ≠ 0) (φ : A →ₗ[K] K) (x y : A)
    (hsym : ∀ a b : ℕ, φ (x ^ a * y * x ^ b) = φ (x ^ b * y * x ^ a)) :
    φ (qSerre K v n x y) = 0 := by
  have h : φ (qSerre K v n x y) = -φ (qSerre K v n x y) := by
    rw [qSerre, map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show n + 1 - 1 - l = n - l by omega, map_smul, map_smul, Nat.sub_sub_self hl',
      qBinomial_symm v hl', hsym l (n - l), smul_eq_mul, smul_eq_mul, ← neg_mul, ← neg_mul]
    congr 2
    have hs : (-1 : K) ^ (n - l) * (-1) ^ l = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hl', hn.neg_one_pow]
    rcases Nat.even_or_odd l with he | ho
    · rw [he.neg_one_pow, mul_one] at hs
      rw [he.neg_one_pow, hs]
    · rw [ho.neg_one_pow, mul_neg, mul_one, neg_inj] at hs
      rw [ho.neg_one_pow, hs, neg_neg]
  have : (2 : K) * φ (qSerre K v n x y) = 0 := by rw [two_mul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (mul_eq_zero.mp this).resolve_left h2

end qSerre

namespace Uq

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}


section orthogonal

variable [Fintype I]

/-- `T_w` fixes `E_i` for an `i` orthogonal to the letters of `w`. -/
theorem braidImageE_eq_E_of_orthogonal (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} {i : I}
    (h : ∀ a ∈ w, C.cartan a i = 0) : braidImageE k q C w i = E k q (RootDatum.rootLattice C) i :=
        by
  rw [braidImageE_eq_braidWord hC hq]
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have hne : i ≠ a := fun e => by rw [e, C.cartan_diag] at ha; omega
    rw [braidWord_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), braid_E, braidE,
      if_neg hne, ha]
    simp [stringE]

/-- The quantum Serre element of `B_i` and `B_j` vanishes for `i` in `X`. -/
theorem qSerre_coidealGen_eq_zero_of_mem (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {X : Set I} {τ : Equiv.Perm I} {w : List I}
    {c s : {i // i ∉ X} → k} (hτ : C.IsFormAutomorphism τ)
    (hww : ∀ v, C.wordProd w (C.wordProd w v) = v)
    (hwα : ∀ a ∈ X, C.wordProd w (single a 1) = -single (τ a) 1)
    (hinv : Function.Involutive τ) (hτX : ∀ i, τ i ∈ X ↔ i ∈ X)
    (hTE : ∀ a ∈ X, braidWord k q hC hq w (E k q (RootDatum.rootLattice C) a) =
      -(F k q (RootDatum.rootLattice C) (τ a) * K k q (RootDatum.rootLattice C) (single (τ a) 1)))
    (hs : ∀ j, s j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    {i j : I} (hi : i ∈ X) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (coidealGen k q C X τ w c s i)
      (coidealGen k q C X τ w c s j) = 0 := by
  rw [coidealGen_of_mem hi]
  by_cases hj : j ∈ X
  · rw [coidealGen_of_mem hj, qSerre_F hij]
  rw [coidealGen_of_notMem hj, qSerre_add_right, qSerre_add_right, qSerre_smul_right,
    qSerre_smul_right, qSerre_F hij, zero_add]
  have hKK : K k q (RootDatum.rootLattice C) (single i 1) * (K k q (RootDatum.rootLattice C)
      (single i (-1))) = 1 := by
    rw [K_mul_K, ← single_add, add_neg_cancel, single_zero, K_zero]
  have hne : τ i ≠ τ j := fun e => hij (τ.injective e)
  have hX : qSerre k (q ^ C.d i) (C.serreExp i j) (F k q (RootDatum.rootLattice C) i)
      (braidImageE k q C w (τ j) * (K k q (RootDatum.rootLattice C) (single j (-1)))) = 0 := by
    have hn : C.serreExp (τ i) (τ j) = C.serreExp i j := by
      rw [CartanDatum.serreExp, CartanDatum.serreExp, hτ.cartan_apply]
    have h0 := congrArg (braidWord k q hC hq w).toAlgHom (qSerre_E (k := k) (q := q) (R :=
        (RootDatum.rootLattice C)) hne)
    rw [map_qSerre, map_zero, hn, hτ.d_apply, AlgEquiv.coe_toAlgHom,
      hTE _ ((hτX i).mpr hi), hinv i, ← braidImageE_eq_braidWord hC hq] at h0
    have h1 : qSerre k (q ^ C.d i) (C.serreExp i j)
        (F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1))
            (braidImageE k q C w (τ j)) = 0 := by
      have h := qSerre_smul_smul (q ^ C.d i) (C.serreExp i j) (-1 : k) 1
        (-(F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1)))
            (braidImageE k q C w (τ j))
      rwa [h0, smul_zero, neg_smul, one_smul, neg_neg, one_smul] at h
    have hgz : (K k q (RootDatum.rootLattice C) (single i (-1))) * braidImageE k q C w (τ j) =
        ((q ^ ((C.d i : ℤ) * C.cartan i j) : kˣ) : k) •
          (braidImageE k q C w (τ j) * (K k q (RootDatum.rootLattice C) (single i (-1)))) := by
      have h2 : C.wordProd w (single i (-1)) = single (τ i) 1 := by
        rw [single_neg, map_neg, hwα i hi, neg_neg]
      have h3 : (K k q (RootDatum.rootLattice C) (single i (-1))) = braidWord k q hC hq w (K k q
          (RootDatum.rootLattice C) (single (τ i) 1)) := by
        rw [braidWord_K, ← h2, hww]
      rw [h3, braidImageE_eq_braidWord hC hq, ← map_mul, ← map_mul, K_mul_E,
        rootLattice_pairing_single, hτ.cartan_apply, hτ.d_apply, one_mul, map_smul]
    have hgx : (K k q (RootDatum.rootLattice C) (single i (-1))) * (F k q (RootDatum.rootLattice C)
        i * K k q (RootDatum.rootLattice C) (single i 1)) =
        ((q ^ (-(RootDatum.rootLattice C).pairing i (single i (-1))) : kˣ) : k) •
          (F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1) * (K k
              q (RootDatum.rootLattice C) (single i (-1)))) := by
      rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_K, K_mul_K,
        add_comm (single i (-1))]
    have hhx : (K k q (RootDatum.rootLattice C) (single j (-1))) * (F k q (RootDatum.rootLattice C)
        i * K k q (RootDatum.rootLattice C) (single i 1)) =
        ((q ^ ((C.d i : ℤ) * C.cartan i j) : kˣ) : k) •
          (F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1) * (K k
              q (RootDatum.rootLattice C) (single j (-1)))) := by
      rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_K, K_mul_K,
        add_comm (single j (-1)), rootLattice_pairing_single, neg_mul, one_mul, neg_neg, C.symm j i]
    have h := qSerre_mul_right_eq_zero (q ^ C.d i) (C.serreExp i j) hgx hgz hhx
      (by rw [K_mul_K, K_mul_K, add_comm]) h1
    rwa [mul_assoc, hKK, mul_one] at h
  rw [hX, smul_zero, zero_add]
  by_cases hsj : s ⟨j, hj⟩ = 0
  · rw [hsj, zero_smul]
  have hji : C.cartan j i = 0 := (hs ⟨j, hj⟩ hsj).2 i hi
  have hij0 : C.cartan i j = 0 := C.cartan_eq_zero_symm hji
  rw [CartanDatum.serreExp, hij0, sub_zero, Int.toNat_one, qSerre_exp_one, K_mul_F,
    rootLattice_pairing_single, hji, mul_zero, mul_zero, neg_zero, zpow_zero, Units.val_one,
    one_smul, sub_self, smul_zero]

end orthogonal

section coord

variable {T : Set (List I)}
  {b : Module.Basis (T × (I →₀ ℤ) × T) k (Uq k q (RootDatum.rootLattice C))}
  (hb : ∀ p, b p = ((p.1 : List I).map (E k q (RootDatum.rootLattice C))).prod *
    K k q (RootDatum.rootLattice C) p.2.1 * negWord k q C (p.2.2 : List I))
  (hw : ∀ J, negWord k q C J ∈ Submodule.span k
    (negWord k q C '' {J' | J' ∈ T ∧ wordRootSum J' = wordRootSum J}))
  (hnil : [] ∈ T) (μ : I →₀ ℤ)


omit [DecidableEq I] in
include hb hw in
/-- The coordinate at `K_μ` vanishes on `E_l U`. -/
theorem coord_E_mul (l : I) (x : (Uq k q (RootDatum.rootLattice C))) : (b.coord (⟨[], hnil⟩, μ,
    ⟨[], hnil⟩)) (E k q (RootDatum.rootLattice C) l * x) = 0 := by
  suffices h : (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) ∘ₗ LinearMap.mulLeft k (E k q
      (RootDatum.rootLattice C) l) = 0 from LinearMap.congr_fun h x
  refine b.ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, hb, ← mul_assoc,
    ← mul_assoc, show E k q (RootDatum.rootLattice C) l * (List.map (E k q (RootDatum.rootLattice
        C)) (p.1 : List I)).prod = (List.map (E k q (RootDatum.rootLattice C)) (l :: (p.1 : List
        I))).prod by simp]
  exact coord_posWord_mul_K_mul_negWord_eq_zero hb hw _ _ _ _
    (Or.inr (Or.inl fun h => List.cons_ne_nil _ _ (eq_nil_of_wordRootSum_eq_zero h)))

omit [DecidableEq I] in
include hb hw in
/-- The coordinate at `K_μ` vanishes on `U F_l`. -/
theorem coord_mul_F (l : I) (x : (Uq k q (RootDatum.rootLattice C))) : (b.coord (⟨[], hnil⟩, μ,
    ⟨[], hnil⟩)) (x * F k q (RootDatum.rootLattice C) l) = 0 := by
  suffices h : (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) ∘ₗ LinearMap.mulRight k (F k q
      (RootDatum.rootLattice C) l) = 0 from LinearMap.congr_fun h x
  refine b.ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply, hb, mul_assoc _ _
    (F k q (RootDatum.rootLattice C) l), show (negWord k q C (p.2.2 : List I)) * F k q
        (RootDatum.rootLattice C) l = (negWord k q C ((p.2.2 : List I) ++ [l])) by
    simp [negWord]]
  exact coord_posWord_mul_K_mul_negWord_eq_zero hb hw _ _ _ _
    (Or.inr (Or.inr fun h => by simpa using eq_nil_of_wordRootSum_eq_zero h))

include hb in
theorem coord_K (ν : I →₀ ℤ) :
    (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (K k q (RootDatum.rootLattice C) ν) = if ν = μ then 1
        else 0 := by
  classical
  have h : K k q (RootDatum.rootLattice C) ν = b (⟨[], hnil⟩, ν, ⟨[], hnil⟩) := by simp [hb]
  rw [h, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases he : ν = μ
  · subst he; simp
  · rw [if_neg he, single_eq_of_ne]; simpa using Ne.symm he

include hb in
/-- The coordinate at `K_μ` vanishes in nonzero degree. -/
theorem coord_eq_zero_of_mem_gradedPart {x : (Uq k q (RootDatum.rootLattice C))} {ν : I →₀ ℤ}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) ν) (hν : ν ≠ 0) : (b.coord (⟨[], hnil⟩, μ,
        ⟨[], hnil⟩)) x = 0 := by
  by_contra hne
  exact hν ((repr_ne_zero_of_mem_gradedPart hb hx hne).symm.trans (by simp))

omit [DecidableEq I] in
include hb hw in
/-- The coordinate at `K_μ` is invariant under an anti-endomorphism fixing the torus that sends
`F_l` into `E_l U` and `E_l` into `U F_l`. -/
theorem coord_unop_eq
    (ι : (Uq k q (RootDatum.rootLattice C)) →ₐ[k] (Uq k q (RootDatum.rootLattice C))ᵐᵒᵖ)
    (hK : ∀ ν, ι (K k q (RootDatum.rootLattice C) ν) = .op (K k q (RootDatum.rootLattice C) ν))
    (hF : ∀ l, ∃ y, ι (F k q (RootDatum.rootLattice C) l) = .op (E k q (RootDatum.rootLattice C) l
        * y))
    (hE : ∀ l, ∃ y, ι (E k q (RootDatum.rootLattice C) l) = .op (y * F k q (RootDatum.rootLattice
        C) l)) (x : (Uq k q (RootDatum.rootLattice C))) :
    (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (ι x).unop = (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) x := by
  suffices h : (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) ∘ₗ ((MulOpposite.opLinearEquiv
      k).symm.toLinearMap ∘ₗ ι.toLinearMap) = (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) from
    LinearMap.congr_fun h x
  refine b.ext fun ⟨⟨L, hL⟩, ν, ⟨J, hJ⟩⟩ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
    MulOpposite.coe_opLinearEquiv_symm]
  rw [hb]
  rcases List.eq_nil_or_concat J with rfl | ⟨J', l, rfl⟩
  · cases L with
    | nil => simp [hK]
    | cons l L =>
      obtain ⟨y, hy⟩ := hE l
      have h1 : (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (ι ((List.map (E k q (RootDatum.rootLattice
          C)) (l :: L)).prod * K k q (RootDatum.rootLattice C) ν * (negWord k q C ([] : List
          I)))).unop = 0 := by
        simp only [List.map_cons, List.prod_cons, negWord_nil, mul_one, map_mul, hy,
          MulOpposite.unop_mul, MulOpposite.unop_op, hK, ← mul_assoc]
        exact coord_mul_F hb hw hnil μ l _
      rw [h1, List.map_cons, List.prod_cons, mul_assoc, mul_assoc]
      exact (coord_E_mul hb hw hnil μ l _).symm
  · obtain ⟨y, hy⟩ := hF l
    have h0 : (negWord k q C (J'.concat l)) = (negWord k q C J') * F k q (RootDatum.rootLattice C)
        l := by simp [negWord]
    rw [show ((⟨J'.concat l, hJ⟩ : T) : List I) = J'.concat l from rfl, h0, ← mul_assoc]
    rw [coord_mul_F hb hw hnil μ l, map_mul, MulOpposite.unop_mul, hy, MulOpposite.unop_op,
      mul_assoc]
    exact coord_E_mul hb hw hnil μ l _

variable (i j : I) (cᵢ cⱼ sᵢ sⱼ : k)

omit [DecidableEq I] in
/-- The elements of degree a multiple of `α_i`. -/
theorem pow_mem_span_multiples {x : (Uq k q (RootDatum.rootLattice C))}
    (hx : x ∈ Submodule.span k {y | ∃ m : ℤ, y ∈ gradedPart k q (RootDatum.rootLattice C) (single i
        m)}) (p : ℕ) :
    x ^ p ∈ Submodule.span k {y | ∃ m : ℤ, y ∈ gradedPart k q (RootDatum.rootLattice C) (single i
        m)} := by
  induction p with
  | zero =>
    exact Submodule.subset_span ⟨0, by
      rw [pow_zero, single_zero]; exact SetLike.one_mem_graded (gradedPart k q
          (RootDatum.rootLattice C))⟩
  | succ p ih =>
    rw [pow_succ]
    have h := Submodule.mul_mem_mul ih hx
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, ⟨m, hy⟩, z, ⟨m', hz⟩, rfl⟩
    exact ⟨m + m', by rw [single_add]; exact SetLike.mul_mem_graded hy hz⟩

include hb hw in
/-- For two vertices that `Θ` negates, the coordinate at `K_μ` of the Serre element vanishes. -/
theorem coord_qSerre_selfDual_eq_zero (hij : i ≠ j) (h2 : (2 : k) ≠ 0) (hci : cᵢ ≠ 0)
    (hsj : sⱼ ≠ 0 → Even (C.cartan i j)) :
    (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (qSerre k (q ^ C.d i) (C.serreExp i j)
      (F k q (RootDatum.rootLattice C) i + cᵢ • (E k q (RootDatum.rootLattice C) i * (K k q
          (RootDatum.rootLattice C) (single i (-1)))) + sᵢ • (K k q (RootDatum.rootLattice C)
          (single i (-1))))
      (F k q (RootDatum.rootLattice C) j + cⱼ • (E k q (RootDatum.rootLattice C) j * (K k q
          (RootDatum.rootLattice C) (single j (-1)))) + sⱼ • (K k q (RootDatum.rootLattice C)
          (single j (-1))))) = 0 := by
  set B := F k q (RootDatum.rootLattice C) i + cᵢ • (E k q (RootDatum.rootLattice C) i * (K k q
      (RootDatum.rootLattice C) (single i (-1)))) + sᵢ • (K k q (RootDatum.rootLattice C) (single i
      (-1))) with hB
  -- terms of nonzero degree at `j` do not contribute
  have hBmem : B ∈ Submodule.span k {y | ∃ m : ℤ, y ∈ gradedPart k q (RootDatum.rootLattice C)
      (single i m)} := by
    refine add_mem (add_mem ?_ (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
    · refine Submodule.subset_span ⟨-1, ?_⟩
      simpa [LatticeDatum.rootLattice_root, single_neg] using F_mem_gradedPart k q
          (RootDatum.rootLattice C) i
    · refine Submodule.subset_span ⟨1, ?_⟩
      simpa [LatticeDatum.rootLattice_root] using
        SetLike.mul_mem_graded (E_mem_gradedPart k q (RootDatum.rootLattice C) i)
          (K_mem_gradedPart k q (RootDatum.rootLattice C) (single i (-1)))
    · refine Submodule.subset_span ⟨0, ?_⟩
      rw [single_zero]
      exact K_mem_gradedPart k q (RootDatum.rootLattice C) _
  have hoff : ∀ (y : (Uq k q (RootDatum.rootLattice C))) (e : ℤ), e ≠ 0 → y ∈ gradedPart k q
      (RootDatum.rootLattice C) (single j e) → ∀ a a' : ℕ,
      (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (B ^ a * y * B ^ a') = 0 := by
    intro y e he hy a a'
    have ha := pow_mem_span_multiples i hBmem a
    have ha' := pow_mem_span_multiples i hBmem a'
    generalize B ^ a = u at ha ⊢
    generalize B ^ a' = v at ha' ⊢
    induction ha using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨m, hm⟩ := hu
      induction ha' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨m', hm'⟩ := hv
        refine coord_eq_zero_of_mem_gradedPart hb hnil μ
          (SetLike.mul_mem_graded (SetLike.mul_mem_graded hm hy) hm') fun h => he ?_
        simpa [hij] using DFunLike.congr_fun h j
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
      | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, smul_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul, add_mul, map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [smul_mul_assoc, smul_mul_assoc, map_smul, hu, smul_zero]
  have hq0 : ∀ y e, e ≠ (0 : ℤ) → y ∈ gradedPart k q (RootDatum.rootLattice C) (single j e) →
      (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (qSerre k (q ^ C.d i) (C.serreExp i j) B y) = 0 := by
    intro y e he hy
    rw [qSerre, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, hoff y e he hy, smul_zero]
  have hKj : sⱼ ≠ 0 → (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) (qSerre k (q ^ C.d i) (C.serreExp i j)
      B (K k q (RootDatum.rootLattice C) (single j (-1)))) = 0 := by
    intro hs
    have hodd : Odd (C.serreExp i j) := by
      obtain ⟨e, he⟩ := hsj hs
      have := C.cartan_nonpos i j hij
      exact ⟨(-e).toNat, by unfold CartanDatum.serreExp; omega⟩
    obtain ⟨Ψ, hΨE, hΨF, hΨK⟩ := exists_algHom_smul (q := q) (R := (RootDatum.rootLattice C)) (fun
        _ : I => -cᵢ⁻¹)
      (fun _ => -cᵢ) (fun _ => by rw [neg_mul_neg, inv_mul_cancel₀ hci])
    set ι : (Uq k q (RootDatum.rootLattice C)) →ₐ[k] (Uq k q (RootDatum.rootLattice C))ᵐᵒᵖ :=
      ((antipode k q (RootDatum.rootLattice C)).comp
        (chevalleyHom k q (RootDatum.rootLattice C))).comp Ψ
    have hιK : ∀ ν, ι (K k q (RootDatum.rootLattice C) ν) = .op (K k q (RootDatum.rootLattice C) ν)
        := fun ν => by
      simp [ι, hΨK]
    have hιF : ∀ l, ι (F k q (RootDatum.rootLattice C) l) = .op (E k q (RootDatum.rootLattice C) l
        * (cᵢ • (K k q (RootDatum.rootLattice C) (single l (-1))))) := fun l => by
      simp [ι, hΨF, LatticeDatum.rootLattice_root, single_neg]
    have hιE : ∀ l, ι (E k q (RootDatum.rootLattice C) l) =
        .op ((cᵢ⁻¹ • K k q (RootDatum.rootLattice C) (single l 1)) * F k q (RootDatum.rootLattice
            C) l) := fun l => by
      simp [ι, hΨE, LatticeDatum.rootLattice_root]
    have hfix : (ι B).unop = B := by
      have hEK : (ι (E k q (RootDatum.rootLattice C) i * (K k q (RootDatum.rootLattice C) (single i
          (-1))))).unop = cᵢ⁻¹ • F k q (RootDatum.rootLattice C) i := by
        rw [map_mul, hιK, hιE, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
          smul_mul_assoc, mul_smul_comm, ← mul_assoc, K_mul_K, ← single_add, neg_add_cancel,
          single_zero, K_zero, one_mul]
      rw [hB, map_add, map_add, map_smul, map_smul, MulOpposite.unop_add, MulOpposite.unop_add,
        MulOpposite.unop_smul, MulOpposite.unop_smul, hEK, hιF, hιK, MulOpposite.unop_op,
        MulOpposite.unop_op, smul_smul, mul_inv_cancel₀ hci, one_smul, mul_smul_comm,
        add_comm (cᵢ • _)]
    refine map_qSerre_eq_zero_of_odd _ hodd h2 (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) _ _ fun a a'
        => ?_
    rw [← coord_unop_eq hb hw hnil μ ι hιK (fun l => ⟨_, hιF l⟩) (fun l => ⟨_, hιE l⟩)
      (B ^ a * (K k q (RootDatum.rootLattice C) (single j (-1))) * B ^ a'), map_mul, map_mul,
          map_pow, map_pow, MulOpposite.unop_mul,
      MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_pow, hfix, hιK,
      MulOpposite.unop_op, ← mul_assoc]
  have hFj : F k q (RootDatum.rootLattice C) j ∈
      gradedPart k q (RootDatum.rootLattice C) (single j (-1)) := by
    simpa [LatticeDatum.rootLattice_root, single_neg] using
      F_mem_gradedPart k q (RootDatum.rootLattice C) j
  have hEj : E k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single j (-1)) ∈
      gradedPart k q (RootDatum.rootLattice C) (single j 1) := by
    simpa [LatticeDatum.rootLattice_root] using
      SetLike.mul_mem_graded (E_mem_gradedPart k q (RootDatum.rootLattice C) j)
        (K_mem_gradedPart k q (RootDatum.rootLattice C) (single j (-1)))
  rw [qSerre_add_right, qSerre_add_right, qSerre_smul_right, qSerre_smul_right, map_add, map_add,
    map_smul, map_smul, hq0 _ (-1) (by norm_num) hFj, hq0 _ 1 one_ne_zero hEj, smul_zero, zero_add,
    zero_add]
  by_cases hs : sⱼ = 0
  · rw [hs, zero_smul]
  · rw [hKj hs, smul_zero]

include hb hw in
/-- For two orthogonal vertices exchanged by `τ` the coordinate at `K_(-α_i - α_j)` of the
commutator vanishes. -/
theorem coord_commutator_swapped_eq_zero (c : k) (hij : i ≠ j) (hd : C.d i = C.d j)
    (hμ : μ = single i (-1) + single j (-1)) :
    (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) ((F k q (RootDatum.rootLattice C) i + c • (E k q
        (RootDatum.rootLattice C) j * (K k q (RootDatum.rootLattice C) (single i (-1))))) * (F k q
        (RootDatum.rootLattice C) j + c • (E k q (RootDatum.rootLattice C) i * (K k q
        (RootDatum.rootLattice C) (single j (-1))))) -
      (F k q (RootDatum.rootLattice C) j + c • (E k q (RootDatum.rootLattice C) i * (K k q
          (RootDatum.rootLattice C) (single j (-1))))) *
        (F k q (RootDatum.rootLattice C) i + c • (E k q (RootDatum.rootLattice C) j * (K k q
            (RootDatum.rootLattice C) (single i (-1)))))) = 0 := by
  classical
  have key : ∀ a a' : I, a ≠ a' → μ = single a (-1) + single a' (-1) →
      (b.coord (⟨[], hnil⟩, μ, ⟨[], hnil⟩)) ((F k q (RootDatum.rootLattice C) a + c • (E k q
          (RootDatum.rootLattice C) a' * (K k q (RootDatum.rootLattice C) (single a (-1))))) * (F k
          q (RootDatum.rootLattice C) a' + c • (E k q (RootDatum.rootLattice C) a * (K k q
          (RootDatum.rootLattice C) (single a' (-1)))))) =
        c * (((q ^ C.d a : kˣ) : k) - ((q ^ C.d a)⁻¹ : kˣ))⁻¹ := by
    intro a a' hne ha
    have h : F k q (RootDatum.rootLattice C) a * (E k q (RootDatum.rootLattice C) a * (K k q
        (RootDatum.rootLattice C) (single a' (-1)))) = E k q (RootDatum.rootLattice C) a * (F k q
        (RootDatum.rootLattice C) a * (K k q (RootDatum.rootLattice C) (single a' (-1)))) -
        (((q ^ C.d a : kˣ) : k) - ((q ^ C.d a)⁻¹ : kˣ))⁻¹ •
          (K k q (RootDatum.rootLattice C) (single a 1 + single a' (-1)) - K k q
              (RootDatum.rootLattice C) (single a (-1) + single a' (-1))) := by
      rw [← K_mul_K, ← K_mul_K, ← sub_mul, ← smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul]
      congr 1
      have hr := E_mul_F_sub (k := k) (q := q) (R := (RootDatum.rootLattice C)) a
      rw [LatticeDatum.rootLattice_root, ← single_neg] at hr
      rw [← hr]
      abel
    have h1 : single a (1 : ℤ) + single a' (-1) ≠ μ := fun e => by
      have := DFunLike.congr_fun (e.trans ha) a
      simp [hne] at this
    rw [add_mul, map_add, mul_add, map_add, coord_mul_F hb hw hnil μ a', zero_add,
      mul_smul_comm, map_smul, h, map_sub, coord_E_mul hb hw hnil μ a, map_smul, map_sub,
      coord_K hb hnil μ, coord_K hb hnil μ, if_neg h1, if_pos ha.symm, smul_mul_assoc, map_smul,
      mul_assoc (E k q (RootDatum.rootLattice C) a'), coord_E_mul hb hw hnil μ a']
    simp
  rw [map_sub, key i j hij hμ, key j i hij.symm (by rw [hμ, add_comm]), hd, sub_self]

end coord

end Uq

end QuantumGroup
