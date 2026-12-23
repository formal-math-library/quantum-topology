/-
The form on the positive part of a quantum group and the ordered monomials in the root vectors.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidIsometry

/-!
# Orthogonality of the ordered monomials in the root vectors

Let `U` be the quantized enveloping algebra of the root lattice datum of a Cartan datum, `q` not
a root of unity, `T i` braid operators with the values of Lusztig's `T_i` on the generators
`E j`, and `( , )` the form `Uq.posForm` on the positive part `U⁺`.  For a reduced word `u` with
root vectors `e_r = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))`:

* `Uq.posForm_monoDec_monoDec`: the ordered monomials `e_t ^ (m_t) ⋯ e_1 ^ (m_1)`, in decreasing
  order, are pairwise orthogonal, and the norm of a monomial is the product over the positions
  `r` of `(e_r, e_r) ^ (m_r) ∏_(t < m_r) ∑_(s ≤ t) q ^ ((i_r · i_r) s)`;
* `Uq.posForm_iterVec_iterVec`: `(e_r, e_r) = c_(i_r) q ^ (d_(i_r) - ∑ d_j n_j)` for the root
  `γ_r = ∑ n_j α_j` of the position `r`, with `c_i = (q_i - q_i⁻¹)⁻¹`;
* `Uq.posForm_rootVectorE_rootVectorE`, `Uq.posForm_prod_rootVectorE_pow`: the same for the root
  vectors `rootVectorE` of a quantum group of finite type, with Lusztig's braid automorphisms
  `Uq.braid`.

The induction over the word uses that the monomials of `u` lie in the kernel of `derL i` when
`i :: u` is reduced, the orthogonality of the decomposition of `U⁺` along the powers of `E i`
(`Uq.posForm_mul_E_pow_mul_E_pow`) and the isometry property of the braid operators
(`Uq.IsBraidOp.posForm_map_map`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The weighted height `∑ d_j ν_j` of an element `ν = ∑ ν_j α_j` of the root lattice. -/
noncomputable def dHeight : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun j => zmultiplesHom ℤ (C.d j : ℤ)

/-- The weighted height of a multiple of a simple root. -/
theorem dHeight_single (j : I) (n : ℤ) : C.dHeight (Finsupp.single j n) = n * (C.d j : ℤ) := by
  simp [dHeight]

/-- A simple reflection lowers the weighted height by the pairing with its simple root. -/
theorem dHeight_rootLatticeReflection (i : I) (μ : I →₀ ℤ) :
    C.dHeight (C.rootLatticeReflection i μ) =
      C.dHeight μ - (RootDatum.rootLattice C).pairing i μ := by
  rw [C.rootLatticeReflection_apply, map_sub, dHeight_single, Uq.rootLattice_pairing_eq]
  ring

end CartanDatum

namespace Uq

open OrderedMonomial

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- Conjugation by `K_i` multiplies the homogeneous elements of degree `ν` by `q ^ (α_i | ν)`. -/
theorem conjK_root_eq_smul (i : I) {ν : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ gradedPart k q (RootDatum.rootLattice C) ν) :
    conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) u =
      ((q ^ (RootDatum.rootLattice C).pairing i ν : kˣ) : k) • u := by
  have hP : ∀ j : I, (RootDatum.rootLattice C).pairing j ((RootDatum.rootLattice C).root i) =
      (RootDatum.rootLattice C).pairing i ((RootDatum.rootLattice C).root j) := fun j => by
    rw [LatticeDatum.pairing_root, LatticeDatum.pairing_root, C.symm i j]
  have key : ∀ l : List (I ⊕ I ⊕ (I →₀ ℤ)),
      conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
          (l.map (generator k q (RootDatum.rootLattice C))).prod =
        ((q ^ (RootDatum.rootLattice C).pairing i
          (l.map (symbolDegree (RootDatum.rootLattice C))).sum : kˣ) : k) •
          (l.map (generator k q (RootDatum.rootLattice C))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      have hs : conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
          (generator k q (RootDatum.rootLattice C) s) =
          ((q ^ (RootDatum.rootLattice C).pairing i
            (symbolDegree (RootDatum.rootLattice C) s) : kˣ) : k) •
            generator k q (RootDatum.rootLattice C) s := by
        rcases s with j | j | ν'
        · show conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (E k q (RootDatum.rootLattice C) j) =
            ((q ^ (RootDatum.rootLattice C).pairing i ((RootDatum.rootLattice C).root j) : kˣ) :
              k) • E k q (RootDatum.rootLattice C) j
          rw [← hP, conjK_E]
        · show conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (F k q (RootDatum.rootLattice C) j) =
            ((q ^ (RootDatum.rootLattice C).pairing i (-(RootDatum.rootLattice C).root j) : kˣ) :
              k) • F k q (RootDatum.rootLattice C) j
          rw [map_neg, ← hP, conjK_F]
        · show conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
              (K k q (RootDatum.rootLattice C) ν') =
            ((q ^ (RootDatum.rootLattice C).pairing i 0 : kˣ) : k) •
              K k q (RootDatum.rootLattice C) ν'
          rw [map_zero, zpow_zero, Units.val_one, one_smul, conjK_K]
      rw [List.map_cons, List.prod_cons, map_mul, hs, ih, smul_mul_smul_comm, List.map_cons,
        List.sum_cons, map_add, zpow_add, Units.val_mul]
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    exact key l
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

/-- A power of a unit with a sum as exponent, in the field. -/
theorem val_zpow_sum (v : kˣ) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((v ^ ∑ r ∈ s, f r : kˣ) : k) = ∏ r ∈ s, ((v ^ f r : kˣ) : k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, Units.val_mul, ih]

section monomials

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
  (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
  (hT : ∀ i, IsBraidOp q C (T i) i)
include hq hrad hT

/-- If `i :: u` is a reduced word, the ordered monomials of `u` in the root vectors, in
increasing and in decreasing order, lie in the kernel of `derL i`. -/
theorem monoInc_mem_kerL_and_monoDec_mem_kerL {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) (m : Fin u.length → ℕ) :
    monoInc (E k q (RootDatum.rootLattice C)) (fun j => (T j : Uq k q (RootDatum.rootLattice C)
        →ₐ[k] Uq k q (RootDatum.rootLattice C))) u m ∈ kerL q (RootDatum.rootLattice C) i ∧
      monoDec (E k q (RootDatum.rootLattice C)) (fun j => (T j : Uq k q (RootDatum.rootLattice C)
        →ₐ[k] Uq k q (RootDatum.rootLattice C))) u m ∈ kerL q (RootDatum.rootLattice C) i := by
  have : Nontrivial (Uq k q (RootDatum.rootLattice C)) :=
    ⟨⟨K k q (RootDatum.rootLattice C) 0, 0, K_ne_zero k q (RootDatum.rootLattice C) 0⟩⟩
  have hgr : ∀ (j : I) (μ : I →₀ ℤ) (x : Uq k q (RootDatum.rootLattice C)),
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
        (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) x ∈
          gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection j μ) :=
    fun j => (hT j).map_gradedPart
  obtain ⟨-, -, hspan, B', hB', hB⟩ := linearIndependent_of_isReducedWord C
    (E k q (RootDatum.rootLattice C))
    (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
    (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
    hgr (iSupIndep_gradedPart k q (RootDatum.rootLattice C)) (IsDerStableSubmodule q C)
    (isDerStableSubmodule_span_one hq hrad)
    (fun j _ h hj => h.step hq hrad _ j (T j) (fun _ => rfl) (hT j) hj)
    (CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu)
  have hle : ∀ x ∈ Submodule.span k (Set.range (monoInc (E k q (RootDatum.rootLattice C))
      (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
      u)), x ∈ kerL q (RootDatum.rootLattice C) i := by
    intro x hx
    rw [← hB] at hx
    refine hB'.le_kerL hq hrad i (fun y hy hdeg => ?_) hx
    have hy' : y ∈ Subalgebra.toSubmodule B' := hy
    rw [hB] at hy'
    exact eq_zero_of_mem_span_monoInc_of_mem_graded C (E k q (RootDatum.rootLattice C))
      (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
      (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
      hgr (iSupIndep_gradedPart k q (RootDatum.rootLattice C)) hu hy' hdeg
  refine ⟨hle _ (Submodule.subset_span ⟨m, rfl⟩), hle _ ?_⟩
  rw [hspan]
  exact Submodule.subset_span ⟨m, rfl⟩

end monomials

section orthogonal

variable [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hrad : ∀ x ∈ Words.radical q C,
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
  (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
  (hT : ∀ i, IsBraidOp q C (T i) i)
  (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
include hq hrad hT hE

/-- The norms of the root vectors of `i :: u` after the first: for a reduced word `i :: u`,
`(T_i e_r, T_i e_r) = q ^ (α_i | γ_r) (e_r, e_r)` with `γ_r` the root of the position `r` of
`u`. -/
theorem posForm_map_iterVec {i : I} {u : List I} (hu : C.IsReducedWord (i :: u))
    (r : Fin u.length) :
    posForm q (RootDatum.rootLattice C)
        (T i (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r))
        (T i (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r)) =
      ((q ^ (RootDatum.rootLattice C).pairing i (C.wordRoot u r) : kˣ) : k) *
        posForm q (RootDatum.rootLattice C)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r) := by
  have hk := (monoInc_mem_kerL_and_monoDec_mem_kerL hq hrad T hT hu (Pi.single r 1)).1
  rw [monoInc_single] at hk
  have hg := iterVec_mem_graded C (E k q (RootDatum.rootLattice C))
    (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
    (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun j => (hT j).map_gradedPart) u r
  rw [(hT i).posForm_map_map hq hrad (hE i) hk hk, conjK_root_eq_smul i hg, map_smul,
    smul_eq_mul]

/-- **Orthogonality of the ordered monomials.**  For a reduced word `u`, the ordered monomials
`e_t ^ (m_t) ⋯ e_1 ^ (m_1)` in the root vectors of `u`, in decreasing order, are pairwise
orthogonal for the form on `U⁺`, and the norm of a monomial is the product over the positions
`r` of `(e_r, e_r) ^ (m_r) ∏_(t < m_r) ∑_(s ≤ t) q ^ ((i_r · i_r) s)`. -/
theorem posForm_monoDec_monoDec {u : List I} (hu : C.IsReducedWord u)
    (m m' : Fin u.length → ℕ) :
    posForm q (RootDatum.rootLattice C)
        (monoDec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u m)
        (monoDec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u m') =
      if m = m' then ∏ r : Fin u.length,
        (posForm q (RootDatum.rootLattice C)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r) ^ m r *
          ∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
            ((q ^ (C.pairing (u.get r) (u.get r) * (s : ℤ)) : kˣ) : k))
      else 0 := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction u with
  | nil =>
    have : Unique (Fin ([] : List I).length → ℕ) := (inferInstance : Unique (Fin 0 → ℕ))
    have h1 : ∀ n : Fin ([] : List I).length → ℕ, monoDec (E k q (RootDatum.rootLattice C))
        (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C))) [] n = 1 := fun n => by simp [monoDec]
    rw [if_pos (Subsingleton.elim m m'), h1, h1, posForm_one_one hker]
    exact (Finset.prod_of_isEmpty (ι := Fin 0) _).symm
  | cons i u ih =>
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    have hx := fun n : Fin u.length → ℕ =>
      (monoInc_mem_kerL_and_monoDec_mem_kerL hq hrad T hT hu n).2
    have hgr := monoDec_mem_graded C (E k q (RootDatum.rootLattice C))
      (fun j => (T j : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
      (gradedPart k q (RootDatum.rootLattice C)) (E_mem_gradedPart k q (RootDatum.rootLattice C))
      (fun j => (hT j).map_gradedPart) u
    rw [monoDec_cons, monoDec_cons]
    show posForm q (RootDatum.rootLattice C)
        (T i (monoDec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u
            fun r => m r.succ) * E k q (RootDatum.rootLattice C) i ^ m 0)
        (T i (monoDec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u
            fun r => m' r.succ) * E k q (RootDatum.rootLattice C) i ^ m' 0) = _
    rw [posForm_mul_E_pow_mul_E_pow hq hrad i _ _ ((hT i).map_mem_kerR (hx _))
        ((hT i).map_mem_kerR (hx _)),
      (hT i).posForm_map_map hq hrad (hE i) (hx _) (hx _), conjK_root_eq_smul i (hgr _),
      map_smul, smul_eq_mul, ih hu']
    by_cases h : m = m'
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      have hprod := Fin.prod_univ_succ (fun r : Fin (u.length + 1) =>
        posForm q (RootDatum.rootLattice C)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
              (i :: u) r)
          (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
              (i :: u) r) ^ m r *
          ∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
            ((q ^ (C.pairing ((i :: u).get r) ((i :: u).get r) * (s : ℤ)) : kˣ) : k))
      refine Eq.trans ?_ hprod.symm
      have h0 : iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) (i :: u)
            (0 : Fin (u.length + 1)) = E k q (RootDatum.rootLattice C) i :=
        iterVec_cons_zero i u
      have hs : ∀ r : Fin u.length,
          posForm q (RootDatum.rootLattice C)
            (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
              Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
                (i :: u) r.succ)
            (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
              Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)))
                (i :: u) r.succ) =
          ((q ^ (RootDatum.rootLattice C).pairing i (C.wordRoot u r) : kˣ) : k) *
            posForm q (RootDatum.rootLattice C)
              (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
                Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r)
              (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
                Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r) :=
        fun r => by
          rw [iterVec_cons_succ]
          exact posForm_map_iterVec hq hrad T hT hE hu r
      have hpow : ((q ^ (RootDatum.rootLattice C).pairing i
          (∑ r : Fin u.length, m r.succ • C.wordRoot u r) : kˣ) : k) =
          ∏ r : Fin u.length,
            ((q ^ (RootDatum.rootLattice C).pairing i (C.wordRoot u r) : kˣ) : k) ^ m r.succ := by
        rw [map_sum, val_zpow_sum]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [map_nsmul, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [h0, posForm_E_E hker hq, hpow]
      have hget : ∀ r : Fin u.length, (i :: u).get r.succ = u.get r := fun _ => rfl
      simp only [hs, hget, mul_pow, Finset.prod_mul_distrib]
      exact congrArg (HMul.hMul _) (mul_assoc _ _ _).symm
    · rw [if_neg h]
      by_cases h0 : m 0 = m' 0
      · have ht : (fun r : Fin u.length => m r.succ) ≠ fun r => m' r.succ := fun ht =>
          h (funext fun r => Fin.cases h0 (fun r' => congrFun ht r') r)
        rw [if_pos h0, if_neg ht, mul_zero, mul_zero]
      · rw [if_neg h0]

/-- **The norms of the root vectors.**  For a reduced word `u`, the root vector `e_r` of the
position `r`, with letter `i_r` and root `γ_r = ∑ n_j α_j`, has the norm
`(e_r, e_r) = c_(i_r) q ^ (d_(i_r) - ∑ d_j n_j)`. -/
theorem posForm_iterVec_iterVec {u : List I} (hu : C.IsReducedWord u) (r : Fin u.length) :
    posForm q (RootDatum.rootLattice C)
        (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r)
        (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r) =
      Words.cst q C (u.get r) *
        ((q ^ ((C.d (u.get r) : ℤ) - C.dHeight (C.wordRoot u r)) : kˣ) : k) := by
  have hker := eval_E_eq_zero_iff hq hrad
  induction u with
  | nil => exact r.elim0
  | cons i u ih =>
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    refine Fin.cases ?_ (fun r' => ?_) r
    · have h0 : iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
          Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) (i :: u)
            (0 : Fin (u.length + 1)) = E k q (RootDatum.rootLattice C) i :=
        iterVec_cons_zero i u
      have h1 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = Finsupp.single i 1 :=
        C.wordRoot_zero i u
      rw [h0, posForm_E_E hker hq, h1, C.dHeight_single, one_mul]
      show Words.cst q C i = Words.cst q C i * ((q ^ ((C.d i : ℤ) - (C.d i : ℤ)) : kˣ) : k)
      rw [sub_self, zpow_zero, Units.val_one, mul_one]
    · rw [iterVec_cons_succ]
      have h1 := posForm_map_iterVec hq hrad T hT hE hu r'
      have h2 : C.wordRoot (i :: u) r'.succ = C.rootLatticeReflection i (C.wordRoot u r') :=
        C.wordRoot_cons_succ i u r'
      rw [h2, C.dHeight_rootLatticeReflection]
      show posForm q (RootDatum.rootLattice C)
          (T i (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r'))
          (T i (iterVec (E k q (RootDatum.rootLattice C)) (fun j => (T j :
            Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) u r')) =
        Words.cst q C (u.get r') * ((q ^ ((C.d (u.get r') : ℤ) - (C.dHeight (C.wordRoot u r') -
          (RootDatum.rootLattice C).pairing i (C.wordRoot u r'))) : kˣ) : k)
      rw [h1, ih hu' r', show (C.d (u.get r') : ℤ) - (C.dHeight (C.wordRoot u r') -
          (RootDatum.rootLattice C).pairing i (C.wordRoot u r')) =
          (RootDatum.rootLattice C).pairing i (C.wordRoot u r') +
            ((C.d (u.get r') : ℤ) - C.dHeight (C.wordRoot u r')) by ring, zpow_add,
        Units.val_mul]
      ring

end orthogonal

section braid

variable [Fintype I] [DecidableEq I]

/-- **The norms of the root vectors of a quantum group of finite type.**  For `q` not a root of
unity and a reduced word `w`, the root vector `E_γ` of the position `r`, with letter `i` and root
`γ = ∑ n_j α_j`, has the norm `(E_γ, E_γ) = c_i q ^ (d_i - ∑ d_j n_j)` for the form on `U⁺`. -/
theorem posForm_rootVectorE_rootVectorE (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) :
    posForm q (RootDatum.rootLattice C)
        (rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r)
        (rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r) =
      Words.cst q C (w.get r) *
        ((q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k) := by
  have hlift := fun (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) =>
    lift_braidSubst (C := C) hq i (braid k q hC hq i : _ →ₐ[k] _) (braid_E hC hq i)
      (braid_F hC hq i) (braid_K hC hq i) x
  rw [rootVectorE_eq_iterVec q C _ _ _ _ (fun i => (braid k q hC hq i : _ →ₐ[k] _)) hlift]
  exact posForm_iterVec_iterVec hq (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx)
    (fun i => braid k q hC hq i) (isBraidOp_braid hC hq) (braid_E hC hq) hw r

/-- **Orthogonality of the PBW monomials of a quantum group of finite type.**  For `q` not a
root of unity and a reduced word `w`, the ordered monomials `E_(γ_t) ^ (m_t) ⋯ E_(γ_1) ^ (m_1)`
in the root vectors of `w`, in decreasing order, are pairwise orthogonal for the form on `U⁺`,
and the norm of a monomial is the product over the positions `r`, with letter `i` and root
`γ = ∑ n_j α_j`, of `(c_i q ^ (d_i - ∑ d_j n_j)) ^ (m_r) ∏_(t < m_r) ∑_(s ≤ t) q ^ ((i · i) s)`. -/
theorem posForm_prod_rootVectorE_pow (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsReducedWord w) (m m' : Fin w.length → ℕ) :
    posForm q (RootDatum.rootLattice C)
        (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^ m r).reverse.prod
        (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
            m' r).reverse.prod =
      if m = m' then ∏ r : Fin w.length,
        ((Words.cst q C (w.get r) *
            ((q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k)) ^ m r *
          ∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
            ((q ^ (C.pairing (w.get r) (w.get r) * (s : ℤ)) : kˣ) : k))
      else 0 := by
  have hlift := fun (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) =>
    lift_braidSubst (C := C) hq i (braid k q hC hq i : _ →ₐ[k] _) (braid_E hC hq i)
      (braid_F hC hq i) (braid_K hC hq i) x
  have hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  have h2 := posForm_monoDec_monoDec hq hrad (fun i => braid k q hC hq i) (isBraidOp_braid hC hq)
    (braid_E hC hq) hw m m'
  simp only [posForm_iterVec_iterVec hq hrad (fun i => braid k q hC hq i)
    (isBraidOp_braid hC hq) (braid_E hC hq) hw] at h2
  simp only [rootVectorE_eq_iterVec q C _ _ _ _ (fun i => (braid k q hC hq i :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))) hlift]
  exact h2

end braid

end Uq

end QuantumGroup
