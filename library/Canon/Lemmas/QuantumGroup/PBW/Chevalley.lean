/-
The braid operators of a quantum group and the Chevalley involution.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.PBW
import Canon.QuantumGroup.Triangular

/-!
# Braid operators and the Chevalley involution

The Chevalley involution `ω` of `U_q(𝔤)` exchanges `E_i` and `F_i` and inverts the `K_μ`.  The
braid operator `T_i` does not commute with `ω`, but it does so up to a character of the root
lattice: `T_i (ω x) = χ_i (μ) • ω (T_i x)` for `x` of degree `μ`, with
`χ_i (α_j) = (-q_i) ^ (-a_ij)`.  Consequently the root vectors `F_r` of a word are non-zero
multiples of the images `ω (E_r)` of the root vectors `E_r`, and the ordered monomials in the
`F_r` are non-zero multiples of the images of the monomials in the `E_r` taken in decreasing
order.  This transports a Poincaré–Birkhoff–Witt basis of the positive part to the negative
part.

## Main results

* `Uq.map_chevalleyHom_eq_smul_of_generators`: an endomorphism that commutes with `ω` up to a
  character on the generators does so on all homogeneous elements.
* `Uq.braidChar`, `Uq.map_chevalleyHom_eq_braidChar_smul`: the case of the braid operator.
* `Uq.rootVectorE_mem_and_rootVectorF_eq_smul`: `F_r = c • ω (E_r)` with `c` a unit, and `E_r`
  is homogeneous of degree the root of the position `r`.
* `Uq.exists_pbwMonomialF_eq_smul`: the monomials in the `F_r`.
* `Uq.linearIndependent_and_span_of_eq_smul_chevalleyHom`: transport of a basis of the positive
  part to the negative part.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The roots of the later positions of a word are the reflections, along the first letter, of
the roots of its tail. -/
theorem wordRoot_succ_eq_reflection (i : I) (u : List I) (r : Fin u.length) :
    C.wordRoot (i :: u) r.succ = C.rootLatticeReflection i (C.wordRoot u r) := by
  simp [wordRoot, wordProd]

end CartanDatum

section recursion

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- If an algebra endomorphism `T` of `B` realises the substitution `braidSubst i` on the images
of the four families of symbols, the root vectors `E` of a word `i :: u` at the positions after
the first are the images under `T` of the root vectors of `u`. -/
theorem rootVectorE_cons_succ_of_lift (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (T : B →ₐ[k] B) (i : I)
    (h : ∀ x, FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubst k v C i x) =
        T (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x))
    (u : List I) (r : Fin u.length) :
    rootVectorE v C e f g ginv (i :: u) r.succ = T (rootVectorE v C e f g ginv u r) := by
  simp only [rootVectorE, Fin.val_succ, List.take_succ_cons, List.foldr_cons, List.get_cons_succ']
  exact h _

/-- If an algebra endomorphism `T` of `B` realises the substitution `braidSubst i` on the images
of the four families of symbols, the root vectors `F` of a word `i :: u` at the positions after
the first are the images under `T` of the root vectors of `u`. -/
theorem rootVectorF_cons_succ_of_lift (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B)
    (T : B →ₐ[k] B) (i : I)
    (h : ∀ x, FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubst k v C i x) =
        T (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) x))
    (u : List I) (r : Fin u.length) :
    rootVectorF v C e f g ginv (i :: u) r.succ = T (rootVectorF v C e f g ginv u r) := by
  simp only [rootVectorF, Fin.val_succ, List.take_succ_cons, List.foldr_cons, List.get_cons_succ']
  exact h _

end recursion

section lists

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The product of a list of unit multiples of images under an algebra map is the product of
the units times the image of the product. -/
theorem prod_map_units_smul_map (φ : A →ₐ[k] B) (l : List (kˣ × A)) :
    (l.map fun p => ((p.1 : kˣ) : k) • φ p.2).prod =
      (((l.map Prod.fst).prod : kˣ) : k) • φ (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, map_mul, smul_mul_smul_comm, Units.val_mul]

end lists

namespace Uq

section general

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- An algebra endomorphism `T` of `U_q(𝔤)` that commutes with the Chevalley involution `ω` on
the generators up to the values of a character `χ` of the lattice, in the sense that
`T (ω x) = χ (deg x) • ω (T x)` for each generator `x`, does so on every homogeneous element. -/
theorem map_chevalleyHom_eq_smul_of_generators (T : Uq k q R →ₐ[k] Uq k q R) (χ : Λ → k)
    (hχ0 : χ 0 = 1) (hχadd : ∀ μ ν, χ (μ + ν) = χ μ * χ ν)
    (hE : ∀ j, T (F k q R j) = χ (R.root j) • chevalleyHom k q R (T (E k q R j)))
    (hF : ∀ j, T (E k q R j) = χ (-R.root j) • chevalleyHom k q R (T (F k q R j)))
    (hK : ∀ μ, T (K k q R (-μ)) = chevalleyHom k q R (T (K k q R μ)))
    {μ : Λ} {x : Uq k q R} (hx : x ∈ gradedPart k q R μ) :
    T (chevalleyHom k q R x) = χ μ • chevalleyHom k q R (T x) := by
  have hgen : ∀ s : I ⊕ I ⊕ Λ, T (chevalleyHom k q R (generator k q R s)) =
      χ (symbolDegree R s) • chevalleyHom k q R (T (generator k q R s)) := by
    rintro (j | j | ν)
    · simpa [generator, symbolDegree] using hE j
    · simpa [generator, symbolDegree] using hF j
    · simpa [generator, symbolDegree, hχ0] using hK ν
  have hlist : ∀ l : List (I ⊕ I ⊕ Λ),
      T (chevalleyHom k q R (l.map (generator k q R)).prod) =
        χ (l.map (symbolDegree R)).sum •
          chevalleyHom k q R (T (l.map (generator k q R)).prod) := by
    intro l
    induction l with
    | nil => simp [hχ0]
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, hgen, ih, List.map_cons,
        List.sum_cons, hχadd, map_mul, map_mul, smul_mul_smul_comm]
  have hle : gradedPart k q R μ ≤ LinearMap.ker
      ((T.toLinearMap.comp (chevalleyHom k q R).toLinearMap) -
        χ μ • ((chevalleyHom k q R).toLinearMap.comp T.toLinearMap)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hlist l, hl,
      sub_self]
  have := hle hx
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, sub_eq_zero] at this

end general

section braid

open Finsupp

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (q C) in
/-- The character `χ_i` of the root lattice with `χ_i (α_j) = (-q_i) ^ (-a_ij)`: the scalar by
which the braid operator `T_i` fails to commute with the Chevalley involution in degree `μ`. -/
noncomputable def braidChar (i : I) (μ : I →₀ ℤ) : kˣ :=
  (-(q ^ C.d i)) ^ (-C.simpleCoroot i μ)

@[simp]
theorem braidChar_zero (i : I) : braidChar q C i 0 = 1 := by
  simp [braidChar]

theorem braidChar_add (i : I) (μ ν : I →₀ ℤ) :
    braidChar q C i (μ + ν) = braidChar q C i μ * braidChar q C i ν := by
  rw [braidChar, braidChar, braidChar, map_add, neg_add, zpow_add]

theorem braidChar_neg (i : I) (μ : I →₀ ℤ) :
    braidChar q C i (-μ) = (braidChar q C i μ)⁻¹ := by
  rw [braidChar, braidChar, map_neg, neg_neg, zpow_neg, inv_inv]

theorem braidChar_single (i j : I) :
    braidChar q C i (single j 1) = (-(q ^ C.d i)) ^ (-C.cartan i j) := by
  rw [braidChar, C.simpleCoroot_single, one_mul]

/-- The Chevalley involution carries the string of `E_j` under `E_i` to the string of `F_j` under
`F_i`. -/
theorem chevalleyHom_stringE (i j : I) (m : ℕ) :
    chevalleyHom k q (RootDatum.rootLattice C) (stringE k q C i j m) = stringF k q C i j m := by
  rw [stringE, stringF, qString, qString, map_twAd, chevalleyHom_E, chevalleyHom_E]

variable [DecidableEq I]

/-- The values of the braid operator on `F_j` and `E_j` are exchanged by the Chevalley
involution up to the value of the character `χ_i` at `α_j`. -/
theorem braidF_eq_smul_chevalleyHom_braidE (i j : I) :
    braidF k q C i j = ((braidChar q C i (single j 1) : kˣ) : k) •
      chevalleyHom k q (RootDatum.rootLattice C) (braidE k q C i j) := by
  by_cases hj : j = i
  · subst hj
    rw [braidF, if_pos rfl, braidE, if_pos rfl, map_neg, map_mul, chevalleyHom_F, chevalleyHom_K,
      braidChar_single, C.cartan_diag, ← single_neg, K_mul_E, smul_neg]
    congr 2
    rw [rootLattice_pairing_single, C.cartan_diag, Even.neg_zpow (by decide), ← zpow_natCast q,
      ← zpow_mul]
    congr 2
    ring
  · rw [braidF, if_neg hj, braidE, if_neg hj, map_smul, chevalleyHom_stringE, smul_smul,
      braidChar_single]
    congr 2
    have h : ((-C.cartan i j).toNat : ℤ) = -C.cartan i j :=
      Int.toNat_of_nonneg (neg_nonneg.mpr (C.cartan_nonpos i j (Ne.symm hj)))
    have h' : ((-(q ^ C.d i)) ^ (-C.cartan i j) : kˣ) =
        (-(q ^ C.d i)) ^ (-C.cartan i j).toNat := by
      conv_lhs => rw [← h]
      rw [zpow_natCast]
    rw [h']
    simp only [Units.val_pow_eq_pow_val, Units.val_neg]

/-- The values of the braid operator on `E_j` and `F_j` are exchanged by the Chevalley
involution up to the value of the character `χ_i` at `-α_j`. -/
theorem braidE_eq_smul_chevalleyHom_braidF (i j : I) :
    braidE k q C i j = ((braidChar q C i (-single j 1) : kˣ) : k) •
      chevalleyHom k q (RootDatum.rootLattice C) (braidF k q C i j) := by
  have h := congrArg (chevalleyHom k q (RootDatum.rootLattice C))
    (braidF_eq_smul_chevalleyHom_braidE (k := k) (q := q) (C := C) i j)
  rw [map_smul, ← AlgHom.comp_apply, chevalleyHom_comp_self, AlgHom.id_apply] at h
  rw [h, smul_smul, braidChar_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **The braid operator and the Chevalley involution.**  An algebra endomorphism `T` of
`U_q(𝔤)` with the values of the braid operator `T_i` on the generators commutes with the
Chevalley involution `ω` on the part of degree `μ` up to the scalar `χ_i (μ)`:
`T (ω x) = χ_i (μ) • ω (T x)`. -/
theorem map_chevalleyHom_eq_braidChar_smul
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
    (hTE : ∀ j, T (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hTF : ∀ j, T (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hTK : ∀ μ, T (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    T (chevalleyHom k q (RootDatum.rootLattice C) x) =
      ((braidChar q C i μ : kˣ) : k) • chevalleyHom k q (RootDatum.rootLattice C) (T x) := by
  refine map_chevalleyHom_eq_smul_of_generators T (fun μ => ((braidChar q C i μ : kˣ) : k))
    (by simp) (fun μ ν => by rw [braidChar_add, Units.val_mul]) (fun j => ?_) (fun j => ?_)
    (fun ν => ?_) hx
  · rw [hTF, hTE]
    exact braidF_eq_smul_chevalleyHom_braidE i j
  · rw [hTF, hTE]
    exact braidE_eq_smul_chevalleyHom_braidF i j
  · rw [hTK, hTK, chevalleyHom_K, map_neg]

end braid

section rootVectors

open Finsupp

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

omit [DecidableEq I] in
/-- An algebra endomorphism `T` of `U_q(𝔤)` with `T (F_l) = c_l • ω (T (E_l))` for units `c_l`
and `T (K_μ) = K_(s_i μ)` commutes with the Chevalley involution `ω` on the part of degree `μ`
up to the unit `∏_l c_l ^ μ_l`. -/
theorem map_chevalleyHom_eq_prod_smul
    (T : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
    (c : I → kˣ)
    (hTF : ∀ l, T (F k q (RootDatum.rootLattice C) l) =
      (c l : k) • chevalleyHom k q (RootDatum.rootLattice C)
        (T (E k q (RootDatum.rootLattice C) l)))
    (hTK : ∀ μ, T (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    {μ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    T (chevalleyHom k q (RootDatum.rootLattice C) x) =
      ((μ.prod fun l n => c l ^ n : kˣ) : k) •
        chevalleyHom k q (RootDatum.rootLattice C) (T x) := by
  have hroot : ∀ j, (RootDatum.rootLattice C).root j = single j 1 := fun j => rfl
  refine map_chevalleyHom_eq_smul_of_generators T
    (fun μ => ((μ.prod fun l n => c l ^ n : kˣ) : k)) (by simp) (fun μ ν => ?_) (fun j => ?_)
    (fun j => ?_) (fun ν => ?_) hx
  · rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
      Units.val_mul]
  · rw [hroot, Finsupp.prod_single_index (zpow_zero _), zpow_one]
    exact hTF j
  · rw [hroot, ← single_neg, Finsupp.prod_single_index (zpow_zero _), hTF, map_smul,
      ← AlgHom.comp_apply, chevalleyHom_comp_self, AlgHom.id_apply, smul_smul, zpow_neg,
      zpow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · rw [hTK, hTK, chevalleyHom_K, map_neg]

/-- **Root vectors and the Chevalley involution.**  Let `T i` be algebra endomorphisms of
`U_q(𝔤)` that realise the substitutions `braidSubst i` on the generators, satisfy
`T i (F_l) = c_il • ω (T i (E_l))` for units `c_il` and `T i (K_μ) = K_(s_i μ)`, and map the
part of degree `μ` to the part of degree `s_i μ`.  Then, for every word `w` and position `r`,
the root vector `E_r` is homogeneous of degree the root of the position, and the root vector
`F_r` is a unit multiple of `ω (E_r)`. -/
theorem rootVectorE_mem_and_rootVectorF_eq_smul
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (c : I → I → kˣ)
    (hlift : ∀ (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)),
      FreeAlgebra.lift k
          (Sum.elim (E k q (RootDatum.rootLattice C))
            (Sum.elim (F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
          (braidSubst k q C i x) =
        T i (FreeAlgebra.lift k
          (Sum.elim (E k q (RootDatum.rootLattice C))
            (Sum.elim (F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x))
    (hTF : ∀ i l, T i (F k q (RootDatum.rootLattice C) l) =
      (c i l : k) • chevalleyHom k q (RootDatum.rootLattice C)
        (T i (E k q (RootDatum.rootLattice C) l)))
    (hTK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (hgr : ∀ (i : I) (μ : I →₀ ℤ) (x : Uq k q (RootDatum.rootLattice C)),
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
        T i x ∈ gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) :
    ∀ (w : List I) (r : Fin w.length),
      rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) ∧
      ∃ c' : kˣ,
        rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
          (c' : k) • chevalleyHom k q (RootDatum.rootLattice C)
            (rootVectorE q C (E k q (RootDatum.rootLattice C))
              (F k q (RootDatum.rootLattice C))
              (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) := by
  intro w
  induction w with
  | nil => exact fun r => r.elim0
  | cons i u ih =>
    intro r
    have h1 : rootVectorE q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u)
        (0 : Fin (u.length + 1)) = E k q (RootDatum.rootLattice C) i :=
      rootVectorE_cons_zero q C _ _ _ _ i u
    have h2 : rootVectorF q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u)
        (0 : Fin (u.length + 1)) = F k q (RootDatum.rootLattice C) i :=
      rootVectorF_cons_zero q C _ _ _ _ i u
    have h3 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 := C.wordRoot_zero i u
    refine Fin.cases ?_ (fun r => ?_) r
    · refine ⟨?_, 1, ?_⟩
      · rw [h1, h3]
        exact E_mem_gradedPart k q (RootDatum.rootLattice C) i
      · rw [h1, h2, chevalleyHom_E, Units.val_one, one_smul]
    · obtain ⟨hmem, c', hc'⟩ := ih r
      refine ⟨?_, c' * (C.wordRoot u r).prod fun l n => c i l ^ n, ?_⟩
      · rw [rootVectorE_cons_succ_of_lift q C _ _ _ _ (T i) i (hlift i),
          C.wordRoot_succ_eq_reflection]
        exact hgr i _ _ hmem
      · rw [rootVectorF_cons_succ_of_lift q C _ _ _ _ (T i) i (hlift i),
          rootVectorE_cons_succ_of_lift q C _ _ _ _ (T i) i (hlift i), hc', map_smul,
          map_chevalleyHom_eq_prod_smul (T i) i (c i) (hTF i) (hTK i) hmem, smul_smul,
          Units.val_mul]

end rootVectors

section monomials

open Finsupp

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- If every root vector `F_r` of a word is a unit multiple of the image of the root vector
`E_r` under an algebra map `φ`, then every ordered monomial in the `F_r` is a unit multiple of
the image under `φ` of the monomial in the `E_r` with the same exponents, taken in decreasing
order of the positions. -/
theorem exists_pbwMonomialF_eq_smul {B : Type*} [Ring B] [Algebra k B] (φ : B →ₐ[k] B)
    (e f g ginv : I → B) (w : List I)
    (h : ∀ r : Fin w.length, ∃ c : kˣ,
      rootVectorF q C e f g ginv w r = (c : k) • φ (rootVectorE q C e f g ginv w r))
    (n : Fin w.length → ℕ) :
    ∃ c : kˣ, pbwMonomialF q C e f g ginv w n =
      (c : k) • φ (List.ofFn fun r => rootVectorE q C e f g ginv w r ^ n r).reverse.prod := by
  choose c hc using h
  refine ⟨((List.ofFn fun r => (c r ^ n r, rootVectorE q C e f g ginv w r ^ n r)).reverse.map
    Prod.fst).prod, ?_⟩
  have h1 : (List.ofFn fun r => rootVectorF q C e f g ginv w r ^ n r) =
      (List.ofFn fun r => (c r ^ n r, rootVectorE q C e f g ginv w r ^ n r)).map
        fun p => ((p.1 : kˣ) : k) • φ p.2 := by
    rw [List.map_ofFn]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rw [hc r, smul_pow, map_pow, Units.val_pow_eq_pow_val]
  have h2 : (List.ofFn fun r => rootVectorE q C e f g ginv w r ^ n r) =
      (List.ofFn fun r => (c r ^ n r, rootVectorE q C e f g ginv w r ^ n r)).map Prod.snd := by
    rw [List.map_ofFn]
    rfl
  rw [pbwMonomialF, h1, ← List.map_reverse, prod_map_units_smul_map, h2, ← List.map_reverse]

end monomials

section parts

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The Chevalley involution maps the positive part onto the negative part. -/
theorem posPart_map_chevalleyHom :
    (posPart k q R).map (chevalleyHom k q R) = negPart k q R := by
  rw [posPart, negPart, AlgHom.map_adjoin, ← Set.range_comp]
  congr 2
  funext i
  exact chevalleyHom_E i

/-- The Chevalley involution is injective. -/
theorem chevalleyHom_injective : Function.Injective (chevalleyHom k q R) :=
  (chevalley (k := k) (q := q) (R := R)).injective

/-- A family of unit multiples of the images under the Chevalley involution of a linearly
independent family that spans the positive part is linearly independent and spans the negative
part. -/
theorem linearIndependent_and_span_of_eq_smul_chevalleyHom {ι : Type*}
    (e f : ι → Uq k q R) (c : ι → kˣ) (hf : ∀ n, f n = (c n : k) • chevalleyHom k q R (e n))
    (he : LinearIndependent k e)
    (hes : Submodule.span k (Set.range e) = Subalgebra.toSubmodule (posPart k q R)) :
    LinearIndependent k f ∧
      Submodule.span k (Set.range f) = Subalgebra.toSubmodule (negPart k q R) := by
  have h1 : LinearIndependent k fun n => chevalleyHom k q R (e n) :=
    he.map' (chevalleyHom k q R).toLinearMap
      (LinearMap.ker_eq_bot.mpr chevalleyHom_injective)
  have h2 : f = c • fun n => chevalleyHom k q R (e n) := by
    funext n
    rw [hf n]
    rfl
  refine ⟨h2 ▸ h1.units_smul c, ?_⟩
  have h3 : Submodule.span k (Set.range f) =
      Submodule.span k (Set.range fun n => chevalleyHom k q R (e n)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨n, rfl⟩
      rw [hf n]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    · rintro _ ⟨n, rfl⟩
      have : chevalleyHom k q R (e n) = ((c n)⁻¹ : kˣ) • f n := by
        rw [hf n, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_smul]
      show chevalleyHom k q R (e n) ∈ Submodule.span k (Set.range f)
      rw [this, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have h4 : (Set.range fun n => chevalleyHom k q R (e n)) =
      (chevalleyHom k q R).toLinearMap '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h3, h4, ← Submodule.map_span, hes, ← posPart_map_chevalleyHom]
  rfl

end parts

section transport

open Finsupp

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- **From the positive to the negative part.**  Let `T i` be algebra endomorphisms of
`U_q(𝔤)` with the properties of the braid operators listed in
`rootVectorE_mem_and_rootVectorF_eq_smul`, and let `w` be a word.  If the monomials in the
root vectors `E_r` of `w`, taken in decreasing order of the positions, are linearly independent
and span the positive part, then the ordered monomials `pbwMonomialF` in the root vectors
`F_r` are linearly independent and span the negative part. -/
theorem linearIndependent_pbwMonomialF_and_span_eq
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (c : I → I → kˣ)
    (hlift : ∀ (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)),
      FreeAlgebra.lift k
          (Sum.elim (E k q (RootDatum.rootLattice C))
            (Sum.elim (F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
          (braidSubst k q C i x) =
        T i (FreeAlgebra.lift k
          (Sum.elim (E k q (RootDatum.rootLattice C))
            (Sum.elim (F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x))
    (hTF : ∀ i l, T i (F k q (RootDatum.rootLattice C) l) =
      (c i l : k) • chevalleyHom k q (RootDatum.rootLattice C)
        (T i (E k q (RootDatum.rootLattice C) l)))
    (hTK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (hgr : ∀ (i : I) (μ : I →₀ ℤ) (x : Uq k q (RootDatum.rootLattice C)),
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
        T i x ∈ gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (w : List I)
    (he : LinearIndependent k fun n : Fin w.length → ℕ =>
      (List.ofFn fun r =>
        rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r ^ n r).reverse.prod)
    (hes : Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
      (List.ofFn fun r =>
        rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r ^ n r).reverse.prod) =
        Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C))) :
    LinearIndependent k
        (pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w) ∧
      Submodule.span k (Set.range
        (pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w)) =
        Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C)) := by
  choose c' hc' using fun n : Fin w.length → ℕ =>
    exists_pbwMonomialF_eq_smul (q := q) (C := C) (chevalleyHom k q (RootDatum.rootLattice C))
      (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
      (fun j => K k q (RootDatum.rootLattice C) (single j 1))
      (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w
      (fun r => (rootVectorE_mem_and_rootVectorF_eq_smul T c hlift hTF hTK hgr w r).2) n
  exact linearIndependent_and_span_of_eq_smul_chevalleyHom _ _ c' hc' he hes

end transport

end Uq

end QuantumGroup
