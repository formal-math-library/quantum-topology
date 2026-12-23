/-
The Poincaré–Birkhoff–Witt theorem for the quantized enveloping algebras of finite type.
-/
import Canon.Lemmas.QuantumGroup.PBW.Basis
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.KernelStrings

/-!
# The PBW theorem for quantized enveloping algebras of finite type

Let `C` be a Cartan datum of finite type, `k` a field, `q` a unit of `k` that is not a root of
unity, and `U` the quantized enveloping algebra of the root lattice datum.  Lusztig's braid
automorphisms `Uq.braid` are braid operators in the sense of `Uq.IsBraidOp`
(`Uq.isBraidOp_braid`): they permute the homogeneous parts by the simple reflections, the
inverse of `T_i` sends the `F j`, `j ≠ i`, into `U⁻`, and `T_i` maps the kernel of the skew
derivation `derL i` of `U⁺` onto the kernel of `derR i`, because it carries the strings that
generate the first onto multiples of the strings that generate the second.  Hence, for every
longest word, the ordered monomials in the root vectors are linearly independent and span `U⁺`
and `U⁻` (`Uq.linearIndependent_pbwMonomial`), and they give bases of `U⁻`, `U⁺` and `U`
(`Uq.pbw_basis_of_isLongestWord`).
-/

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- In finite type and for `q` not a root of unity, Lusztig's braid automorphism `T_i` is a
braid operator in the sense of `Uq.IsBraidOp`. -/
theorem isBraidOp_braid (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    IsBraidOp q C (braid k q hC hq i) i where
  map_K := braid_K hC hq i
  map_F := by
    rw [braid_F, braidF, if_pos rfl, LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  symm_F_mem := fun _ hj => braid_symm_F_mem_negPart hC hq (Ne.symm hj)
  map_gradedPart := fun _ _ hx =>
    map_mem_gradedPart_of_braid i (braidHom k q hC hq i) (braidHom_E hC hq i)
      (braidHom_F hC hq i) (braidHom_K hC hq i) hx
  map_kerL := map_kerL_eq_kerR hq (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx) i
    (braid k q hC hq i) fun _ hj _ hs => exists_braidHom_qString_E hC hq (Ne.symm hj) hs

/-- **The ordered monomials of a longest word.**  In finite type and for `q` not a root of
unity, for every longest word `w` the root vectors `e_r`, `f_r` of `w` are homogeneous of
degrees `γ_r`, `-γ_r`; the ordered monomials in the `e_r`, in increasing and in decreasing
order, are linearly independent and span `U⁺`; and the ordered monomials `f^n` are linearly
independent and span `U⁻`. -/
theorem linearIndependent_pbwMonomial (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) :
    (∀ r : Fin w.length,
      rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) ∧
      rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r)) ∧
    (LinearIndependent k (pbwMonomialE q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w) ∧
      Submodule.span k (Set.range (pbwMonomialE q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
        Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C))) ∧
    (LinearIndependent k (fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
            (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
            n r).reverse.prod) ∧
      Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
            (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
            n r).reverse.prod) =
        Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C))) ∧
    (LinearIndependent k (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w) ∧
      Submodule.span k (Set.range (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
        Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C))) :=
  linearIndependent_pbwMonomial_of_isBraidOp hq
    (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx) (fun i => braid k q hC hq i)
    (isBraidOp_braid hC hq) (braid_E hC hq) (braid_F hC hq) hw

/-- **The PBW bases of a quantized enveloping algebra of finite type.**  In finite type and for
`q` not a root of unity, for every longest word `w` the root vectors `e_r`, `f_r` of `w` are
homogeneous of degrees `γ_r`, `-γ_r`, the ordered monomials `f^n` form a basis of `U⁻`, the
ordered monomials `e^m` a basis of `U⁺`, and the products `f^n * K j * e^m` a basis of `U`. -/
theorem pbw_basis_of_isLongestWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) :
    (∀ r : Fin w.length,
      rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) ∧
      rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r)) ∧
    (∃ b : Module.Basis (Fin w.length → ℕ) k (negPart k q (RootDatum.rootLattice C)),
      ∀ n : Fin w.length → ℕ, (b n : Uq k q (RootDatum.rootLattice C)) =
        pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n) ∧
    (∃ b : Module.Basis (Fin w.length → ℕ) k (posPart k q (RootDatum.rootLattice C)),
      ∀ m : Fin w.length → ℕ, (b m : Uq k q (RootDatum.rootLattice C)) =
        pbwMonomialE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
        (Uq k q (RootDatum.rootLattice C)),
      ∀ (n : Fin w.length → ℕ) (j : I →₀ ℤ) (m : Fin w.length → ℕ), b (n, j, m) =
        pbwMonomialF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n *
        K k q (RootDatum.rootLattice C) j *
        pbwMonomialE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m :=
  pbw_basis_of_isBraidOp hq (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx)
    (fun i => braid k q hC hq i) (isBraidOp_braid hC hq) (braid_E hC hq) (braid_F hC hq) hw

end Uq

end QuantumGroup
