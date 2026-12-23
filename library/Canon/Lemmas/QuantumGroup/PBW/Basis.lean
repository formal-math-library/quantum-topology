/-
The PBW bases of a quantized enveloping algebra from one step of the braid operators.
-/
import Canon.Lemmas.QuantumGroup.PBW.Assembly
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat
import Canon.Lemmas.QuantumGroup.PBW.Chevalley
import Canon.Lemmas.QuantumGroup.PBW.Step
import Canon.Lemmas.QuantumGroup.PBW.SuffixInduction

/-!
# The PBW bases from one step of the braid operators

Let `T i` be algebra endomorphisms of the quantized enveloping algebra `U` of the root lattice
datum with the values of Lusztig's braid operators on the generators.  This file reduces the
Poincaré–Birkhoff–Witt theorem for a longest word to one step of the induction over the word
(`Uq.linearIndependent_pbwMonomial_of_braid`, `Uq.pbw_basis_of_braid`): a class of subspaces of
`U⁺`, closed under multiplication, containing the line of `1`, such that for `B` in the class
without nonzero elements of degree `α_i` the maps `(b_n) ↦ ∑ E_i ^ n * T_i b_n` and
`(b_n) ↦ ∑ T_i b_n * E_i ^ n` are injective with the same range, again in the class.  The root
vectors are then homogeneous, the ordered monomials in the `E_γ` form a basis of `U⁺`, those in
the `F_γ` a basis of `U⁻` (by the Chevalley involution), and their products with the `K μ` a
basis of `U` (by the triangular decomposition).

For braid operators in the sense of `Uq.IsBraidOp` the subspaces of the derivation-stable
subalgebras are such a class (`Uq.IsDerStableSubmodule.step`), whence the theorem for them
(`Uq.linearIndependent_pbwMonomial_of_isBraidOp`, `Uq.pbw_basis_of_isBraidOp`).
-/

namespace QuantumGroup

namespace Uq

open OrderedMonomial

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- **The ordered monomials from one step of the braid operators.**  Let `q` be not a root of
unity and let `T i` be algebra endomorphisms of `U_q(𝔤)` with the values `braidE`, `braidF` of
the braid operators on the generators `E j`, `F j`, and `T i (K μ) = K (s_i μ)`.  Let `Nice` be
a class of subspaces of `U⁺`, closed under multiplication, containing the line of `1`, such that
for `B` in the class without nonzero elements of degree `α_i` the maps
`(b_n) ↦ ∑ E_i ^ n * T_i b_n` and `(b_n) ↦ ∑ T_i b_n * E_i ^ n` on finitely supported families in
`B` are injective with the same range, again in the class.  Then for every longest word `w` the
root vectors `e_r`, `f_r` of `w` are homogeneous of degrees `γ_r`, `-γ_r`; the ordered monomials
in the `e_r`, in increasing and in decreasing order, are linearly independent and span `U⁺`; and
the ordered monomials `f^n` are linearly independent and span `U⁻`. -/
theorem linearIndependent_pbwMonomial_of_braid (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (Nice : Submodule k (Uq k q (RootDatum.rootLattice C)) → Prop)
    (h0 : Nice (Submodule.span k {1}))
    (hle : ∀ B, Nice B → B ≤ Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)))
    (hmul : ∀ B, Nice B → ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B)
    (hstep : ∀ (i : I) (B : Submodule k (Uq k q (RootDatum.rootLattice C))), Nice B →
      (∀ x ∈ B, x ∈ gradedPart k q (RootDatum.rootLattice C) (Finsupp.single i 1) → x = 0) →
      Nice (LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B)) ∧
      LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B) =
        LinearMap.range (stepR (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepL (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepR (E k q (RootDatum.rootLattice C)) T i B))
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
        Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C))) := by
  have hlift := fun (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) =>
    lift_braidSubst hq i (T i) (hE i) (hF i) (hK i) x
  have hgr : ∀ (i : I) (μ : I →₀ ℤ) (x : Uq k q (RootDatum.rootLattice C)),
      x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
        T i x ∈ gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) :=
    fun i μ x hx => map_mem_gradedPart_of_braid i (T i) (hE i) (hF i) (hK i) hx
  obtain ⟨hinc, hdec⟩ := pbwMonomialE_of_braid k q C T hlift hgr Nice h0 hle hmul hstep hw
  exact ⟨fun r => rootVector_mem_gradedPart_of_braid k q C T hlift hgr w r, hinc, hdec,
    linearIndependent_pbwMonomialF_and_span_eq T
      (fun i l => braidChar q C i (Finsupp.single l 1)) hlift
      (fun i l => by rw [hF, hE]; exact braidF_eq_smul_chevalleyHom_braidE i l) hK hgr w
      hdec.1 hdec.2⟩

/-- **The PBW bases from one step of the braid operators.**  In the situation of
`linearIndependent_pbwMonomial_of_braid`, for every longest word `w` the root vectors `e_r`,
`f_r` of `w` are homogeneous of degrees `γ_r`, `-γ_r`, the ordered monomials `f^n` form a basis
of `U⁻`, the ordered monomials `e^m` a basis of `U⁺`, and the products `f^n * K j * e^m` a basis
of `U`. -/
theorem pbw_basis_of_braid (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
    (hK : ∀ i μ, T i (K k q (RootDatum.rootLattice C) μ) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ))
    (Nice : Submodule k (Uq k q (RootDatum.rootLattice C)) → Prop)
    (h0 : Nice (Submodule.span k {1}))
    (hle : ∀ B, Nice B → B ≤ Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)))
    (hmul : ∀ B, Nice B → ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B)
    (hstep : ∀ (i : I) (B : Submodule k (Uq k q (RootDatum.rootLattice C))), Nice B →
      (∀ x ∈ B, x ∈ gradedPart k q (RootDatum.rootLattice C) (Finsupp.single i 1) → x = 0) →
      Nice (LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B)) ∧
      LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B) =
        LinearMap.range (stepR (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepL (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepR (E k q (RootDatum.rootLattice C)) T i B))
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
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m := by
  obtain ⟨hdeg, ⟨he, hes⟩, -, hf, hfs⟩ :=
    linearIndependent_pbwMonomial_of_braid k q C hq T hE hF hK Nice h0 hle hmul hstep hw
  exact ⟨hdeg, exists_basis_pbwMonomial k q C w he hes hf hfs⟩

variable {k q C}

/-- **The ordered monomials from the braid operators.**  Let `q` be not a root of unity, let the
radical of the form on words be killed in `U⁺`, and let `T i` be braid operators of `U_q(𝔤)`
with the values `braidE`, `braidF` on the generators `E j`, `F j`.  Then for every longest word
`w` the root vectors `e_r`, `f_r` of `w` are homogeneous of degrees `γ_r`, `-γ_r`; the ordered
monomials in the `e_r`, in increasing and in decreasing order, are linearly independent and span
`U⁺`; and the ordered monomials `f^n` are linearly independent and span `U⁻`. -/
theorem linearIndependent_pbwMonomial_of_isBraidOp (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
    (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hT : ∀ i, IsBraidOp q C (T i) i)
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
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
  linearIndependent_pbwMonomial_of_braid k q C hq (fun i => (T i : _ →ₐ[k] _)) hE hF
    (fun i => (hT i).map_K) (IsDerStableSubmodule q C) (isDerStableSubmodule_span_one hq hrad)
    (fun _ h => h.le_posPart) (fun _ h _ hx _ hy => h.mul_mem hx hy)
    (fun i _ h hi => h.step hq hrad _ i (T i) (fun _ => rfl) (hT i) hi) hw

/-- **The PBW bases from the braid operators.**  Let `q` be not a root of unity, let the radical
of the form on words be killed in `U⁺`, and let `T i` be braid operators of `U_q(𝔤)` with the
values `braidE`, `braidF` on the generators `E j`, `F j`.  Then for every longest word `w` the
root vectors `e_r`, `f_r` of `w` are homogeneous of degrees `γ_r`, `-γ_r`, the ordered monomials
`f^n` form a basis of `U⁻`, the ordered monomials `e^m` a basis of `U⁺`, and the products
`f^n * K j * e^m` a basis of `U`. -/
theorem pbw_basis_of_isBraidOp (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
    (T : I → Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
    (hT : ∀ i, IsBraidOp q C (T i) i)
    (hE : ∀ i j, T i (E k q (RootDatum.rootLattice C) j) = braidE k q C i j)
    (hF : ∀ i j, T i (F k q (RootDatum.rootLattice C) j) = braidF k q C i j)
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
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m := by
  obtain ⟨hdeg, ⟨he, hes⟩, -, hf, hfs⟩ :=
    linearIndependent_pbwMonomial_of_isBraidOp hq hrad T hT hE hF hw
  exact ⟨hdeg, exists_basis_pbwMonomial k q C w he hes hf hfs⟩

end Uq

end QuantumGroup
