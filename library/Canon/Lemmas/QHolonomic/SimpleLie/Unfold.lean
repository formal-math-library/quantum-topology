/-
The product formula of the R-matrix of a module as a finite sum of tensors of monomial operators.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.SchemeFactors

/-!
# Unfolding the product formula into monomials

The product formula of the R-matrix of a module `ρ` of a quantum group is a product of the
diagonal part and of sums `∑_t c t • E_r^(t) ⊗ F_r^(t)` over the divided powers of root vectors,
and the root vectors are conjugates of the divided powers of the generators by the braid elements
of the module.  When the braid elements and their inverses are sums of monomial operators
(`QuantumGroup.monoOp`), with data that do not depend on the module, the whole product is
represented by a scheme (`QuantumGroup.Scheme`) that does not depend on the module either.

## Main definitions

* `QuantumGroup.tensScheme`: the scheme of `X ⊗ X` for a sum `X` of monomial operators.
* `QuantumGroup.rootScheme`: the scheme of the sum over the divided powers of a root vector.

## Main results

* `QuantumGroup.braidConj_tmul_braidConj`: the tensor of two conjugates by braid elements.
* `QuantumGroup.represents_rootScheme`, `QuantumGroup.isProper_rootScheme`.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

open QHolonomic

section General

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {I : Type*}

/-- The tensor of two conjugates by the braid elements along a word is the conjugate of the
tensor by the tensor squares of the braid elements. -/
theorem braidConj_tmul_braidConj (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (w : List I)
    (x y : A) :
    braidConj v e f P w x ⊗ₜ[k] braidConj v e f P w y =
      (w.map fun i => braidElt (v i) (e i) (f i) (coordProj P i) ⊗ₜ[k]
          braidElt (v i) (e i) (f i) (coordProj P i)).prod * (x ⊗ₜ[k] y) *
        (w.reverse.map fun i => braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) ⊗ₜ[k]
          braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n)).prod := by
  induction w with
  | nil => simp [braidConj]
  | cons i w ih =>
    have h1 : braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
        braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) := rfl
    have h2 : braidConj v e f P (i :: w) y = braidElt (v i) (e i) (f i) (coordProj P i) *
        braidConj v e f P w y * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) := rfl
    rw [h1, h2, ← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul, ih,
      List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    simp only [mul_assoc]

/-- The sum over `t` of the tensors of the conjugates of two families is the conjugate of the sum
of the tensors, when only finitely many of the tensors are not zero. -/
theorem finsum_smul_braidConj_tmul_braidConj (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A)
    (w : List I) (c : ℕ → k) (x y : ℕ → A)
    (hfin : (Function.support fun t => c t • (x t ⊗ₜ[k] y t)).Finite) :
    ∑ᶠ t, c t • (braidConj v e f P w (x t) ⊗ₜ[k] braidConj v e f P w (y t)) =
      (w.map fun i => braidElt (v i) (e i) (f i) (coordProj P i) ⊗ₜ[k]
          braidElt (v i) (e i) (f i) (coordProj P i)).prod *
        ((∑ᶠ t, c t • (x t ⊗ₜ[k] y t)) *
          (w.reverse.map fun i => braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) ⊗ₜ[k]
            braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n)).prod) := by
  rw [finsum_mul' _ _ hfin, mul_finsum']
  · refine finsum_congr fun t => ?_
    rw [braidConj_tmul_braidConj, smul_mul_assoc, mul_smul_comm, mul_assoc]
  · refine hfin.subset fun t ht h0 => ht ?_
    have h0' : c t • (x t ⊗ₜ[k] y t) = 0 := h0
    change c t • (x t ⊗ₜ[k] y t) * _ = 0
    rw [h0', zero_mul]

end General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The scheme of the tensor square `X ⊗ X` of a sum `X` of monomial operators with three
parameters. -/
def tensScheme (g : (I ⊕ Fin 3 → ℤ) → K) (w : PWord I (Fin 3)) : Scheme I K :=
  (Scheme.left (Fin 3) g w).mul C (Scheme.right (Fin 3) g w)

/-- The scheme of the sum over the divided powers of a root vector: the root vector is the
conjugate of the generators of the index `i` by the braid elements along the word `w`; the braid
element of an index `j` has the scalar function `gT j` and the word `wT j`, and its inverse has
`gT' j` and `wT' j`; the scalar function of the sum is `u`. -/
def rootScheme (gT gT' : I → (I ⊕ Fin 3 → ℤ) → K) (wT wT' : I → PWord I (Fin 3)) (w : List I)
    (i : I) (u : ℤ → K) : Scheme I K :=
  (Scheme.prod C (w.map fun j => tensScheme C (gT j) (wT j))).mul C
    ((Scheme.theta i u).mul C (Scheme.prod C (w.reverse.map fun j => tensScheme C (gT' j) (wT' j))))

variable {C}

/-- The scheme `tensScheme` represents the tensor square of the sum of the monomial operators. -/
theorem represents_tensScheme (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {g : (I ⊕ Fin 3 → ℤ) → K} {w : PWord I (Fin 3)}
    {X : Matrix ι ι K} (hfin : (Function.support (monoOp C s ρ g w)).Finite)
    (hX : X = ∑ᶠ κ, monoOp C s ρ g w κ) : (tensScheme C g w).Represents C s ρ (X ⊗ₜ[K] X) := by
  have h := (Scheme.represents_left hq hW hfin hX).mul hq hW (Scheme.represents_right hq hW hfin hX)
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h

/-- The scheme `tensScheme` is proper when the scalar function is `q`-proper and the exponents of
the word are affine forms. -/
theorem isProper_tensScheme {g : (I ⊕ Fin 3 → ℤ) → K} {w : PWord I (Fin 3)} (hg : IsQProper s g)
    (hw : w.IsAff) : (tensScheme C g w).IsProper s :=
  (Scheme.isProper_left hg hw).mul (Scheme.isProper_right hg hw)

/-- The product of the schemes of a list represents the product of the elements of the list. -/
theorem Scheme.represents_prod_map (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {α : Type*} (f : α → Scheme I K)
    (X : α → Matrix ι ι K ⊗[K] Matrix ι ι K) (h : ∀ a, (f a).Represents C s ρ (X a))
    (l : List α) : (Scheme.prod C (l.map f)).Represents C s ρ (l.map X).prod := by
  refine Scheme.represents_prod hq hW ?_
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (h a) ih

/-- The scheme `rootScheme` represents the sum over the divided powers of the root vector. -/
theorem represents_rootScheme (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {gT gT' : I → (I ⊕ Fin 3 → ℤ) → K}
    {wT wT' : I → PWord I (Fin 3)}
    (hT : ∀ j, (Function.support (monoOp C s ρ (gT j) (wT j))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d j) (eDiv C s ρ j) (fDiv C s ρ j)
        (coordProj (weightProj C s ρ) j) = ∑ᶠ κ, monoOp C s ρ (gT j) (wT j) κ)
    (hT' : ∀ j, (Function.support (monoOp C s ρ (gT' j) (wT' j))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d j)⁻¹ (fDiv C s ρ j) (eDiv C s ρ j)
        (fun n => coordProj (weightProj C s ρ) j (-n)) = ∑ᶠ κ, monoOp C s ρ (gT' j) (wT' j) κ)
    (w : List I) (i : I) (c : ℕ → K) :
    (rootScheme C gT gT' wT wT' w i fun z : ℤ => if 0 ≤ z then c z.toNat else 0).Represents C s ρ
      (∑ᶠ t : ℕ, c t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
            (eDiv C s ρ i t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
            (fDiv C s ρ i t))) := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  have hfin : (Function.support fun t =>
      c t • (eDiv C s ρ i t ⊗ₜ[K] fDiv C s ρ i t)).Finite := by
    refine (Set.finite_lt_nat N).subset fun t ht => ?_
    by_contra hlt
    refine ht ?_
    have h0 : eDiv C s ρ i t = 0 := (hN i t (not_lt.1 hlt)).1
    change c t • (eDiv C s ρ i t ⊗ₜ[K] fDiv C s ρ i t) = 0
    rw [h0, TensorProduct.zero_tmul, smul_zero]
  rw [finsum_smul_braidConj_tmul_braidConj _ _ _ _ _ _ _ _ hfin]
  refine (Scheme.represents_prod_map hq hW _ _ (fun j => ?_) w).mul hq hW
    ((Scheme.represents_theta hq hW i c).mul hq hW
      (Scheme.represents_prod_map hq hW _ _ (fun j => ?_) w.reverse))
  · exact represents_tensScheme hq hW (hT j).1 (hT j).2
  · exact represents_tensScheme hq hW (hT' j).1 (hT' j).2

/-- The scheme `rootScheme` is proper when its ingredients are. -/
theorem isProper_rootScheme {gT gT' : I → (I ⊕ Fin 3 → ℤ) → K} {wT wT' : I → PWord I (Fin 3)}
    (hg : ∀ j, IsQProper s (gT j)) (hg' : ∀ j, IsQProper s (gT' j)) (hw : ∀ j, (wT j).IsAff)
    (hw' : ∀ j, (wT' j).IsAff) (w : List I) (i : I) {u : ℤ → K} (hu : IsQProperOne s u) :
    (rootScheme C gT gT' wT wT' w i u).IsProper s := by
  refine (Scheme.isProper_prod fun S hS => ?_).mul
    ((Scheme.isProper_theta i hu).mul (Scheme.isProper_prod fun S hS => ?_))
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact isProper_tensScheme (hg j) (hw j)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact isProper_tensScheme (hg' j) (hw' j)

end QuantumGroup

end
