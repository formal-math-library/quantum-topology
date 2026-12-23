/-
Rings of polynomials that are symmetric in blocks of variables.
-/
import Canon.Lemmas.Soergel.Singular.Hochschild.Generators
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Rings of partially symmetric polynomials

For polynomials in `a + b` roots, the ring of those that are symmetric in three consecutive blocks
of roots is the polynomial ring in the elementary symmetric polynomials of the blocks, and it
contains the ring of those that are symmetric in the first block and in all other roots.

The bimodules of a crossing are tensor products of these rings.

## Main results

* `Soergel.PartiallySymmetric.exists_algHom_threeBlocks`, `algHom_threeBlocks_ext`: algebra maps out
  of the ring are three monic polynomials.
* `Soergel.PartiallySymmetric.coeff_mul_blockSym`: the second and third polynomial multiply to that
  of the roots outside the first block.
* `Soergel.PartiallySymmetric.exists_algEquiv_tensor`: how to recognise a tensor product of rings.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.PartiallySymmetric

open Singular

section Blocks

variable {k : Type} [CommRing k] {N n : ℕ} (c : Fin N → Fin n)

/-- A coefficient of the polynomial whose roots are the variables of one block: an elementary
symmetric polynomial of the block, up to sign. -/
def blockSym (s : Fin n) (r : ℕ) : blockInvariants k c :=
  ⟨(blockPoly k c s).coeff r,
    blockVar_mem_blockInvariants (μ := fun _ => r + 1) c ⟨s, ⟨r, r.lt_succ_self⟩⟩⟩

/-- The polynomial of a block has its coefficients among the symmetric polynomials. -/
theorem exists_map_val_eq (s : Fin n) : ∃ P : (blockInvariants k c)[X],
    P.map (blockInvariants k c).val.toRingHom = blockPoly k c s ∧
      ∀ r, P.coeff r = blockSym c s r := by
  obtain ⟨P, hP⟩ : blockPoly k c s ∈ lifts (blockInvariants k c).val.toRingHom :=
    (lifts_iff_coeff_lifts _).mpr fun r => ⟨blockSym c s r, rfl⟩
  exact ⟨P, hP, fun r => Subtype.ext
    ((coeff_map (blockInvariants k c).val.toRingHom r).symm.trans (congrArg (coeff · r) hP))⟩

variable {c} {μ : Fin n → ℕ} (hμ : ∀ s, (Finset.univ.filter fun p => c p = s).card = μ s)
include hμ

/-- The polynomial of a block is monic of the size of the block. -/
theorem hasTop_blockPoly (s : Fin n) : HasTop (μ s) (blockPoly k c s) := by
  rcases subsingleton_or_nontrivial k with h | h
  · exact ⟨by rw [natDegree_of_subsingleton]; exact Nat.zero_le _, Subsingleton.elim _ _⟩
  have hd : (blockPoly k c s).natDegree = μ s := by
    rw [blockPoly, natDegree_finsetProd_X_sub_C_eq_card, hμ]
  exact ⟨hd.le, hd ▸ (monic_blockPoly k c s).coeff_natDegree⟩

variable [IsDomain k] {T : Type*} [CommRing T] [Algebra k T]

/-- The polynomial ring in the elementary symmetric polynomials of the blocks is the ring of the
polynomials symmetric in blocks. -/
def symEquiv : MvPolynomial (ColourVar μ) k ≃ₐ[k] blockInvariants k c :=
  AlgEquiv.ofBijective
    ((MvPolynomial.aeval (blockVar k c μ)).codRestrict _ fun g => by
      have h : (MvPolynomial.aeval (R := k) (blockVar k c μ)).range ≤ blockInvariants k c := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact Algebra.adjoin_le (Set.range_subset_iff.2 (blockVar_mem_blockInvariants c))
      exact h ⟨g, rfl⟩)
    ⟨fun _ _ h => aeval_blockVar_injective c hμ (congrArg Subtype.val h),
      fun ⟨_, hf⟩ => (exists_aeval_blockVar_eq c hμ hf).imp fun _ h => Subtype.ext h⟩

/-- A variable becomes an elementary symmetric polynomial. -/
theorem symEquiv_X (s : Fin n) (r : Fin (μ s)) :
    symEquiv hμ (MvPolynomial.X ⟨s, r⟩) = blockSym (k := k) c s r :=
  Subtype.ext (MvPolynomial.aeval_X _ _)

/-- Algebra maps out of the polynomials symmetric in blocks that agree on the elementary symmetric
polynomials are equal. -/
theorem algHom_blockInvariants_ext {φ ψ : blockInvariants k c →ₐ[k] T}
    (h : ∀ s (r : Fin (μ s)), φ (blockSym c s r) = ψ (blockSym c s r)) : φ = ψ := by
  have he : φ.comp (symEquiv hμ).toAlgHom = ψ.comp (symEquiv hμ).toAlgHom :=
    MvPolynomial.algHom_ext fun ⟨s, r⟩ => (congrArg φ (symEquiv_X hμ s r)).trans
      ((h s r).trans (congrArg ψ (symEquiv_X hμ s r)).symm)
  refine AlgHom.ext fun f => ?_
  obtain ⟨g, rfl⟩ := (symEquiv hμ).surjective f
  exact AlgHom.congr_fun he g

/-- Elements of an algebra, one for each elementary symmetric polynomial, are their values under an
algebra map. -/
theorem exists_algHom_blockInvariants (P : ∀ s, Fin (μ s) → T) :
    ∃ φ : blockInvariants k c →ₐ[k] T, ∀ s (r : Fin (μ s)), φ (blockSym c s r) = P s r :=
  ⟨(MvPolynomial.aeval fun x : ColourVar μ => P x.1 x.2).comp (symEquiv hμ).symm.toAlgHom,
    fun s r => (congrArg _ ((symEquiv hμ).symm_apply_eq.mpr (symEquiv_X hμ s r).symm)).trans
      (MvPolynomial.aeval_X _ _)⟩

end Blocks

variable (k : Type) [CommRing k] (a b i : ℕ)

/-- The `a + b` roots in three blocks: the first `i`, the following ones up to the `m`-th, and
the others. -/
def threeBlocks (m : ℕ) (p : Fin (a + b)) : Fin 3 :=
  if (p : ℕ) < i then 0 else if (p : ℕ) < m then 1 else 2

/-- The `a + b` roots in two blocks: the first `i` and the others. -/
def twoBlocks (p : Fin (a + b)) : Fin 2 := if (p : ℕ) < i then 0 else 1

/-- The ring `R_{i, m-i, a+b-m}` of the polynomials in `a + b` roots that are symmetric in the
first `i`, in the following `m - i` and in the others. -/
abbrev ThreeSymmetric (m : ℕ) : Type := blockInvariants k (threeBlocks a b i m)

/-- The ring `R_{i, a+b-i}` of the polynomials in `a + b` roots that are symmetric in the first `i`
and in the others. -/
abbrev TwoSymmetric : Type := blockInvariants k (twoBlocks a b i)

/-- What is symmetric in all roots outside the first block is symmetric in both other blocks. -/
theorem twoSymmetric_le (m : ℕ) :
    blockInvariants k (twoBlocks a b i) ≤ blockInvariants k (threeBlocks a b i m) := by
  intro f hf p q h
  refine hf p q ?_
  unfold threeBlocks at h
  unfold twoBlocks
  split_ifs at h ⊢ <;> first | rfl | (exfalso; revert h; decide)

variable {a b i}

/-- The sizes of the three blocks. -/
theorem card_threeBlocks {m : ℕ} (hm : i ≤ m) (hm' : m ≤ a + b) (s : Fin 3) :
    (Finset.univ.filter fun p => threeBlocks a b i m p = s).card = ![i, m - i, a + b - m] s := by
  have hlt : ∀ j ≤ a + b, (Finset.univ.filter fun p : Fin (a + b) => (p : ℕ) < j).card = j :=
    fun j hj => by rw [Fin.card_filter_val_lt]; omega
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin (a + b) => (p : ℕ) < m) (fun p => (p : ℕ) < i)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (a + b)))) (fun p => (p : ℕ) < m)
  have h0 : (Finset.univ.filter fun p : Fin (a + b) => (p : ℕ) < m ∧ (p : ℕ) < i) =
      Finset.univ.filter fun p : Fin (a + b) => (p : ℕ) < i :=
    Finset.filter_congr fun p _ => by omega
  rw [Finset.filter_filter, Finset.filter_filter, hlt m hm', h0, hlt i (by omega)] at h1
  rw [hlt m hm', Finset.card_univ, Fintype.card_fin] at h2
  fin_cases s
  · refine Eq.trans (congrArg _ (Finset.filter_congr fun p _ => ?_)) (hlt i (hm.trans hm'))
    unfold threeBlocks
    split_ifs <;> simp [*]
  · refine Eq.trans (congrArg _ (Finset.filter_congr fun p _ => ?_)) (Nat.eq_sub_of_add_eq' h1)
    unfold threeBlocks
    split_ifs <;> simp [*]
  · refine Eq.trans (congrArg _ (Finset.filter_congr fun p _ => ?_)) (Nat.eq_sub_of_add_eq' h2)
    unfold threeBlocks
    split_ifs <;> simp [*]
    omega

/-- The sizes of the two blocks. -/
theorem card_twoBlocks (hi : i ≤ a + b) (s : Fin 2) :
    (Finset.univ.filter fun p => twoBlocks a b i p = s).card = ![i, a + b - i] s := by
  have h0 : (Finset.univ.filter fun p : Fin (a + b) => (p : ℕ) < i).card = i := by
    rw [Fin.card_filter_val_lt]
    omega
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (a + b)))) (fun p => (p : ℕ) < i)
  rw [h0, Finset.card_univ, Fintype.card_fin] at h1
  fin_cases s
  · refine Eq.trans (congrArg _ (Finset.filter_congr fun p _ => ?_)) h0
    unfold twoBlocks
    split_ifs <;> simp [*]
  · refine Eq.trans (congrArg _ (Finset.filter_congr fun p _ => ?_)) (Nat.eq_sub_of_add_eq' h1)
    unfold twoBlocks
    split_ifs <;> simp [*]

/-- The first block is the same. -/
theorem blockPoly_twoBlocks_zero (m : ℕ) :
    blockPoly k (twoBlocks a b i) 0 = blockPoly k (threeBlocks a b i m) 0 := by
  refine Finset.prod_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  unfold twoBlocks threeBlocks
  split_ifs <;> simp

/-- The roots outside the first block are those of the two other blocks. -/
theorem blockPoly_twoBlocks_one (m : ℕ) :
    blockPoly k (twoBlocks a b i) 1 =
      blockPoly k (threeBlocks a b i m) 1 * blockPoly k (threeBlocks a b i m) 2 := by
  rw [blockPoly, blockPoly, blockPoly, ← Finset.prod_union]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    unfold twoBlocks threeBlocks
    split_ifs <;> simp
  · exact Finset.disjoint_filter.mpr fun p _ h h' => by simp [h] at h'

/-- The elementary symmetric polynomials of the first block. -/
theorem inclusion_blockSym_zero (m t : ℕ) :
    Subalgebra.inclusion (twoSymmetric_le k a b i m) (blockSym _ 0 t) = blockSym _ 0 t :=
  Subtype.ext (congrArg (coeff · t) (blockPoly_twoBlocks_zero k m))

/-- A coefficient of the polynomial of the roots outside the first block, in terms of the two
blocks that they form. -/
theorem coeff_mul_blockSym {T : Type*} [CommRing T] {m n : ℕ} (hm : i ≤ m) (hm' : m ≤ a + b)
    (hn : n = a + b - m) (φ : ThreeSymmetric k a b i m →+* T) (r : ℕ) :
    (monicOf (fun t : Fin (m - i) => φ (blockSym _ 1 t)) *
        monicOf (fun t : Fin n => φ (blockSym _ 2 t))).coeff r =
      φ (Subalgebra.inclusion (twoSymmetric_le k a b i m) (blockSym _ 1 r)) := by
  subst hn
  obtain ⟨P, hP, hP'⟩ := exists_map_val_eq (k := k) (threeBlocks a b i m) 1
  obtain ⟨Q, hQ, hQ'⟩ := exists_map_val_eq (k := k) (threeBlocks a b i m) 2
  have htop : ∀ {R : (ThreeSymmetric k a b i m)[X]} {s : Fin 3},
      R.map (blockInvariants k (threeBlocks a b i m)).val.toRingHom = blockPoly k _ s →
        HasTop (![i, m - i, a + b - m] s) R := fun {R s} h => by
    have hB := hasTop_blockPoly (k := k) (card_threeBlocks hm hm') s
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun t ht => Subtype.ext ?_, Subtype.ext ?_⟩
    · exact (coeff_map _ _).symm.trans ((congrArg (coeff · t) h).trans
        (coeff_eq_zero_of_natDegree_lt (hB.1.trans_lt ht)))
    · exact (coeff_map _ _).symm.trans ((congrArg (coeff · _) h).trans hB.2)
  have h1 : monicOf (fun t : Fin (m - i) => φ (blockSym _ 1 t)) = P.map φ := by
    simp only [← hP', ← coeff_map]
    exact monicOf_coeff ((htop hP).map φ)
  have h2 : monicOf (fun t : Fin (a + b - m) => φ (blockSym _ 2 t)) = Q.map φ := by
    simp only [← hQ', ← coeff_map]
    exact monicOf_coeff ((htop hQ).map φ)
  rw [h1, h2, ← Polynomial.map_mul, coeff_map]
  refine congrArg φ (Subtype.ext ?_)
  refine Eq.trans ?_ (congrArg (coeff · r) (blockPoly_twoBlocks_one k m)).symm
  rw [← hP, ← hQ, ← Polynomial.map_mul, coeff_map]
  rfl

/-- Algebra maps from the two rings of partially symmetric polynomials agree on the common ring
when they take the polynomials of the blocks to polynomials with the same products. -/
theorem inclusion_eq_inclusion [IsDomain k] {T : Type*} [CommRing T] [Algebra k T] {m m' n n' : ℕ}
    (hm : i ≤ m) (hm' : i ≤ m') (hn : m + n = a + b) (hn' : m' + n' = a + b)
    (φ : ThreeSymmetric k a b i m →ₐ[k] T) (ψ : ThreeSymmetric k a b i m' →ₐ[k] T)
    (h0 : ∀ t : Fin i, φ (blockSym _ 0 t) = ψ (blockSym _ 0 t))
    (h1 : monicOf (fun t : Fin (m - i) => φ (blockSym _ 1 t)) *
        monicOf (fun t : Fin n => φ (blockSym _ 2 t)) =
      monicOf (fun t : Fin (m' - i) => ψ (blockSym _ 1 t)) *
        monicOf (fun t : Fin n' => ψ (blockSym _ 2 t))) (u : TwoSymmetric k a b i) :
    φ (Subalgebra.inclusion (twoSymmetric_le k a b i m) u) =
      ψ (Subalgebra.inclusion (twoSymmetric_le k a b i m') u) := by
  have h := algHom_blockInvariants_ext (k := k) (card_twoBlocks (show i ≤ a + b by omega))
    (φ := φ.comp (Subalgebra.inclusion (twoSymmetric_le k a b i m)))
    (ψ := ψ.comp (Subalgebra.inclusion (twoSymmetric_le k a b i m'))) fun s t => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      match s, t with
      | 0, t => rw [inclusion_blockSym_zero, inclusion_blockSym_zero, h0 t]
      | 1, t =>
        have e1 := coeff_mul_blockSym k hm (by omega) (show n = a + b - m by omega) φ.toRingHom t
        have e2 := coeff_mul_blockSym k hm' (by omega) (show n' = a + b - m' by omega)
          ψ.toRingHom t
        exact e1.symm.trans ((congrArg (coeff · (t : ℕ)) h1).trans e2)
  exact AlgHom.congr_fun h u

/-- A ring generated by two others over a common one, out of which compatible maps glue, is their
tensor product. -/
theorem exists_algEquiv_tensor {k U L M S : Type} [CommRing k] [CommRing U] [CommRing L]
    [CommRing M] [CommRing S] [Algebra k L] [Algebra k M] [Algebra k S] [Algebra k U] [Algebra U L]
    [Algebra U M] [IsScalarTower k U L] [IsScalarTower k U M] (l : L →ₐ[k] S) (r : M →ₐ[k] S)
    (hlr : ∀ u : U, l (algebraMap U L u) = r (algebraMap U M u))
    (hex : ∀ (T : Type) [CommRing T] [Algebra k T] (p : L →ₐ[k] T) (q : M →ₐ[k] T),
      (∀ u : U, p (algebraMap U L u) = q (algebraMap U M u)) →
        ∃ φ : S →ₐ[k] T, (∀ x, φ (l x) = p x) ∧ ∀ y, φ (r y) = q y)
    (hext : ∀ φ : S →ₐ[k] S, (∀ x, φ (l x) = l x) → (∀ y, φ (r y) = r y) → ∀ z, φ z = z) :
    ∃ e : S ≃ₐ[k] L ⊗[U] M, (∀ x, e (l x) = x ⊗ₜ 1) ∧ ∀ y, e (r y) = 1 ⊗ₜ y := by
  let : Algebra U S := (l.toRingHom.comp (algebraMap U L)).toAlgebra
  have hk : IsScalarTower k U S := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k S c = l (algebraMap U L (algebraMap k U c))
    rw [← IsScalarTower.algebraMap_apply k U L, AlgHom.commutes]
  let l' : L →ₐ[U] S := { l.toRingHom with commutes' := fun u => rfl }
  let r' : M →ₐ[U] S := { r.toRingHom with commutes' := fun u => (hlr u).symm }
  let ψ : L ⊗[U] M →ₐ[U] S := Algebra.TensorProduct.lift l' r' fun _ _ => Commute.all _ _
  obtain ⟨φ, hφl, hφr⟩ := hex (L ⊗[U] M)
    ((Algebra.TensorProduct.includeLeft : L →ₐ[U] L ⊗[U] M).restrictScalars k)
    ((Algebra.TensorProduct.includeRight : M →ₐ[U] L ⊗[U] M).restrictScalars k)
    fun u => Algebra.TensorProduct.tmul_one_eq_one_tmul u
  have hψφ : ∀ z, ψ (φ z) = z := hext ((ψ.restrictScalars k).comp φ)
    (fun x => by
      change ψ (φ (l x)) = _
      rw [hφl]
      exact (Algebra.TensorProduct.lift_tmul l' r' _ _ _).trans (by simp [l']))
    (fun y => by
      change ψ (φ (r y)) = _
      rw [hφr]
      exact (Algebra.TensorProduct.lift_tmul l' r' _ _ _).trans (by simp [r']))
  have hφψ : ∀ t, φ (ψ t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have h1 : ψ (x ⊗ₜ y) = l x * r y := Algebra.TensorProduct.lift_tmul l' r' _ _ _
      rw [h1, map_mul, hφl, hφr]
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by simp)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨AlgEquiv.ofBijective φ ⟨fun x y h => by rw [← hψφ x, h, hψφ], fun t => ⟨ψ t, hφψ t⟩⟩,
    hφl, hφr⟩

/-- Algebra maps out of the ring of the three blocks are given by three monic polynomials. -/
theorem exists_algHom_threeBlocks [IsDomain k] {T : Type*} [CommRing T] [Algebra k T] {m n : ℕ}
    (hm : i ≤ m) (hn : m + n = a + b) (Y : Fin i → T) (A : Fin (m - i) → T) (B : Fin n → T) :
    ∃ φ : ThreeSymmetric k a b i m →ₐ[k] T, (∀ t : Fin i, φ (blockSym _ 0 t) = Y t) ∧
      (∀ t : Fin (m - i), φ (blockSym _ 1 t) = A t) ∧ ∀ t : Fin n, φ (blockSym _ 2 t) = B t := by
  have hm' : m ≤ a + b := hn ▸ Nat.le_add_right m n
  obtain rfl : n = a + b - m := by omega
  obtain ⟨φ, hφ⟩ := exists_algHom_blockInvariants (k := k) (card_threeBlocks hm hm') fun s =>
    match s with
    | 0 => Y
    | 1 => A
    | 2 => B
  exact ⟨φ, hφ 0, hφ 1, hφ 2⟩

/-- Two algebra maps out of the ring of the three blocks are equal if they agree on the elementary
symmetric polynomials of the blocks. -/
theorem algHom_threeBlocks_ext [IsDomain k] {T : Type*} [CommRing T] [Algebra k T] {m n : ℕ}
    (hm : i ≤ m) (hn : m + n = a + b) {φ ψ : ThreeSymmetric k a b i m →ₐ[k] T}
    (h0 : ∀ t : Fin i, φ (blockSym _ 0 t) = ψ (blockSym _ 0 t))
    (h1 : ∀ t : Fin (m - i), φ (blockSym _ 1 t) = ψ (blockSym _ 1 t))
    (h2 : ∀ t : Fin n, φ (blockSym _ 2 t) = ψ (blockSym _ 2 t)) : φ = ψ := by
  have hm' : m ≤ a + b := hn ▸ Nat.le_add_right m n
  obtain rfl : n = a + b - m := by omega
  refine algHom_blockInvariants_ext (card_threeBlocks hm hm') fun s t => ?_
  match s, t with
  | 0, t => exact h0 t
  | 1, t => exact h1 t
  | 2, t => exact h2 t

end Soergel.PartiallySymmetric

end
