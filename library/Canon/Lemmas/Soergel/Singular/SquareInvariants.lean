/-
The bimodule of a crossing as a tensor product of rings of invariants.
-/
import Canon.Lemmas.Soergel.Singular.PartiallySymmetric

/-!
# The bimodule of a crossing as a tensor product of rings of invariants

Let `R_{i, m-i, a+b-m}` be the ring of the polynomials in `a + b` variables that are invariant under
the permutations of the first `i` variables, of the following `m - i` and of the others, and
`R_{i, a+b-i}` that of the polynomials invariant under the permutations of the first `i` variables
and of the others. The bimodule `M_i` of a crossing of colours `a` and `b` is
`R_{i, a-i, b} ⊗ R_{i, b-i, a}` over `R_{i, a+b-i}`.

## Main results

* `Soergel.Singular.mem_blockInvariants_iff`: what is symmetric in blocks is invariant under the
  permutations that keep the blocks.
* `Soergel.Singular.SquareRing.nonempty_algEquiv_tensorInvariants`: **`M_i` is the tensor product
  of the rings of invariants.**
* `Soergel.Singular.SquareRing.exists_algEquiv`: the isomorphism on the generators.
-/

noncomputable section

namespace Soergel.Singular

open MvPolynomial PartiallySymmetric TensorProduct

section Invariants

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*} {c : Fin n → ι} {f : MvPolynomial (Fin n) k}

/-- A polynomial is symmetric in the variables of each block exactly when it is invariant under the
permutations of the variables that keep the blocks. -/
theorem mem_blockInvariants_iff :
    f ∈ blockInvariants k c ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ p, c (σ p) = c p) → rename σ f = f := by
  refine ⟨fun hf σ => ?_, fun h p q hpq => h _ fun r => ?_⟩
  · induction hN : σ.support.card using Nat.strong_induction_on generalizing σ with
    | _ N ih =>
      intro hσ
      by_cases h1 : σ = 1
      · subst h1
        exact rename_id_apply f
      obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra! h
        exact h1 (Equiv.ext h)
      have hτ := ih _ (hN ▸ Equiv.Perm.card_support_swap_mul hx) (Equiv.swap x (σ x) * σ) rfl
        fun p => by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
          split_ifs with h h'
          · rw [hσ x, ← h, hσ p]
          · rw [← hσ x, ← h', hσ p]
          · exact hσ p
      have hs : σ = Equiv.swap x (σ x) * (Equiv.swap x (σ x) * σ) := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [hs, Equiv.Perm.coe_mul, ← rename_rename, hτ]
      exact hf x (σ x) (hσ x).symm
  · rw [Equiv.swap_apply_def]
    split_ifs with h h'
    · rw [h, hpq]
    · rw [h', hpq]
    · rfl

end Invariants

variable (k : Type) [CommRing k] {a b i : ℕ}

/-- The ring `R_{i, m-i, a+b-m}` is an algebra over its subring `R_{i, a+b-i}`. -/
abbrev algebraThreeSymmetric (m : ℕ) :
    Algebra (TwoSymmetric k a b i) (ThreeSymmetric k a b i m) :=
  (Subalgebra.inclusion (twoSymmetric_le k a b i m)).toAlgebra

attribute [local instance] algebraThreeSymmetric

/-- Algebra maps out of `M_i` are the choices of five monic polynomials of degrees `i`, `a - i`,
`b`, `b - i`, `a`, of which the second and third have the same product as the last two. -/
theorem SquareRing.existsUnique_algHom {T : Type*} [CommRing T] [Algebra k T] (Y : Fin i → T)
    (A : Fin (a - i) → T) (B : Fin b → T) (C' : Fin (b - i) → T) (D : Fin a → T)
    (h : monicOf A * monicOf B = monicOf C' * monicOf D) :
    ∃! φ : SquareRing k a b i →ₐ[k] T,
      ∀ g, φ (Ideal.Quotient.mk _ (X g)) =
        Sum.elim Y (Sum.elim A (Sum.elim B (Sum.elim C' D))) g := by
  set v := Sum.elim Y (Sum.elim A (Sum.elim B (Sum.elim C' D)))
  have hle : ∀ f ∈ squareIdeal k a b i, aeval v f = 0 := by
    change squareIdeal k a b i ≤ RingHom.ker (aeval (R := k) v).toRingHom
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← Polynomial.coeff_map]
    simp [squareRelation, freePoly, map_monicOf, v, h]
  refine ⟨Ideal.Quotient.liftₐ _ (aeval v) hle, fun g => (aeval_X v g), fun ψ hψ => ?_⟩
  apply AlgHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ψ.comp (Ideal.Quotient.mkₐ k _) f = aeval v f
  congr 1
  exact algHom_ext fun g => by simpa using hψ g

/-- The isomorphism of `M_i` with the tensor product of the rings `R_{i, a-i, b}` and `R_{i, b-i, a}`
of partially symmetric polynomials over `R_{i, a+b-i}`. The generators are the elementary symmetric
polynomials of the blocks, up to sign: those of the left ring for the common alphabet, the rest of
the first left one and the second left one, and those of the right ring for the rest of the first
right alphabet and the second right one. -/
theorem SquareRing.exists_algEquiv [IsDomain k] (ha : i ≤ a) (hb : i ≤ b) :
    ∃ e : SquareRing k a b i ≃ₐ[k]
        ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b,
      (∀ r : Fin i, e (Ideal.Quotient.mk _ (X (.common r))) = blockSym _ 0 r ⊗ₜ 1) ∧
      (∀ r : Fin (a - i), e (Ideal.Quotient.mk _ (X (.leftFirst r))) = blockSym _ 1 r ⊗ₜ 1) ∧
      (∀ r : Fin b, e (Ideal.Quotient.mk _ (X (.leftSecond r))) = blockSym _ 2 r ⊗ₜ 1) ∧
      (∀ r : Fin (b - i), e (Ideal.Quotient.mk _ (X (.rightFirst r))) = 1 ⊗ₜ blockSym _ 1 r) ∧
      ∀ r : Fin a, e (Ideal.Quotient.mk _ (X (.rightSecond r))) = 1 ⊗ₜ blockSym _ 2 r := by
  have : IsScalarTower k (TwoSymmetric k a b i) (ThreeSymmetric k a b i a) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (TwoSymmetric k a b i) (ThreeSymmetric k a b i b) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x : SquareGen a b i → SquareRing k a b i := fun g => Ideal.Quotient.mk _ (X g)
  obtain ⟨l, hl0, hl1, hl2⟩ := exists_algHom_threeBlocks (k := k) ha rfl
    (fun t => x (.common t)) (fun t => x (.leftFirst t)) (fun t => x (.leftSecond t))
  obtain ⟨r, hr0, hr1, hr2⟩ := exists_algHom_threeBlocks (k := k) hb (Nat.add_comm b a)
    (fun t => x (.common t)) (fun t => x (.rightFirst t)) (fun t => x (.rightSecond t))
  have hlr := inclusion_eq_inclusion k ha hb rfl (Nat.add_comm b a) l r
    (fun t => (hl0 t).trans (hr0 t).symm) (by
      simp only [hl1, hl2, hr1, hr2]
      exact squarePoly_relation k a b i)
  have hex : ∀ (T : Type) [CommRing T] [Algebra k T] (p : ThreeSymmetric k a b i a →ₐ[k] T)
      (q : ThreeSymmetric k a b i b →ₐ[k] T),
      (∀ u : TwoSymmetric k a b i, p (algebraMap _ (ThreeSymmetric k a b i a) u) =
        q (algebraMap _ (ThreeSymmetric k a b i b) u)) →
        ∃ φ : SquareRing k a b i →ₐ[k] T, (∀ x, φ (l x) = p x) ∧ ∀ y, φ (r y) = q y := by
    intro T _ _ p q hpq
    obtain ⟨φ, hφ, -⟩ := SquareRing.existsUnique_algHom k (T := T) (fun t => p (blockSym _ 0 t))
      (fun t => p (blockSym _ 1 t)) (fun t => p (blockSym _ 2 t)) (fun t => q (blockSym _ 1 t))
      (fun t => q (blockSym _ 2 t)) (by
        ext t
        exact (coeff_mul_blockSym k ha (Nat.le_add_right a b) (by omega) p.toRingHom t).trans
          ((hpq _).trans (coeff_mul_blockSym k hb (Nat.le_add_left b a) (by omega)
            q.toRingHom t).symm))
    have h0 : ∀ t : Fin i, p (blockSym _ 0 t) = q (blockSym _ 0 t) := fun t =>
      (congrArg p (inclusion_blockSym_zero k a t)).symm.trans
        ((hpq _).trans (congrArg q (inclusion_blockSym_zero k b t)))
    refine ⟨φ, AlgHom.congr_fun (algHom_threeBlocks_ext k ha rfl (φ := φ.comp l) (ψ := p)
      (fun t => ?_) (fun t => ?_) fun t => ?_), AlgHom.congr_fun (algHom_threeBlocks_ext k hb
        (Nat.add_comm b a) (φ := φ.comp r) (ψ := q) (fun t => ?_) (fun t => ?_) fun t => ?_)⟩
    · exact (congrArg φ (hl0 t)).trans (hφ _)
    · exact (congrArg φ (hl1 t)).trans (hφ _)
    · exact (congrArg φ (hl2 t)).trans (hφ _)
    · exact (congrArg φ (hr0 t)).trans ((hφ _).trans (h0 t))
    · exact (congrArg φ (hr1 t)).trans (hφ _)
    · exact (congrArg φ (hr2 t)).trans (hφ _)
  have hext : ∀ φ : SquareRing k a b i →ₐ[k] SquareRing k a b i, (∀ x, φ (l x) = l x) →
      (∀ y, φ (r y) = r y) → ∀ z, φ z = z := by
    intro φ hl hr
    have hx : ∀ g, φ (x g) = x g := by
      rintro (t | t | t | t | t)
      · rw [← hl0 t, hl]
      · rw [← hl1 t, hl]
      · rw [← hl2 t, hl]
      · rw [← hr1 t, hr]
      · rw [← hr2 t, hr]
    exact AlgHom.congr_fun (Ideal.Quotient.algHom_ext _ (algHom_ext hx) : φ = AlgHom.id k _)
  obtain ⟨e, he, he'⟩ := exists_algEquiv_tensor l r hlr hex hext
  refine ⟨e, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (congrArg e (hl0 t)).symm.trans (he _)
  · exact (congrArg e (hl1 t)).symm.trans (he _)
  · exact (congrArg e (hl2 t)).symm.trans (he _)
  · exact (congrArg e (hr1 t)).symm.trans (he' _)
  · exact (congrArg e (hr2 t)).symm.trans (he' _)

/-- **The bimodule `M_i` is the tensor product of the rings of invariants** `R_{i, a-i, b}` and
`R_{i, b-i, a}` over `R_{i, a+b-i}`. -/
theorem SquareRing.nonempty_algEquiv_tensorInvariants [IsDomain k] (ha : i ≤ a) (hb : i ≤ b) :
    Nonempty (SquareRing k a b i ≃ₐ[k]
      ThreeSymmetric k a b i a ⊗[TwoSymmetric k a b i] ThreeSymmetric k a b i b) :=
  ⟨(SquareRing.exists_algEquiv k ha hb).choose⟩

end Soergel.Singular

end
