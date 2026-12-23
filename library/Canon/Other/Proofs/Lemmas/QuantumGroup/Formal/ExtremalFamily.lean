import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Exchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorRep

/-!
# The separating family of lattice representations

For every dominant weight the lattice in the simple module and its exchanged form, of lowest
weight, give representations of `U_ℏ` whose pairwise tensor products separate the PBW monomials
modulo `ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.LatticeRep.exchange`: the lattice with the roles of `E`, `F` exchanged.
* `Canon.FormalQuantumGroup.MatrixRep.classicalRep`: the constant term of a representation.
* `Canon.FormalQuantumGroup.IsExtremalLattice`: what is used of the lattice of a dominant weight.

## Main statements

* `Canon.FormalQuantumGroup.exists_extremalLattice`
* `Canon.FormalQuantumGroup.linearIndependent_monomials_lattice`
-/

noncomputable section

open scoped TensorProduct
open Finsupp Matrix PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {c : k} {d : I → kˣ}
  {n : ℕ}

namespace MatrixRep

/-- The constant terms of a representation as an action of the symbols on vectors. -/
def classicalAction {a : I → I → ℤ} (φ : MatrixRep a d n) :
    Free I k →ₐ[k] Module.End k (Fin n → k) where
  __ := (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toAlgHom.toRingHom.comp
    ((constantCoeff (R := Matrix (Fin n) (Fin n) k)).comp φ.action.toRingHom)
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The value of `classicalAction`. -/
theorem classicalAction_apply {a : I → I → ℤ} (φ : MatrixRep a d n) (x : Free I k)
    (u : Fin n → k) : φ.classicalAction x u = (coeff 0 (φ.action x)).mulVec u := by
  simp [classicalAction, coeff_zero_eq_constantCoeff_apply]

/-- The constant term of a representation, as a representation of the classical limit. -/
def classicalRep {a : I → I → ℤ} (φ : MatrixRep a d n) :
    Classical a k →ₐ[k] Module.End k (Fin n → k) :=
  Classical.lift φ.classicalAction fun x y h ↦ by
    obtain ⟨r, hr, hr0⟩ := Classical.exists_rel_constantCoeff (d := d) h
    refine LinearMap.ext fun u ↦ ?_
    have h0 := congrArg (coeff 0) (φ.rel r hr)
    rw [HAdic.coeff_zero_extend, coeff_zero_eq_constantCoeff_apply r, hr0, map_sub, map_sub,
      map_zero, sub_eq_zero] at h0
    rw [classicalAction_apply, classicalAction_apply, h0]

/-- The classical representation on the class of an element of the free algebra. -/
theorem classicalRep_mk {a : I → I → ℤ} (φ : MatrixRep a d n) (x : Free I k) (u : Fin n → k) :
    φ.classicalRep (Classical.mk a k x) u = (coeff 0 (φ.action x)).mulVec u := by
  rw [classicalRep, Classical.lift_mk, classicalAction_apply]

end MatrixRep

namespace LatticeRep

/-- A lattice representation composed with the exchange of the `E i` and the `F i`; its weights
are the opposite ones. -/
def exchange (Λ : LatticeRep D c d n) : LatticeRep D c d n where
  toMatrixRep := Λ.toMatrixRep.exchange
  weight a := -Λ.weight a
  rep := Λ.rep.comp (QuantumGroup.flipHom D.rootLattice (laurentParam c))
  action_H i := by
    simp [Λ.action_H, ← Matrix.diagonal_neg]
  rep_E i := by simp [Λ.rep_F]
  rep_F i := by simp [Λ.rep_E]
  rep_K γ := by
    rw [AlgHom.comp_apply, QuantumGroup.flipHom_K, Λ.rep_K]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [show D.weightPairing (Λ.weight a) (-γ) = D.weightPairing (-Λ.weight a) γ by
      simp [CartanDatum.weightPairing, Finsupp.linearCombination_apply, Finsupp.sum]]

/-- The `H i` act diagonally on the classical representation. -/
theorem classicalRep_H (Λ : LatticeRep D c d n) (i : I) (u : Fin n → k) (t : Fin n) :
    Λ.toMatrixRep.classicalRep (Classical.H D.a k i) u t = (Λ.weight t i : k) * u t := by
  rw [Classical.H, MatrixRep.classicalRep_mk, Λ.action_H, coeff_zero_C, mulVec_diagonal]

/-- A coordinate vector from which words in the `F i` span at `ℏ = 0` generates the classical
representation. -/
theorem exists_classicalRep_apply_single_eq (Λ : LatticeRep D c d n) {top : Fin n}
    (h : Submodule.span k (Set.range fun w : List I => fun a =>
      coeff 0 (Λ.action (w.map freeF).prod) a top) = ⊤) (u : Fin n → k) :
    ∃ z, Λ.toMatrixRep.classicalRep z (Pi.single top 1) = u := by
  have hu : u ∈ Submodule.span k (Set.range fun w : List I => fun a =>
      coeff 0 (Λ.action (w.map freeF).prod) a top) := h ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨Classical.mk D.a k (w.map freeF).prod, funext fun a => ?_⟩
    rw [MatrixRep.classicalRep_mk, mulVec_single_one]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨zx, rfl⟩ := hx
    obtain ⟨zy, rfl⟩ := hy
    exact ⟨zx + zy, by simp⟩
  | smul r x _ hx =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨r • z, by simp⟩

end LatticeRep

/-- What is used of the lattice of a dominant weight `l`: a basis vector of weight `l` from which
the words in the `F i` span, all weights below `l`, and in the degrees up to `l` as many basis
vectors as exponents of the word. -/
structure IsExtremalLattice (w : List I) (Λ : LatticeRep D c d n) (top : Fin n) (l : I → ℕ) :
    Prop where
  /-- The weight of the top vector. -/
  weight_top : ∀ i, Λ.weight top i = (l i : ℤ)
  /-- The words in the `F i` at the top vector span. -/
  span_words : Submodule.span (PowerSeries k) (Set.range fun u : List I => fun a =>
    matrixEntry a top (Λ.action (u.map freeF).prod)) = ⊤
  /-- All weights lie below that of the top vector. -/
  weight_below : ∀ t, ∃ η, 0 ≤ η ∧ Λ.weight t = Λ.weight top - D.weightLattice.rootHom η
  /-- The number of basis vectors of each weight near the top. -/
  card_weight : ∀ η : I →₀ ℤ, (∀ i, η i ≤ (l i : ℤ)) →
    Nat.card {t // Λ.weight t = Λ.weight top - D.weightLattice.rootHom η} =
      Nat.card {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η}

/-- Every dominant weight has an extremal lattice. -/
theorem exists_extremalLattice (hD : D.IsFiniteType) (hc : c ≠ 0)
    (hd : ∀ i, (d i : k) = c * D.d i) {w : List I} (hw : D.IsLongestWord w) (l : I → ℕ) :
    ∃ (n : ℕ) (Λ : LatticeRep D c d n) (top : Fin n), IsExtremalLattice w Λ top l := by
  have hl : D.weightLattice.IsDominant fun i => (l i : ℤ) := fun i => by
    simp [CartanDatum.weightLattice]
  obtain ⟨n, Λ, e, top, htop, he, -, hspan⟩ := exists_latticeRep hD hc hd hl
  refine ⟨n, Λ, top, ⟨fun i => congrFun htop i, hspan, fun t => ?_, fun η hη => ?_⟩⟩
  · rw [htop]
    exact Λ.exists_weight_eq_sub e he hD hc hl t
  · rw [htop]
    exact Λ.card_weight_eq_sub e he hD hc hl hw hη

variable [Fintype I] [DecidableEq I] [CharZero k] {w : List I} {size : (I → ℕ) → ℕ}

omit [DecidableEq I] in
open CartanDatum.ChevalleyRelations in
/-- The tensor products of exchanged and plain extremal lattices separate the PBW monomials of the
classical limit in the root vectors of a reduced word of the longest element. -/
theorem linearIndependent_monomials_lattice (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (Λ : ∀ l, LatticeRep D c d (size l)) (top : ∀ l, Fin (size l))
    (hΛ : ∀ l, IsExtremalLattice w (Λ l) (top l) l) :
    LinearIndependent k
      fun (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) (s : (I → ℕ) × (I → ℕ)) =>
        Classical.tensorRep (Λ s.1).exchange.toMatrixRep.classicalRep
          (Λ s.2).toMatrixRep.classicalRep
          ((List.ofFn fun r : Fin w.length => wordApply (Classical.symmetry D k) (w.take r)
              (Classical.F D.a k (w.get r)) ^ p.1 r).reverse.prod *
            (Finset.univ.toList.map fun i => Classical.H D.a k i ^ p.2.1 i).prod *
            (List.ofFn fun r : Fin w.length => wordApply (Classical.symmetry D k) (w.take r)
              (Classical.E D.a k (w.get r)) ^ p.2.2 r).reverse.prod)
          (Pi.single (top s.1) 1 ⊗ₜ[k] Pi.single (top s.2) 1) := by
  have hwords := fun l => (Λ l).span_constantCoeff_word_eq_top (hΛ l).span_words
  refine Classical.linearIndependent_monomials_extremal hD hw
    (fun l => (Λ l).exchange.toMatrixRep.classicalRep) (fun l t => -(Λ l).weight t) top
    (fun l => (Λ l).exchange.classicalRep_H) (fun l i => by simp [(hΛ l).weight_top])
    (fun l u => ?_) (fun l t => ?_) (fun l η hη => ?_)
    (fun l => (Λ l).toMatrixRep.classicalRep) (fun l => (Λ l).weight) top
    (fun l => (Λ l).classicalRep_H) (fun l => (hΛ l).weight_top)
    (fun l => (Λ l).exists_classicalRep_apply_single_eq (hwords l))
    (fun l => (hΛ l).weight_below) (fun l => (hΛ l).card_weight)
  · -- the words in the `E i` span the exchanged lattice
    obtain ⟨z, hz⟩ := (Λ l).exists_classicalRep_apply_single_eq (hwords l) u
    obtain ⟨x, rfl⟩ := Classical.mk_surjective D.a k z
    refine ⟨Classical.mk D.a k (exchangeSymbols I k x), ?_⟩
    rw [MatrixRep.classicalRep_mk] at hz ⊢
    rwa [show (Λ l).exchange.toMatrixRep = (Λ l).toMatrixRep.exchange from rfl,
      MatrixRep.exchange_action_apply, exchangeSymbols_exchangeSymbols]
  · obtain ⟨η, hη, e⟩ := (hΛ l).weight_below t
    exact ⟨η, hη, by simp only [e]; abel⟩
  · rw [← (hΛ l).card_weight η hη]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
    rw [show -(Λ l).weight (top l) + D.weightLattice.rootHom η =
      -((Λ l).weight (top l) - D.weightLattice.rootHom η) by abel, neg_inj]

omit [DecidableEq I] in
/-- The tensor representations of the family have independent constant matrix entries at elements
which are, in the classical limit, non-zero multiples of the PBW monomials: the hypothesis of
separation. -/
theorem linearIndependent_entries_lattice (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (Λ : ∀ l, LatticeRep D c d (size l)) (top : ∀ l, Fin (size l))
    (hΛ : ∀ l, IsExtremalLattice w (Λ l) (top l) l)
    (Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (hΔ : ∀ r, Rel d D.a r → HAdic.extend Δ r ∈ relationIdeal d D.a 2)
    (hΔ₀ : ∀ x, coeff 0 (Δ (FreeAlgebra.ι k x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (FreeAlgebra.ι k x) +
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
          (FreeAlgebra.ι k x))
    {b : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) → Free I k}
    {s₀ : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) → kˣ}
    (hb : ∀ p, Classical.mk D.a k (b p) = (s₀ p : k) •
      ((List.ofFn fun r : Fin w.length => CartanDatum.ChevalleyRelations.wordApply
          (Classical.symmetry D k) (w.take r) (Classical.F D.a k (w.get r)) ^ p.1 r).reverse.prod *
        (Finset.univ.toList.map fun i => Classical.H D.a k i ^ p.2.1 i).prod *
        (List.ofFn fun r : Fin w.length => CartanDatum.ChevalleyRelations.wordApply
          (Classical.symmetry D k) (w.take r) (Classical.E D.a k (w.get r)) ^ p.2.2
              r).reverse.prod)) :
    let φ : ∀ l : Bool × (I → ℕ), MatrixRep D.a d (size l.2) := fun l =>
      (bif l.1 then Λ l.2 else (Λ l.2).exchange).toMatrixRep
    let pair : (I → ℕ) × (I → ℕ) → Fin 2 → Bool × (I → ℕ) := fun s => ![(false, s.1), (true, s.2)]
    LinearIndependent k fun p (e : Σ s, Fin (Fintype.card (∀ i, Fin (size (pair s i).2))) ×
        Fin (Fintype.card (∀ i, Fin (size (pair s i).2)))) ↦
      coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair e.1)).action (b p)) e.2.1 e.2.2 := by
  intro φ pair
  refine linearIndependent_entries_of_tensor φ Δ hΔ hΔ₀ (b := b) pair
    (fun s => (Classical.tensorRep (Λ s.1).exchange.toMatrixRep.classicalRep
      (Λ s.2).toMatrixRep.classicalRep).comp (Classical.mk D.a k))
    (fun s x u v => ?_) (fun s => Pi.single (top s.1) 1 ⊗ₜ[k] Pi.single (top s.2) 1) ?_
  · refine (Classical.tensorRep_tmul_of_mem _ _ ?_ u v).trans ?_
    · rcases x with i | i | i
      exacts [LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩),
        LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩)),
        LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))]
    · change Fin (size s.1) → k at u
      change Fin (size s.2) → k at v
      exact congrArg₂
        (fun (y : Fin (size s.1) → k) (z : Fin (size s.2) → k) => y ⊗ₜ[k] v + u ⊗ₜ[k] z)
        (MatrixRep.classicalRep_mk _ _ _) (MatrixRep.classicalRep_mk _ _ _)
  · change LinearIndependent k fun p (s : (I → ℕ) × (I → ℕ)) =>
      Classical.tensorRep (Λ s.1).exchange.toMatrixRep.classicalRep
        (Λ s.2).toMatrixRep.classicalRep (Classical.mk D.a k (b p))
        (Pi.single (top s.1) 1 ⊗ₜ[k] Pi.single (top s.2) 1)
    have h := (linearIndependent_monomials_lattice hD hw Λ top hΛ).units_smul s₀
    convert h using 1
    funext p s
    rw [hb, map_smul, LinearMap.smul_apply]
    rfl

end Canon.FormalQuantumGroup

end
