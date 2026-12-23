/-
The torsion of a complex of finitely generated abelian groups in lattice bases.
-/
import Canon.Lemmas.Torsion.AdaptedBasis
import Canon.Lemmas.Torsion.LatticeSequence
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The torsion of a complex in lattice bases

Let `C` be a bounded complex of finitely generated abelian groups with cohomology `H`.  In bases
of the lattices `C_q / tors C_q` and `H_q / tors H_q`, the real complex has an adapted basis
whose alternating product of Gram determinants is

`∏ q, (|tors H_q| / |tors C_q|) ^ (2 * (-1) ^ q)`

(`Module.exists_adapted_lattice`).  With `Matrix.prod_det_laplacian_mul_prod_gram` this computes
the Ray-Singer torsion of a triangulation from the integral cohomology, and, applied to an exact
sequence, it gives the gluing of torsions.
-/

noncomputable section

open Submodule Matrix

namespace Module

variable {C : ℕ → Type*} [∀ q, AddCommGroup (C q)]

/-- A member of a family placed in another degree: itself in its own degree, zero in the others. -/
def placeInDegree (p q : ℕ) : C q →ₗ[ℤ] C p :=
  if h : q = p then h ▸ LinearMap.id else 0

/-- In its own degree a member is itself. -/
@[simp] theorem placeInDegree_self (q : ℕ) (x : C q) : placeInDegree q q x = x := by
  simp [placeInDegree]

/-- In another degree a member is zero. -/
theorem placeInDegree_of_ne {p q : ℕ} (h : q ≠ p) (x : C q) : placeInDegree p q x = 0 := by
  simp [placeInDegree, h]

variable {ι : ℕ → Type*} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
  (bC : ∀ q, Basis (ι q) ℤ (C q ⧸ torsion ℤ (C q)))

/-- The real coordinates, modulo torsion, of an element of degree `q` among the degrees below
`N + 1`. -/
def latticeCoords (N q : ℕ) (x : C q) : (Σ p : Fin (N + 1), ι p) → ℝ :=
  fun a => ((bC a.1).repr (mkQ _ (placeInDegree (a.1 : ℕ) q x)) a.2 : ℝ)

/-- The real matrix of a differential in lattice bases, among the degrees below `N + 1`. -/
def latticeMatrix (N : ℕ) (d : ∀ q, C q →ₗ[ℤ] C (q + 1)) (c : ∀ q, ι q → C q) :
    Matrix (Σ p : Fin (N + 1), ι p) (Σ p : Fin (N + 1), ι p) ℝ :=
  fun a b => latticeCoords bC N (b.1 + 1) (d b.1 (c b.1 b.2)) a

variable {bC} {N : ℕ}

omit [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] in
/-- Coordinates are additive. -/
theorem latticeCoords_sum {μ : Type*} (s : Finset μ) (q : ℕ) (u : μ → ℤ) (x : μ → C q) :
    latticeCoords bC N q (∑ i ∈ s, u i • x i) = ∑ i ∈ s, (u i : ℝ) • latticeCoords bC N q (x i) := by
  funext a
  simp [latticeCoords, map_sum, Finsupp.finsetSum_apply]

omit [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] in
/-- Coordinates do not see torsion. -/
theorem latticeCoords_eq_of_sub_mem {q : ℕ} {x y : C q} (h : x - y ∈ torsion ℤ (C q)) :
    latticeCoords bC N q x = latticeCoords bC N q y := by
  funext a
  have h' := map_mem_torsion_int (placeInDegree (a.1 : ℕ) q) h
  rw [map_sub, ← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, sub_eq_zero] at h'
  simp only [latticeCoords, h']

omit [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] in
/-- Coordinates outside the degree vanish. -/
theorem latticeCoords_of_ne {q : ℕ} {x : C q} {a : Σ p : Fin (N + 1), ι p}
    (h : (a.1 : ℕ) ≠ q) : latticeCoords bC N q x a = 0 := by
  simp [latticeCoords, placeInDegree_of_ne h.symm]

omit [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] in
/-- The coordinates of a torsion element vanish. -/
theorem latticeCoords_of_mem_torsion {q : ℕ} {x : C q} (h : x ∈ torsion ℤ (C q)) :
    latticeCoords bC N q x = 0 := by
  rw [latticeCoords_eq_of_sub_mem (y := 0) (by simpa using h)]
  funext a
  simp [latticeCoords]

variable {d : ∀ q, C q →ₗ[ℤ] C (q + 1)} {c : ∀ q, ι q → C q}
  (hc : ∀ q i, mkQ (torsion ℤ (C q)) (c q i) = bC q i)

omit [∀ q, DecidableEq (ι q)] in
include hc in
/-- An element is its combination of the lifts of the basis, up to torsion. -/
theorem sub_sum_mem_torsion (q : ℕ) (x : C q) :
    x - ∑ i, (bC q).repr (mkQ _ x) i • c q i ∈ torsion ℤ (C q) := by
  rw [← Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum]
  simp only [map_zsmul, hc]
  rw [(bC q).sum_repr, sub_self]

omit [∀ q, DecidableEq (ι q)] in
include hc in
/-- The matrix of the differential computes the differential. -/
theorem latticeMatrix_mulVec {q : ℕ} (hq : q < N + 1) (x : C q) :
    latticeMatrix bC N d c *ᵥ latticeCoords bC N q x = latticeCoords bC N (q + 1) (d q x) := by
  funext a
  have h₁ : latticeCoords bC N (q + 1) (d q x) =
      latticeCoords bC N (q + 1) (∑ i, (bC q).repr (mkQ _ x) i • d q (c q i)) := by
    refine latticeCoords_eq_of_sub_mem ?_
    have := map_mem_torsion_int (d q) (sub_sum_mem_torsion hc q x)
    simpa [map_sub, map_sum] using this
  rw [h₁, latticeCoords_sum, Finset.sum_apply]
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨q, hq⟩ : Fin (N + 1))]
  · exact Finset.sum_congr rfl fun i _ => by simp [latticeMatrix, latticeCoords, mul_comm]
  · intro p _ hp
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [latticeCoords_of_ne (a := ⟨p, i⟩) (fun h => hp (Fin.ext h)), mul_zero]
  · simp

variable {H : ℕ → Type*} [∀ q, AddCommGroup (H q)] [∀ q, Module.Finite ℤ (C q)]
  [∀ q, Module.Finite ℤ (H q)] {κ : ℕ → Type*} [∀ q, Fintype (κ q)] [∀ q, DecidableEq (κ q)]

/-- The coboundaries in each degree: zero in degree zero. -/
def coboundariesInt (d : ∀ q, C q →ₗ[ℤ] C (q + 1)) : ∀ q, Submodule ℤ (C q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (d q)

/-- The alternating product of the products of neighbours telescopes. -/
theorem prod_mul_succ_zpow (t : ℕ → ℝ) (ht : ∀ q, t q ≠ 0) (M : ℕ) :
    ∏ q ∈ Finset.range M, (t q * t (q + 1)) ^ ((-1 : ℤ) ^ q) =
      t 0 * t M ^ (-(-1 : ℤ) ^ M) := by
  induction M with
  | zero => simp [ht 0]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, mul_zpow, show -(-1 : ℤ) ^ (M + 1) = (-1) ^ M by ring,
      _root_.zpow_neg]
    have : t M ^ ((-1 : ℤ) ^ M) ≠ 0 := zpow_ne_zero _ (ht M)
    field_simp

omit [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] in
/-- A subgroup of a torsion group has no lattice. -/
theorem finrank_quotient_torsion_eq_zero (A : Type*) [AddCommGroup A] [Subsingleton A] :
    finrank ℤ (A ⧸ torsion ℤ A) = 0 :=
  finrank_zero_of_subsingleton

variable {π : ∀ q, LinearMap.ker (d q) →ₗ[ℤ] H q}

include hc in
/-- **The torsion of a complex in lattice bases.**  For a complex of finitely generated abelian
groups that vanishes from degree `N` on, with cohomology `π q : ker (d q) → H q`, bases of the
lattices and lifts `c`, `z` of these, the real complex has an adapted basis `[D W | W | Z]` whose
alternating product of Gram determinants is the alternating product of
`(|tors H_q| / |tors C_q|) ^ 2`. -/
theorem exists_adapted_lattice (hdd : ∀ q x, d (q + 1) (d q x) = 0)
    (hN : ∀ q, N ≤ q → Subsingleton (C q))
    (hπ : ∀ q, Function.Surjective (π q))
    (hker : ∀ q, LinearMap.ker (π q) = (coboundariesInt d q).comap (LinearMap.ker (d q)).subtype)
    (bH : ∀ q, Basis (κ q) ℤ (H q ⧸ torsion ℤ (H q))) {z : ∀ q, κ q → LinearMap.ker (d q)}
    (hz : ∀ q j, mkQ (torsion ℤ (H q)) (π q (z q j)) = bH q j) :
    let D := latticeMatrix bC N d c
    let Z : Matrix (Σ p : Fin (N + 1), ι p) (Σ p : Fin (N + 1), κ p) ℝ :=
      fun a b => latticeCoords bC N b.1 (z b.1 b.2 : C b.1) a
    ∃ (r : ℕ → ℕ) (W : Matrix (Σ p : Fin (N + 1), ι p) (Σ p : Fin N, Fin (r (p + 1))) ℝ)
      (Q : Matrix (((Σ p : Fin N, Fin (r (p + 1))) ⊕ Σ p : Fin N, Fin (r (p + 1))) ⊕
        Σ p : Fin (N + 1), κ p) (Σ p : Fin (N + 1), ι p) ℝ),
      RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
          (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ)) 1 D ∧
        RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
          (fun b : Σ p : Fin N, Fin (r (p + 1)) => (b.1 : ℕ)) 0 W ∧
        RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
          (fun b : Σ p : Fin (N + 1), κ p => (b.1 : ℕ)) 0 Z ∧
        D * D = 0 ∧ D * Z = 0 ∧ Q * adaptedMatrix D W Z = 1 ∧ adaptedMatrix D W Z * Q = 1 ∧
        ∏ q ∈ Finset.range (N + 1),
            degDet (fun x => adaptedDegree (fun b : Σ p : Fin N, Fin (r (p + 1)) => (b.1 : ℕ))
              (fun b : Σ p : Fin (N + 1), κ p => (b.1 : ℕ)) x = q)
              ((adaptedMatrix D W Z)ᵀ * adaptedMatrix D W Z) ^ ((-1 : ℤ) ^ q) =
          ∏ q ∈ Finset.range (N + 1),
            (((Nat.card (torsion ℤ (H q)) : ℝ) / Nat.card (torsion ℤ (C q))) ^ 2) ^
              ((-1 : ℤ) ^ q) := by
  intro D Z
  classical
  set A := coboundariesInt d with hA
  have hAle : ∀ q, A q ≤ LinearMap.ker (d q) := by
    rintro (_ | q)
    · exact bot_le
    · rintro _ ⟨x, rfl⟩
      exact hdd q x
  set r : ℕ → ℕ := fun q => finrank ℤ (A q ⧸ torsion ℤ (A q)) with hr
  have : ∀ q, Module.Free ℤ (A q ⧸ torsion ℤ (A q)) := fun q =>
    Module.free_of_finite_type_torsion_free'
  let bA : ∀ q, Basis (Fin (r q)) ℤ (A q ⧸ torsion ℤ (A q)) := fun q => Module.finBasis ℤ _
  choose a ha using fun q i => mkQ_surjective (torsion ℤ (A q)) (bA q i)
  have hpre : ∀ q (i : Fin (r (q + 1))), ∃ w : C q, d q w = (a (q + 1) i : C (q + 1)) :=
    fun q i => (a (q + 1) i).2
  choose w hw using hpre
  -- the local bases
  let loc : ∀ q, (Fin (r q) ⊕ Fin (r (q + 1))) ⊕ κ q → C q := fun q =>
    Sum.elim (Sum.elim (fun i => (a q i : C q)) (w q)) fun j => (z q j : C q)
  let Pq : ∀ q, Matrix (ι q) ((Fin (r q) ⊕ Fin (r (q + 1))) ⊕ κ q) ℤ := fun q =>
    (bC q).toMatrix fun x => mkQ _ (loc q x)
  have hlocal : ∀ q, Nonempty ((Fin (r q) ⊕ Fin (r (q + 1))) ⊕ κ q ≃ ι q) ∧
      ((Pq q)ᵀ * Pq q).det * (Nat.card (torsion ℤ (C q)) : ℤ) ^ 2 =
        ((Nat.card (torsion ℤ (A q)) : ℤ) * Nat.card (torsion ℤ (A (q + 1))) *
          Nat.card (torsion ℤ (H q))) ^ 2 := by
    intro q
    refine card_torsion_mul_det_of_filtration (C := A (q + 1))
      (g := (d q).codRestrict (A (q + 1)) fun x => ⟨x, rfl⟩) (i := Submodule.inclusion (hAle q))
      (bA q) (bC q) (bA (q + 1)) (bH q) (Submodule.inclusion_injective _) (hπ q)
      (by rw [hker, Submodule.range_inclusion]) ?_ (LinearMap.ker_codRestrict ..) (ha q) ?_ (hz q)
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    · intro i
      rw [show (d q).codRestrict (A (q + 1)) (fun x => ⟨x, rfl⟩) (w q i) = a (q + 1) i from
        Subtype.ext (hw q i)]
      exact ha (q + 1) i
  -- the global matrices
  let W : Matrix (Σ p : Fin (N + 1), ι p) (Σ p : Fin N, Fin (r (p + 1))) ℝ :=
    fun x b => latticeCoords bC N b.1 (w b.1 b.2) x
  have hD : RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
      (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ)) 1 D := fun x y h => by
    by_contra hne
    exact h (latticeCoords_of_ne hne)
  have hW : RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
      (fun b : Σ p : Fin N, Fin (r (p + 1)) => (b.1 : ℕ)) 0 W := fun x y h => by
    by_contra hne
    exact h (latticeCoords_of_ne hne)
  have hZ : RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ))
      (fun b : Σ p : Fin (N + 1), κ p => (b.1 : ℕ)) 0 Z := fun x y h => by
    by_contra hne
    exact h (latticeCoords_of_ne hne)
  have hzero : ∀ q, latticeCoords bC N q (0 : C q) = 0 := fun q =>
    latticeCoords_of_mem_torsion (zero_mem _)
  have hbig : ∀ q, N + 1 ≤ q → ∀ x : C q, latticeCoords bC N q x = 0 := fun q hq x => by
    have := hN q (by omega)
    rw [Subsingleton.elim x 0, hzero]
  have hDD : D * D = 0 := by
    ext x y
    have h : (D * D) x y = (D *ᵥ latticeCoords bC N (y.1 + 1) (d y.1 (c y.1 y.2))) x := rfl
    by_cases hy : (y.1 : ℕ) + 1 < N + 1
    · rw [h, latticeMatrix_mulVec hc hy, hdd, hzero]
      rfl
    · rw [h, hbig _ (by omega), mulVec_zero]
      rfl
  have hDZ : D * Z = 0 := by
    ext x y
    have h : (D * Z) x y = (D *ᵥ latticeCoords bC N y.1 (z y.1 y.2 : C y.1)) x := rfl
    rw [h, latticeMatrix_mulVec hc y.1.2, LinearMap.mem_ker.1 (z y.1 y.2).2, hzero]
    rfl
  set P := adaptedMatrix D W Z with hP
  set degW := fun b : Σ p : Fin N, Fin (r (p + 1)) => (b.1 : ℕ)
  set deg' := fun b : Σ p : Fin (N + 1), κ p => (b.1 : ℕ)
  set e := adaptedDegree degW deg'
  have hr0 : r 0 = 0 := by
    have : Subsingleton (A 0) := by
      change Subsingleton (⊥ : Submodule ℤ (C 0))
      infer_instance
    exact finrank_quotient_torsion_eq_zero _
  have hrN : ∀ q, N ≤ q → r q = 0 := fun q hq => by
    have := hN q hq
    exact finrank_quotient_torsion_eq_zero _
  have hgraded : RaisesDeg (fun a : Σ p : Fin (N + 1), ι p => (a.1 : ℕ)) e 0 P :=
    raisesDeg_adaptedMatrix hD hW hZ
  -- comparison with the local bases
  have hinj : ∀ q, ((Pq q)ᵀ * Pq q).det ≠ 0 := fun q h => by
    have h' := (hlocal q).2
    rw [h, zero_mul, eq_comm, pow_eq_zero_iff two_ne_zero, mul_eq_zero, mul_eq_zero] at h'
    rcases h' with (h' | h') | h' <;>
      exact absurd h' (by exact_mod_cast (card_torsion_pos _).ne')
  have hfib : ∀ q (hq : q < N + 1), ∃ φ : (Fin (r q) ⊕ Fin (r (q + 1))) ⊕ κ q ≃ {x // e x = q},
      ∀ i x, P ⟨⟨q, hq⟩, i⟩ (φ x).1 = (Pq q i x : ℝ) := by
    intro q hq
    suffices h : ∃ f : (Fin (r q) ⊕ Fin (r (q + 1))) ⊕ κ q → {x // e x = q},
        Function.Surjective f ∧ ∀ i x, P ⟨⟨q, hq⟩, i⟩ (f x).1 = (Pq q i x : ℝ) by
      obtain ⟨f, hf, hval⟩ := h
      refine ⟨Equiv.ofBijective f ⟨fun x y hxy => by_contra fun hne => hinj q ?_, hf⟩, hval⟩
      have hcol : ∀ i, Pq q i x = Pq q i y := fun i => by
        exact_mod_cast (hval i x).symm.trans (hxy ▸ hval i y)
      exact det_zero_of_column_eq hne fun k => by simp [mul_apply, hcol]
    have hcoord : ∀ (i : ι q) (x : C q), latticeCoords bC N q x ⟨⟨q, hq⟩, i⟩ =
        ((bC q).repr (mkQ _ x) i : ℝ) := fun i x => by simp [latticeCoords]
    rcases q with _ | q
    · have : IsEmpty (Fin (r 0)) := by rw [hr0]; infer_instance
      refine ⟨fun x => match x with
        | .inl (.inl i) => isEmptyElim i
        | .inl (.inr i) => if h : 0 < N then ⟨.inl (.inr ⟨⟨0, h⟩, i⟩), rfl⟩ else
            (Fin.cast (hrN 1 (by omega)) i).elim0
        | .inr j => ⟨.inr ⟨⟨0, hq⟩, j⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨(b | ⟨p, b⟩) | ⟨p, b⟩, hx⟩
        · simp [e, adaptedDegree] at hx
        · obtain ⟨p, hp⟩ := p
          obtain rfl : p = 0 := hx
          exact ⟨.inl (.inr b), dif_pos hp⟩
        · obtain ⟨p, hp⟩ := p
          obtain rfl : p = 0 := hx
          exact ⟨.inr b, rfl⟩
      · rintro i ((k | k) | k)
        · exact isEmptyElim k
        · by_cases h0 : 0 < N
          · simp only [dif_pos h0]
            change latticeCoords bC N 0 (w 0 k) ⟨⟨0, hq⟩, i⟩ = _
            rw [hcoord]
            rfl
          · exact (Fin.cast (hrN 1 (by omega)) k).elim0
        · change latticeCoords bC N 0 (z 0 k : C 0) ⟨⟨0, hq⟩, i⟩ = _
          rw [hcoord]
          rfl
    · have hqN : q < N := by omega
      refine ⟨fun x => match x with
        | .inl (.inl i) => ⟨.inl (.inl ⟨⟨q, hqN⟩, i⟩), rfl⟩
        | .inl (.inr i) => if h : q + 1 < N then ⟨.inl (.inr ⟨⟨q + 1, h⟩, i⟩), rfl⟩ else
            (Fin.cast (hrN (q + 1 + 1) (by omega)) i).elim0
        | .inr j => ⟨.inr ⟨⟨q + 1, hq⟩, j⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨(⟨p, b⟩ | ⟨p, b⟩) | ⟨p, b⟩, hx⟩
        · obtain ⟨p, hp⟩ := p
          obtain rfl : p = q := Nat.succ_injective hx
          exact ⟨.inl (.inl b), rfl⟩
        · obtain ⟨p, hp⟩ := p
          obtain rfl : p = q + 1 := hx
          exact ⟨.inl (.inr b), dif_pos hp⟩
        · obtain ⟨p, hp⟩ := p
          obtain rfl : p = q + 1 := hx
          exact ⟨.inr b, rfl⟩
      · rintro i ((k | k) | k)
        · change (D *ᵥ latticeCoords bC N q (w q k)) ⟨⟨q + 1, hq⟩, i⟩ = _
          rw [latticeMatrix_mulVec hc (by omega), hw, hcoord]
          rfl
        · by_cases h0 : q + 1 < N
          · simp only [dif_pos h0]
            change latticeCoords bC N (q + 1) (w (q + 1) k) ⟨⟨q + 1, hq⟩, i⟩ = _
            rw [hcoord]
            rfl
          · exact (Fin.cast (hrN (q + 1 + 1) (by omega)) k).elim0
        · change latticeCoords bC N (q + 1) (z (q + 1) k : C (q + 1)) ⟨⟨q + 1, hq⟩, i⟩ = _
          rw [hcoord]
          rfl
  have hgram : ∀ q (hq : q < N + 1), degDet (fun x => e x = q) (Pᵀ * P) =
      ((((Pq q)ᵀ * Pq q).det : ℤ) : ℝ) := by
    intro q hq
    obtain ⟨φ, hφ⟩ := hfib q hq
    rw [degDet_eq_det_toBlock, ← det_submatrix_equiv_self φ, Int.cast_det]
    congr 1
    ext x y
    simp only [submatrix_apply, toBlock_apply, Matrix.map_apply, mul_apply, transpose_apply,
      Int.cast_sum, Int.cast_mul, ← hφ]
    rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨q, hq⟩ : Fin (N + 1))]
    · intro p _ hp
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show P ⟨p, i⟩ (φ x).1 = 0 from by
        by_contra h
        exact hp (Fin.ext (by
          have := hgraded _ _ h
          rw [(φ x).2, add_zero] at this
          exact this)), zero_mul]
    · simp
  have htA : ∀ q, (Nat.card (torsion ℤ (A q)) : ℝ) ≠ 0 := fun q =>
    Nat.cast_ne_zero.2 (card_torsion_pos _).ne'
  have htC : ∀ q, (Nat.card (torsion ℤ (C q)) : ℝ) ≠ 0 := fun q =>
    Nat.cast_ne_zero.2 (card_torsion_pos _).ne'
  have htH : ∀ q, (Nat.card (torsion ℤ (H q)) : ℝ) ≠ 0 := fun q =>
    Nat.cast_ne_zero.2 (card_torsion_pos _).ne'
  have hg : ∀ q (hq : q < N + 1), degDet (fun x => e x = q) (Pᵀ * P) =
      (((Nat.card (torsion ℤ (A q)) : ℝ) * Nat.card (torsion ℤ (A (q + 1)))) ^ 2) *
        (((Nat.card (torsion ℤ (H q)) : ℝ) / Nat.card (torsion ℤ (C q))) ^ 2) := by
    intro q hq
    have h := (hlocal q).2
    rw [hgram q hq]
    generalize ((Pq q)ᵀ * Pq q).det = u at h ⊢
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    have := htC q
    field_simp
    linear_combination h'
  -- the matrix is invertible
  have hcard : Fintype.card (Σ p : Fin (N + 1), ι p) =
      Fintype.card (((Σ p : Fin N, Fin (r (p + 1))) ⊕ Σ p : Fin N, Fin (r (p + 1))) ⊕
        Σ p : Fin (N + 1), κ p) := by
    have h : ∀ p : Fin (N + 1), Fintype.card (ι p) =
        r (p : ℕ) + r ((p : ℕ) + 1) + Fintype.card (κ p) := fun p => by
      rw [← Fintype.card_congr (hlocal p).1.some]
      simp
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, h, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun p : Fin (N + 1) => r (p : ℕ)),
      Fin.sum_univ_castSucc (f := fun p : Fin (N + 1) => r ((p : ℕ) + 1))]
    simp [hr0, hrN (N + 1) (by omega)]
  have hdet : (Pᵀ * P).det ≠ 0 := by
    have h := degDet_eq_prod_of_lt (deg := e) hgraded.isGraded_transpose_mul (n := N + 1) (by
      rintro ((b | b) | j)
      · exact Nat.succ_lt_succ b.1.2
      · exact b.1.2.trans (Nat.lt_succ_self N)
      · exact j.1.2) (fun _ => True)
    rw [degDet, indProj, show (fun x : ((Σ p : Fin N, Fin (r (p + 1))) ⊕
      Σ p : Fin N, Fin (r (p + 1))) ⊕ Σ p : Fin (N + 1), κ p => if True then (1 : ℝ) else 0) =
        fun _ => 1 by simp, diagonal_one, Matrix.one_mul, add_sub_cancel] at h
    rw [h]
    refine Finset.prod_ne_zero_iff.2 fun q hq => ?_
    rw [if_pos trivial, hg q (Finset.mem_range.1 hq)]
    have := htA q; have := htA (q + 1); have := htC q; have := htH q
    positivity
  set Q := (Pᵀ * P)⁻¹ * Pᵀ
  have hQ : Q * P = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  have hQ' : P * Q = 1 := (mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard.symm).some).1 hQ
  refine ⟨r, W, Q, hD, hW, hZ, hDD, hDZ, hQ, hQ', ?_⟩
  calc ∏ q ∈ Finset.range (N + 1), degDet (fun x => e x = q) (Pᵀ * P) ^ ((-1 : ℤ) ^ q)
      = (∏ q ∈ Finset.range (N + 1), ((Nat.card (torsion ℤ (A q)) : ℝ) ^ 2 *
          (Nat.card (torsion ℤ (A (q + 1))) : ℝ) ^ 2) ^ ((-1 : ℤ) ^ q)) *
        ∏ q ∈ Finset.range (N + 1),
          (((Nat.card (torsion ℤ (H q)) : ℝ) / Nat.card (torsion ℤ (C q))) ^ 2) ^
            ((-1 : ℤ) ^ q) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [hg q (Finset.mem_range.1 hq), mul_pow, ← mul_zpow]
    _ = _ := by
        rw [prod_mul_succ_zpow (fun q => (Nat.card (torsion ℤ (A q)) : ℝ) ^ 2)
          (fun q => pow_ne_zero _ (htA q))]
        have e0 : Nat.card (torsion ℤ (A 0)) = 1 := by
          have : Subsingleton (A 0) := by
            change Subsingleton (⊥ : Submodule ℤ (C 0))
            infer_instance
          exact Nat.card_of_subsingleton 0
        have eN : Nat.card (torsion ℤ (A (N + 1))) = 1 := by
          have := hN (N + 1) (by omega)
          exact Nat.card_of_subsingleton 0
        simp only [e0, eN, Nat.cast_one, one_pow, _root_.one_zpow, one_mul]

end Module
