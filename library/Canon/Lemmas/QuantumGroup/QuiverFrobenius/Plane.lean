/-
The quantum plane with its monomial basis.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Operations

/-!
# The quantum plane

The quantum plane has generators `z_1, …, z_N` with `z_j z_l = q z_l z_j` for `j < l`.  It acts on
the space of monomials, so the descending monomials `z_N^(m_N) ⋯ z_1^(m_1)` form a basis.

* `QuantumGroup.QuiverFrobenius.IsPlane`: the relations on a row.
* `QuantumGroup.QuiverFrobenius.PlaneAlgebra`: the algebra, with `planeGen` and `planeLift`.
* `QuantumGroup.QuiverFrobenius.planeEquiv`: the coordinates in the monomial basis.
* `QuantumGroup.QuiverFrobenius.planeDeg`: the homogeneous parts.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- A row is a quantum plane if `z_j z_l = q z_l z_j` for `j < l`. -/
def IsPlane (z : Matrix (Fin 1) (Fin N) B) : Prop :=
  ∀ j l, j < l → z 0 j * z 0 l = (q : k) • (z 0 l * z 0 j)

/-- An algebra homomorphism preserves the relations of the quantum plane. -/
theorem IsPlane.map {C : Type*} [Ring C] [Algebra k C] {z : Matrix (Fin 1) (Fin N) B}
    (h : IsPlane q z) (f : B →ₐ[k] C) : IsPlane q (z.map f) := fun j l hjl => by
  simp only [Matrix.map_apply, ← map_mul, h j l hjl, map_smul]

/-- The defining relation of the quantum plane. -/
inductive PlaneRelation (N : ℕ) : FreeAlgebra k (Fin N) → FreeAlgebra k (Fin N) → Prop
  | comm {j l : Fin N} (h : j < l) :
      PlaneRelation N (FreeAlgebra.ι k j * FreeAlgebra.ι k l)
        ((q : k) • (FreeAlgebra.ι k l * FreeAlgebra.ι k j))

set_option backward.inferInstanceAs.wrap false in
/-- The quantum plane. -/
def PlaneAlgebra (N : ℕ) : Type _ := RingQuot (PlaneRelation q N)
deriving Ring, Algebra k

/-- The projection from the free algebra. -/
def planeProj (N : ℕ) : FreeAlgebra k (Fin N) →ₐ[k] PlaneAlgebra q N := RingQuot.mkAlgHom k _

/-- The free algebra maps onto the quantum plane. -/
theorem planeProj_surjective : Function.Surjective (planeProj q N) :=
  RingQuot.mkAlgHom_surjective k _

/-- The row of generators of the quantum plane. -/
def planeGen (N : ℕ) : Matrix (Fin 1) (Fin N) (PlaneAlgebra q N) :=
  Matrix.of fun _ j => planeProj q N (FreeAlgebra.ι k j)

/-- The generators of the quantum plane satisfy its relations. -/
theorem isPlane_planeGen : IsPlane q (planeGen q N) := fun _ _ h =>
  ((map_mul (RingQuot.mkAlgHom k (PlaneRelation q N)) _ _).symm.trans
      (RingQuot.mkAlgHom_rel k (PlaneRelation.comm h))).trans
    ((map_smul (RingQuot.mkAlgHom k (PlaneRelation q N)) _ _).trans
      (congrArg _ (map_mul (RingQuot.mkAlgHom k (PlaneRelation q N)) _ _)))

variable {q}

/-- The homomorphism out of the quantum plane of a row satisfying its relations. -/
def planeLift (z : Matrix (Fin 1) (Fin N) B) (h : IsPlane q z) : PlaneAlgebra q N →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (z 0), fun {a b} r => by
    cases r with
    | comm hjl => simpa using h _ _ hjl⟩

/-- The lift of a row with the plane relations takes the generators to its entries. -/
@[simp]
theorem planeLift_gen (z : Matrix (Fin 1) (Fin N) B) (h : IsPlane q z) (j : Fin N) :
    planeLift z h (planeGen q N 0 j) = z 0 j := by
  simp only [planeLift, planeGen, planeProj]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- A submodule containing `1` and stable under the generators from the left is everything. -/
theorem plane_induction {p : Submodule k (PlaneAlgebra q N)} (h1 : (1 : PlaneAlgebra q N) ∈ p)
    (hz : ∀ j, ∀ f ∈ p, planeGen q N 0 j * f ∈ p) (f : PlaneAlgebra q N) : f ∈ p := by
  suffices ∀ g ∈ p, f * g ∈ p by simpa using this 1 h1
  obtain ⟨a, rfl⟩ := planeProj_surjective q f
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro g hg
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact p.smul_mem r hg
  | grade1 j => exact fun g hg => hz j g hg
  | mul a b ha hb =>
    intro g hg
    rw [map_mul, mul_assoc]
    exact ha _ (hb g hg)
  | add a b ha hb =>
    intro g hg
    rw [map_add, add_mul]
    exact p.add_mem (ha g hg) (hb g hg)

section Basis

/-- The total degree of the exponents above `j`. -/
def degAbove (m : Fin N → ℕ) (j : Fin N) : ℕ := ∑ i ∈ Ioi j, m i

/-- Raising one exponent raises the degree above the places before it by one. -/
theorem degAbove_add_single (m : Fin N → ℕ) (j l : Fin N) :
    degAbove (m + Pi.single l 1) j = degAbove m j + if j < l then 1 else 0 := by
  simp [degAbove, Finset.sum_add_distrib, Pi.single_apply, Finset.mem_Ioi]

variable (q)

/-- Left multiplication by `z_j` on the space of monomials. -/
def planeOp (j : Fin N) : Module.End k ((Fin N → ℕ) →₀ k) :=
  Finsupp.linearCombination k fun m => Finsupp.single (m + Pi.single j 1) ((q : k) ^ degAbove m j)

/-- Left multiplication by a generator, on the coordinate vector of one monomial. -/
theorem planeOp_single (j : Fin N) (m : Fin N → ℕ) (r : k) :
    planeOp q j (Finsupp.single m r) =
      Finsupp.single (m + Pi.single j 1) (r * (q : k) ^ degAbove m j) := by
  simp [planeOp]

/-- The operators of left multiplication on coordinates satisfy the plane relations. -/
theorem isPlane_planeOp :
    IsPlane q (Matrix.of fun (_ : Fin 1) (j : Fin N) => planeOp q j) := by
  intro j l hjl
  refine Finsupp.lhom_ext fun m r => ?_
  simp only [Matrix.of_apply, Module.End.mul_apply, LinearMap.smul_apply, planeOp_single,
    Finsupp.smul_single, degAbove_add_single, if_pos hjl, if_neg hjl.not_gt, add_zero,
    smul_eq_mul]
  rw [add_right_comm m]
  ring_nf

/-- The coordinates of the quantum plane. -/
def planeCoord : PlaneAlgebra q N →ₗ[k] (Fin N → ℕ) →₀ k :=
  LinearMap.applyₗ (Finsupp.single 0 1) ∘ₗ (planeLift _ (isPlane_planeOp q)).toLinearMap

/-- The coordinate vector of one is the empty monomial. -/
theorem planeCoord_one : planeCoord q (N := N) 1 = Finsupp.single 0 1 := by simp [planeCoord]

/-- Coordinates turn left multiplication by a generator into its operator. -/
theorem planeCoord_gen_mul (j : Fin N) (f : PlaneAlgebra q N) :
    planeCoord q (planeGen q N 0 j * f) = planeOp q j (planeCoord q f) := by
  simp [planeCoord]

/-- The product of the powers of the generators over a list. -/
def listMonomial (L : List (Fin N)) (m : Fin N → ℕ) : PlaneAlgebra q N :=
  (L.map fun i => planeGen q N 0 i ^ m i).prod

/-- A generator passes into a descending product of powers. -/
theorem gen_mul_listMonomial (m : Fin N → ℕ) (j : Fin N) :
    ∀ L : List (Fin N), L.Pairwise (· > ·) → j ∈ L →
      planeGen q N 0 j * listMonomial q L m =
        ((q : k) ^ ∑ i ∈ L.toFinset.filter (j < ·), m i) •
          listMonomial q L (m + Pi.single j 1)
  | [], _, h => by simp at h
  | i :: L, hL, h => by
    obtain ⟨hi, hL⟩ := List.pairwise_cons.1 hL
    rcases eq_or_ne j i with rfl | hne
    · have h0 : (j :: L).toFinset.filter (j < ·) = ∅ := by
        simpa [Finset.filter_eq_empty_iff] using fun a ha => (hi a ha).le
      have hL' : listMonomial q L (m + Pi.single j 1) = listMonomial q L m :=
        congrArg List.prod (List.map_congr_left fun a ha => by simp [(hi a ha).ne])
      rw [h0, Finset.sum_empty, pow_zero, one_smul]
      simp only [listMonomial, List.map_cons, List.prod_cons] at hL' ⊢
      rw [hL']
      simp [← mul_assoc, pow_succ']
    · have hj : j ∈ L := by simpa [hne] using h
      have hji : j < i := hi j hj
      have hcomm : ∀ p : ℕ, planeGen q N 0 j * planeGen q N 0 i ^ p =
          (q : k) ^ p • (planeGen q N 0 i ^ p * planeGen q N 0 j) := fun p => by
        induction p with
        | zero => simp
        | succ p ih =>
          rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, isPlane_planeGen q _ _ hji,
            mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc]
      have hs : ∑ a ∈ (i :: L).toFinset.filter (j < ·), m a =
          m i + ∑ a ∈ L.toFinset.filter (j < ·), m a := by
        have hiL : i ∉ L := fun h => (hi i h).false
        rw [List.toFinset_cons, Finset.filter_insert, if_pos hji,
          Finset.sum_insert (by simp [hiL])]
      have ih := gen_mul_listMonomial m j L hL hj
      simp only [listMonomial, List.map_cons, List.prod_cons] at ih ⊢
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, hs,
        pow_add]
      simp [hne.symm]

/-- The descending monomial `z_N^(m_N) ⋯ z_1^(m_1)`. -/
def planeMonomial (m : Fin N → ℕ) : PlaneAlgebra q N :=
  listMonomial q (List.finRange N).reverse m

/-- The monomial without factors is one. -/
theorem planeMonomial_zero : planeMonomial q (0 : Fin N → ℕ) = 1 := by
  simp [planeMonomial, listMonomial]

/-- A generator times an ordered monomial is a power of `q` times the next one. -/
theorem gen_mul_planeMonomial (j : Fin N) (m : Fin N → ℕ) :
    planeGen q N 0 j * planeMonomial q m =
      (q : k) ^ degAbove m j • planeMonomial q (m + Pi.single j 1) := by
  rw [planeMonomial, gen_mul_listMonomial q m j _ (List.pairwise_reverse.2
    (List.pairwise_lt_finRange N)) (by simp)]
  congr 3
  ext i
  simp

/-- An ordered monomial has a single coordinate, equal to one. -/
theorem planeCoord_monomial (m : Fin N → ℕ) :
    planeCoord q (planeMonomial q m) = Finsupp.single m 1 := by
  suffices ∀ n (m : Fin N → ℕ), ∑ i, m i = n →
      planeCoord q (planeMonomial q m) = Finsupp.single m 1 from this _ m rfl
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := funext fun i => (Finset.sum_eq_zero_iff.1 hm) i (mem_univ i)
    rw [planeMonomial_zero, planeCoord_one]
  | succ n ih =>
    intro m hm
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! h
      simp [h] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Pi.single j 1 :=
      ⟨m - Pi.single j 1, funext fun i => by
        rcases eq_or_ne i j with rfl | h
        · simp; omega
        · simp [h]⟩
    have hm' : ∑ i, m' i = n := by simpa [Finset.sum_add_distrib] using hm
    have e := planeCoord_gen_mul q j (planeMonomial q m')
    rw [gen_mul_planeMonomial, map_smul, ih m' hm', planeOp_single, one_mul] at e
    refine ((q ^ degAbove m' j).isUnit.smul_left_cancel).1 ?_
    simpa [Units.smul_def] using e

/-- The quantum plane is free on the descending monomials. -/
def planeEquiv : PlaneAlgebra q N ≃ₗ[k] (Fin N → ℕ) →₀ k :=
  LinearEquiv.ofLinearMap (planeCoord q) (Finsupp.linearCombination k (planeMonomial q))
    (Finsupp.lhom_ext fun m r => by simp [planeCoord_monomial, Finsupp.smul_single])
    (LinearMap.ext fun f => by
      refine plane_induction
        (p := LinearMap.eqLocus
          (Finsupp.linearCombination k (planeMonomial q) ∘ₗ planeCoord q) LinearMap.id)
        (by simp [planeCoord_one, planeMonomial_zero]) (fun j g hg => ?_) f
      simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.id_apply] at hg ⊢
      rw [planeCoord_gen_mul]
      conv_rhs => rw [← hg]
      induction planeCoord q g using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, mul_add, ha, hb]
      | single m r =>
        simp [planeOp_single, gen_mul_planeMonomial, smul_smul])

/-- The equivalence with coordinate vectors is the coordinate map. -/
@[simp]
theorem planeEquiv_apply (f : PlaneAlgebra q N) : planeEquiv q f = planeCoord q f := rfl

/-- The coordinates of a power of one generator. -/
theorem planeCoord_gen_pow (j : Fin N) (p : ℕ) :
    planeCoord q (planeGen q N 0 j ^ p) = Finsupp.single (Pi.single j p) 1 := by
  induction p with
  | zero => simp [planeCoord_one]
  | succ p ih =>
    rw [pow_succ', planeCoord_gen_mul, ih, planeOp_single, ← Pi.single_add,
      show degAbove (Pi.single j p) j = 0 from
        Finset.sum_eq_zero fun i hi => by simp [(mem_Ioi.1 hi).ne'],
      pow_zero, mul_one]

/-- The homogeneous part of degree `n`. -/
def planeDeg (n : ℕ) : Submodule k (PlaneAlgebra q N) :=
  Submodule.span k (Set.range fun j => planeGen q N 0 j) ^ n

/-- One has degree zero. -/
theorem one_mem_planeDeg : (1 : PlaneAlgebra q N) ∈ planeDeg q 0 := by
  rw [planeDeg, Submodule.pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- Multiplication by a generator raises the degree by one. -/
theorem gen_mul_mem_planeDeg {n : ℕ} (j : Fin N) {f : PlaneAlgebra q N}
    (hf : f ∈ planeDeg q n) : planeGen q N 0 j * f ∈ planeDeg q (n + 1) := by
  rw [planeDeg, pow_succ']
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨j, rfl⟩) hf

/-- To map the degree `n` into a family of submodules it suffices to treat `1` and left
multiplication by the generators. -/
theorem planeDeg_induction {P : ℕ → Submodule k (PlaneAlgebra q N)} (h0 : 1 ∈ P 0)
    (hs : ∀ n j, ∀ f ∈ P n, planeGen q N 0 j * f ∈ P (n + 1)) (n : ℕ) : planeDeg q n ≤ P n := by
  induction n with
  | zero =>
    rw [planeDeg, Submodule.pow_zero, Submodule.one_le]
    exact h0
  | succ n ih =>
    rw [planeDeg, pow_succ', Submodule.mul_le]
    intro a ha f hf
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hs n j f (ih hf)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The coordinates of an element of degree `n` live on exponents of total `n`. -/
theorem planeCoord_mem_supported {n : ℕ} {f : PlaneAlgebra q N} (hf : f ∈ planeDeg q n) :
    planeCoord q f ∈ Finsupp.supported k k {m : Fin N → ℕ | ∑ i, m i = n} := by
  refine planeDeg_induction q
    (P := fun n => (Finsupp.supported k k {m : Fin N → ℕ | ∑ i, m i = n}).comap (planeCoord q))
    ?_ (fun n j g hg => ?_) n hf
  · simp [planeCoord_one, Finsupp.single_mem_supported]
  · simp only [Submodule.mem_comap, planeCoord_gen_mul] at hg ⊢
    rw [Finsupp.supported_eq_span_single] at hg
    generalize planeCoord q g = x at hg ⊢
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [planeOp_single]
      exact Finsupp.single_mem_supported _ _ (by simpa [Finset.sum_add_distrib] using hm)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end Basis

end QuantumGroup.QuiverFrobenius
