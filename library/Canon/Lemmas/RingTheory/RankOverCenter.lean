import Canon.RingTheory.RankOverCenter
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Values of the rank of a ring over its centre

`Ring.rankOverCenterB R` is the rank of `R` as a module over its centre, taken as a subring or as
a subalgebra. For a central algebra over a commutative ring `K` that embeds in it, it is the rank
over `K`; so it is `n ^ 2` for `n × n` matrices over a nontrivial commutative ring and `4` for
Hamilton's quaternions, and it is `1` for a commutative ring. Isomorphic rings have the same rank.
For a product of two nontrivial rings of finite rank over their centres it is the smaller of the
two ranks (`Ring.rankOverCenter_prod_eq_min`): the centre of a product is not a domain.
For an algebra over a field that is a finite module over its centre `Z`, a domain, it is the
finite dimension of `Frac Z ⊗[Z] R` (`Unicity.rankOverCenter_eq_finrank_fractionRing`).
-/

open TensorProduct

namespace Ring

universe u v

/-- The rank over the centre is the rank of the ring as a module over its centre: tensoring
with the ring of fractions of the centre does not change the rank. -/
theorem rankOverCenter_eq_rank_center (R : Type*) [Ring R] :
    Ring.rankOverCenterB R = Module.rank (Subring.center R) R := by
  unfold Ring.rankOverCenterB
  rw [IsLocalization.rank_eq (FractionRing (Subring.center R))
    (nonZeroDivisors (Subring.center R)) le_rfl]
  exact IsLocalizedModule.rank_eq (nonZeroDivisors (Subring.center R)) le_rfl
    (TensorProduct.mk (Subring.center R) (FractionRing (Subring.center R)) R 1)

/-- The rank over the centre of an algebra is its rank as a module over its centre, taken as a
subalgebra. -/
theorem rankOverCenter_eq_rank_subalgebraCenter (k R : Type*) [CommSemiring k] [Ring R]
    [Algebra k R] : Ring.rankOverCenterB R = Module.rank (Subalgebra.center k R) R := by
  rw [rankOverCenter_eq_rank_center]
  exact rank_eq_of_equiv_equiv
    (fun z : Subring.center R => (⟨z.1, z.2⟩ : Subalgebra.center k R)) (AddEquiv.refl R)
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun z => ⟨⟨z.1, z.2⟩, rfl⟩⟩
    (fun _ _ => rfl)

/-- The rank over the centre of an algebra with centre `Z`, taken as a subalgebra, is the rank
of `Frac Z ⊗[Z] R` over the ring of fractions `Frac Z`. -/
theorem rankOverCenter_eq_rank_fractionRing_tensorProduct (k R : Type*) [CommSemiring k]
    [Ring R] [Algebra k R] :
    Ring.rankOverCenterB R = Module.rank (FractionRing (Subalgebra.center k R))
      (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) := by
  rw [rankOverCenter_eq_rank_subalgebraCenter k R,
    IsLocalization.rank_eq (FractionRing (Subalgebra.center k R))
      (nonZeroDivisors (Subalgebra.center k R)) le_rfl]
  exact (IsLocalizedModule.rank_eq (nonZeroDivisors (Subalgebra.center k R)) le_rfl
    (TensorProduct.mk (Subalgebra.center k R) (FractionRing (Subalgebra.center k R)) R 1)).symm

/-- For every field of fractions `K` of the centre `Z` of a ring `R`, the rank over the centre
is the dimension of the `K`-vector space `K ⊗[Z] R`: the choice of the field of fractions does
not matter. -/
theorem rankOverCenter_eq_rank_of_isFractionRing (R : Type u) [Ring R] (K : Type v) [Field K]
    [Algebra (Subring.center R) K] [IsFractionRing (Subring.center R) K] :
    Cardinal.lift.{v} (Ring.rankOverCenterB R) = Module.rank K (K ⊗[Subring.center R] R) := by
  rw [rankOverCenter_eq_rank_center,
    IsLocalization.rank_eq K (nonZeroDivisors (Subring.center R)) le_rfl]
  have h := IsLocalizedModule.lift_rank_eq (nonZeroDivisors (Subring.center R))
    (TensorProduct.mk (Subring.center R) K R 1) le_rfl
  rw [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at h
  exact h.symm

/-- The rank over the centre is at least `1`. -/
theorem one_le_rankOverCenter (R : Type*) [Ring R] : 1 ≤ Ring.rankOverCenterB R := by
  rw [rankOverCenter_eq_rank_center]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (rank_subsingleton (Subring.center R) R).ge
  · let f : Subring.center R →ₗ[Subring.center R] R :=
      { toFun := fun z => (z : R)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h := LinearMap.rank_le_of_injective f Subtype.val_injective
    rwa [Module.rank_self] at h

/-- For an algebra `A` whose centre is the image of the base ring `K`, mapped injectively, the
rank over the centre is the rank of `A` over `K`. -/
theorem rankOverCenter_eq_rank_of_isCentral (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] (hinj : Function.Injective (algebraMap K A)) :
    Ring.rankOverCenterB A = Module.rank K A := by
  rw [rankOverCenter_eq_rank_center]
  symm
  refine rank_eq_of_equiv_equiv
    (fun c : K => (⟨algebraMap K A c, Subring.mem_center_iff.mpr fun x =>
      (Algebra.commutes c x).symm⟩ : Subring.center A)) (AddEquiv.refl A) ⟨?_, ?_⟩ ?_
  · intro a b h
    exact hinj (congrArg Subtype.val h)
  · intro z
    have hz : (z : A) ∈ Subalgebra.center K A := Subalgebra.mem_center_iff.mpr fun x =>
      Subring.mem_center_iff.mp z.2 x
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff K).mp hz
    exact ⟨c, Subtype.ext hc.symm⟩
  · intro c m
    exact Algebra.smul_def c m

/-- The rank over the centre of the ring of `n × n` matrices over a nontrivial commutative ring
is `n ^ 2`, for `n ≥ 1`. -/
theorem rankOverCenter_matrix (D : Type*) [CommRing D] [Nontrivial D] (n : Type*) [Fintype n]
    [DecidableEq n] [Nonempty n] :
    Ring.rankOverCenterB (Matrix n n D) = ((Fintype.card n ^ 2 : ℕ) : Cardinal) := by
  rw [rankOverCenter_eq_rank_of_isCentral D]
  · rw [rank_matrix]
    simp [sq]
  · intro a b h
    have := congrFun (congrFun h (Classical.arbitrary n)) (Classical.arbitrary n)
    simpa [Matrix.algebraMap_matrix_apply] using this

/-- A commutative ring has rank `1` over its centre, which is the ring itself. -/
theorem rankOverCenter_of_commRing (R : Type*) [CommRing R] : Ring.rankOverCenterB R = 1 := by
  rw [rankOverCenter_eq_rank_center]
  have h : Module.rank (Subring.center R) R = Module.rank R R :=
    rank_eq_of_equiv_equiv (fun z : Subring.center R => (z : R)) (AddEquiv.refl R)
      ⟨Subtype.val_injective,
        fun x => ⟨⟨x, Subring.mem_center_iff.mpr fun y => mul_comm y x⟩, rfl⟩⟩
      (fun _ _ => rfl)
  rw [h]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact rank_subsingleton R R
  · exact Module.rank_self R

/-- The centre of the quaternions over a field of characteristic zero consists of the
scalars. -/
theorem _root_.Quaternion.isCentral (F : Type*) [Field F] [CharZero F] :
    Algebra.IsCentral F (Quaternion F) where
  out := by
    intro x hx
    rw [Subalgebra.mem_center_iff] at hx
    obtain ⟨qi, hi0, hi1, hi2, hi3⟩ :
        ∃ q : Quaternion F, q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 :=
      ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨qj, hj0, hj1, hj2, hj3⟩ :
        ∃ q : Quaternion F, q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
      ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
    have hi := hx qi
    have hj := hx qj
    rw [Quaternion.ext_iff] at hi hj
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3] at hi hj
    rw [Algebra.mem_bot]
    refine ⟨x.re, ?_⟩
    obtain ⟨-, -, h1, h2⟩ := hi
    obtain ⟨-, -, -, h3⟩ := hj
    have e1 : x.imK = 0 := by linear_combination (-1 / 2 : F) * h1
    have e2 : x.imJ = 0 := by linear_combination (1 / 2 : F) * h2
    have e3 : x.imI = 0 := by linear_combination (-1 / 2 : F) * h3
    ext <;> simp [e1, e2, e3]

/-- The quaternions over a field of characteristic zero have rank `4` over their centre. -/
theorem rankOverCenter_quaternion (F : Type*) [Field F] [CharZero F] :
    Ring.rankOverCenterB (Quaternion F) = 4 := by
  have := Quaternion.isCentral F
  rw [rankOverCenter_eq_rank_of_isCentral F (Quaternion F)
    (algebraMap F (Quaternion F)).injective]
  exact Quaternion.rank_eq_four

/-- Isomorphic rings have the same rank over their centres. -/
theorem rankOverCenter_congr {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.rankOverCenterB R = Ring.rankOverCenterB S := by
  rw [rankOverCenter_eq_rank_center, rankOverCenter_eq_rank_center]
  exact rank_eq_of_equiv_equiv (Subring.centerCongr e) e.toAddEquiv
    (Subring.centerCongr e).bijective (fun z m => map_mul e (z : R) m)

section Prod

variable (A : Type u) (B : Type v) [Ring A] [Ring B]

/-- A natural number is at most the rank over the centre of a product of two nontrivial rings
exactly when it is at most the rank over the centre of each factor: the rank over the centre of
a product is the smaller of the ranks of the factors. -/
theorem natCast_le_rankOverCenter_prod_iff [Nontrivial A] [Nontrivial B] (n : ℕ) :
    (n : Cardinal) ≤ Ring.rankOverCenterB (A × B) ↔
      (n : Cardinal) ≤ Ring.rankOverCenterB A ∧ (n : Cardinal) ≤ Ring.rankOverCenterB B := by
  rw [rankOverCenter_eq_rank_center, rankOverCenter_eq_rank_center, rankOverCenter_eq_rank_center,
    natCast_le_rank_iff, natCast_le_rank_iff, natCast_le_rank_iff]
  have hl : ∀ z : Subring.center A, ((z : A), (0 : B)) ∈ Subring.center (A × B) := by
    intro z
    rw [Subring.mem_center_iff]
    rintro ⟨a, b⟩
    ext
    · exact Subring.mem_center_iff.mp z.2 a
    · simp
  have hr : ∀ z : Subring.center B, ((0 : A), (z : B)) ∈ Subring.center (A × B) := by
    intro z
    rw [Subring.mem_center_iff]
    rintro ⟨a, b⟩
    ext
    · simp
    · exact Subring.mem_center_iff.mp z.2 b
  have hfst : ∀ z : Subring.center (A × B), (z : A × B).1 ∈ Subring.center A := by
    intro z
    rw [Subring.mem_center_iff]
    intro a
    exact congrArg Prod.fst (Subring.mem_center_iff.mp z.2 (a, 0))
  have hsnd : ∀ z : Subring.center (A × B), (z : A × B).2 ∈ Subring.center B := by
    intro z
    rw [Subring.mem_center_iff]
    intro b
    exact congrArg Prod.snd (Subring.mem_center_iff.mp z.2 (0, b))
  constructor
  · rintro ⟨f, hf⟩
    rw [Fintype.linearIndependent_iff] at hf
    refine ⟨⟨fun i => (f i).1, ?_⟩, ⟨fun i => (f i).2, ?_⟩⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := hf (fun i => ⟨((g i : A), (0 : B)), hl (g i)⟩) (by
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact hg
        · rw [Prod.snd_sum]
          exact Finset.sum_eq_zero fun j _ => zero_mul _) i
      exact Subtype.ext (congrArg (fun z : Subring.center (A × B) => (z : A × B).1) h0)
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := hf (fun i => ⟨((0 : A), (g i : B)), hr (g i)⟩) (by
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact Finset.sum_eq_zero fun j _ => zero_mul _
        · rw [Prod.snd_sum]
          exact hg) i
      exact Subtype.ext (congrArg (fun z : Subring.center (A × B) => (z : A × B).2) h0)
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    rw [Fintype.linearIndependent_iff] at hf hg
    refine ⟨fun i => (f i, g i), ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := hf (fun i => ⟨(c i : A × B).1, hfst (c i)⟩) (by
      have := congrArg Prod.fst hc
      rw [Prod.fst_sum] at this
      exact this) i
    have h2 := hg (fun i => ⟨(c i : A × B).2, hsnd (c i)⟩) (by
      have := congrArg Prod.snd hc
      rw [Prod.snd_sum] at this
      exact this) i
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))

/-- The rank over the centre of a product of two nontrivial rings whose ranks over their centres
are the natural numbers `a` and `b` is the smaller of `a` and `b`. -/
theorem rankOverCenter_prod_eq_min [Nontrivial A] [Nontrivial B] {a b : ℕ}
    (hA : Ring.rankOverCenterB A = a) (hB : Ring.rankOverCenterB B = b) :
    Ring.rankOverCenterB (A × B) = (min a b : ℕ) := by
  have key := natCast_le_rankOverCenter_prod_iff A B
  simp only [hA, hB, Nat.cast_le] at key
  have h1 : ((min a b : ℕ) : Cardinal) ≤ Ring.rankOverCenterB (A × B) :=
    (key _).mpr ⟨min_le_left a b, min_le_right a b⟩
  have h2 : Ring.rankOverCenterB (A × B) < ((min a b + 1 : ℕ) : Cardinal) := by
    refine lt_of_not_ge fun h => ?_
    have := (key _).mp h
    omega
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
  rw [hr] at h1 h2 ⊢
  rw [Nat.cast_le] at h1
  rw [Nat.cast_lt] at h2
  congr 1
  omega

end Prod

end Ring

namespace Unicity

open TensorProduct

/-- For an algebra that is a finite module over its centre `Z`, a domain, the rank over the
centre is the dimension of `Frac Z ⊗[Z] R` over `Frac Z`, with `Z` the centre as a
subalgebra. -/
theorem rankOverCenter_eq_finrank_fractionRing (k : Type*) {R : Type*} [Field k] [Ring R]
    [Algebra k R] [IsDomain (Subalgebra.center k R)] [Module.Finite (Subalgebra.center k R) R] :
    Ring.rankOverCenterB R =
      ((Module.finrank (FractionRing (Subalgebra.center k R))
        (FractionRing (Subalgebra.center k R) ⊗[Subalgebra.center k R] R) : ℕ) : Cardinal) := by
  rw [Ring.rankOverCenter_eq_rank_fractionRing_tensorProduct k R, Module.finrank_eq_rank]

end Unicity
