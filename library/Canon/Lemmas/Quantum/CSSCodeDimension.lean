import Canon.Lemmas.Quantum.PauliString
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The dimension of a code cut out by strings of Pauli operators

Let `a` and `b` be two families of bit patterns on a finite set of qubits, such that each pattern
of `a` meets each pattern of `b` in an even number of qubits. A vector is fixed by all the strings
`X (a i)` and `Z (b j)` exactly when its coefficients vanish outside the bit strings orthogonal to
all `b j` and are invariant under translation by the span of the `a i`. The vectors of this kind
are the functions on the cosets of this span among those bit strings, so they form a space of
dimension `2 ^ (n - rank a - rank b)`, where `n` is the number of qubits.
-/

namespace Quantum

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- For subgroups `B ≤ C` of bit strings, the vectors that vanish outside `C` and are invariant
under translation by `B` are the functions on the cosets of `B` in `C`: their space has dimension
`2 ^ (dim C - dim B)`. -/
theorem finrank_eq_two_pow_sub {B C : Submodule (ZMod 2) (ι → ZMod 2)} (hBC : B ≤ C)
    (G : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    (hG : ∀ ψ, ψ ∈ G ↔
      (∀ x ∉ C, ψ.ofLp x = 0) ∧ ∀ v ∈ B, ∀ x, ψ.ofLp (x + v) = ψ.ofLp x) :
    finrank ℂ G = 2 ^ (finrank (ZMod 2) C - finrank (ZMod 2) B) := by
  classical
  set B' : Submodule (ZMod 2) C := B.comap C.subtype
  let f : G →ₗ[ℂ] ((C ⧸ B') → ℂ) :=
    { toFun := fun ψ q => (ψ : EuclideanSpace ℂ (ι → ZMod 2)).ofLp (q.out : ι → ZMod 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hout : ∀ (ψ : EuclideanSpace ℂ (ι → ZMod 2)), ψ ∈ G → ∀ x : C,
      ψ.ofLp ((Submodule.Quotient.mk (p := B') x).out : ι → ZMod 2) = ψ.ofLp (x : ι → ZMod 2) := by
    intro ψ hψ x
    have hq : (Submodule.Quotient.mk (p := B') x).out - x ∈ B' :=
      (Submodule.Quotient.eq B').mp (Quotient.out_eq _)
    have h := ((hG ψ).mp hψ).2 _ hq x
    simpa using h
  have hinj : Function.Injective f := by
    intro ψ φ h
    ext x
    by_cases hx : x ∈ C
    · have hq := congrFun h (Submodule.Quotient.mk ⟨x, hx⟩)
      change (ψ : EuclideanSpace ℂ (ι → ZMod 2)).ofLp _ =
        (φ : EuclideanSpace ℂ (ι → ZMod 2)).ofLp _ at hq
      rw [hout _ ψ.2 ⟨x, hx⟩, hout _ φ.2 ⟨x, hx⟩] at hq
      exact hq
    · rw [((hG _).mp ψ.2).1 x hx, ((hG _).mp φ.2).1 x hx]
  have hsurj : Function.Surjective f := by
    intro g
    set ψ : EuclideanSpace ℂ (ι → ZMod 2) := WithLp.toLp 2 fun x =>
      if hx : x ∈ C then g (Submodule.Quotient.mk ⟨x, hx⟩) else 0
    have hψ : ψ ∈ G := (hG ψ).mpr ⟨fun x hx => dif_neg hx, fun v hv x => by
      by_cases hx : x ∈ C
      · have hxv : x + v ∈ C := C.add_mem hx (hBC hv)
        simp only [ψ, dif_pos hx, dif_pos hxv]
        refine congrArg g ((Submodule.Quotient.eq B').mpr ?_)
        simpa [B'] using hv
      · have hxv : x + v ∉ C := fun h => hx ((Submodule.add_mem_iff_left C (hBC hv)).mp h)
        simp only [ψ, dif_neg hx, dif_neg hxv]⟩
    refine ⟨⟨ψ, hψ⟩, funext fun q => ?_⟩
    change ψ.ofLp ((q.out : C) : ι → ZMod 2) = g q
    simp only [ψ, SetLike.coe_mem, dite_true, Subtype.coe_eta]
    exact congrArg g (Quotient.out_eq q)
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, finrank_pi,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := C ⧸ B'), ZMod.card, Submodule.finrank_quotient,
    (Submodule.comapSubtypeEquivOfLe hBC).finrank_eq]

omit [DecidableEq ι] in
/-- The bit strings orthogonal to all patterns of a family form a space of dimension the number of
qubits less the rank of the family. -/
theorem finrank_ker_mulVecLin_add_finrank_span {β : Type*} [Finite β] (b : β → ι → ZMod 2) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.of b).mulVecLin) +
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) = Fintype.card ι := by
  cases nonempty_fintype β
  have h := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := ι → ZMod 2)
    (Matrix.of b).mulVecLin
  have hrow : Matrix.rank (Matrix.of b) =
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) :=
    (Matrix.of b).rank_eq_finrank_span_row
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [← h, ← hrow, Matrix.rank, add_comm]

variable {α β : Type*} (a : α → ι → ZMod 2) (b : β → ι → ZMod 2)

/-- A vector is fixed by all the strings `X (a i)` and `Z (b j)` exactly when its coefficients
vanish outside the bit strings orthogonal to all `b j` and are invariant under translation by the
span of the `a i`. -/
theorem forall_string_eq_self_iff (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ((∀ i, pauliXString (a i) ψ = ψ) ∧ ∀ j, pauliZString (b j) ψ = ψ) ↔
      (∀ x ∉ LinearMap.ker (Matrix.of b).mulVecLin, ψ.ofLp x = 0) ∧
        ∀ v ∈ Submodule.span (ZMod 2) (Set.range a), ∀ x, ψ.ofLp (x + v) = ψ.ofLp x := by
  simp only [pauliXString_apply_eq_self_iff, pauliZString_apply_eq_self_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨fun x hx => ?_, fun v hv => ?_⟩
    · rw [LinearMap.mem_ker, funext_iff, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      exact hZ j x hj
    · induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        exact hX i
      | zero => simp
      | add u v _ _ hu hv => exact fun x => by rw [← add_assoc, hv, hu]
      | smul c v _ hv =>
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
        · simp
        · simpa using hv
  · rintro ⟨hC, hB⟩
    refine ⟨fun i => hB _ (Submodule.subset_span ⟨i, rfl⟩), fun j x hx => hC x fun h => hx ?_⟩
    exact congrFun (LinearMap.mem_ker.mp h) j

omit [DecidableEq ι] in
/-- When every pattern of `a` meets every pattern of `b` in an even number of qubits, the span of
`a` lies among the bit strings orthogonal to all patterns of `b`. -/
theorem span_le_ker_mulVecLin (hab : ∀ i j, a i ⬝ᵥ b j = 0) :
    Submodule.span (ZMod 2) (Set.range a) ≤ LinearMap.ker (Matrix.of b).mulVecLin := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  ext j
  exact (dotProduct_comm (b j) (a i)).trans (hab i j)

variable [Finite β]

/-- When every pattern of `a` meets every pattern of `b` in an even number of qubits, the space of
the vectors fixed by all the strings `X (a i)` and `Z (b j)` has dimension
`2 ^ (n - rank a - rank b)`, for `n` the number of qubits. -/
theorem finrank_eq_two_pow_of_mem_iff_forall_string_eq_self (hab : ∀ i j, a i ⬝ᵥ b j = 0)
    (G : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    (hG : ∀ ψ, ψ ∈ G ↔ (∀ i, pauliXString (a i) ψ = ψ) ∧ ∀ j, pauliZString (b j) ψ = ψ) :
    finrank ℂ G = 2 ^ (Fintype.card ι - finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range a)) -
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b))) := by
  rw [finrank_eq_two_pow_sub (span_le_ker_mulVecLin a b hab) G
    fun ψ => (hG ψ).trans (forall_string_eq_self_iff a b ψ),
    ← finrank_ker_mulVecLin_add_finrank_span b]
  congr 1
  omega

omit [Finite β] in
/-- When every pattern of `a` meets every pattern of `b` in an even number of qubits, some non-zero
vector is fixed by all the strings `X (a i)` and `Z (b j)`. -/
theorem exists_ne_zero_forall_string_eq_self (hab : ∀ i j, a i ⬝ᵥ b j = 0) :
    ∃ ψ : EuclideanSpace ℂ (ι → ZMod 2), ψ ≠ 0 ∧
      (∀ i, pauliXString (a i) ψ = ψ) ∧ ∀ j, pauliZString (b j) ψ = ψ := by
  classical
  set B := Submodule.span (ZMod 2) (Set.range a)
  refine ⟨WithLp.toLp 2 fun x => if x ∈ B then (1 : ℂ) else 0, fun h => ?_, ?_⟩
  · simpa using congrArg (fun φ : EuclideanSpace ℂ (ι → ZMod 2) => φ.ofLp 0) h
  rw [forall_string_eq_self_iff]
  refine ⟨fun x hx => if_neg fun hB => hx (span_le_ker_mulVecLin a b hab hB), fun v hv x => ?_⟩
  simp only [Submodule.add_mem_iff_left B hv]

end Quantum
