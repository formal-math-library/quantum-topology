/-
The square lengths of the roots of a Cartan datum, and symmetrizers of indecomposable data.
-/
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Square lengths of roots

The reflections of the root lattice preserve the invariant form, so every root of a Cartan datum
has the square length `2 * d i` of a simple root (`exists_rootNorm_eq_of_mem_roots`), and the set
of square lengths of the roots is the set of the numbers `2 * d i` (`image_rootNorm_roots`).
The quotient of the greatest by the least square length is therefore the quotient of the
greatest by the least symmetrizer (`sSup_div_sInf_rootNorm_roots`).

On an indecomposable datum the symmetrizers are determined by the Cartan matrix up to a common
factor (`IsIndecomposable.d_mul_eq`): any other family `D` with `D i * a i j = D j * a j i` is
proportional to `d`.  A datum on `Fin (n + 1)` in which every index other than `0` is joined to
a smaller one by a nonzero Cartan integer is indecomposable (`isIndecomposable_of_exists_lt`),
and so is any datum whose indices descend to one of them along nonzero Cartan integers
(`isIndecomposable_of_exists_rank_lt`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-! ### Square lengths of roots -/

/-- The reflection `β ↦ β - ⟨β, α_i^∨⟩ α_i` of the root lattice preserves the square length. -/
theorem rootNorm_rootReflection [DecidableEq I] (i : I) (β : I → ℤ) :
    C.rootNorm (C.rootReflection i β) = C.rootNorm β := by
  rw [rootReflection, rootNorm_sub, rootNorm_smul, rootNorm_single, toWeight_smul,
    form_smul_right, form_toWeight_comm, form_single_left]
  ring

/-- Every root has the square length `2 * d i` of some simple root. -/
theorem exists_rootNorm_eq_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, C.rootNorm β = 2 * C.d i := by
  classical
  refine C.roots_induction (P := fun β => ∃ i, C.rootNorm β = 2 * C.d i)
    (fun i => ⟨i, C.rootNorm_single i⟩) ?_ hβ
  rintro i β - ⟨j, hj⟩
  exact ⟨j, by rw [rootNorm_rootReflection, hj]⟩

/-- The square lengths of the roots are the numbers `2 * d i`. -/
theorem image_rootNorm_roots :
    C.rootNorm '' C.roots = Set.range fun i => (2 * C.d i : ℤ) := by
  classical
  ext t
  constructor
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Pi.single i 1, C.single_mem_roots i, C.rootNorm_single i⟩

/-- If the symmetrizer `d i₀` is the greatest one, `2 * d i₀` is the greatest square length of a
root. -/
theorem isGreatest_rootNorm_roots {i₀ : I} (hmax : ∀ i, C.d i ≤ C.d i₀) :
    IsGreatest (C.rootNorm '' C.roots) (2 * C.d i₀) := by
  rw [image_rootNorm_roots]
  refine ⟨⟨i₀, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have := hmax i
  show (2 * (C.d i : ℤ)) ≤ 2 * C.d i₀
  omega

/-- If the symmetrizer `d j₀` is the least one, `2 * d j₀` is the least square length of a
root. -/
theorem isLeast_rootNorm_roots {j₀ : I} (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    IsLeast (C.rootNorm '' C.roots) (2 * C.d j₀) := by
  rw [image_rootNorm_roots]
  refine ⟨⟨j₀, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have := hmin i
  show (2 * (C.d j₀ : ℤ)) ≤ 2 * C.d i
  omega

/-- The integer part of the quotient of the greatest by the least square length of a root is
the integer part of the quotient of the greatest by the least symmetrizer. -/
theorem sSup_div_sInf_rootNorm_roots {i₀ j₀ : I} (hmax : ∀ i, C.d i ≤ C.d i₀)
    (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = C.d i₀ / C.d j₀ := by
  rw [(C.isGreatest_rootNorm_roots hmax).csSup_eq, (C.isLeast_rootNorm_roots hmin).csInf_eq,
    Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2), ← Int.natCast_ediv, Int.toNat_natCast]

/-! ### Symmetrizers of an indecomposable datum -/

omit [Fintype I] in
/-- A Cartan integer `a i j` vanishes exactly when `a j i` does. -/
theorem cartan_eq_zero_iff (i j : I) : C.cartan i j = 0 ↔ C.cartan j i = 0 := by
  have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
  have h := C.symm i j
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hj
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hi

variable {C}

/-- On an indecomposable Cartan datum the symmetrizers are determined up to a common factor:
a family `D` with `D i * a i j = D j * a j i` is proportional to the symmetrizers `d`. -/
theorem IsIndecomposable.d_mul_eq (hC : C.IsIndecomposable) (D : I → ℕ)
    (hD : ∀ i j, (D i : ℤ) * C.cartan i j = D j * C.cartan j i) (i j : I) :
    C.d i * D j = C.d j * D i := by
  classical
  obtain ⟨⟨i₀⟩, hind⟩ := hC
  have hpos : ∀ i, (0 : ℤ) < C.d i := fun i => by exact_mod_cast C.d_pos i
  -- the indices whose symmetrizer is in the same proportion as at `i₀`
  have key : ∀ k, (C.d k : ℤ) * D i₀ = D k * C.d i₀ := by
    have hS := hind (Finset.univ.filter fun k => (C.d k : ℤ) * D i₀ = D k * C.d i₀)
      ⟨i₀, by simp [mul_comm]⟩ ?_
    · intro k
      have := Finset.mem_univ k
      rw [← hS] at this
      exact (Finset.mem_filter.mp this).2
    · intro k hk l hl
      by_contra hkl
      apply hl
      have hk' := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
      have h1 := C.symm k l
      have h2 := hD k l
      -- `D l * d k = d l * D k`, as `a k l ≠ 0`
      have h3 : (D l : ℤ) * C.d k = C.d l * D k := by
        apply mul_right_cancel₀ hkl
        calc (D l : ℤ) * C.d k * C.cartan k l = D l * (C.d k * C.cartan k l) := by ring
          _ = D l * (C.d l * C.cartan l k) := by rw [h1]
          _ = C.d l * (D l * C.cartan l k) := by ring
          _ = C.d l * (D k * C.cartan k l) := by rw [h2]
          _ = C.d l * D k * C.cartan k l := by ring
      apply mul_left_cancel₀ (hpos k).ne'
      calc (C.d k : ℤ) * (C.d l * D i₀) = C.d l * (C.d k * D i₀) := by ring
        _ = C.d l * (D k * C.d i₀) := by rw [hk']
        _ = C.d l * D k * C.d i₀ := by ring
        _ = D l * C.d k * C.d i₀ := by rw [h3]
        _ = C.d k * (D l * C.d i₀) := by ring
  have hi := key i
  have hj := key j
  have : (C.d i : ℤ) * D j = C.d j * D i := by
    apply mul_right_cancel₀ (hpos i₀).ne'
    calc (C.d i : ℤ) * D j * C.d i₀ = C.d i * (D j * C.d i₀) := by ring
      _ = C.d i * (C.d j * D i₀) := by rw [hj]
      _ = C.d j * (C.d i * D i₀) := by ring
      _ = C.d j * (D i * C.d i₀) := by rw [hi]
      _ = C.d j * D i * C.d i₀ := by ring
  exact_mod_cast this

/-- On an indecomposable Cartan datum, a positive family `D` with `D i * a i j = D j * a j i`
has its greatest and least members at the same indices as the symmetrizers, and the integer
part of the quotient of the greatest by the least square length of a root is the integer part
of the quotient of the greatest by the least member of `D`. -/
theorem IsIndecomposable.sSup_div_sInf_rootNorm_roots (hC : C.IsIndecomposable) (D : I → ℕ)
    (hD0 : ∀ i, 0 < D i) (hD : ∀ i j, (D i : ℤ) * C.cartan i j = D j * C.cartan j i)
    {i₀ j₀ : I} (hmax : ∀ i, D i ≤ D i₀) (hmin : ∀ i, D j₀ ≤ D i) :
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat = D i₀ / D j₀ := by
  have hmax' : ∀ i, C.d i ≤ C.d i₀ := fun i => by
    have h := hC.d_mul_eq D hD i i₀
    have h' : C.d i * D i₀ ≤ C.d i₀ * D i₀ := h ▸ Nat.mul_le_mul_left _ (hmax i)
    exact Nat.le_of_mul_le_mul_right h' (hD0 i₀)
  have hmin' : ∀ i, C.d j₀ ≤ C.d i := fun i => by
    have h := hC.d_mul_eq D hD j₀ i
    have h' : C.d j₀ * D i ≤ C.d i * D i := h ▸ Nat.mul_le_mul_left _ (hmin i)
    exact Nat.le_of_mul_le_mul_right h' (hD0 i)
  rw [C.sSup_div_sInf_rootNorm_roots hmax' hmin']
  have h := hC.d_mul_eq D hD i₀ j₀
  calc C.d i₀ / C.d j₀ = C.d i₀ * D j₀ / (C.d j₀ * D j₀) :=
        (Nat.mul_div_mul_right _ _ (hD0 j₀)).symm
    _ = C.d j₀ * D i₀ / (C.d j₀ * D j₀) := by rw [h]
    _ = D i₀ / D j₀ := Nat.mul_div_mul_left _ _ (C.d_pos j₀)

/-- A Cartan datum is indecomposable as soon as, for some function `r` from the indices to the
natural numbers and some index `i₀`, every index `i` other than `i₀` is joined by a nonzero
Cartan integer to an index `j` with `r j < r i`. -/
theorem isIndecomposable_of_exists_rank_lt {C : CartanDatum I} (r : I → ℕ) (i₀ : I)
    (h : ∀ i, i ≠ i₀ → ∃ j, r j < r i ∧ C.cartan i j ≠ 0) : C.IsIndecomposable := by
  refine ⟨⟨i₀⟩, fun S hS hclosed => ?_⟩
  -- from any element of `S` one descends to `i₀` inside `S`
  have hdown : ∀ m : ℕ, ∀ k ∈ S, r k = m → i₀ ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hm
      by_cases hk0 : k = i₀
      · exact hk0 ▸ hk
      · obtain ⟨j, hj, hcj⟩ := h k hk0
        have hjS : j ∈ S := by
          by_contra hjS
          exact hcj (hclosed k hk j hjS)
        exact ih (r j) (hm ▸ hj) j hjS rfl
  obtain ⟨k, hk⟩ := hS
  have h0 : i₀ ∈ S := hdown (r k) k hk rfl
  -- and from `i₀` one climbs to every index
  have hup : ∀ m : ℕ, ∀ i, r i = m → i ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hi0 : i = i₀
      · exact hi0 ▸ h0
      · obtain ⟨j, hj, hcj⟩ := h i hi0
        have hjS : j ∈ S := ih (r j) (hi ▸ hj) j rfl
        by_contra hiS
        exact hcj ((C.cartan_eq_zero_iff j i).mp (hclosed j hjS i hiS))
  exact Finset.eq_univ_of_forall fun i => hup (r i) i rfl

/-- A Cartan datum on `Fin (n + 1)` in which every index other than `0` is joined to a smaller
index by a nonzero Cartan integer is indecomposable. -/
theorem isIndecomposable_of_exists_lt {n : ℕ} {C : CartanDatum (Fin (n + 1))}
    (h : ∀ i : Fin (n + 1), i ≠ 0 → ∃ j, j < i ∧ C.cartan i j ≠ 0) : C.IsIndecomposable :=
  isIndecomposable_of_exists_rank_lt (fun i => i.val) 0 h

end CartanDatum

end QuantumGroup
