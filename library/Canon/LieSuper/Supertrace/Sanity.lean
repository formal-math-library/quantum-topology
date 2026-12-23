/-
Tests for the supertrace of an endomorphism of a super vector space.
-/
import Canon.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Tests for the supertrace

* The supertrace is the trace of the even block minus the trace of the odd block; in a basis of
  homogeneous vectors it is the supertrace of the matrix.
* The supertrace of the identity is the superdimension; on a purely even space the supertrace is
  the trace, on a purely odd space minus the trace.
* The supertrace vanishes on supercommutators: `str (f h) = (-1)^(|f| |h|) str (h f)`, and the
  form `str (f h)` is invariant for the supercommutator.
* Values on the super line `ℚ^(1|1)`: the supertrace of `f` is `f₁₁ - f₂₂`, the diagonal map
  with entries `a`, `b` has supertrace `a - b`, the identity has supertrace `0` and trace `2`;
  the form `str (f h)` on the endomorphisms, the example of the source, is non-degenerate, with
  its values on the odd basis maps.
* On the twisted super line, where `[h, q] = q` for the even `h` and the odd `q`, the square of
  `ad h` has supertrace `-1` and trace `1`.
* On a module without a finite basis the supertrace is zero, as the trace of Mathlib is.
* The parity operator is an involution, the identity on even and minus the identity on odd
  elements.
-/

namespace LieSuper.SupertraceSanity

open LieSuperalgebraB.Witness

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (part : ZMod 2 → Submodule R L) (hc : IsCompl (part 0) (part 1))

/-- Default. On a module without a finite basis the supertrace is zero, as the trace of Mathlib
is. -/
theorem supertrace_eq_zero_of_not_exists_basis
    (h : ¬∃ s : Finset L, Nonempty (Module.Basis s R L)) : supertrace part hc = 0 := by
  ext f
  rw [supertrace, LinearMap.comp_apply, LinearMap.trace, dif_neg h]
  rfl

/-- Value. The supertrace of `f` is the trace of `P ∘ f` for the operator `P` that is the
identity on even elements and minus the identity on odd elements. -/
theorem supertrace_eq_trace_parity_mul (P : Module.End R L) (h0 : ∀ x ∈ part 0, P x = x)
    (h1 : ∀ x ∈ part 1, P x = -x) (f : Module.End R L) :
    supertrace part hc f = LinearMap.trace R L (P * f) := by
  have hP : parityOperator part hc = P := by
    refine linearMap_ext_of_parts part hc fun a x hx => ?_
    rcases ZMod.two_eq_zero_or_one a with rfl | rfl
    · rw [parityOperator_apply_of_mem_zero part hc hx, h0 x hx]
    · rw [parityOperator_apply_of_mem_one part hc hx, h1 x hx]
  rw [supertrace_apply, hP]

/-- Value. The parity operator is the identity on even elements and minus the identity on odd
elements. -/
theorem parityOperator_values {x y : L} (hx : x ∈ part 0) (hy : y ∈ part 1) :
    parityOperator part hc x = x ∧ parityOperator part hc y = -y :=
  ⟨parityOperator_apply_of_mem_zero part hc hx, parityOperator_apply_of_mem_one part hc hy⟩

/-- Property. The parity operator is an involution. -/
theorem parityOperator_mul_self : parityOperator part hc * parityOperator part hc = 1 := by
  refine linearMap_ext_of_parts part hc fun a x hx => ?_
  rw [Module.End.mul_apply, parityOperator_apply_of_mem part hc hx, map_smul,
    parityOperator_apply_of_mem part hc hx, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul, Module.End.one_apply]

/-- Link. In a basis of homogeneous vectors, `b a` of degree `ε a`, the supertrace of an
endomorphism is the supertrace of its matrix, the sum of the diagonal entries at the even basis
vectors minus the sum of those at the odd ones. -/
theorem supertrace_eq_matrix_supertrace_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R L) (ε : ι → ZMod 2) (hb : ∀ a, b a ∈ part (ε a))
    (f : Module.End R L) :
    supertrace part hc f = Matrix.supertrace ε (LinearMap.toMatrix b b f) :=
  supertrace_eq_matrix_supertrace part hc b ε hb f

/-- Degenerate case. On a purely even space, an ordinary module, the supertrace is the trace. -/
theorem supertrace_eq_trace_of_purely_even (h : ∀ x : L, x ∈ part 0) (f : Module.End R L) :
    supertrace part hc f = LinearMap.trace R L f :=
  supertrace_eq_trace_of_even part hc h f

/-- Degenerate case. On a purely odd space the supertrace is minus the trace. -/
theorem supertrace_eq_neg_trace_of_purely_odd (h : ∀ x : L, x ∈ part 1) (f : Module.End R L) :
    supertrace part hc f = -LinearMap.trace R L f :=
  supertrace_eq_neg_trace_of_odd part hc h f

/-- Property. The supertrace vanishes on supercommutators: for an endomorphism `f` of degree `i`
and an endomorphism `h` of degree `j`, `str (f h) = (-1)^(i j) str (h f)`. -/
theorem supertrace_mul_comm_eq {i j : ZMod 2} {f h : Module.End R L}
    (hf : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x ∈ part (a + i))
    (hh : ∀ (a : ZMod 2) (x : L), x ∈ part a → h x ∈ part (a + j)) :
    supertrace part hc (f * h) = (-1 : R) ^ (i.val * j.val) * supertrace part hc (h * f) :=
  supertrace_mul_comm part hc hf hh

/-- Property of the source. The form `(f, h) ↦ str (f h)` on the endomorphisms is invariant for
the supercommutator `[f, z] = f z - (-1)^(|f| |z|) z f`: for `f`, `z`, `h` of degrees `i`, `j`,
`l`, `str ([f, z] h) = str (f [z, h])`. -/
theorem supertrace_supercommutator_mul {i j l : ZMod 2} {f z h : Module.End R L}
    (hf : ∀ (a : ZMod 2) (x : L), x ∈ part a → f x ∈ part (a + i))
    (hz : ∀ (a : ZMod 2) (x : L), x ∈ part a → z x ∈ part (a + j))
    (hh : ∀ (a : ZMod 2) (x : L), x ∈ part a → h x ∈ part (a + l)) :
    supertrace part hc ((f * z - (-1 : R) ^ (i.val * j.val) • (z * f)) * h) =
      supertrace part hc (f * (z * h - (-1 : R) ^ (j.val * l.val) • (h * z))) := by
  have hfh : ∀ (a : ZMod 2) (x : L), x ∈ part a → (f * h) x ∈ part (a + (l + i)) := by
    intro a x hx
    rw [Module.End.mul_apply, ← add_assoc]
    exact hf _ _ (hh a x hx)
  have key := supertrace_mul_comm part hc hz hfh
  have hsign : (-1 : R) ^ (i.val * j.val) * (-1) ^ (j.val * (l + i).val) =
      (-1) ^ (j.val * l.val) := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one l with rfl | rfl <;> simp [ZMod.val_one, h11]
  rw [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, map_sub, map_sub, map_smul, map_smul,
    mul_assoc z f h, key, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsign, mul_assoc f z h,
    mul_assoc f h z]

end General

section Field

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (part : ZMod 2 → Submodule k V) (hc : IsCompl (part 0) (part 1))

/-- The formula of the source. The supertrace of an endomorphism `f` of a finite-dimensional
super vector space is the trace of the block of `f` from the even part to the even part minus
the trace of its block from the odd part to the odd part. -/
theorem supertrace_eq_trace_even_block_sub_trace_odd_block (f : Module.End k V) :
    supertrace part hc f =
      LinearMap.trace k (part 0)
          ((part 0).projectionOnto (part 1) hc ∘ₗ f ∘ₗ (part 0).subtype) -
        LinearMap.trace k (part 1)
          ((part 1).projectionOnto (part 0) hc.symm ∘ₗ f ∘ₗ (part 1).subtype) :=
  supertrace_eq_trace_sub_trace part hc f

/-- Value. The supertrace of the identity is the superdimension `dim V₀ - dim V₁`. -/
theorem supertrace_one_eq :
    supertrace part hc 1 = (Module.finrank k (part 0) : k) - Module.finrank k (part 1) :=
  supertrace_one part hc

omit [FiniteDimensional k V] in
/-- Property. An odd endomorphism, one that exchanges the even and the odd part, has supertrace
zero in characteristic zero. -/
theorem supertrace_eq_zero_of_odd [CharZero k] {f : Module.End k V}
    (hf : ∀ (a : ZMod 2) (x : V), x ∈ part a → f x ∈ part (a + 1)) :
    supertrace part hc f = 0 := by
  have h := supertrace_mul_comm_of_degree part hc hf 1
  rw [mul_one, one_mul, ZMod.val_one, pow_one, neg_one_mul] at h
  have h2 : (2 : k) * supertrace part hc f = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

end Field

/-! ### The super line `ℚ^(1|1)` -/

/-- The parity operator of the super line fixes the first axis and negates the second. -/
theorem superLine_parityOperator :
    parityOperator superLine.part superLine.isCompl =
      LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
  refine linearMap_ext_of_parts superLine.part superLine.isCompl fun a x hx => ?_
  rcases ZMod.two_eq_zero_or_one a with rfl | rfl
  · rw [parityOperator_apply_of_mem_zero _ _ hx]
    have h2 := mem_superLine_part_zero.1 hx
    ext <;> simp [h2]
  · rw [parityOperator_apply_of_mem_one _ _ hx]
    have h1 := mem_superLine_part_one.1 hx
    ext <;> simp [h1]

/-- Value. On the super line the diagonal map with entry `a` on the even axis and `b` on the odd
axis has supertrace `a - b`. -/
theorem superLine_supertrace_diagonal (a b : ℚ) :
    supertrace superLine.part superLine.isCompl
        (LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id) : Module.End ℚ (ℚ × ℚ)) =
      a - b := by
  rw [supertrace_apply, superLine_parityOperator]
  have h : (LinearMap.prodMap LinearMap.id (-LinearMap.id) : Module.End ℚ (ℚ × ℚ)) *
      LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id) =
        LinearMap.prodMap (a • LinearMap.id) (-(b • LinearMap.id)) := by
    ext <;> simp
  rw [h, LinearMap.trace_prodMap', map_smul, map_neg, map_smul, LinearMap.trace_id]
  simp [sub_eq_add_neg]

/-- Value. The identity of the super line has supertrace zero. -/
theorem superLine_supertrace_one : supertrace superLine.part superLine.isCompl 1 = 0 := by
  have h := superLine_supertrace_diagonal 1 1
  rw [one_smul, LinearMap.prodMap_id, sub_self] at h
  exact h

/-- Non-example. On the super line the supertrace differs from the trace: the identity has
trace two. -/
theorem superLine_supertrace_ne_trace :
    supertrace superLine.part superLine.isCompl ≠ LinearMap.trace ℚ (ℚ × ℚ) := by
  intro h
  have h1 := congrArg (fun F => F 1) h
  simp only [superLine_supertrace_one, LinearMap.trace_one] at h1
  rw [Module.finrank_prod, Module.finrank_self] at h1
  norm_num at h1

/-- The standard basis of the super line is homogeneous: the first vector is even, the second
odd. -/
theorem superLine_basis_mem (a : Fin 2) :
    Module.Basis.finTwoProd ℚ a ∈ superLine.part (![0, 1] a) := by
  fin_cases a
  · exact mem_superLine_part_zero.2 (by simp)
  · exact mem_superLine_part_one.2 (by simp)

/-- Value. On the super line the supertrace of an endomorphism `f` is its diagonal entry on the
even axis minus its diagonal entry on the odd axis. -/
theorem superLine_supertrace_eq (f : Module.End ℚ (ℚ × ℚ)) :
    supertrace superLine.part superLine.isCompl f = (f (1, 0)).1 - (f (0, 1)).2 := by
  rw [supertrace_eq_matrix_supertrace superLine.part superLine.isCompl
    (Module.Basis.finTwoProd ℚ) ![0, 1] superLine_basis_mem, Matrix.supertrace_apply,
    Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, ZMod.val_one, sub_eq_add_neg]

/-- Value. The example of the source: on the space of dimension `1 + 1` let `G` be the projection
onto the odd axis, `Q₊` the map sending the even basis vector to the odd one and `Q₋` the map
sending the odd basis vector to the even one.  The form `⟨x, y⟩ = str (x y)` has `⟨G, G⟩ = -1`,
`⟨Q₊, Q₋⟩ = -1` and `⟨Q₋, Q₊⟩ = 1`. -/
theorem superLine_supertrace_mul_values :
    supertrace superLine.part superLine.isCompl
        ((LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) *
          (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) : Module.End ℚ (ℚ × ℚ)) = -1 ∧
      supertrace superLine.part superLine.isCompl
        ((LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) *
          (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) : Module.End ℚ (ℚ × ℚ)) = -1 ∧
      supertrace superLine.part superLine.isCompl
        ((LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) *
          (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) : Module.End ℚ (ℚ × ℚ)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [superLine_supertrace_eq] <;> simp

/-- Property of the source. On the space of dimension `1 + 1` the form `⟨x, y⟩ = str (x y)` on
the endomorphisms is non-degenerate. -/
theorem superLine_supertrace_mul_nondegenerate (f : Module.End ℚ (ℚ × ℚ))
    (hf : ∀ h : Module.End ℚ (ℚ × ℚ), supertrace superLine.part superLine.isCompl (f * h) = 0) :
    f = 0 := by
  have h1 := hf (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
  have h2 := hf (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
  have h3 := hf (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
  have h4 := hf (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
  rw [superLine_supertrace_eq] at h1 h2 h3 h4
  simp [Prod.mk_zero_zero] at h1 h2 h3 h4
  refine LinearMap.ext fun x => ?_
  have hx : x = x.1 • ((1 : ℚ), (0 : ℚ)) + x.2 • ((0 : ℚ), (1 : ℚ)) := by
    ext <;> simp
  rw [hx, map_add, map_smul, map_smul]
  have e1 : f (1, 0) = 0 := Prod.ext h1 h3
  have e2 : f (0, 1) = 0 := Prod.ext h2 h4
  rw [e1, e2]
  simp

/-! ### The twisted super line -/

/-- Value. On the twisted super line, with even basis vector `h`, odd basis vector `q` and
`[h, q] = q`, the square of `ad h` is the projection onto the odd axis: its supertrace is `-1`
while its trace is `1`. -/
theorem twistedSuperLine_supertrace_ad_sq :
    supertrace twistedSuperLine.part twistedSuperLine.isCompl
        (twistedSuperLine.bracket (1, 0) * twistedSuperLine.bracket (1, 0)) = -1 ∧
      LinearMap.trace ℚ (ℚ × ℚ)
        (twistedSuperLine.bracket (1, 0) * twistedSuperLine.bracket (1, 0)) = 1 := by
  constructor
  · have h := twistedSuperLine_supertrace_bracket_mul_bracket (1, 0) (1, 0)
    rw [mul_one] at h
    exact h
  · rw [LinearMap.trace_eq_matrix_trace ℚ (Module.Basis.finTwoProd ℚ), Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, twistedSuperLine_bracket]

/-! ### The planes `ℚ^(2|0)` and `ℚ^(0|2)` -/

/-- Value. The identity of the even plane has supertrace two. -/
theorem evenPlane_supertrace_one : supertrace evenPlane.part evenPlane.isCompl 1 = 2 := by
  rw [supertrace_eq_trace_of_even evenPlane.part evenPlane.isCompl mem_evenPart_zero,
    LinearMap.trace_one, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- Value. The identity of the odd plane has supertrace minus two. -/
theorem oddPlane_supertrace_one : supertrace oddPlane.part oddPlane.isCompl 1 = -2 := by
  rw [supertrace_eq_neg_trace_of_odd oddPlane.part oddPlane.isCompl mem_oddPlane_part_one,
    LinearMap.trace_one, Module.finrank_prod, Module.finrank_self]
  norm_num

end LieSuper.SupertraceSanity
