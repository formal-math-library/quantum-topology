import Canon.Other.Proofs.FiniteType.LieWeightSystem.Enveloping
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.CasimirInvariance

/-!
# The parity of the universal enveloping superalgebra

The enveloping superalgebra carries the involution which multiplies the odd generators by `-1`;
away from characteristic two its eigenspaces are the parts of the grading, for which left
multiplication by the generators is a representation. The products along chord words in it are even and central and do
not see the first point of the word.
-/

namespace Canon.FiniteType.LieSuperalgebra

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebra K L)

/-- The generators satisfy the supercommutator relation. -/
theorem toEnvelopingAlgebra_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    g.toEnvelopingAlgebra (g.bracket x y) =
      g.toEnvelopingAlgebra x * g.toEnvelopingAlgebra y -
        koszulSign K i j • (g.toEnvelopingAlgebra y * g.toEnvelopingAlgebra x) := by
  refine Eq.trans
    (RingQuot.mkAlgHom_rel K (s := g.EnvelopingRel) ⟨i, j, x, hx, y, hy, rfl, rfl⟩).symm ?_
  simp [toEnvelopingAlgebra, map_sub, map_mul, map_smul]
  rfl

/-- A linear map to an algebra which carries brackets to supercommutators extends to the enveloping
superalgebra. -/
noncomputable def envelopingLift {A : Type*} [Ring A] [Algebra K A] (f : L →ₗ[K] A)
    (hf : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
      f (g.bracket x y) = f x * f y - koszulSign K i j • (f y * f x)) :
    g.EnvelopingAlgebra →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K f, fun {a b} h => by
    obtain ⟨i, j, x, hx, y, hy, rfl, rfl⟩ := h
    simp [hf x hx y hy]⟩

@[simp] theorem envelopingLift_apply {A : Type*} [Ring A] [Algebra K A] (f : L →ₗ[K] A)
    (hf : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
      f (g.bracket x y) = f x * f y - koszulSign K i j • (f y * f x)) (x : L) :
    g.envelopingLift f hf (g.toEnvelopingAlgebra x) = f x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (TensorAlgebra.lift_ι_apply f x)

/-- Maps out of the enveloping superalgebra are determined on the generators. -/
theorem envelopingAlgebra_hom_ext {A : Type*} [Ring A] [Algebra K A]
    {φ ψ : g.EnvelopingAlgebra →ₐ[K] A}
    (h : ∀ x, φ (g.toEnvelopingAlgebra x) = ψ (g.toEnvelopingAlgebra x)) : φ = ψ :=
  RingQuot.ringQuot_ext' _ _ _ (TensorAlgebra.hom_ext (LinearMap.ext h))

/-- The parity operator carries a bracket of homogeneous elements as it does their product. -/
theorem parityOperator_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    g.toSuperGrading.parityOperator (g.bracket x y) =
      (koszulSign K i i * koszulSign K j j) • g.bracket x y := by
  rw [g.toSuperGrading.parityOperator_apply_mem (g.bracket_mem x hx y hy)]
  rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The parity involution of the enveloping superalgebra. -/
noncomputable def envelopingParity : g.EnvelopingAlgebra →ₐ[K] g.EnvelopingAlgebra :=
  g.envelopingLift (g.toEnvelopingAlgebra ∘ₗ g.toSuperGrading.parityOperator)
    fun i j x hx y hy => by
      simp only [LinearMap.comp_apply, g.parityOperator_bracket hx hy,
        g.toSuperGrading.parityOperator_apply_mem hx,
        g.toSuperGrading.parityOperator_apply_mem hy, map_smul, g.toEnvelopingAlgebra_bracket hx hy,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      ring_nf

/-- A homogeneous generator is multiplied by its sign. -/
theorem envelopingParity_apply_mem {i : ZMod 2} {x : L} (hx : x ∈ g.part i) :
    g.envelopingParity (g.toEnvelopingAlgebra x) =
      koszulSign K i i • g.toEnvelopingAlgebra x := by
  simp [envelopingParity, g.toSuperGrading.parityOperator_apply_mem hx]

theorem envelopingParity_involutive : Function.Involutive g.envelopingParity := fun v => by
  have h : g.envelopingParity.comp g.envelopingParity = AlgHom.id K _ :=
    g.envelopingAlgebra_hom_ext fun x => by
      have hx := Submodule.projection_add_projection_eq_self g.isCompl x
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← hx, map_add, map_add, map_add,
        g.envelopingParity_apply_mem (Submodule.projection_apply_mem _ _), map_smul,
        g.envelopingParity_apply_mem (Submodule.projection_apply_mem _ _),
        g.envelopingParity_apply_mem (Submodule.projection_apply_mem _ _), map_smul,
        g.envelopingParity_apply_mem (Submodule.projection_apply_mem _ _), smul_smul, smul_smul,
        koszulSign_mul_self, koszulSign_mul_self, one_smul, one_smul]
  exact DFunLike.congr_fun h v

/-- The parity involution acts on each part of the grading by its sign. -/
theorem envelopingParity_apply_of_mem {i : ZMod 2} {v : g.EnvelopingAlgebra}
    (hv : v ∈ g.envelopingGrading.part i) : g.envelopingParity v = koszulSign K i i • v := by
  have hsign : ∀ i j : ZMod 2,
      koszulSign K i i * koszulSign K j j = koszulSign K (i + j) (i + j) := fun i j => by
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl, rfl⟩ := hv
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      rw [g.envelopingParity_apply_mem (hw p List.mem_cons_self),
        ih fun q hq => hw q (List.mem_cons_of_mem _ hq), smul_mul_smul_comm, hsign]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

variable [NeZero (2 : K)]

/-- Away from characteristic two the even part consists of the elements fixed by the involution,
the odd part of those it negates. -/
theorem mem_envelopingGrading {i : ZMod 2} {v : g.EnvelopingAlgebra} :
    v ∈ g.envelopingGrading.part i ↔ g.envelopingParity v = koszulSign K i i • v := by
  refine ⟨g.envelopingParity_apply_of_mem, fun h => ?_⟩
  have hv : v ∈ g.envelopingGrading.part 0 ⊔ g.envelopingGrading.part 1 := by
    rw [g.envelopingGrading.isCompl.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, g.envelopingParity_apply_of_mem ha, g.envelopingParity_apply_of_mem hb] at h
  rcases zmod_two_eq i with rfl | rfl
  · rw [koszulSign_zero_left, koszulSign_one_one, one_smul, one_smul, neg_smul, one_smul,
      add_right_inj, neg_eq_iff_add_eq_zero, ← two_smul K] at h
    rw [(smul_eq_zero.1 h).resolve_left (NeZero.ne 2), add_zero]
    exact ha
  · rw [koszulSign_zero_left, koszulSign_one_one, one_smul, neg_smul, neg_smul, one_smul, one_smul,
      neg_add, add_left_inj, eq_neg_iff_add_eq_zero, ← two_smul K] at h
    rw [(smul_eq_zero.1 h).resolve_left (NeZero.ne 2), zero_add]
    exact hb

/-- Left multiplication by the generators, a representation on the enveloping superalgebra. -/
noncomputable def regularRepresentation : g.Representation g.envelopingGrading where
  toLinearMap := (Algebra.lmul K g.EnvelopingAlgebra).toLinearMap ∘ₗ g.toEnvelopingAlgebra
  map_mem i x hx j v hv := by
    rw [mem_envelopingGrading] at hv ⊢
    change g.envelopingParity (g.toEnvelopingAlgebra x * v) = _ • (g.toEnvelopingAlgebra x * v)
    rw [map_mul, g.envelopingParity_apply_mem hx, hv, smul_mul_smul_comm]
    congr 1
    rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  map_bracket i j x hx y hy := LinearMap.ext fun v => by
    change g.toEnvelopingAlgebra (g.bracket x y) * v =
      g.toEnvelopingAlgebra x * (g.toEnvelopingAlgebra y * v) -
        koszulSign K i j • (g.toEnvelopingAlgebra y * (g.toEnvelopingAlgebra x * v))
    rw [g.toEnvelopingAlgebra_bracket hx hy, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc]

theorem regularRepresentation_apply (x : L) (v : g.EnvelopingAlgebra) :
    g.regularRepresentation.toLinearMap x v = g.toEnvelopingAlgebra x * v :=
  rfl

end Canon.FiniteType.LieSuperalgebra
