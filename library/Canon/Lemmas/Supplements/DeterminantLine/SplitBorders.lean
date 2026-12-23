/-
Borders that split off the kernel and the cokernel of a linear map, and their relative signs.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FurtherNotions.OrientationTransport.DeterminantLine

/-!
# Borders from bases of the kernel and of the cokernel

Let `D` be linear on the subspace `U0` of admitted unknowns, with right-hand sides in `T0`.  A basis
of its kernel and one of its cokernel give a framing: the equations are the coordinates on the
kernel, extended to all unknowns, and the vectors represent the basis of the cokernel.  Two such
framings differ by the sign by which the two generators of the determinant line
`det (ker D) ⊗ (det (coker D))^*` differ.

## Main results

* `Supplements.DeterminantLine.isFraming_split`: these borders are framings.
* `Supplements.DeterminantLine.relSign_split`: their relative signs.
-/

open SingularInstanton Module
open scoped TensorProduct

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} (hD : IsLinearMap ℝ fun u : U0 => D u) (T0 : Submodule ℝ T)

/-- The kernel of the map: the admitted unknowns that it takes to zero. -/
abbrev kernel : Submodule ℝ U0 :=
  LinearMap.ker (IsLinearMap.mk' _ hD)

/-- The admitted right-hand sides that are values of the map. -/
abbrev image : Submodule ℝ T0 :=
  (LinearMap.range (IsLinearMap.mk' _ hD)).comap T0.subtype

/-- The determinant line `det (ker D) ⊗ (det (coker D))^*` of the map. -/
abbrev Line : Type _ :=
  detLine ℝ (kernel hD) ⊗[ℝ] Dual ℝ (detLine ℝ (T0 ⧸ image hD T0))

variable {hD T0} {p q : ℕ}

/-- The equations `Q` and the vectors `ψ` *split off* the kernel and the cokernel for the bases `k`
and `c`: on the kernel the equations are the coordinates for `k`, and the vectors represent `c`. -/
structure IsSplit (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0))
    (ψ : Fin q → T0) (Q : U →ₗ[ℝ] Fin p → ℝ) : Prop where
  mk_eq : ∀ j, Submodule.Quotient.mk (ψ j) = c j
  apply_eq : ∀ i, Q (k i : U0) = Pi.single i 1

/-- Bases of the kernel and of the cokernel are split off by some equations and vectors. -/
theorem exists_isSplit (k : Basis (Fin p) ℝ (kernel hD))
    (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) : ∃ ψ Q, IsSplit k c ψ Q := by
  choose ψ hψ using fun j => Submodule.Quotient.mk_surjective _ (c j)
  obtain ⟨Q₁, h₁⟩ := LinearMap.exists_extend (k.equivFun : kernel hD →ₗ[ℝ] Fin p → ℝ)
  obtain ⟨Q, h⟩ := LinearMap.exists_extend Q₁
  refine ⟨ψ, Q, hψ, fun i => ?_⟩
  have h2 : Q (k i : U0) = Q₁ (k i) := LinearMap.congr_fun h (k i : U0)
  have h3 : Q₁ (k i) = k.equivFun (k i) := LinearMap.congr_fun h₁ (k i)
  rw [h2, h3]
  funext l
  simp [Pi.single_apply, eq_comm]

variable {k k' : Basis (Fin p) ℝ (kernel hD)} {c c' : Basis (Fin q) ℝ (T0 ⧸ image hD T0)}
  {ψ ψ' : Fin q → T0} {Q Q' : U →ₗ[ℝ] Fin p → ℝ}

/-- The border of equations and vectors, with the matrix zero. -/
abbrev border (ψ : Fin q → T0) (Q : U →ₗ[ℝ] Fin p → ℝ) : Border U T :=
  ⟨q, p, fun j => ψ j, Q, 0⟩

/-- On the kernel the equations are the coordinates. -/
theorem IsSplit.apply_kernel (h : IsSplit k c ψ Q) (x : kernel hD) : Q (x : U0) = k.equivFun x := by
  conv_lhs => rw [← k.sum_equivFun x]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
  funext i
  simp only [SetLike.val_smul, map_smul, h.apply_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The class in the cokernel of a combination of the vectors. -/
theorem IsSplit.mk_sum (h : IsSplit k c ψ Q) (x : Fin q → ℝ) :
    (Submodule.Quotient.mk (∑ j, x j • ψ j) : T0 ⧸ image hD T0) = ∑ j, x j • c j := by
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Submodule.mkQ_apply, h.mk_eq]

/-- **A border that splits off kernel and cokernel is a framing.** -/
theorem isFraming_split (h : IsSplit k c ψ Q) : (border ψ Q).IsFraming D U0 T0 Set.univ := by
  refine (Border.isFraming_mk_iff _ _ _).2 ⟨fun j => (ψ j).2, fun _ => trivial,
    fun u _ v _ => map_add Q u v, fun r u _ => map_smul Q r u, fun f hf y => ?_⟩
  have hx : ∀ (u : U) (x : Fin q → ℝ),
      Border.extend D (fun j => (ψ j : T)) Q 0 (u, x) = (D u + ∑ j, x j • (ψ j : T), Q u) :=
    fun u x => by simp [Border.extend]
  have hmem : ∀ (t : T0), (Submodule.Quotient.mk t : T0 ⧸ image hD T0) = 0 ↔
      ∃ u : U0, D u = t := fun t => by
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨x, hx0⟩ : ∃ x : Fin q → ℝ, ∑ j, x j • c j = Submodule.Quotient.mk (⟨f, hf⟩ : T0) :=
    ⟨c.equivFun _, c.sum_equivFun _⟩
  obtain ⟨u, hu⟩ := (hmem (⟨f, hf⟩ - ∑ j, x j • ψ j)).1 (by
    rw [Submodule.Quotient.mk_sub, h.mk_sum, hx0, sub_self])
  have hu' : D u = f - ∑ j, x j • (ψ j : T) := by simpa using hu
  let z : kernel hD := k.equivFun.symm (y - Q u)
  have hz : D ((z : U0) : U) = 0 := LinearMap.mem_ker.1 z.2
  have hzQ : Q (z : U0) = y - Q u := by
    rw [h.apply_kernel]
    exact k.equivFun.apply_symm_apply _
  refine ⟨((u + z : U0), x), ⟨(u + z : U0).2, ?_⟩, ?_⟩
  · have h1 : D ((u + z : U0) : U) = D u + D (z : U0) := hD.map_add u z
    rw [hx, h1, hz, hu']
    exact Prod.ext (by simp) (by simp [hzQ])
  · rintro ⟨v, x'⟩ ⟨hv, hvx⟩
    rw [hx] at hvx
    have e1 : D v + ∑ j, x' j • (ψ j : T) = f := congrArg Prod.fst hvx
    have e2 : Q v = y := congrArg Prod.snd hvx
    have e3 : x' = x := by
      have h1 : (Submodule.Quotient.mk (⟨f, hf⟩ - ∑ j, x' j • ψ j) : T0 ⧸ image hD T0) = 0 :=
        (hmem _).2 ⟨⟨v, hv⟩, by simp [← e1]⟩
      rw [Submodule.Quotient.mk_sub, h.mk_sum, ← hx0, ← Finset.sum_sub_distrib] at h1
      simp only [← sub_smul] at h1
      exact funext fun j => (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 c.linearIndependent _
        h1 j)).symm
    subst e3
    have e4 : (⟨v, hv⟩ : U0) - (u + z) ∈ kernel hD := by
      have h1 : D (((⟨v, hv⟩ : U0) - (u + z) : U0) : U) = D v - (D u + D (z : U0)) :=
        (hD.map_sub _ _).trans (congrArg (D v - ·) (hD.map_add u z))
      rw [LinearMap.mem_ker]
      refine h1.trans ?_
      rw [hz, hu', ← e1]
      simp
    have e5 : Q ((⟨v, hv⟩ : U0) - (u + z) : U0) = 0 := by
      simp [e2, hzQ]
    have e6 := h.apply_kernel ⟨_, e4⟩
    rw [e5] at e6
    have e7 := k.equivFun.map_eq_zero_iff.1 e6.symm
    have e8 : (⟨v, hv⟩ : U0) = u + z := sub_eq_zero.1 (congrArg Subtype.val e7)
    exact Prod.ext (congrArg Subtype.val e8) rfl

/-- **The relative sign of two such framings** is the sign by which the generators of the
determinant line differ. -/
theorem relSign_split (h : IsSplit k c ψ Q) (h' : IsSplit k' c' ψ' Q') :
    relSign D (U0 : Set U) T0 Set.univ (border ψ Q) (border ψ' Q') =
      (SignType.sign (k.det k' * c'.det c) : ℤ) := by
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD (isFraming_split h)
    (isFraming_split h')]
  have hu := (isFraming_split h').2.2.2.2
  have hmk : ∀ t : T0, (∃ u : U0, D u = t) → (Submodule.Quotient.mk t : T0 ⧸ image hD T0) = 0 :=
    fun t ht => (Submodule.Quotient.mk_eq_zero _).2 ht
  have h1 : ∀ i j, (Border.solve D (U0 : Set U) (fun j => (ψ' j : T)) Q' 0
      ((ψ j : T) - ψ' j, 0)).2 i = c'.repr (c j) i - c'.repr (c' j) i := fun i j => by
    obtain ⟨hs, hx⟩ := Border.solve_spec (hu _ (T0.sub_mem (ψ j).2 (ψ' j).2) 0).exists
    set x := Border.solve D (U0 : Set U) (fun j => (ψ' j : T)) Q' 0 ((ψ j : T) - ψ' j, 0)
    have e1 : D x.1 + ∑ i, x.2 i • (ψ' i : T) = ψ j - ψ' j := congrArg Prod.fst hx
    have e2 := hmk (ψ j - ψ' j - ∑ i, x.2 i • ψ' i) ⟨⟨x.1, hs⟩, by simp [← e1]⟩
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, h'.mk_sum, h.mk_eq, h'.mk_eq,
      sub_eq_zero] at e2
    rw [← Finsupp.sub_apply, ← map_sub, e2, c'.repr_sum_self]
  have h2 : ∀ i, Border.solve D (U0 : Set U) (fun j => (ψ' j : T)) Q' 0 (0, Pi.single i 1) =
      (((k' i : U0) : U), 0) := fun i => by
    refine Border.solve_eq (hu 0 T0.zero_mem _) ⟨(k' i : U0).2, ?_⟩
    have e1 : D ((k' i : U0) : U) = 0 := LinearMap.mem_ker.1 (k' i).2
    have e2 : Border.extend D (fun j => (ψ' j : T)) Q' 0 (((k' i : U0) : U), 0) =
        (0, Pi.single i 1) := by
      simp [Border.extend, e1, h'.apply_eq]
    exact e2
  have hblock : Border.compMatrix D (U0 : Set U) (fun j => (ψ j : T)) (fun j => (ψ' j : T)) Q Q' 0 0
      = Matrix.fromBlocks (c'.toMatrix c) 0 (Matrix.of fun i j => Q (Border.solve D (U0 : Set U)
        (fun j => (ψ' j : T)) Q' 0 ((ψ j : T) - ψ' j, 0)).1 i - Q' (Border.solve D (U0 : Set U)
        (fun j => (ψ' j : T)) Q' 0 ((ψ j : T) - ψ' j, 0)).1 i) (k.toMatrix k') := by
    ext l i
    rcases i with j | i <;> rcases l with j' | i'
    · simp [Border.compMatrix, h1, Matrix.one_apply, Basis.toMatrix_apply, Finsupp.single_apply,
        eq_comm]
    · simp [Border.compMatrix]
    · simp [Border.compMatrix, h2]
    · simp [Border.compMatrix, h2, h.apply_kernel, h'.apply_eq, Matrix.one_apply,
        Basis.toMatrix_apply, Pi.single_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Basis.det_apply, Basis.det_apply, mul_comm]

end Supplements.DeterminantLine
