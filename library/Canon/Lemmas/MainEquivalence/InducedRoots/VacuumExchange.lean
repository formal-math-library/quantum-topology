import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicSpinors

/-!
# Vacuum lines of submodules that differ by vectors

An isotropic submodule `B` of a quadratic module contains vectors `v`, and `A` arises from it when
they are exchanged for vectors `w` dual to them.  Elements of a Fock module that `A` kills and those
that `B` kills correspond to each other: the product of the vectors `v`, in the reversed order,
takes the first to the second.

## Main results

* `SatakeTheory.IsDualSystem.exchanged`: the vectors `w` of `A` have the vectors `v` as dual ones.
* `SatakeTheory.IsDualSystem.exists_vacuumEquiv`: the isomorphism of vacuum lines.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {M A B : Submodule R V} {n : ℕ} {v w : Fin n → V}

/-- A vector of an isotropic submodule kills its product with all vectors of the submodule. -/
theorem ι_mul_vectorProd_eq_zero (hB : ∀ x ∈ B, Q x = 0) (hv : ∀ i, v i ∈ B) (i : Fin n) :
    ι Q (v i) * vectorProd Q v = 0 := by
  have := (wedgeProd hB (n + 1)).map_eq_zero_of_eq (Fin.cons ⟨v i, hv i⟩ fun j => ⟨v j, hv j⟩)
    (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
  rwa [wedgeProd_apply, vectorProd_succ] at this

/-- Vectors of a dual system take what the rest of the submodule kills to what it kills. -/
theorem IsDualSystem.vectorProd_smul_mem (h : IsDualSystem Q B v w) (hB : ∀ x ∈ B, Q x = 0)
    {y : FockModule Q M} (hy : y ∈ vacuumLine Q M (deepPart Q B w)) :
    vectorProd Q v • y ∈ vacuumLine Q M B := fun b hb => by
  rw [← sub_add_cancel b (∑ i, polar Q b (w i) • v i), map_add, add_smul,
    ι_smul_vectorProd_smul_eq_zero (fun i => polar_eq_zero_of_isotropic hB
      (h.sub_sum_mem_deepPart hb).1 (h.mem i)) (hy _ (h.sub_sum_mem_deepPart hb)), zero_add,
    smul_smul, map_sum, Finset.sum_mul, Finset.sum_eq_zero, zero_smul]
  intro i _
  rw [map_smul, smul_mul_assoc, ι_mul_vectorProd_eq_zero hB h.mem, smul_zero]

namespace IsDualSystem

variable (h : IsDualSystem Q B v w)

include h

/-- The reversed systems are dual. -/
theorem rev : IsDualSystem Q B (v ∘ Fin.rev) (w ∘ Fin.rev) :=
  ⟨fun i => h.mem _, fun i => h.isotropic _, fun i j => h.polar_eq_zero _ _, fun i j => by
    simp [h.polar_eq, Fin.rev_inj]⟩

omit h in
theorem deepPart_rev : deepPart Q B (w ∘ Fin.rev) = deepPart Q B w :=
  Submodule.ext fun x => and_congr_right'
    (Fin.rev_surjective.forall (p := fun i => polar Q x (w i) = 0)).symm

variable (hB : ∀ x ∈ B, Q x = 0)

include hB

/-- The vectors exchanged for those of a dual system have them as a dual system. -/
theorem exchanged : IsDualSystem Q (deepPart Q B w ⊔ Submodule.span R (Set.range w)) w v :=
  ⟨fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩), fun i => hB _ (h.mem i),
    fun i j => polar_eq_zero_of_isotropic hB (h.mem i) (h.mem j), fun i j => by
      rw [polar_comm, h.polar_eq]
      exact if_congr eq_comm rfl rfl⟩

theorem isotropic_exchanged :
    ∀ x ∈ deepPart Q B w ⊔ Submodule.span R (Set.range w), Q x = 0 := by
  have h₁ {x : V} (hx : ∀ i, polar Q x (w i) = 0) {y : V}
      (hy : y ∈ Submodule.span R (Set.range w)) : polar Q x y = 0 :=
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hx i) :
      _ ≤ LinearMap.ker (polarBilin Q x)) hy
  have h₂ : ∀ y ∈ Submodule.span R (Set.range w), Q y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h.isotropic i
    | zero => exact map_zero Q
    | add y z hy hz hy' hz' =>
      rw [QuadraticMap.map_add Q, hy', hz', h₁ (fun i => ?_) hz, add_zero, add_zero]
      rw [polar_comm]
      exact h₁ (fun j => h.polar_eq_zero i j) hy
    | smul a y _ hy => rw [QuadraticMap.map_smul, hy, smul_zero]
  intro x hx
  obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  rw [QuadraticMap.map_add Q, hB d hd.1, h₂ y hy, h₁ hd.2 hy, add_zero, add_zero]

theorem deepPart_exchanged_le :
    deepPart Q (deepPart Q B w ⊔ Submodule.span R (Set.range w)) v ≤ B := by
  intro x hx
  obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy
  have h₂ (j : Fin n) : a j = 0 := by
    have h₃ := hx.2 j
    rw [polar_add_left, polar_eq_zero_of_isotropic hB hd.1 (h.mem j), zero_add] at h₃
    change polarBilin Q (∑ i, a i • w i) (v j) = 0 at h₃
    simpa [polar_comm _ (w _), h.polar_eq] using h₃
  simpa [h₂] using hd.1

/-- **Vacuum lines of submodules that differ by vectors** are identified by the products of these
vectors. -/
theorem exists_vacuumEquiv (hA : deepPart Q B w ⊔ Submodule.span R (Set.range w) = A) :
    ∃ φ : vacuumLine Q M A ≃ₗ[R] vacuumLine Q M B,
      (∀ y, (φ y).1 = vectorProd Q (v ∘ Fin.rev) • y.1) ∧
        ∀ t, (φ.symm t).1 = vectorProd Q w • t.1 := by
  subst hA
  have h₁ (y : vacuumLine Q M (deepPart Q B w ⊔ Submodule.span R (Set.range w))) :
      vectorProd Q (v ∘ Fin.rev) • y.1 ∈ vacuumLine Q M B :=
    h.rev.vectorProd_smul_mem hB fun x hx =>
      y.2 x (Submodule.mem_sup_left (deepPart_rev.le hx))
  have h₂ (t : vacuumLine Q M B) : vectorProd Q w • t.1 ∈
      vacuumLine Q M (deepPart Q B w ⊔ Submodule.span R (Set.range w)) :=
    (h.exchanged hB).vectorProd_smul_mem (h.isotropic_exchanged hB) fun x hx =>
      t.2 x (h.deepPart_exchanged_le hB hx)
  refine ⟨{ toFun y := ⟨_, h₁ y⟩
            invFun t := ⟨_, h₂ t⟩
            map_add' _ _ := Subtype.ext (smul_add _ _ _)
            map_smul' _ _ := Subtype.ext (smul_comm _ _ _)
            left_inv y := Subtype.ext ?_
            right_inv t := Subtype.ext ?_ }, fun _ => rfl, fun _ => rfl⟩
  · have := vectorProd_smul_vectorProd_smul (e := w ∘ Fin.rev) (f := v ∘ Fin.rev) (t := y.1)
      (h.exchanged hB).rev.polar_eq fun i => y.2 _ ((h.exchanged hB).mem _)
    rwa [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id] at this
  · exact vectorProd_smul_vectorProd_smul h.polar_eq fun i => t.2 _ (h.mem i)

end IsDualSystem

end SatakeTheory
