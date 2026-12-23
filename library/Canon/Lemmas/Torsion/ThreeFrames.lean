/-
The torsion of a complex of length two with homology in degrees one and two, from three bases.
-/
import Canon.Lemmas.LinearAlgebra.SquareDet
import Canon.Lemmas.Torsion.HomologyCertificate
import Canon.Lemmas.Torsion.Unique
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The torsion from three bases

Let `C_2 → C_1 → C_0` be a complex with cycles `z₂`, `z₁` and chains `b₂`, `b₁` such that
`z₂ b₂`, `∂b₂ z₁ b₁` and `∂b₁` are bases of the three spaces.  The classes of the cycles are
bases of the homology, and the square of the torsion in them is the quotient of the squared
determinants of the three bases.

## Main results

* `Torsion.exists_torsion_sq`: the homology bases and the torsion.
-/

open CategoryTheory Matrix

namespace Torsion

universe u v

variable {F : Type u} [Field F]

/-- The square of the determinant of a basis listed in some order. -/
theorem bracket_sq {V : Type v} [AddCommGroup V] [Module F V] {N N' : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (c : Module.Basis (Fin N) F V) (u : α → V) (v : Fin N' → V)
    (σ : Fin N' ≃ α) (hv : ∀ j, v j = u (σ j)) (hN : N = N') :
    bracket c v ^ 2 = (c.toMatrix u).sqDet := by
  subst hN
  have e : bracket c v = c.det v := by simp [bracket]
  rw [e, Module.Basis.det_apply, ← sqDet_eq_sq, ← sqDet_submatrix (c.toMatrix u) (Equiv.refl _) σ]
  exact congrArg sqDet (Matrix.ext fun i j => by simp [Module.Basis.toMatrix_apply, hv])

variable (C : ChainComplex (ModuleCat.{v} F) ℕ) {m : ℕ} {β₂ β₁ : Type*} [Fintype β₂] [Fintype β₁]
  [DecidableEq β₂] [DecidableEq β₁]

/-- **The torsion from three bases.** -/
theorem exists_torsion_sq {N : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (N i)) F (C.X i))
    (hlen : ∀ i, 2 < i → N i = 0) (z₂ : Fin m → C.X 2) (b₂ : β₂ → C.X 2) (z₁ : Fin m → C.X 1)
    (b₁ : β₁ → C.X 1) (hz₂ : ∀ k, (C.d 2 1).hom (z₂ k) = 0)
    (hz₁ : ∀ k, (C.d 1 0).hom (z₁ k) = 0)
    (u₂ : Module.Basis (Fin m ⊕ β₂) F (C.X 2)) (hu₂ : ⇑u₂ = Sum.elim z₂ b₂)
    (u₁ : Module.Basis (β₂ ⊕ (Fin m ⊕ β₁)) F (C.X 1))
    (hu₁ : ⇑u₁ = Sum.elim (fun x => (C.d 2 1).hom (b₂ x)) (Sum.elim z₁ b₁))
    (u₀ : Module.Basis β₁ F (C.X 0)) (hu₀ : ⇑u₀ = fun x => (C.d 1 0).hom (b₁ x)) :
    ∃ (h : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then m else 0)) F (C.homology i))
      (y₁ : Fin m → C.cycles 1) (y₂ : Fin m → C.cycles 2),
      (∀ k, (C.iCycles 1).hom (y₁ k) = z₁ k ∧
          (C.homologyπ 1).hom (y₁ k) = h 1 (Fin.cast (by simp) k)) ∧
        (∀ k, (C.iCycles 2).hom (y₂ k) = z₂ k ∧
          (C.homologyπ 2).hom (y₂ k) = h 2 (Fin.cast (by simp) k)) ∧
        torsion C c h ^ 2 = ((c 1).toMatrix u₁).sqDet /
          (((c 0).toMatrix u₀).sqDet * ((c 2).toMatrix u₂).sqDet) := by
  classical
  choose y₁ hy₁ using fun k => exists_cycle_of_d_eq_zero C 0 (z₁ k) (hz₁ k)
  choose y₂ hy₂ using fun k => exists_cycle_of_d_eq_zero C 1 (z₂ k) (hz₂ k)
  have hzero : ∀ i, 2 < i → Subsingleton (C.X i) := fun i hi =>
    (card_eq_zero_iff_subsingleton (c i)).1 (hlen i hi)
  have hdd : ∀ x, (C.d 1 0).hom ((C.d 2 1).hom x) = 0 := fun x =>
    congrArg (fun f => f.hom x) (C.d_comp_d 2 1 0)
  -- cycles have no coordinates at the chains
  have hc₂ : ∀ x : C.X 2, (C.d 2 1).hom x = 0 → ∀ a, u₂.repr x (.inr a) = 0 := by
    intro x hx a
    have h1 := congrArg (fun y => u₁.repr y (.inl a))
      (congrArg (C.d 2 1).hom (u₂.sum_repr x))
    simp only [hx, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [map_sum, Fintype.sum_sum_type] at h1
    simp only [map_smul, hu₂, Sum.elim_inl, Sum.elim_inr, hz₂, smul_zero, Finset.sum_const_zero,
      zero_add] at h1
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a] at h1
    · rw [map_smul, show (C.d 2 1).hom (b₂ a) = u₁ (.inl a) by simp [hu₁], u₁.repr_self] at h1
      simpa using h1
    · intro b _ hb
      rw [map_smul, show (C.d 2 1).hom (b₂ b) = u₁ (.inl b) by simp [hu₁], u₁.repr_self]
      simp [hb]
    · simp
  have hc₁ : ∀ x : C.X 1, (C.d 1 0).hom x = 0 → ∀ a, u₁.repr x (.inr (.inr a)) = 0 := by
    intro x hx a
    have h1 := congrArg (fun y => u₀.repr y a) (congrArg (C.d 1 0).hom (u₁.sum_repr x))
    simp only [hx, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    simp only [map_smul, hu₁, Sum.elim_inl, Sum.elim_inr, hdd, hz₁, smul_zero,
      Finset.sum_const_zero, zero_add] at h1
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a] at h1
    · rw [map_smul, show (C.d 1 0).hom (b₁ a) = u₀ a by simp [hu₀], u₀.repr_self] at h1
      simpa using h1
    · intro b _ hb
      rw [map_smul, show (C.d 1 0).hom (b₁ b) = u₀ b by simp [hu₀], u₀.repr_self]
      simp [hb]
    · simp
  -- the homology
  obtain ⟨g₁, hg₁⟩ := exists_basis_homology C 1 y₁ (fun k => u₁.coord (.inr (.inl k)))
    (fun k x => by
      have e := u₂.sum_repr x
      rw [← e, Module.Basis.coord_apply, map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with q | q
      · simp [hu₂, hz₂]
      · rw [map_smul, map_smul,
          show (C.d 2 1).hom (u₂ (.inr q)) = u₁ (.inl q) by simp [hu₁, hu₂], u₁.repr_self]
        simp)
    (fun k l => by
      rw [hy₁, show z₁ l = u₁ (.inr (.inl l)) by simp [hu₁], Module.Basis.coord_apply,
        u₁.repr_self, Finsupp.single_apply]
      simp [eq_comm])
    fun y => by
      refine ⟨∑ a, u₁.repr ((C.iCycles 1).hom y) (.inl a) • b₂ a, ?_⟩
      rw [eq_sub_iff_add_eq, map_sum]
      conv_rhs => rw [← u₁.sum_repr ((C.iCycles 1).hom y)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [hu₁, hy₁, hc₁ _ (d_iCycles_apply C 1 0 y)]
  obtain ⟨g₂, hg₂⟩ := exists_basis_homology C 2 y₂ (fun k => u₂.coord (.inl k))
    (fun k x => by
      rw [@Subsingleton.elim _ (hzero 3 (by decide)) x 0]
      simp)
    (fun k l => by
      rw [hy₂, show z₂ l = u₂ (.inl l) by simp [hu₂], Module.Basis.coord_apply,
        u₂.repr_self, Finsupp.single_apply]
      simp [eq_comm])
    fun y => by
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, sub_eq_zero]
      conv_lhs => rw [← u₂.sum_repr ((C.iCycles 2).hom y)]
      rw [Fintype.sum_sum_type]
      simp [hu₂, hy₂, hc₂ _ (d_iCycles_apply C 2 1 y)]
  have hsub : ∀ i, ¬(i = 1 ∨ i = 2) → Subsingleton (C.homology i) := by
    intro i hi
    refine subsingleton_homology C i fun y => ?_
    rcases i with _ | _ | _ | i
    · refine ⟨∑ a, u₀.repr ((C.iCycles 0).hom y) a • b₁ a, ?_⟩
      rw [map_sum]
      conv_rhs => rw [← u₀.sum_repr ((C.iCycles 0).hom y)]
      simp [hu₀]
    · simp at hi
    · simp at hi
    · rw [@Subsingleton.elim _ (hzero (i + 3) (by omega)) ((C.iCycles (i + 3)).hom y) 0]
      exact zero_mem _
  let h : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then m else 0)) F (C.homology i) := fun i =>
    match i with
    | 1 => g₁
    | 2 => g₂
    | 0 => @Module.Basis.empty (Fin 0) F _ _ _ _ (hsub 0 (by simp)) _
    | i + 3 => @Module.Basis.empty (Fin (if i + 3 = 1 ∨ i + 3 = 2 then m else 0)) F _ _ _ _
        (hsub (i + 3) (by simp)) (by simp; infer_instance)
  refine ⟨h, y₁, y₂, fun k => ⟨hy₁ k, (hg₁ k).symm⟩, fun k => ⟨hy₂ k, (hg₂ k).symm⟩, ?_⟩
  -- the auxiliary choices
  let e₁ := Fintype.equivFin β₁
  let e₂ := Fintype.equivFin β₂
  let r : ℕ → ℕ := fun i => if i = 1 then Fintype.card β₁ else if i = 2 then Fintype.card β₂ else 0
  let b : ∀ i, Fin (r i) → C.X i := fun i =>
    match i with
    | 1 => fun j => b₁ (e₁.symm (Fin.cast (by simp [r]) j))
    | 2 => fun j => b₂ (e₂.symm (Fin.cast (by simp [r]) j))
    | 0 => fun j => (Fin.cast (by simp [r]) j : Fin 0).elim0
    | i + 3 => fun j => (Fin.cast (by simp [r]) j : Fin 0).elim0
  let z : ∀ i, Fin (if i = 1 ∨ i = 2 then m else 0) → C.cycles i := fun i =>
    match i with
    | 1 => fun j => y₁ (Fin.cast (by simp) j)
    | 2 => fun j => y₂ (Fin.cast (by simp) j)
    | 0 => fun j => (Fin.cast (by simp) j : Fin 0).elim0
    | i + 3 => fun j => (Fin.cast (by simp) j : Fin 0).elim0
  have hd₁ : boundarySeq C b 1 0 = ⇑u₀ ∘ e₁.symm ∘ Fin.cast (by simp [r]) := by
    funext j; simp [boundarySeq, b, hu₀]
  have hd₂ : boundarySeq C b 2 1 = ⇑u₁ ∘ Sum.inl ∘ e₂.symm ∘ Fin.cast (by simp [r]) := by
    funext j; simp [boundarySeq, b, hu₁]
  have hs : IsSplitting C h b z := by
    refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · rcases i with _ | _ | i
      · rw [hd₁]
        exact u₀.linearIndependent.comp _ (e₁.symm.injective.comp (Fin.cast_injective _))
      · rw [hd₂]
        exact u₁.linearIndependent.comp _
          (Sum.inl_injective.comp (e₂.symm.injective.comp (Fin.cast_injective _)))
      · exact @linearIndependent_empty_type _ _ _ _ _ _ _ (by simp [r]; infer_instance)
    · rintro _ ⟨x, rfl⟩
      rcases i with _ | _ | i
      · rw [hd₁, ← u₀.sum_repr ((C.d 1 0).hom x)]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨Fin.cast (by simp [r]) (e₁ a), by simp⟩
      · rw [hd₂, ← u₂.sum_repr x, map_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        rcases a with a | a
        · rw [hu₂, Sum.elim_inl, hz₂]; exact zero_mem _
        · exact Submodule.subset_span ⟨Fin.cast (by simp [r]) (e₂ a), by simp [hu₁, hu₂]⟩
      · rw [@Subsingleton.elim _ (hzero (i + 3) (by omega)) x 0, map_zero]
        exact zero_mem _
    · rcases i with _ | _ | _ | i
      · exact (Fin.cast (by simp) j : Fin 0).elim0
      · exact (hg₁ _).symm
      · exact (hg₂ _).symm
      · exact (Fin.cast (by simp) j : Fin 0).elim0
  rw [torsion_eq_prod hs c 2 fun i hi => hlen i hi]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  -- the three determinants
  have hN₀ : N 0 = r 1 + (if (0 : ℕ) = 1 ∨ (0 : ℕ) = 2 then m else 0) + r 0 := hs.card_eq c 0
  have hN₁ : N 1 = r 2 + (if (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 then m else 0) + r 1 := hs.card_eq c 1
  have hN₂ : N 2 = r 3 + (if (2 : ℕ) = 1 ∨ (2 : ℕ) = 2 then m else 0) + r 2 := hs.card_eq c 2
  have k₀ : bracket (c 0) (juxtaposed C b z 1 0) ^ 2 = ((c 0).toMatrix u₀).sqDet := by
    refine bracket_sq (c 0) u₀ _ ((finCongr (by simp [r])).trans e₁.symm) (fun j => ?_) hN₀
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j =>
        rw [juxtaposed_boundary C b z 0,
          show (C.d 1 0).hom (b 1 j) = boundarySeq C b 1 0 j from rfl, hd₁]
        rfl
      | right j => exact (Fin.cast (by simp) j : Fin 0).elim0
    | right j => exact (Fin.cast (by simp [r]) j : Fin 0).elim0
  have k₁ : bracket (c 1) (juxtaposed C b z 2 1) ^ 2 = ((c 1).toMatrix u₁).sqDet := by
    refine bracket_sq (c 1) u₁ _ (((finSumFinEquiv.sumCongr (Equiv.refl _)).trans
      finSumFinEquiv).symm.trans ((Equiv.sumAssoc _ _ _).trans
      (((finCongr (by simp [r])).trans e₂.symm).sumCongr
        ((finCongr (by simp)).sumCongr ((finCongr (by simp [r])).trans e₁.symm)))))
      (fun j => ?_) hN₁
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j =>
        rw [juxtaposed_boundary C b z 1,
          show (C.d 2 1).hom (b 2 j) = boundarySeq C b 2 1 j from rfl, hd₂]
        simp
      | right j =>
        rw [juxtaposed_cycle C b z 1]
        simp [z, hu₁, hy₁]
    | right j =>
      rw [juxtaposed_chain C b z 1]
      simp [b, hu₁]
  have k₂ : bracket (c 2) (juxtaposed C b z 3 2) ^ 2 = ((c 2).toMatrix u₂).sqDet := by
    refine bracket_sq (c 2) u₂ _ (((finSumFinEquiv.sumCongr (Equiv.refl _)).trans
      finSumFinEquiv).symm.trans ((Equiv.sumCongr ((Equiv.sumCongr (finCongr (show r 3 = 0 by
        simp [r])) (Equiv.refl _)).trans (Equiv.emptySum (Fin 0) _)) (Equiv.refl _)).trans
      ((finCongr (by simp)).sumCongr ((finCongr (by simp [r])).trans e₂.symm))))
      (fun j => ?_) hN₂
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j => exact (Fin.cast (by simp [r]) j : Fin 0).elim0
      | right j =>
        rw [juxtaposed_cycle C b z 2]
        simp [z, hu₂, hy₂]
    | right j =>
      rw [juxtaposed_chain C b z 2]
      simp [b, hu₂]
  rw [mul_pow, mul_pow, ← k₀, ← k₁, ← k₂]
  simp
  ring

end Torsion
