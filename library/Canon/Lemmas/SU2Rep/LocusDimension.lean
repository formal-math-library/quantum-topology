/-
The dimension of the first cohomology at an irreducible representation of a free group and of a
surface group.
-/
import Canon.Lemmas.SU2Rep.SliceFrame
import Canon.Lemmas.SU2Rep.TraceChart
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Crossed homomorphisms at irreducible representations of free groups and surface groups

At an irreducible representation `ρ` the principal crossed homomorphisms form a space of
dimension `3`.  For a group with a free basis of `m` elements the crossed homomorphisms are
given freely by their values on the basis, so they form a space of dimension `3 m` and
`h¹(ρ) = 3 m - 3`.  For a group with standard generators of genus `g` their values on the
generators are the kernel of the differential of the relator, which is surjective, so they form a
space of dimension `6 g - 3` and `h¹(ρ) = 6 g - 6`.

## Main results

* `SU2Rep.h0_eq_zero_of_isIrreducible`, `SU2Rep.finrank_coboundaries_of_isIrreducible`.
* `SU2Rep.exists_mem_cocycles_forall_eq_of_freeGroupBasis`: prescribed values on a free basis.
* `SU2Rep.h1_of_freeGroupBasis`, `SU2Rep.IsStandardGenerators.h1_eq`.
-/

open Matrix

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- An irreducible representation has no invariant in `su(2)` other than `0`. -/
theorem h0_eq_zero_of_isIrreducible {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : IsIrreducible ρ) : h0 ρ = 0 := by
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 h
  refine h0_eq_zero_of_not_commute ρ (g := γ) (h := δ) fun e => hne (Subtype.ext ?_)
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  exact e

/-- At an irreducible representation the principal crossed homomorphisms form a space of
dimension `3`. -/
theorem finrank_coboundaries_of_isIrreducible {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : IsIrreducible ρ) : Module.finrank ℝ (coboundaries ρ) = 3 := by
  have := finrank_coboundaries_add_h0 ρ
  rw [h0_eq_zero_of_isIrreducible h] at this
  omega

/-- Values in `su(2)` on a free basis extend to exactly one crossed homomorphism; this is its
existence. -/
theorem exists_mem_cocycles_forall_eq_of_freeGroupBasis {ι G : Type*} [Group G]
    (x : FreeGroupBasis ι G) (ρ : G →* specialUnitaryGroup (Fin 2) ℂ)
    {X : ι → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ i, X i ∈ su2) :
    ∃ f ∈ cocycles ρ, ∀ i, f (x i) = X i := by
  obtain ⟨f, hf, hfπ⟩ := exists_mem_cocycles_comp_eq ρ x.repr.symm.toMonoidHom
    x.repr.symm.surjective (freeCocycle_mem_cocycles (ρ.comp x.repr.symm.toMonoidHom) hX)
    (fun w hw => by
      have h1 : w = 1 := x.repr.symm.injective (hw.trans (map_one _).symm)
      rw [h1, freeCocycle_one])
  refine ⟨f, hf, fun i => ?_⟩
  have h1 := congrFun hfπ (FreeGroup.of i)
  rw [freeCocycle_of] at h1
  exact h1

/-- A free basis generates the group. -/
theorem closure_range_freeGroupBasis {ι G : Type*} [Group G] (x : FreeGroupBasis ι G) :
    Subgroup.closure (Set.range x) = ⊤ := by
  have h := congrArg (Subgroup.map x.repr.symm.toMonoidHom) (FreeGroup.closure_range_of ι)
  rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ x.repr.symm.surjective,
    ← Set.range_comp] at h
  exact h

section Basis

variable {ι G : Type*} [Group G] [Fintype ι]

/-- The crossed homomorphisms of a group with a free basis of `m` elements form a space of
dimension `3 m`. -/
theorem finrank_cocycles_of_freeGroupBasis (x : FreeGroupBasis ι G)
    (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    Module.finrank ℝ (cocycles ρ) = 3 * Fintype.card ι := by
  rw [← finrank_cocycles_free (ρ.comp x.repr.symm.toMonoidHom), cocycles_comp_equiv]
  exact (LinearEquiv.submoduleMap (compEquivLinearEquiv x.repr.symm) (cocycles ρ)).finrank_eq

/-- The crossed homomorphisms of a group with a finite free basis form a finite-dimensional
space. -/
theorem finite_cocycles_of_freeGroupBasis (x : FreeGroupBasis ι G)
    (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) : Module.Finite ℝ (cocycles ρ) := by
  have := finite_su2
  exact Module.Finite.of_injective (cocyclesEval ρ x)
    (cocyclesEval_injective ρ (closure_range_freeGroupBasis x))

/-- At an irreducible representation of a group with a free basis of `m` elements,
`h¹ = 3 m - 3`. -/
theorem h1_of_freeGroupBasis (x : FreeGroupBasis ι G)
    {ρ : G →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) :
    h1 ρ = 3 * Fintype.card ι - 3 := by
  have := finite_cocycles_of_freeGroupBasis x ρ
  have h2 := h1_add_three ρ
  rw [finrank_cocycles_of_freeGroupBasis x ρ, h0_eq_zero_of_isIrreducible h] at h2
  omega

end Basis

section Surface

variable {g : ℕ} {a b : Fin g → Γ}

/-- The crossed homomorphisms of a group with standard generators form a finite-dimensional
space. -/
theorem IsStandardGenerators.finite_cocycles (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Module.Finite ℝ (cocycles ρ) := by
  have := finite_su2
  exact Module.Finite.of_injective (cocyclesEval ρ (Sum.elim a b))
    (cocyclesEval_injective ρ (by
      rw [← MonoidHom.range_eq_top.2 hab.1, FreeGroup.range_lift_eq_closure]))

/-- The coordinates of the values of crossed homomorphisms on standard generators of genus `g`
are exactly the vectors killed by the differential of the relator: the values of a crossed
homomorphism are killed, and every vector that is killed comes from one. -/
theorem IsStandardGenerators.exists_mem_cocycles_iff (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (X : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ f ∈ cocycles ρ, ∀ k, f (Sum.elim a b k) = X k) ↔
      (∀ k, X k ∈ su2) ∧ freeCocycle (ρ.comp (FreeGroup.lift (Sum.elim a b))) X
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 0 := by
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b) with hπ
  have hπof : ∀ k, π (FreeGroup.of k) = Sum.elim a b k := fun k => by simp [π]
  constructor
  · rintro ⟨f, hf, hfX⟩
    refine ⟨fun k => hfX k ▸ hf.1 _, ?_⟩
    have h1 := congrFun (comp_eq_freeCocycle ρ π hf.2)
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)
    simp only [hπof, hfX, Function.comp_apply] at h1
    rw [← h1, hπ, hab.lift_relator]
    exact cocycle_one ρ hf
  · rintro ⟨hX, hR⟩
    have hker : ∀ w : FreeGroup (Fin g ⊕ Fin g), π w = 1 →
        freeCocycle (ρ.comp π) X w = 0 := by
      let N : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
        { carrier := {w | π w = 1 ∧ freeCocycle (ρ.comp π) X w = 0}
          one_mem' := ⟨map_one π, freeCocycle_one _ X⟩
          mul_mem' := by
            rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
            exact ⟨by rw [map_mul, hv, hw, one_mul], by rw [freeCocycle_mul, hv', hw']; simp⟩
          inv_mem' := by
            rintro v ⟨hv, hv'⟩
            refine ⟨by rw [map_inv, hv, inv_one], ?_⟩
            rw [cocycle_inv (ρ.comp π) (freeCocycle_mul _ X), hv']
            simp }
      have hN : N.Normal := ⟨fun w hw v => by
        obtain ⟨hw1, hw2⟩ := hw
        refine ⟨by rw [map_mul, map_mul, map_inv, hw1, mul_one, mul_inv_cancel], ?_⟩
        have e : (ρ.comp π) (v * w) = (ρ.comp π) v := by
          rw [map_mul, MonoidHom.comp_apply ρ π w, hw1, map_one, mul_one]
        rw [freeCocycle_mul, freeCocycle_mul, hw2, e, mul_zero, zero_mul, add_zero]
        have h0 := freeCocycle_mul (ρ.comp π) X v v⁻¹
        rw [mul_inv_cancel, freeCocycle_one] at h0
        exact h0.symm⟩
      intro w hw
      have hw' : w ∈ π.ker := hw
      rw [hπ, hab.2] at hw'
      exact (Subgroup.normalClosure_le_normal (N := N)
        (Set.singleton_subset_iff.2 ⟨hab.lift_relator, hR⟩) hw').2
    obtain ⟨f, hf, hfπ⟩ := exists_mem_cocycles_comp_eq ρ π hab.1
      (freeCocycle_mem_cocycles (ρ.comp π) hX) hker
    refine ⟨f, hf, fun k => ?_⟩
    have h1 := congrFun hfπ (FreeGroup.of k)
    rw [freeCocycle_of] at h1
    rw [← hπof k]
    exact h1

/-- At an irreducible representation, the crossed homomorphisms of a group with standard
generators of genus `g` form a space of dimension `6 g - 3`. -/
theorem IsStandardGenerators.finrank_cocycles (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) :
    Module.finrank ℝ (cocycles ρ) + 3 = 6 * g := by
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b) with hπ
  obtain ⟨k, l, hkl⟩ := hab.exists_not_commute h
  have hkl' : (ρ.comp π) (FreeGroup.of k) * (ρ.comp π) (FreeGroup.of l) ≠
      (ρ.comp π) (FreeGroup.of l) * (ρ.comp π) (FreeGroup.of k) := by
    simpa [π] using hkl
  have hgen : Subgroup.closure (Set.range (Sum.elim a b)) = ⊤ := by
    rw [← MonoidHom.range_eq_top.2 hab.1, FreeGroup.range_lift_eq_closure]
  let Φ : cocycles ρ →ₗ[ℝ] ((Fin g ⊕ Fin g) × Fin 3 → ℝ) :=
    LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ
      LinearMap.proj (R := ℝ) (φ := fun _ : Γ => Matrix (Fin 2) (Fin 2) ℂ)
        (Sum.elim a b p.1) ∘ₗ (cocycles ρ).subtype
  have hΦ : ∀ (f : cocycles ρ) p, Φ f p = su2CoordLin p.2 (f.1 (Sum.elim a b p.1)) :=
    fun f p => rfl
  have hval : ∀ (f : cocycles ρ),
      su2Family (Fin g ⊕ Fin g) (Φ f) = fun k => f.1 (Sum.elim a b k) := by
    intro f
    funext k
    rw [su2Family_apply]
    exact su2Mat_su2CoordLin (f.2.1 _)
  have hinj : Function.Injective Φ := by
    intro f f' hff
    refine cocyclesEval_injective ρ hgen (funext fun k => Subtype.ext ?_)
    have e := congrArg (fun ξ => su2Family (Fin g ⊕ Fin g) ξ k) hff
    simp only [hval] at e
    exact e
  have hrange : LinearMap.range Φ = LinearMap.ker (relatorDiff (ρ.comp π)) := by
    ext ξ
    constructor
    · rintro ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      funext t
      rw [relatorDiff_apply, hval,
        ((hab.exists_mem_cocycles_iff ρ _).1 ⟨f.1, f.2, fun _ => rfl⟩).2, map_zero]
      rfl
    · intro hξ
      rw [LinearMap.mem_ker] at hξ
      have hR : freeCocycle (ρ.comp π) (su2Family (Fin g ⊕ Fin g) ξ)
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 0 :=
        eq_zero_of_su2CoordLin_eq_zero (freeCocycle_mem_su2 _ (su2Family_mem ξ) _)
          fun t => congrFun hξ t
      obtain ⟨f, hf, hfX⟩ := (hab.exists_mem_cocycles_iff ρ _).2 ⟨su2Family_mem ξ, hR⟩
      refine ⟨⟨f, hf⟩, funext fun p => ?_⟩
      rw [hΦ]
      change su2CoordLin p.2 (f (Sum.elim a b p.1)) = ξ p
      rw [hfX, su2CoordLin_su2Family]
  have h1 := LinearMap.finrank_range_add_finrank_ker (relatorDiff (ρ.comp π))
  rw [LinearMap.range_eq_top.2 (relatorDiff_surjective _ hkl'), finrank_top, ← hrange,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h1
  simp at h1
  omega

/-- At an irreducible representation of a group with standard generators of genus `g`,
`h¹ = 6 g - 6`. -/
theorem IsStandardGenerators.h1_eq (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) : h1 ρ = 6 * g - 6 := by
  have := hab.finite_cocycles ρ
  have h2 := h1_add_three ρ
  have h3 := hab.finrank_cocycles h
  rw [h0_eq_zero_of_isIrreducible h] at h2
  omega

end Surface

end SU2Rep
