import Canon.Lemmas.MainEquivalence.Groups.Isogeny

/-!
# Fundamental weights

The simple coroots of a simply connected group are a basis of the cocharacters of the torus. The
dual basis consists of the fundamental weights.

## Main results

* `MainEquivalence.exists_basis_isCoroot`: the basis of the fundamental weights.
-/

open HopfAlgebra Module

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- If the coroots generate the cocharacters of the torus, there is a basis of the characters whose
coordinates are the simple coroots. -/
theorem exists_basis_isCoroot (h : IsReductive k H) {P : Pinning k H X}
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) {ι : Type*} {α : ι → X}
    (hα : Function.Injective α) (hα' : Set.range α = P.simpleRoots) :
    ∃ ω : Basis ι ℤ X, ∀ i, P.IsCoroot (α i) (ω.coord i).toAddMonoidHom := by
  classical
  obtain ⟨κ, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  have : Algebra.Smooth k H := h.1
  have hmem (i : ι) : ∃ j : b.support, R.root j = α i := by
    obtain ⟨j, hj, h⟩ := hb.image_support.ge (hα' ▸ Set.mem_range_self i)
    exact ⟨⟨j, hj⟩, h⟩
  choose s hs using hmem
  have hs' : Function.Injective s := fun i j hij => hα (by rw [← hs, hij, hs])
  have hs'' : Function.Surjective s := fun j => by
    obtain ⟨i, hi⟩ := hα'.ge (hb.image_support ▸ Set.mem_image_of_mem _ j.2)
    exact ⟨i, Subtype.ext (R.root.injective ((hs i).trans hi))⟩
  have := Finite.of_injective s hs'
  let y (i : ι) : Dual ℤ X := R.toLinearMap.flip (R.coroot (s i))
  have hy : LinearIndependent ℤ y :=
    (b.linearIndepOn_coroot.linearIndependent.comp s hs').map' R.toLinearMap.flip
      (LinearMap.ker_eq_bot.2 (LinearMap.IsPerfPair.bijective_right R.toLinearMap).1)
  have hy' : ⊤ ≤ Submodule.span ℤ (Set.range y) := fun l _ => by
    have hl : l.toAddMonoidHom ∈ AddSubgroup.closure P.positiveCoroots := hP ▸ AddSubgroup.mem_top _
    suffices ∀ l ∈ AddSubgroup.closure P.positiveCoroots,
        l.toIntLinearMap ∈ Submodule.span ℤ (Set.range y) from this _ hl
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | zero => exact zero_mem _
    | add l m _ _ hl hm => exact add_mem hl hm
    | neg l _ hl => exact neg_mem hl
    | mem c hc =>
      obtain ⟨β, hβ, hc⟩ := hc
      obtain ⟨j, rfl⟩ := hb.range_root.ge (P.positiveRoots_subset hβ)
      obtain rfl := (hb.isCoroot j).unique P.toBorelTorus hc
      have hj := Submodule.mem_map_of_mem (f := R.toLinearMap.flip) (b.coroot_mem_span_int j)
      rw [Submodule.map_span] at hj
      refine Submodule.span_mono ?_ hj
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨i', hi'⟩ := hs'' ⟨i, hi⟩
      exact ⟨i', congrArg (fun j : b.support => R.toLinearMap.flip (R.coroot j)) hi'⟩
  let c := Basis.mk hy hy'
  let ω := c.dualBasis.map (evalEquiv ℤ X).symm
  refine ⟨ω, fun i => ?_⟩
  have hω : ω.coord i = y i := ω.ext fun j => by
    have h₁ : y i (ω j) = c.dualBasis j (c i) := by
      rw [Basis.mk_apply]
      exact apply_evalEquiv_symm_apply ..
    rw [h₁, Basis.coord_apply, Basis.repr_self, Basis.dualBasis_apply_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hω, ← hs]
  exact hb.isCoroot (s i)

end MainEquivalence
