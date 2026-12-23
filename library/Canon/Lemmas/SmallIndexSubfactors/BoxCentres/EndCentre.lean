import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# The centre of the endomorphisms of a semisimple module

For a semisimple module whose simple submodules have scalar endomorphisms only, the centre of the
endomorphism algebra has at most as many dimensions as there are classes of simple submodules,
and at least as many as any family of pairwise non-isomorphic simple submodules.

## Main results

* `SmallIndexSubfactors.exists_simple_submodule_equiv`
* `SmallIndexSubfactors.finrank_center_end_le`
* `SmallIndexSubfactors.card_le_finrank_center_end`
-/

open Module

universe u v w

namespace SmallIndexSubfactors

variable {K : Type*} [Field K] {R : Type u} [Ring R] [Algebra K R] {X : Type v} [AddCommGroup X]
  [Module K X] [Module R X] [IsScalarTower K R X] [IsSemisimpleModule R X] {ι : Type w}

omit [Algebra K R] [Module K X] [IsScalarTower K R X] [IsSemisimpleModule R X] in
/-- A simple module with a nonzero map to a module is isomorphic to a simple submodule. -/
theorem exists_simple_submodule_equiv {S : Type*} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] (g : S →ₗ[R] X) (hg : g ≠ 0) :
    ∃ T : Submodule R X, IsSimpleModule R T ∧ Nonempty (S ≃ₗ[R] T) :=
  ⟨_, IsSimpleModule.congr (LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero hg)).symm,
    ⟨LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero hg)⟩⟩

/-- Classes of simple submodules bound the dimension of the centre of the endomorphisms. -/
theorem finrank_center_end_le [Fintype ι]
    (hschur : ∀ S : Submodule R X, IsSimpleModule R S →
      ∀ f : S →ₗ[R] S, ∃ c : K, f = c • LinearMap.id)
    (cls : {S : Submodule R X // IsSimpleModule R S} → ι)
    (hcls : ∀ S S', cls S = cls S' → Nonempty (S.1 ≃ₗ[R] S'.1)) :
    finrank K (Subalgebra.center K (Module.End R X)) ≤ Fintype.card ι := by
  classical
  -- a central endomorphism acts on each simple submodule by a scalar
  have hscal : ∀ z ∈ Subalgebra.center K (Module.End R X), ∀ S : Submodule R X,
      IsSimpleModule R S → ∃ c : K, ∀ x ∈ S, z x = c • x := by
    intro z hz S hS
    obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property _ S.subtype_injective
      (LinearMap.id : S →ₗ[R] S)
    have hpS : ∀ x : S, p x = x := fun x => LinearMap.congr_fun hp x
    obtain ⟨c, hc⟩ := hschur S hS (p ∘ₗ (z : X →ₗ[R] X) ∘ₗ S.subtype)
    refine ⟨c, fun x hx => ?_⟩
    have h1 := LinearMap.congr_fun (Subalgebra.mem_center_iff.1 hz (S.subtype ∘ₗ p)) x
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hc ⟨x, hx⟩)
    simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, hpS ⟨x, hx⟩] at h1
    rw [← h1]
    simpa using h2
  let ι' := {i : ι // ∃ S, cls S = i}
  choose S hS using fun i : ι' => i.2
  have hne : ∀ i : ι', ∃ x ∈ (S i).1, x ≠ 0 := fun i => by
    have := (S i).2
    exact Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial R (S i).1))
  choose v hv hv0 using hne
  let L : Subalgebra.center K (Module.End R X) →ₗ[K] Π i : ι', (K ∙ v i) :=
    { toFun := fun z i => ⟨(z : Module.End R X) (v i), by
        obtain ⟨c, hc⟩ := hscal z z.2 (S i).1 (S i).2
        rw [hc _ (hv i)]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      map_add' := fun z z' => funext fun i => Subtype.ext rfl
      map_smul' := fun c z => funext fun i => Subtype.ext rfl }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun z hz => Subtype.ext ?_
    refine LinearMap.ker_eq_top.1 (top_unique ?_)
    rw [← IsSemisimpleModule.sSup_simples_eq_top R X]
    refine sSup_le fun T hT x hx => LinearMap.mem_ker.2 ?_
    let i : ι' := ⟨cls ⟨T, hT⟩, _, rfl⟩
    obtain ⟨g⟩ := hcls _ _ (hS i)
    obtain ⟨c, hc⟩ := hscal z z.2 (S i).1 (S i).2
    have hvi : (z : Module.End R X) (v i) = 0 := congrArg Subtype.val (congrFun hz i)
    rw [hc _ (hv i), smul_eq_zero] at hvi
    have hc0 : c = 0 := hvi.resolve_right (hv0 i)
    obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property _ (S i).1.subtype_injective
      (T.subtype ∘ₗ g.toLinearMap)
    have hpx : p ((g.symm ⟨x, hx⟩ : (S i).1) : X) = x := by
      refine (LinearMap.congr_fun hp _).trans ?_
      simp
    have h1 := LinearMap.congr_fun (Subalgebra.mem_center_iff.1 z.2 p)
      ((g.symm ⟨x, hx⟩ : (S i).1) : X)
    simp only [Module.End.mul_apply] at h1
    rw [hc _ (g.symm ⟨x, hx⟩).2, hc0, zero_smul, map_zero, hpx] at h1
    exact h1.symm
  calc finrank K (Subalgebra.center K (Module.End R X)) ≤ finrank K (Π i : ι', (K ∙ v i)) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ = Fintype.card ι' := by
        rw [Module.finrank_pi_fintype K,
          Finset.sum_congr rfl fun i _ => finrank_span_singleton (K := K) (hv0 i),
          Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ Fintype.card ι := Fintype.card_subtype_le _

/-- Pairwise non-isomorphic simple submodules bound the dimension of the centre of the
endomorphisms from below. -/
theorem card_le_finrank_center_end [Fintype ι]
    [FiniteDimensional K (Subalgebra.center K (Module.End R X))] (S : ι → Submodule R X)
    (hS : ∀ i, IsSimpleModule R (S i)) (hdist : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) :
    Fintype.card ι ≤ finrank K (Subalgebra.center K (Module.End R X)) := by
  classical
  let C : ι → Submodule R X := fun i => isotypicComponent R X (S i)
  have hC : ∀ i, C i ∈ isotypicComponents R X := fun i => ⟨S i, hS i, rfl⟩
  have hCinj : Function.Injective C := fun i j h => by
    have := hS i
    have := hS j
    refine hdist i j (isIsotypicOfType_submodule_iff.1 (.isotypicComponent R X (S j)) (S i) ?_)
    exact (S i).le_isotypicComponent.trans h.le
  let D : ι → Submodule R X := fun i => sSup (isotypicComponents R X \ {C i})
  have hCD : ∀ i, IsCompl (C i) (D i) := fun i =>
    ⟨sSupIndep_isotypicComponents R X (hC i), codisjoint_iff.2 <| by
      rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hC i),
        sSup_isotypicComponents]⟩
  have hD : ∀ i, (D i).IsFullyInvariant := fun i =>
    isFullyInvariant_iff_sSup_isotypicComponents.2 ⟨_, Set.sdiff_subset, rfl⟩
  let z : ι → Module.End R X := fun i => (C i).projection (D i) (hCD i)
  have hz : ∀ i, z i ∈ Subalgebra.center K (Module.End R X) := fun i => by
    refine Subalgebra.mem_center_iff.2 fun f => LinearMap.ext fun x => ?_
    obtain ⟨a, b, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl (hCD i) x
    have hfa : f a ∈ C i := Submodule.IsFullyInvariant.of_mem_isotypicComponents (hC i) f a.2
    have hfb : f b ∈ D i := hD i f b.2
    simp [z, map_add, Submodule.projection_apply_left, Submodule.projection_apply_right,
      Submodule.projection_apply_of_mem_left _ hfa, Submodule.projection_apply_of_mem_right _ hfb]
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨z i, hz i⟩ :
    Subalgebra.center K (Module.End R X))) (Fintype.linearIndependent_iff.2 fun g hg j => ?_)
  have := hS j
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.1 (IsSimpleModule.nontrivial R (S j)))
  have hxC : x ∈ C j := (S j).le_isotypicComponent hx
  have h1 : ∑ i, g i • z i x = 0 := by
    have := congrArg (fun y : Subalgebra.center K (Module.End R X) => (y : Module.End R X) x) hg
    simpa using this
  rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)] at h1
  · rw [show z j x = x by simp [z, Submodule.projection_apply_of_mem_left _ hxC],
      smul_eq_zero] at h1
    exact h1.resolve_right hx0
  · have hxD : x ∈ D i :=
      le_sSup (s := isotypicComponents R X \ {C i}) ⟨hC j, fun h => hij (hCinj h).symm⟩ hxC
    simp [z, Submodule.projection_apply_of_mem_right _ hxD]

end SmallIndexSubfactors
