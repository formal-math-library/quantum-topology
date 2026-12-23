/-
Real spans of the subgroups carried by diffeomorphisms of marked surfaces.
-/
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle

/-!
# Real spans and the composition of morphisms of marked surfaces

A field theory reads a marked surface through the real span of its Lagrangian subgroup.  Real
spans commute with the subgroups carried along diffeomorphisms and with disjoint unions, and
Wall's triple index of three subgroups is a Maslov index of their real spans.  So the correction
in the composition of morphisms of marked surfaces is the correction in the gluing of cobordisms.

## Main results

* `AlgebraicTopology.map_intClassMap`: real classes commute with pull-backs.
* `FarTopology.ConformalBlocks.span_intClassMap_push`,
  `FarTopology.ConformalBlocks.span_intClassMap_union`: spans of carried subgroups and of unions.
* `FarTopology.ConformalBlocks.wallIndex_eq_maslovIndexB`: Wall's index of the real spans.
* `FarTopology.ConformalBlocks.comp_weight_eq_add_maslovIndexB`: the integer of a composite in
  terms of the middle surface.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}

/-- The real class of a pulled back integral class is the pull-back of its real class. -/
theorem map_intClassMap (g : C(X, Y)) (a : singularCohomologyB ℤ Y ℤ q) :
    singularCohomologyB.map ℝ ℝ q g (intClassMap Y q a) =
      intClassMap X q (singularCohomologyB.map ℤ ℤ q g a) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rfl

/-- The pull-back of the real span of a subgroup is the real span of the pulled back subgroup. -/
theorem map_span_intClassMap (g : C(X, Y)) (L : Submodule ℤ (singularCohomologyB ℤ Y ℤ q)) :
    (Submodule.span ℝ (intClassMap Y q '' L)).map (singularCohomologyB.map ℝ ℝ q g) =
      Submodule.span ℝ (intClassMap X q '' (L.map (singularCohomologyB.map ℤ ℤ q g))) := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp_rw [map_intClassMap]

end AlgebraicTopology

namespace LinearMap.BilinForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {α : LinearMap.BilinForm ℝ V} {β : LinearMap.BilinForm ℝ W} {r : V →ₗ[ℝ] W}

/-- A Lagrangian subspace contains the kernel of a linear map along which the form is pulled
back. -/
theorem IsLagrangianB.mem_of_map_eq_zero (hr : ∀ x y, β (r x) (r y) = α x y) {L : Submodule ℝ V}
    (hL : α.IsLagrangianB L) {v : V} (hv : r v = 0) : v ∈ L := by
  have h₁ : ∀ y, α v y = 0 := fun y => by simp [← hr, hv]
  have h₂ : ∀ y, α y v = 0 := fun y => by simp [← hr, hv]
  refine hL.2 (L ⊔ Submodule.span ℝ {v}) le_sup_left (fun x hx y hy => ?_)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  obtain ⟨x₁, hx₁, _, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₁, hy₁, _, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
  simp [hL.1 x₁ hx₁ y₁ hy₁, h₁, h₂]

/-- The image of a Lagrangian subspace under a surjective map along which the form is pulled
back is Lagrangian. -/
theorem IsLagrangianB.map_of_surjective (hr : ∀ x y, β (r x) (r y) = α x y)
    (hs : Function.Surjective r) {L : Submodule ℝ V} (hL : α.IsLagrangianB L) :
    β.IsLagrangianB (L.map r) := by
  refine ⟨?_, fun L' hle hiso w hw => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hr]
    exact hL.1 x hx y hy
  · obtain ⟨v, rfl⟩ := hs w
    exact Submodule.mem_map_of_mem (hL.2 (L'.comap r)
      (fun x hx => hle (Submodule.mem_map_of_mem hx))
      (fun a ha b hb => (hr a b).symm.trans (hiso _ ha _ hb)) hw)

/-- The Maslov index does not change under a linear map along which the form is pulled back and
whose kernel lies in the third subspace. -/
theorem maslovIndexB_map [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hr : ∀ x y, β (r x) (r y) = α x y) {A B C : Submodule ℝ V}
    (hker : ∀ v, r v = 0 → v ∈ C) :
    maslovIndexB β (A.map r) (B.map r) (C.map r) = maslovIndexB α A B C := by
  let g : maslovDomain A B C →ₗ[ℝ] maslovDomain (A.map r) (B.map r) (C.map r) :=
    (r.prodMap r).restrict fun x hx => by
      simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.prodMap_apply] at hx ⊢
      rw [← map_add]
      exact ⟨⟨Submodule.mem_map_of_mem hx.1.1, Submodule.mem_map_of_mem hx.1.2⟩,
        Submodule.mem_map_of_mem hx.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨⟨x, y⟩, hxy⟩
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hxy
    obtain ⟨⟨⟨x', hx', rfl⟩, y', hy', rfl⟩, z', hz', hz⟩ := hxy
    have hmem : x' + y' ∈ C := by
      have h := hker (x' + y' - z') (by rw [map_sub, map_add, hz, sub_self])
      simpa using add_mem h hz'
    refine ⟨⟨(x', y'), ?_⟩, rfl⟩
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨⟨hx', hy'⟩, hmem⟩
  have e : maslovForm α A B C = (maslovForm β (A.map r) (B.map r) (C.map r)).comp g := by
    ext x
    change α (x : V × V).2 ((x : V × V).1 + (x : V × V).2) =
      β (r (x : V × V).2) (r (x : V × V).1 + r (x : V × V).2)
    rw [← map_add, hr]
  rw [maslovIndexB, maslovIndexB, e, Goeritz.sigPos_comp_of_surjective _ _ hg,
    Goeritz.sigNeg_comp_of_surjective _ _ hg]

end LinearMap.BilinForm

namespace FarTopology.ConformalBlocks

variable {S S₁ S₂ S₃ : MarkedSurface}

/-- The real pull-back along a diffeomorphism of marked surfaces is injective. -/
theorem injective_map_markedDiffeo (h : Morphism.MarkedDiffeo S₁ S₂) :
    Function.Injective (singularCohomologyB.map ℝ ℝ 1
      (⟨h.1, h.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))) := by
  refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1
    (⟨h.1.symm, h.1.symm.continuous⟩ : C(S₂.surface.carrier, S₁.surface.carrier))) fun a => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact (LinearMap.congr_fun (congrArg _ (ContinuousMap.ext fun x => h.1.apply_symm_apply x)) a).trans
    (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a)

/-- **The real span of a carried subgroup** consists of the classes whose pull-back lies in the
real span of the subgroup. -/
theorem span_intClassMap_push (h : Morphism.MarkedDiffeo S₁ S₂)
    (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)) :
    Submodule.span ℝ (intClassMap S₂.surface.carrier 1 '' Morphism.push (Quot.mk _ h) L) =
      (Submodule.span ℝ (intClassMap S₁.surface.carrier 1 '' L)).comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨h.1, h.1.continuous⟩) := by
  set g : C(S₁.surface.carrier, S₂.surface.carrier) := ⟨h.1, h.1.continuous⟩ with hg
  have e : (Morphism.push (Quot.mk _ h) L).map (singularCohomologyB.map ℤ ℤ 1 g) = L :=
    Submodule.map_comap_eq_of_surjective h.pullEquiv.surjective L
  have hmap := map_span_intClassMap g (Morphism.push (Quot.mk _ h) L)
  rw [e] at hmap
  rw [← hmap, Submodule.comap_map_eq_of_injective]
  exact injective_map_markedDiffeo h

/-- The real span of a subgroup carried back along a diffeomorphism is the pull-back of its real
span. -/
theorem span_intClassMap_push_invClass (h : Morphism.MarkedDiffeo S₁ S₂)
    (L : Submodule ℤ (singularCohomologyB ℤ S₂.surface.carrier ℤ 1)) :
    Submodule.span ℝ (intClassMap S₁.surface.carrier 1 ''
        Morphism.push (Morphism.invClass (Quot.mk _ h)) L) =
      (Submodule.span ℝ (intClassMap S₂.surface.carrier 1 '' L)).map
        (singularCohomologyB.map ℝ ℝ 1 ⟨h.1, h.1.continuous⟩) := by
  rw [map_span_intClassMap]
  congr 3
  exact (Submodule.map_equiv_eq_comap_symm h.pullEquiv L).symm

/-- **The real span of the Lagrangian subgroup of a disjoint union** is the direct sum of the two
real spans: it lies in the direct sum and both are Lagrangian. -/
theorem span_intClassMap_union (S T : MarkedSurface) :
    Submodule.span ℝ (intClassMap (S.union T).surface.carrier 1 '' (S.union T).lagrangian) =
      sumLagrangian (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian))
        (Submodule.span ℝ (intClassMap T.surface.carrier 1 '' T.lagrangian)) := by
  have hle : Submodule.span ℝ
      (intClassMap (S.union T).surface.carrier 1 '' (S.union T).lagrangian) ≤
      sumLagrangian (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian))
        (Submodule.span ℝ (intClassMap T.surface.carrier 1 '' T.lagrangian)) := by
    have key : ∀ {X : Type} [TopologicalSpace X] (i : C(X, (S.surface.sum T.surface).carrier))
        (L : Submodule ℤ (singularCohomologyB ℤ X ℤ 1))
        (x : singularCohomologyB ℤ (S.surface.sum T.surface).carrier ℤ 1),
        singularCohomologyB.map ℤ ℤ 1 i x ∈ L →
          singularCohomologyB.map ℝ ℝ 1 i (intClassMap _ 1 x) ∈
            Submodule.span ℝ (intClassMap X 1 '' L) := fun i L x hx => by
      rw [map_intClassMap]
      exact Submodule.subset_span ⟨_, hx, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨key _ S.lagrangian a ha.1, key _ T.lagrangian a ha.2⟩
  obtain ⟨β, hβ, hspan⟩ := isLagrangianB_span_intClassMap (S.union T)
  obtain ⟨β', hβ', hsum⟩ := (isLagrangianB_span_intClassMap S).sum
    (isLagrangianB_span_intClassMap T)
  obtain rfl : β' = β := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ' hβ
  exact le_antisymm hle (hspan.2 _ hle hsum.1)

/-- **Wall's triple index of a marked surface** of three subgroups, the third its own orthogonal,
is a Maslov index of their real spans: integral classes map onto the real cohomology with a
kernel in the radical of the real intersection form. -/
theorem wallIndex_eq_maslovIndexB (S : MarkedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    {A B C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0)
    (mC : ∀ x, (∀ y ∈ C, S.cupForm x y = 0) → x ∈ C) :
    S.wallIndex A B C hA hB hC =
      β.maslovIndexB (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' B))
        (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' A))
        (Submodule.span ℝ (intClassMap S.surface.carrier 1 '' C)) := by
  have := S.finite_singularCohomologyB_one
  have : Module.Finite ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    Module.Finite.of_surjective _ (realClassTensor_surjective S)
  simp only [← map_baseChange_realClassTensor]
  rw [MarkedSurface.wallIndex, ← LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex,
    LinearMap.BilinForm.maslovIndexB_map (cupPairing_apply_realClassTensor S hβ) fun v hv =>
      (S.isLagrangianB_realForm_baseChange hC mC).mem_of_map_eq_zero
        (cupPairing_apply_realClassTensor S hβ) hv]

/-- **The integer of a composite**, read on the middle surface: for diffeomorphisms `f` and `h`
the correction is the Maslov index of the carried span of the first surface, the span of the
middle one and the pulled back span of the last. -/
theorem comp_weight_eq_add_maslovIndexB (f : Morphism.MarkedDiffeo S₁ S₂)
    (h : Morphism.MarkedDiffeo S₂ S₃) (s t : ℤ)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₂.surface.carrier ℝ 1)}
    (hβ : S₂.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    (Morphism.comp ⟨Quot.mk _ h, t⟩ ⟨Quot.mk _ f, s⟩).weight = t + s +
      β.maslovIndexB
        ((Submodule.span ℝ (intClassMap S₁.surface.carrier 1 '' S₁.lagrangian)).comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨f.1, f.1.continuous⟩))
        (Submodule.span ℝ (intClassMap S₂.surface.carrier 1 '' S₂.lagrangian))
        ((Submodule.span ℝ (intClassMap S₃.surface.carrier 1 '' S₃.lagrangian)).map
          (singularCohomologyB.map ℝ ℝ 1 ⟨h.1, h.1.continuous⟩)) := by
  set cf : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)) := Quot.mk _ f
  set ch : Quot (Morphism.Isotopic (S₁ := S₂) (S₂ := S₃)) := Quot.mk _ h
  set C := Morphism.push (Morphism.invClass ch) S₃.lagrangian with hC
  have eC : Morphism.push ch C = S₃.lagrangian := by
    rw [hC, ← Morphism.push_compClass, Morphism.compClass_invClass, Morphism.push_oneClass]
  have hA := S₂.cupForm_push_apply_eq_zero cf
  have hC0 : ∀ a ∈ C, ∀ b ∈ C, S₂.cupForm a b = 0 := S₂.cupForm_push_apply_eq_zero _
  have mC := mem_push_of_forall_cupForm_apply_eq_zero (Morphism.invClass ch)
    S₃.mem_lagrangian_of_forall_cupForm_eq_zero
  show t + s - S₃.wallIndex _ _ _ _ _ _ = _
  rw [wallIndex_congr S₃ (Morphism.push_compClass ch cf S₁.lagrangian) rfl eC.symm _ _ _
      (cupForm_apply_eq_zero_of_mem_push ch hA) (S₃.cupForm_push_apply_eq_zero ch)
      (cupForm_apply_eq_zero_of_mem_push ch hC0),
    wallIndex_push ch hA S₂.cupForm_apply_eq_zero hC0,
    wallIndex_eq_maslovIndexB S₂ hβ hA S₂.cupForm_apply_eq_zero hC0 mC,
    span_intClassMap_push, hC, span_intClassMap_push_invClass]
  -- exchange of the first two subspaces
  have hω : β.IsAlt := ClosedOrientedManifold.IsCupPairing.isAlt hβ
  set A := (Submodule.span ℝ (intClassMap S₁.surface.carrier 1 '' S₁.lagrangian)).comap
    (singularCohomologyB.map ℝ ℝ 1 ⟨f.1, f.1.continuous⟩) with hA'
  set B := Submodule.span ℝ (intClassMap S₂.surface.carrier 1 '' S₂.lagrangian) with hB'
  set D := (Submodule.span ℝ (intClassMap S₃.surface.carrier 1 '' S₃.lagrangian)).map
    (singularCohomologyB.map ℝ ℝ 1 ⟨h.1, h.1.continuous⟩) with hD'
  have := S₂.finite_singularCohomologyB_one
  have : Module.Finite ℝ (singularCohomologyB ℝ S₂.surface.carrier ℝ 1) :=
    Module.Finite.of_surjective _ (realClassTensor_surjective S₂)
  have key : ∀ L : Submodule ℤ (singularCohomologyB ℤ S₂.surface.carrier ℤ 1),
      (∀ a ∈ L, ∀ b ∈ L, S₂.cupForm a b = 0) →
      (∀ x, (∀ y ∈ L, S₂.cupForm x y = 0) → x ∈ L) →
      β.IsLagrangianB (Submodule.span ℝ (intClassMap S₂.surface.carrier 1 '' L)) := by
    intro L hL mL
    rw [← map_baseChange_realClassTensor]
    exact (S₂.isLagrangianB_realForm_baseChange hL mL).map_of_surjective
      (cupPairing_apply_realClassTensor S₂ hβ) (realClassTensor_surjective S₂)
  have LA : β.IsLagrangianB A := by
    rw [hA', ← span_intClassMap_push]
    exact key _ hA
      (mem_push_of_forall_cupForm_apply_eq_zero cf S₁.mem_lagrangian_of_forall_cupForm_eq_zero)
  have LB : β.IsLagrangianB B :=
    key _ S₂.cupForm_apply_eq_zero S₂.mem_lagrangian_of_forall_cupForm_eq_zero
  have LD : β.IsLagrangianB D := by
    rw [hD', ← span_intClassMap_push_invClass]
    exact key _ hC0 mC
  have h₁ := LinearMap.BilinForm.maslovIndexB_cocycle hω LA LB LD LB
  rw [LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β A LB.1,
    LinearMap.BilinForm.maslovIndexB_rotate hω LB LB LD,
    LinearMap.BilinForm.maslovIndexB_rotate hω LD LB LB,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β D LB.1,
    LinearMap.BilinForm.maslovIndexB_rotate hω LB LA LD] at h₁
  omega

end FarTopology.ConformalBlocks

end
