/-
A pointed fusion category that is not tensor equivalent to any of its dual categories.
-/
import Canon.Lemmas.GroupCohomology.CarryCocycle
import Canon.Lemmas.GroupCohomology.ReverseInv
import Canon.Lemmas.Ostrik.FreeRankOne
import Canon.Lemmas.TensorCat.ActionFixedPoint
import Canon.Lemmas.TensorCat.VecG.Reverse
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# A category that is none of its own dual categories

For a commutative group `G` in which every non-trivial element `g` has order three and
`ω g 1 1 * ω g (g * g) g * ω g g g * ω 1 1 g ≠ 1`, the only exact module category over
`Vec_G^ω` with fusion dual is the regular one: a non-trivial element fixes no simple object, as
its twist would act on it as the identity. So the only dual category is `Vec_G^ω` with the
opposite tensor product, which is the category of `(x, y, z) ↦ ω (z, y, x)⁻¹`.

* `TensorCat.VecG.isTensorEquivalent_mop_moduleEnd_of_cubeTwist`: every dual category with the
  opposite tensor product that is a fusion category is tensor equivalent to `Vec_G^ω`.
* `TensorCat.VecG.not_isTensorEquivalent_moduleEnd_carryCocycle`: for the carry cocycle of the
  group with three elements, `Vec_G^ω` is tensor equivalent to none of its dual categories
  taken without reversing the tensor product. So the reversal in categorical Morita equivalence
  matters.
-/

universe u v v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open groupCohomology

namespace TensorCat.VecG

section General

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The twist of a one-dimensional object with tensor cube `𝟙` is a scalar multiple of the
identity. -/
theorem cubeTwist_single (g : G) (φ : (single k ω g ⊗ single k ω g) ⊗ single k ω g ≅ 𝟙_ (VecG k ω)) :
    cubeTwist (single k ω g) φ =
      ((((ω.1 g 1 1)⁻¹ * (ω.1 g (g * g) g)⁻¹ * (ω.1 g g g)⁻¹ * (ω.1 1 1 g)⁻¹ : kˣ) : k)) •
        𝟙 (single k ω g) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_cubeTwist, mat_smul, Matrix.smul_apply, mat_id, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- An object all of whose basis vectors have degree `1`, with one dimensional space of
morphisms from the unit object, receives an isomorphism by each non-zero such morphism. -/
theorem isIso_of_deg_eq_one {A : VecG k ω} (hdeg : ∀ i : A.ι, A.deg i = 1)
    (hconn : Module.finrank k (𝟙_ (VecG k ω) ⟶ A) = 1) (η : 𝟙_ (VecG k ω) ⟶ A) (hη : η ≠ 0) :
    IsIso η := by
  have e : (𝟙_ (VecG k ω) ⟶ A) ≃ₗ[k] (A.ι → k) :=
    { toFun := fun f i => mat f PUnit.unit i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ofMat (X := 𝟙_ (VecG k ω)) (Y := A) (Matrix.of fun _ i => c i)
        fun _ i hi => absurd (hdeg i).symm hi
      left_inv := fun f => hom_ext fun _ _ => rfl
      right_inv := fun c => rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card] at hconn
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hconn
  have hne : mat η PUnit.unit i ≠ 0 := by
    intro h0
    apply hη
    apply hom_ext
    rintro ⟨⟩ j
    rw [hi j, h0]
    rfl
  let E : PUnit ≃ A.ι :=
    ⟨fun _ => i, fun _ => PUnit.unit, fun _ => rfl, fun j => (hi j).symm⟩
  have hη' : η = (monoIso (X := 𝟙_ (VecG k ω)) (Y := A) E (fun _ => hdeg i)
      fun _ => Units.mk0 _ hne).hom := by
    apply hom_ext
    rintro ⟨⟩ j
    rw [hi j]
    exact ((if_pos rfl : (if E PUnit.unit = i then mat η PUnit.unit i else 0) = _)).symm
  rw [hη']
  infer_instance

end General

section CubeTwist

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] [Finite G]
  {ω : mulCocycles₃ G kˣ}
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (VecG k ω) M] [IsExactModuleCategory k (VecG k ω) M]

/-- If every non-trivial element has order three and twist different from `1`, the dual
category of an exact module category over `Vec_G^ω`, with the opposite tensor product, is
tensor equivalent to `Vec_G^ω` when it is a fusion category. -/
theorem isTensorEquivalent_mop_moduleEnd_of_cubeTwist
    [IsFusion k (ModuleEnd k (VecG k ω) M)ᴹᵒᵖ]
    (hord : ∀ g : G, g * g * g = 1)
    (hne : ∀ g : G, g ≠ 1 → ω.1 g 1 1 * ω.1 g (g * g) g * ω.1 g g g * ω.1 1 1 g ≠ 1) :
    IsTensorEquivalent k (VecG k ω) (ModuleEnd k (VecG k ω) M)ᴹᵒᵖ := by
  obtain ⟨m, hm⟩ := Ostrik.exists_simple k
    (Ostrik.isSemisimple_of_isExactModuleCategory k (VecG k ω) M)
    (Ostrik.bijective_algebraMap_end_unit_moduleEnd k (C := VecG k ω) (M := M))
  have ih : ∀ n : M, InternalHom (VecG k ω) m n := fun n => (nonempty_internalHom k m n).some
  have habel : Abelian M := IsLocallyFinite.toAbelian k M
  have hfin : FiniteDimensional k (m ⟶ m) := IsLocallyFinite.finite_hom (k := k) m m
  have hend := finrank_endomorphism_simple_eq_one k m
  have hscal : ∀ e : m ⟶ m, ∃ c : k, e = c • 𝟙 m := fun e => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 m) (id_nonzero m)).1 hend e
    exact ⟨c, hc.symm⟩
  have hzero : ∀ X : VecG k ω, (actionLeft M X).PreservesZeroMorphisms := fun X => by
    have : (actionLeft M X).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
    infer_instance
  -- no non-trivial element fixes `m`
  have hfree : ∀ g : G, g ≠ 1 → ∀ f : single k ω g ⊙ₗ m ⟶ m, f = 0 := by
    intro g hg f
    by_contra hf
    have hsimple : Simple (single k ω g ⊙ₗ m) :=
      have := hzero (single k ω g)
      simple_actionObj
        (monoIso (X := single k ω g ⊗ single k ω g⁻¹) (Y := 𝟙_ (VecG k ω))
          (Equiv.prodPUnit PUnit) (fun _ => (mul_inv_cancel g).symm) fun _ => 1)
        (monoIso (X := single k ω g⁻¹ ⊗ single k ω g) (Y := 𝟙_ (VecG k ω))
          (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel g).symm) fun _ => 1) m
    have : IsIso f := isIso_of_hom_simple hf
    let ψ : (single k ω g ⊗ single k ω g) ⊗ single k ω g ≅ 𝟙_ (VecG k ω) :=
      monoIso (X := (single k ω g ⊗ single k ω g) ⊗ single k ω g) (Y := 𝟙_ (VecG k ω))
        ((Equiv.prodPUnit (PUnit × PUnit)).trans (Equiv.prodPUnit PUnit))
        (fun _ => (hord g).symm) fun _ => 1
    have h := cubeTwist_actionHomLeft_comp k f hscal ψ
    rw [cubeTwist_single, ActionLinear.smul_actionHomLeft, id_actionHomLeft, Linear.smul_comp,
      Category.id_comp] at h
    have h1 := smul_left_injective k hf (h.trans (one_smul k f).symm)
    simp only [Units.val_eq_one, ← mul_inv, inv_eq_one] at h1
    exact hne g hg h1
  have hdeg : ∀ i : (ih m).obj.ι, (ih m).obj.deg i = 1 := by
    intro i
    by_contra hi
    have h : incl (ih m).obj i ⊵ₗ m ≫ (ih m).ev = 0 := hfree _ hi _
    have hincl : incl (ih m).obj i = 0 := by
      apply (ih m).hom_ext_ev
      rw [h, ← zero_smul k (0 : single k ω ((ih m).obj.deg i) ⟶ (ih m).obj),
        ActionLinear.smul_actionHomLeft, zero_smul, zero_comp]
    have h1 := congrArg (fun t => mat t PUnit.unit i) hincl
    simp only [mat_incl, if_pos] at h1
    exact one_ne_zero h1
  have hη : (ih m).unit ≠ 0 := by
    intro h0
    have h := (ih m).unit_ev
    rw [h0, ← zero_smul k (0 : 𝟙_ (VecG k ω) ⟶ (ih m).obj), ActionLinear.smul_actionHomLeft,
      zero_smul, zero_comp] at h
    refine id_nonzero m ?_
    rw [← (λₗ[VecG k ω] m).inv_hom_id, ← h, comp_zero]
  exact isTensorEquivalent_mop_moduleEnd_of_isIso_unit k hm ih
    (isIso_of_deg_eq_one hdeg ((Ostrik.finrank_unit_hom_endMon k ih).trans hend) _ hη)

/-- If every non-trivial element has order three and twist different from `1`, and no twist is
inverse to that of `g₀`, then `Vec_G^ω` is tensor equivalent to no dual category of an exact
module category over it, the tensor product not reversed. -/
theorem not_isTensorEquivalent_moduleEnd_of_cubeTwist
    (hord : ∀ g : G, g * g * g = 1)
    (hne : ∀ g : G, g ≠ 1 → ω.1 g 1 1 * ω.1 g (g * g) g * ω.1 g g g * ω.1 1 1 g ≠ 1)
    (g₀ : G)
    (hinv : ∀ y : G, ω.1 y 1 1 * ω.1 y (y * y) y * ω.1 y y y * ω.1 1 1 y ≠
      (ω.1 g₀ 1 1 * ω.1 g₀ (g₀ * g₀) g₀ * ω.1 g₀ g₀ g₀ * ω.1 1 1 g₀)⁻¹) :
    ¬ IsTensorEquivalent k (VecG k ω) (ModuleEnd k (VecG k ω) M) := by
  intro h
  let ω' : mulCocycles₃ G kˣ :=
    ⟨fun x y z => (ω.1 z y x)⁻¹, (mem_mulCocycles₃.1 ω.2).inv_reverse⟩
  have h' := isTensorEquivalent_mop_moduleEnd_of_reverse (ω' := ω') (fun _ _ _ => rfl) h
  have hfus : IsFusion k (ModuleEnd k (VecG k ω) M)ᴹᵒᵖ := h'.isFusion
  refine not_isTensorEquivalent_of_cubeTwist (ω := ω') (ω' := ω) g₀ (hord g₀) (fun y => ?_)
    (h'.trans (isTensorEquivalent_mop_moduleEnd_of_cubeTwist hord hne).symm)
  refine fun e => hinv y (e.trans ?_)
  change (ω.1 1 1 g₀)⁻¹ * (ω.1 g₀ (g₀ * g₀) g₀)⁻¹ * (ω.1 g₀ g₀ g₀)⁻¹ * (ω.1 g₀ 1 1)⁻¹ = _
  simp only [mul_inv]
  ac_rfl

end CubeTwist

/-- For the carry cocycle `ω` on the group with three elements, the complex category `Vec_G^ω`
is tensor equivalent to no dual category of an exact module category over it, the tensor
product not reversed. -/
theorem not_isTensorEquivalent_moduleEnd_carryCocycle {M : Type u₁} [Category.{v₁} M]
    [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M]
    [IsExactModuleCategory ℂ
      (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M] :
    ¬ IsTensorEquivalent ℂ (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle))
      (ModuleEnd ℂ (VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)) M) := by
  have hT : ∀ y : Multiplicative (ZMod 3),
      Circle.toUnits (carryCocycleB y 1 1) * Circle.toUnits (carryCocycleB y (y * y) y) *
          Circle.toUnits (carryCocycleB y y y) * Circle.toUnits (carryCocycleB 1 1 y) =
        Circle.toUnits (if y = 1 then 1 else cubeRoot) := fun y => by
    rw [← map_mul, ← map_mul, ← map_mul, carryCocycle_cube]
  have hinj : Function.Injective Circle.toUnits := fun a b hab =>
    Circle.ext (congrArg (fun u : ℂˣ => (u : ℂ)) hab)
  refine not_isTensorEquivalent_moduleEnd_of_cubeTwist (by decide) (fun g hg => ?_)
    (Multiplicative.ofAdd 1) fun y => ?_
  · change Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ ≠ 1
    rw [hT, if_neg hg, ← map_one Circle.toUnits]
    exact fun e => cubeRoot_ne_one (hinj e)
  · change Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ ≠
      (Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _ * Circle.toUnits _)⁻¹
    rw [hT, hT, if_neg (show Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 by decide), ← map_inv]
    intro e
    have e' := hinj e
    split_ifs at e'
    · exact cubeRoot_ne_one (inv_eq_one.1 e'.symm)
    · exact cubeRoot_ne_inv e'

end TensorCat.VecG
