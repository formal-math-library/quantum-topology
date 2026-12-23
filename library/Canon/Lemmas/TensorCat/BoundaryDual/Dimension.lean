/-
The loop of an object of a C*-module category.
-/
import Canon.Lemmas.TensorCat.BoundaryDual.Loops
import Canon.Lemmas.TensorCat.CStar.Conjugate.Spherical
import Canon.Lemmas.TensorCat.CStar.StandardPairing

/-!
# The loop of a balanced dual

Let `M` be a module category over a monoidal category `C` and `m` an object of `M` with a dual
`m̄`, given as the module functor `G : n ↦ n ⊗ m̄`, right adjoint to `c ↦ c ⊗ m`. The object
`G m = m ⊗ m̄` of `C` is an algebra, for a C*-module category a Frobenius algebra, and so its own
dual. If the two loops of the dual agree on all endomorphisms of `m`, then this self-duality of
`m ⊗ m̄` is spherical, and the loop of `m` is the square root of the dimension of `m ⊗ m̄`.

* `TensorCat.dualPairing`: the self-duality of `m ⊗ m̄`.
* `TensorCat.rightTr_dualPairing_eq_leftTr`: it is spherical.
* `TensorCat.unitLoop_id_eq_sqrt_FPdim`: the loop of `m`.
-/

universe v u u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

attribute [local instance] selfLeftAction

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v} M]
  [MonoidalLeftAction C M] {m : M} {G : M ⥤ C}

/-- The isomorphism `c ⊗ (n ⊗ m̄) ≅ (c ⊗ n) ⊗ m̄` of the module functor `G : n ↦ n ⊗ m̄`. -/
def dualAssoc (G : M ⥤ C) [G.LeftLinear C] (c : C) (n : M) : c ⊗ G.obj n ≅ G.obj (c ⊙ₗ n) :=
  Functor.LeftLinear.μₗIso G c n

/-- The unit of the algebra `m ⊗ m̄`. -/
def dualOne (adj : actionRight C m ⊣ G) : 𝟙_ C ⟶ G.obj m :=
  dualUnit adj (𝟙_ C) ≫ G.map (λₗ[C] m).hom

variable [G.LeftLinear C]

/-- The product of the algebra `m ⊗ m̄`, and its action on `n ⊗ m̄`. -/
def dualMul (adj : actionRight C m ⊣ G) (n : M) : G.obj n ⊗ G.obj m ⟶ G.obj n :=
  (dualAssoc G (G.obj n) m).hom ≫ G.map (dualCounit adj n)

theorem dualAssoc_naturality_left {c c' : C} (f : c ⟶ c') (n : M) :
    f ▷ G.obj n ≫ (dualAssoc G c' n).hom = (dualAssoc G c n).hom ≫ G.map (f ⊵ₗ n) :=
  μₗ_naturality_left G f n

theorem dualAssoc_naturality_right (c : C) {n n' : M} (f : n ⟶ n') :
    c ◁ G.map f ≫ (dualAssoc G c n').hom = (dualAssoc G c n).hom ≫ G.map (c ⊴ₗ f) :=
  μₗ_naturality_right G c f

theorem dualAssoc_associativity (c c' : C) (n : M) :
    (dualAssoc G (c ⊗ c') n).hom ≫ G.map (αₗ c c' n).hom =
      (α_ c c' (G.obj n)).hom ≫ c ◁ (dualAssoc G c' n).hom ≫ (dualAssoc G c (c' ⊙ₗ n)).hom :=
  μₗ_associativity G c c' n

theorem dualAssoc_unitality (n : M) :
    (dualAssoc G (𝟙_ C) n).hom ≫ G.map (λₗ[C] n).hom = (λ_ (G.obj n)).hom :=
  (μₗ_unitality G (C := C) n).symm

variable (adj : actionRight C m ⊣ G)

omit [G.LeftLinear C] in
/-- A morphism to `n ⊗ m̄` is given by its mate. -/
theorem dualUnit_comp_map {c : C} {n : M} (f : c ⟶ G.obj n) :
    dualUnit adj c ≫ G.map (f ⊵ₗ m ≫ dualCounit adj n) = f := by
  rw [G.map_comp, ← reassoc_of% (dualUnit_naturality adj f), dualUnit_comp_map_dualCounit,
    Category.comp_id]

omit [G.LeftLinear C] in
theorem dualOne_comp_map (f : 𝟙_ C ⟶ G.obj m) :
    dualOne adj ≫ G.map ((λₗ[C] m).inv ≫ f ⊵ₗ m ≫ dualCounit adj m) = f := by
  rw [dualOne, Category.assoc, ← G.map_comp, Iso.hom_inv_id_assoc, dualUnit_comp_map]

omit [G.LeftLinear C] in
theorem dualOne_action : dualOne adj ⊵ₗ m ≫ dualCounit adj m = (λₗ[C] m).hom := by
  rw [dualOne, comp_actionHomLeft, Category.assoc, dualCounit_naturality,
    reassoc_of% (dualUnit_comp_dualCounit adj (𝟙_ C))]

theorem dualMul_naturality {n n' : M} (f : n ⟶ n') :
    G.map f ▷ G.obj m ≫ dualMul adj n' = dualMul adj n ≫ G.map f := by
  rw [dualMul, dualMul, reassoc_of% (dualAssoc_naturality_left (G := G) (G.map f) m),
    ← G.map_comp, dualCounit_naturality, G.map_comp, Category.assoc]

theorem dualOne_dualMul : dualOne adj ▷ G.obj m ≫ dualMul adj m = (λ_ (G.obj m)).hom := by
  rw [dualMul, reassoc_of% (dualAssoc_naturality_left (G := G) _ m), ← G.map_comp, dualOne_action,
    dualAssoc_unitality]

variable (hadj : ∀ (c : C) (n : M), (dualAssoc G c n).hom ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
  (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n)

include hadj

theorem dualUnit_eq (c : C) :
    dualUnit adj c = (ρ_ c).inv ≫ c ◁ dualOne adj ≫ (dualAssoc G c m).hom := by
  refine hom_ext_dualCounit adj ?_
  rw [dualUnit_comp_dualCounit, comp_actionHomLeft, comp_actionHomLeft, Category.assoc,
    Category.assoc, hadj, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, dualOne_action, ← rightUnitor_actionHom, ← comp_actionHomLeft,
    Iso.inv_hom_id, id_actionHomLeft]

theorem dualMul_action (c : C) (n : M) : (dualAssoc G c n).hom ▷ G.obj m ≫ dualMul adj (c ⊙ₗ n) =
    (α_ c (G.obj n) (G.obj m)).hom ≫ c ◁ dualMul adj n ≫ (dualAssoc G c n).hom := by
  rw [dualMul, dualMul, reassoc_of% (dualAssoc_naturality_left (G := G) (dualAssoc G c n).hom m),
    ← G.map_comp, hadj, G.map_comp,
    reassoc_of% (dualAssoc_associativity (G := G) c (G.obj n) m), whiskerLeft_comp, Category.assoc,
    dualAssoc_naturality_right]

theorem dualMul_dualOne (n : M) : G.obj n ◁ dualOne adj ≫ dualMul adj n = (ρ_ (G.obj n)).hom := by
  rw [← cancel_epi (ρ_ (G.obj n)).inv, Iso.inv_hom_id, dualMul, ← dualUnit_comp_map_dualCounit adj,
    dualUnit_eq adj hadj (G.obj n)]
  simp only [Category.assoc]

theorem dualMul_assoc : dualMul adj m ▷ G.obj m ≫ dualMul adj m =
    (α_ (G.obj m) (G.obj m) (G.obj m)).hom ≫ G.obj m ◁ dualMul adj m ≫ dualMul adj m := by
  have h1 := dualMul_action adj hadj (G.obj m) m
  have h2 := dualMul_naturality adj (dualCounit adj m)
  nth_rw 1 [dualMul]
  rw [comp_whiskerRight, Category.assoc, h2, reassoc_of% h1, ← dualMul]

/-- The product, followed by an evaluation, is two evaluations. -/
theorem dualMul_dualCounit (n : M) : dualMul adj n ⊵ₗ m ≫ dualCounit adj n =
    (αₗ (G.obj n) (G.obj m) m).hom ≫ G.obj n ⊴ₗ dualCounit adj m ≫ dualCounit adj n := by
  rw [dualMul, comp_actionHomLeft, Category.assoc, dualCounit_naturality,
    reassoc_of% (hadj (G.obj n) m)]

end Algebra

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M] {m : M} {G : M ⥤ C} (adj : actionRight C m ⊣ G)

include adj in
/-- The functor `n ↦ n ⊗ m̄` is linear. -/
theorem map_smul_of_rightAdjoint (t : ℂ) {n n' : M} (f : n ⟶ n') : G.map (t • f) = t • G.map f := by
  refine hom_ext_dualCounit adj ?_
  rw [dualCounit_naturality, Linear.comp_smul, ← dualCounit_naturality, ← Linear.smul_comp,
    ← ActionLinear.smul_actionHomLeft]

include adj in
/-- The morphisms from `c ⊗ m` to `n` are those from `c` to `n ⊗ m̄`. -/
theorem finrank_action_hom_eq (c : C) (n : M) :
    Module.finrank ℂ (c ⊙ₗ m ⟶ n) = Module.finrank ℂ (c ⟶ G.obj n) := by
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (M := c ⟶ G.obj n) (M₂ := c ⊙ₗ m ⟶ n)
    { toFun := fun f => f ⊵ₗ m ≫ dualCounit adj n
      map_add' := fun f g => by
        rw [ActionLinear.add_actionHomLeft (k := ℂ), Preadditive.add_comp]
      map_smul' := fun t f => by
        rw [ActionLinear.smul_actionHomLeft, Linear.smul_comp, RingHom.id_apply] }
    ⟨fun f g hfg => hom_ext_dualCounit adj hfg, fun g => ⟨dualUnit adj c ≫ G.map g, ?_⟩⟩)).symm
  change (dualUnit adj c ≫ G.map g) ⊵ₗ m ≫ dualCounit adj n = g
  rw [comp_actionHomLeft, Category.assoc, dualCounit_naturality,
    reassoc_of% (dualUnit_comp_dualCounit adj c)]

theorem dualOne_comp_map_comp_dagger (hG : IsDaggerFunctor G) (f : m ⟶ m) :
    dualOne adj ≫ G.map f ≫ dagger (dualOne adj) = unitLoop adj f := by
  rw [unitLoop, dualOne, dagger_comp, ← hG, IsUnitaryModuleCategory.dagger_actionUnitIso,
    unit_actionHomRight]
  simp only [Category.assoc, G.map_comp]

variable [G.LeftLinear C] (hG : IsDaggerFunctor G)
  (hGμ : ∀ (c : C) (n : M), dagger (dualAssoc G c n).hom = (dualAssoc G c n).inv)

include hG hGμ

omit [IsFusion ℂ C] [IsCStarFusion C] [IsCStarModuleCategory C M] in
theorem dagger_dualMul : dagger (dualMul adj m) =
    G.map (dagger (dualCounit adj m)) ≫ (dualAssoc G (G.obj m) m).inv := by
  rw [dualMul, dagger_comp, hGμ, hG]

variable (hadj : ∀ (c : C) (n : M), (dualAssoc G c n).hom ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
  (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n)

include hadj

omit [IsFusion ℂ C] [IsCStarFusion C] [IsCStarModuleCategory C M] in
/-- The Frobenius relation for the algebra `m ⊗ m̄`. -/
theorem dualMul_comp_dagger : dualMul adj m ≫ dagger (dualMul adj m) =
    dagger (dualMul adj m) ▷ G.obj m ≫ (α_ (G.obj m) (G.obj m) (G.obj m)).hom ≫
      G.obj m ◁ dualMul adj m := by
  have h1 := dualMul_action adj hadj (G.obj m) m
  have h2 := dualMul_naturality adj (dagger (dualCounit adj m))
  rw [dagger_dualMul adj hG hGμ, comp_whiskerRight, Category.assoc, ← reassoc_of% h2]
  congr 1
  rw [← cancel_epi ((dualAssoc G (G.obj m) m).hom ▷ G.obj m), reassoc_of% h1, Iso.hom_inv_id,
    Category.comp_id, hom_inv_whiskerRight_assoc]

omit [IsCStarModuleCategory C M] in
theorem dualPairing_aux : (dualOne adj ≫ dagger (dualMul adj m)) ▷ G.obj m ≫
    (α_ (G.obj m) (G.obj m) (G.obj m)).hom ≫ G.obj m ◁ (dualMul adj m ≫ dagger (dualOne adj)) =
      (λ_ (G.obj m)).hom ≫ (ρ_ (G.obj m)).inv := by
  have h1 := congrArg dagger (dualMul_dualOne adj hadj m)
  rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor] at h1
  rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    ← reassoc_of% (dualMul_comp_dagger adj hG hGμ hadj), reassoc_of% (dualOne_dualMul adj), h1]

/-- The object `m ⊗ m̄` is its own dual: its algebra is a Frobenius algebra. -/
@[instance_reducible]
def dualPairing : ExactPairing (G.obj m) (G.obj m) where
  coevaluation' := dualOne adj ≫ dagger (dualMul adj m)
  evaluation' := dualMul adj m ≫ dagger (dualOne adj)
  coevaluation_evaluation' := by
    have h1 := congrArg dagger (dualPairing_aux adj hG hGμ hadj)
    rw [dagger_comp, dagger_comp, dagger_comp (λ_ (G.obj m)).hom,
      IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_leftUnitor,
      IsUnitaryFusion.dagger_rightUnitor_inv, dagger_comp (dualMul adj m),
      dagger_comp (dualOne adj), dagger_dagger, dagger_dagger, Category.assoc] at h1
    exact h1
  evaluation_coevaluation' := dualPairing_aux adj hG hGμ hadj

omit [IsCStarModuleCategory C M] in
/-- The right trace of `m ⊗ m̄` is the trace over `m̄` followed by that over `m`. -/
theorem rightTr_dualPairing (f : G.obj m ⟶ G.obj m) :
    rightTr (dualPairing adj hG hGμ hadj) f • 𝟙 (𝟙_ C) =
      dualOne adj ≫ G.map (dagger (dualCounit adj m) ≫ f ⊵ₗ m ≫ dualCounit adj m) ≫
        dagger (dualOne adj) := by
  rw [rightTr_smul_id]
  change (dualOne adj ≫ dagger (dualMul adj m)) ≫ f ▷ G.obj m ≫
    dagger (dualOne adj ≫ dagger (dualMul adj m)) = _
  rw [dagger_comp, dagger_dagger, dagger_dualMul adj hG hGμ, dualMul]
  simp only [Category.assoc, G.map_comp]
  rw [reassoc_of% (dualAssoc_naturality_left (G := G) f m), Iso.inv_hom_id_assoc]

omit [IsCStarModuleCategory C M] in
/-- The left trace of `m ⊗ m̄` is the trace over `m` followed by that over `m̄`. -/
theorem leftTr_dualPairing (f : G.obj m ⟶ G.obj m) :
    leftTr (dualPairing adj hG hGμ hadj) f • 𝟙 (𝟙_ C) =
      dualOne adj ≫ (dagger (dualMul adj m) ≫ G.obj m ◁ f ≫ dualMul adj m) ≫
        dagger (dualOne adj) := by
  rw [leftTr_smul_id]
  change dagger (dualMul adj m ≫ dagger (dualOne adj)) ≫ G.obj m ◁ f ≫
    dualMul adj m ≫ dagger (dualOne adj) = _
  rw [dagger_comp, dagger_dagger]
  simp only [Category.assoc]

variable (hs : ∀ f : m ⟶ m, ∃ t : ℂ,
  unitLoop adj f = t • 𝟙 (𝟙_ C) ∧ ∀ n : M, counitLoop adj f n = t • 𝟙 n)

include hs

/-- If the two loops of a dual agree, then the self-duality of `m ⊗ m̄` is spherical. -/
theorem rightTr_dualPairing_eq_leftTr :
    rightTr (dualPairing adj hG hGμ hadj) = leftTr (dualPairing adj hG hGμ hadj) := by
  refine LinearMap.ext fun f => ?_
  refine smul_id_injective ℂ
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C))) ?_
  beta_reduce
  -- the right partial trace `g` of `f`, the left one `ζ` and its mate `g'`
  obtain ⟨g, hg⟩ : ∃ g : m ⟶ m, g = dagger (dualCounit adj m) ≫ f ⊵ₗ m ≫ dualCounit adj m :=
    ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : G.obj m ⟶ G.obj m,
    ζ = dagger (dualMul adj m) ≫ G.obj m ◁ f ≫ dualMul adj m := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : m ⟶ m,
    g' = (λₗ[C] m).inv ≫ (dualOne adj ≫ ζ) ⊵ₗ m ≫ dualCounit adj m := ⟨_, rfl⟩
  have h1 : dualOne adj ≫ ζ = dualOne adj ≫ G.map g' := by
    rw [hg', dualOne_comp_map]
  rw [rightTr_dualPairing, leftTr_dualPairing, ← hζ, ← hg, reassoc_of% h1,
    dualOne_comp_map_comp_dagger adj hG, dualOne_comp_map_comp_dagger adj hG]
  obtain ⟨t, ht, ht'⟩ := hs g
  obtain ⟨s, hs, hs'⟩ := hs g'
  -- the left partial trace is a morphism of modules
  have h2 : G.obj m ◁ ζ ≫ dualMul adj m = dualMul adj m ≫ ζ := by
    have h3 := congrArg dagger (dualMul_comp_dagger adj hG hGμ hadj)
    rw [dagger_comp, dagger_comp, dagger_comp, dagger_dagger, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator, dagger_dagger,
      Category.assoc] at h3
    rw [hζ, reassoc_of% h3, ← whisker_exchange_assoc, dualMul_assoc adj hadj]
    simp
  have h4 : G.obj m ⊴ₗ g' ≫ dualCounit adj m = ζ ⊵ₗ m ≫ dualCounit adj m := by
    have h5 : G.obj m ⊴ₗ (λₗ[C] m).inv = (ρ_ (G.obj m)).inv ⊵ₗ m ≫
        (αₗ (G.obj m) (𝟙_ C) m).hom := by
      rw [← cancel_epi ((ρ_ (G.obj m)).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc,
        rightUnitor_actionHom, Category.assoc, ← actionHomRight_comp, Iso.hom_inv_id,
        actionHomRight_id, Category.comp_id]
    have h6 : (αₗ (G.obj m) (𝟙_ C) m).hom ≫ G.obj m ⊴ₗ ((dualOne adj ≫ ζ) ⊵ₗ m) =
        (G.obj m ◁ (dualOne adj ≫ ζ)) ⊵ₗ m ≫ (αₗ (G.obj m) (G.obj m) m).hom := by
      rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [hg', actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, h5,
      Category.assoc, reassoc_of% h6, ← dualMul_dualCounit adj hadj, ← comp_actionHomLeft_assoc,
      ← comp_actionHomLeft_assoc, whiskerLeft_comp, Category.assoc, Category.assoc, h2,
      reassoc_of% (dualMul_dualOne adj hadj m), Iso.inv_hom_id_assoc]
  have h5 : s • 𝟙 m = t • 𝟙 m := by
    have h6 := congrArg dagger (dualMul_dualCounit adj hadj m)
    rw [dagger_comp, dagger_comp, dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft,
      IsUnitaryModuleCategory.dagger_actionHomRight,
      IsUnitaryModuleCategory.dagger_actionAssocIso, Category.assoc] at h6
    rw [← hs' m, ← ht' m, counitLoop, counitLoop, h4, hζ, hg, comp_actionHomLeft,
      comp_actionHomLeft, Category.assoc, Category.assoc, dualMul_dualCounit adj hadj,
      reassoc_of% h6, whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]
  by_cases hm : 𝟙 m = 0
  · have h6 : g = g' := by
      rw [← Category.comp_id g, ← Category.comp_id g', hm, Limits.comp_zero, Limits.comp_zero]
    rw [h6]
  · rw [ht, hs, smul_id_injective ℂ hm h5]

/-- **The loop of a balanced dual.** If the two loops of a dual of `m` agree, then the loop of `m`
is the square root of the dimension of `m ⊗ m̄`. -/
theorem unitLoop_id_eq_sqrt_FPdim :
    unitLoop adj (𝟙 m) = ((√(FPdim (G.obj m)) : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
  have hunit : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C))
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  obtain ⟨t, ht, ht'⟩ := hs (𝟙 m)
  have ht2 : dagger (dualCounit adj m) ≫ dualCounit adj m = t • 𝟙 m := by
    have := ht' m
    rwa [counitLoop, actionHomRight_id, Category.id_comp] at this
  have h1 : dualOne adj ≫ dagger (dualOne adj) = t • 𝟙 (𝟙_ C) := by
    rw [← ht, ← dualOne_comp_map_comp_dagger adj hG, G.map_id, Category.id_comp]
  obtain ⟨_, p₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace (G.obj m)
  have h2 := rightTr_eq_fpTrace_of_rightTr_eq_leftTr p₀ hR hL (dualPairing adj hG hGμ hadj)
    (rightTr_dualPairing_eq_leftTr adj hG hGμ hadj hs)
  have h3 := rightTr_dualPairing adj hG hGμ hadj (𝟙 (G.obj m))
  rw [h2, fpTrace_id, id_actionHomLeft, Category.id_comp, ht2, map_smul_of_rightAdjoint adj,
    G.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h1, smul_smul] at h3
  have h4 : (FPdim (G.obj m) : ℂ) = t * t := smul_id_injective ℂ hunit h3
  have h5 : 0 ≤ t := by
    have : IsLocallyFinite ℂ C := IsMultitensor.toIsLocallyFinite
    have h6 := daggerInner_self_nonneg (dualOne adj)
    have h7 := comp_dagger_eq_daggerInner_smul (dualOne adj) (dualOne adj)
    rw [h1] at h7
    rwa [smul_id_injective ℂ hunit h7]
  obtain ⟨h6, h7⟩ := Complex.nonneg_iff.1 h5
  have h8 : t = (t.re : ℂ) := Complex.ext rfl h7.symm
  rw [ht, h8]
  congr 2
  rw [h8, ← Complex.ofReal_mul, Complex.ofReal_inj] at h4
  rw [h4, Real.sqrt_mul_self h6]

end TensorCat
