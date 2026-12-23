/-
Every object of an indecomposable C*-module category has a dual with equal loops.
-/
import Canon.Lemmas.TensorCat.BoundaryDual.Loops
import Canon.Lemmas.TensorCat.CStar.BalancedFunctional

/-!
# Balanced duals in a C*-module category

Let `M` be an indecomposable C*-module category over a C*-fusion category `C`.  The two loops of a
dual of an object `m` are positive functionals on the endomorphisms of `m`, and an automorphism of
`m` exchanges them.  Changing the dual by this automorphism makes the loops equal.

* `TensorCat.exists_balanced_rightAdjoint`: the dual with equal loops.
-/

universe v u u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

attribute [local instance] selfLeftAction

/-- Let `L` be a linear map from the endomorphisms of `Y` to those of a simple object `S`,
compatible with the daggers, that sends `u† ∘ u` to some `y† ∘ y` with `y ≠ 0` for every `u ≠ 0` out
of a simple object.  Then its scalars are a positive functional. -/
theorem exists_positive_functional {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear ℂ D']
    [IsLocallyFinite ℂ D'] [DaggerCategory D'] [IsCStarCat D'] {Y : D} {S : D'} [Simple S]
    (L : (Y ⟶ Y) → (S ⟶ S)) (hadd : ∀ f g, L (f + g) = L f + L g)
    (hsmul : ∀ (c : ℂ) f, L (c • f) = c • L f) (hd : ∀ f, L (dagger f) = dagger (L f))
    (hpos : ∀ (T : D) [Simple T] (u : T ⟶ Y), u ≠ 0 →
      ∃ (Z : D') (y : S ⟶ Z), y ≠ 0 ∧ L (dagger u ≫ u) = y ≫ dagger y) :
    ∃ φ : (Y ⟶ Y) →ₗ[ℂ] ℂ, (∀ f, L f = φ f • 𝟙 S) ∧
      (∀ f, φ (dagger f) = starRingEnd ℂ (φ f)) ∧
      ∀ (T : D) [Simple T] (u : T ⟶ Y), u ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (dagger u ≫ u) = r := by
  have hS := bijective_algebraMap_end_of_simple' S
  let φ : (Y ⟶ Y) →ₗ[ℂ] ℂ :=
    { toFun := fun f => endScalar ℂ (L f)
      map_add' := fun f g => by rw [hadd, endScalar_add hS]
      map_smul' := fun c f => by rw [hsmul, endScalar_smul hS]; rfl }
  have hφ : ∀ f, L f = φ f • 𝟙 S := fun f => (endScalar_smul_id_eq hS (L f)).symm
  refine ⟨φ, hφ, fun f => smul_id_injective ℂ (id_nonzero S) ?_, fun T _ u hu => ?_⟩
  · change φ (dagger f) • 𝟙 S = starRingEnd ℂ (φ f) • 𝟙 S
    rw [← hφ, hd, hφ, dagger_smul, dagger_id]
  · obtain ⟨Z, y, hy, hy'⟩ := hpos T u hu
    have h : φ (dagger u ≫ u) = daggerInner y y := congrArg (endScalar ℂ) hy'
    have h0 := daggerInner_self_nonneg y
    have hne : daggerInner y y ≠ 0 := fun h => hy ((daggerInner_self_eq_zero_iff _).1 h)
    rw [Complex.nonneg_iff] at h0
    refine ⟨(daggerInner y y).re, lt_of_le_of_ne h0.1 fun h1 => hne (Complex.ext h1.symm h0.2.symm),
      h.trans (Complex.ext rfl h0.2.symm)⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

/-- **Balanced duals.**  Every object `m` of an indecomposable C*-module category has a dual, a
unitary module functor right adjoint to `c ↦ c ⊙ m`, whose two loops around every endomorphism of
`m` are the same scalar. -/
theorem exists_balanced_rightAdjoint (hM : IsIndecomposableModuleCategory C M) (m : M) :
    ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C m ⊣ G), IsDaggerFunctor G ∧
      (∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n) ∧
      (∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
        (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n) ∧
      ∀ f : m ⟶ m, ∃ t : ℂ, unitLoop adj f = t • 𝟙 (𝟙_ C) ∧
        ∀ n : M, counitLoop adj f n = t • 𝟙 n := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsFiniteAbelian ℂ M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).1
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : ActionLinear ℂ C M := IsModuleCategory.toActionLinear
  have : IsCStarCat M :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian ℂ M
  have := IsFusion.simple_unit ℂ C
  have : IsLocallyFinite ℂ C := hC.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
  have : IsCStarCat C := ⟨IsUnitaryFusion.eq_zero_of_dagger_comp_self, IsCStarFusion.cstarPositive⟩
  obtain ⟨G, hGl, adj, hGa, hGk, hG, hGμ, hadj₀⟩ := exists_unitary_rightAdjoint C m
  have hadj : ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ dualCounit adj (c ⊙ₗ n) =
    (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ dualCounit adj n := hadj₀
  obtain ⟨n₀, hn₀⟩ := exists_simple_of_isIndecomposableModuleCategory ℂ hM
  -- acting with the unit object is faithful
  have hunit : ∀ {n n' : M} (x : n ⟶ n'), 𝟙_ C ⊴ₗ x = 0 → x = 0 := fun x hx => by
    have h := actionUnitIso_hom_naturality (C := C) x
    rw [hx, Limits.zero_comp] at h
    exact (cancel_epi (λₗ _).hom).1 (h.trans Limits.comp_zero.symm)
  obtain ⟨φ, hφ, hφd, hφ₀⟩ := exists_positive_functional (D := M) (unitLoop adj)
    (fun f g => by
      simp only [unitLoop, ActionLinear.actionHomRight_add (k := ℂ), G.map_add,
        Preadditive.comp_add, Preadditive.add_comp])
    (fun c f => by
      simp only [unitLoop, ActionLinear.actionHomRight_smul, G.map_smul, Linear.comp_smul,
        Linear.smul_comp])
    (fun f => by
      simp only [unitLoop, dagger_comp, dagger_dagger, Category.assoc, ← hG _,
        IsUnitaryModuleCategory.dagger_actionHomRight])
    (fun T _ u hu => by
      refine ⟨_, dualUnit adj (𝟙_ C) ≫ G.map (𝟙_ C ⊴ₗ dagger u), fun h => hu ?_, ?_⟩
      · have h' := congrArg (fun x => x ⊵ₗ m ≫ dualCounit adj (𝟙_ C ⊙ₗ T)) h
        simp only [comp_actionHomLeft, Category.assoc, dualCounit_naturality,
          ActionLinear.zero_actionHomLeft ℂ, Limits.zero_comp] at h'
        rw [← Category.assoc, dualUnit_comp_dualCounit, Category.id_comp] at h'
        exact (dagger_eq_zero_iff u).1 (hunit _ h')
      · simp only [unitLoop, dagger_comp, Category.assoc, ← hG _, actionHomRight_comp, G.map_comp,
          IsUnitaryModuleCategory.dagger_actionHomRight, dagger_dagger])
  obtain ⟨ψ, hψ, hψd, hψ₀⟩ := exists_positive_functional (D := M) (S := n₀)
    (fun f => counitLoop adj f n₀)
    (fun f g => by
      simp only [counitLoop, ActionLinear.actionHomRight_add (k := ℂ), Preadditive.comp_add,
        Preadditive.add_comp])
    (fun c f => by
      simp only [counitLoop, ActionLinear.actionHomRight_smul, Linear.comp_smul, Linear.smul_comp])
    (fun f => by
      simp only [counitLoop, dagger_comp, dagger_dagger, Category.assoc,
        IsUnitaryModuleCategory.dagger_actionHomRight])
    (fun T _ u hu => by
      have hL : ∀ n, counitLoop adj (dagger u ≫ u) n =
          (dagger (dualCounit adj n) ≫ G.obj n ⊴ₗ dagger u) ≫
            dagger (dagger (dualCounit adj n) ≫ G.obj n ⊴ₗ dagger u) := fun n => by
        simp only [counitLoop, dagger_comp, Category.assoc, actionHomRight_comp,
          IsUnitaryModuleCategory.dagger_actionHomRight, dagger_dagger]
      refine ⟨_, dagger (dualCounit adj n₀) ≫ G.obj n₀ ⊴ₗ dagger u, fun h => hu ?_, hL n₀⟩
      obtain ⟨t, ht⟩ := exists_counitLoop_eq_smul_id adj hG hGμ hadj hM (dagger u ≫ u)
      have ht0 : t = 0 := by
        have h1 := (ht n₀).symm.trans (hL n₀)
        rw [h, Limits.zero_comp] at h1
        exact (smul_eq_zero.1 h1).resolve_right (id_nonzero n₀)
      have h2 := (hL (𝟙_ C ⊙ₗ m)).symm.trans (ht _)
      rw [ht0, zero_smul] at h2
      have h3 := congrArg (fun x => dagger x) (IsCStarCat.eq_zero_of_comp_dagger_self _ h2)
      simp only [dagger_comp, dagger_dagger, IsUnitaryModuleCategory.dagger_actionHomRight,
        map_zero] at h3
      refine hunit u ?_
      have h4 : 𝟙_ C ⊴ₗ u ≫ dualUnit adj (𝟙_ C) ⊵ₗ m =
          dualUnit adj (𝟙_ C) ⊵ₗ T ≫ G.obj (𝟙_ C ⊙ₗ m) ⊴ₗ u := action_exchange _ _
      rw [← Category.comp_id (𝟙_ C ⊴ₗ u), ← dualUnit_comp_dualCounit adj (𝟙_ C), reassoc_of% h4, h3,
        Limits.comp_zero])
  obtain ⟨g, hg⟩ := exists_iso_balancing φ ψ hφd hφ₀ hψd hψ₀
  let adj' : actionRight C m ⊣ G := adj.ofNatIsoLeft ((curriedAction C M).flip.mapIso g)
  have hu : ∀ c, dualUnit adj' c = dualUnit adj c ≫ G.map (c ⊴ₗ g.hom) := fun c => rfl
  have hc : ∀ n, dualCounit adj' n = G.obj n ⊴ₗ g.inv ≫ dualCounit adj n := fun n => rfl
  refine ⟨G, hGl, adj', hG, hGμ, fun c n => ?_, fun f => ?_⟩
  · have h : (μₗ G c n) ⊵ₗ m ≫ G.obj (c ⊙ₗ n) ⊴ₗ g.inv = (c ⊗ G.obj n) ⊴ₗ g.inv ≫ μₗ G c n ⊵ₗ m :=
      (action_exchange _ _).symm
    rw [hc, hc, reassoc_of% h, hadj, tensor_actionHomRight, actionHomRight_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · obtain ⟨t, ht⟩ := exists_counitLoop_eq_smul_id adj hG hGμ hadj hM (dagger g.inv ≫ f ≫ g.inv)
    have hψt : ψ (dagger g.inv ≫ f ≫ g.inv) = t :=
      smul_id_injective ℂ (id_nonzero n₀) ((hψ _).symm.trans (ht n₀))
    refine ⟨t, ?_, fun n => ?_⟩
    · rw [← hψt, ← hg, ← hφ]
      simp only [unitLoop, hu, dagger_comp, Category.assoc, ← hG _, actionHomRight_comp, G.map_comp,
        IsUnitaryModuleCategory.dagger_actionHomRight]
    · rw [← ht n]
      simp only [counitLoop, hc, dagger_comp, Category.assoc, actionHomRight_comp,
        IsUnitaryModuleCategory.dagger_actionHomRight]

end TensorCat
