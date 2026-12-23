import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.UnitaryModule
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.CStar.ModuleWeight
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.Lemmas.TensorCat.Stability.Bending
import Canon.Lemmas.LinearAlgebra.SesquilinearBound

/-!
# The stability estimate for a unitary module category

Let a unitary fusion category `C` act on a unitary module category `M`, and let `tr` be a
cyclic, positive and faithful family of traces on the endomorphism algebras of `M`, so that
`‖f‖² = tr (f ≫ f†)` is a Hilbert norm on every morphism space. Let `S` be a finite family of
simple objects of `C` and `B` an object with a nonzero morphism `𝟙 ⟶ B ⊗ S i` for every `i`.

The stability estimate says that there is a constant `K`, which depends on `B`, `S`, `Y`, `Y'`
only, such that for every object `W` of `C` with an orthonormal decomposition into members of
`S`, every `ξ : W ⊙ₗ Y ⟶ W ⊙ₗ Y'` that commutes with the endomorphisms of `W`, and every
`ζ : (B ⊗ W) ⊙ₗ Y ⟶ (B ⊗ W) ⊙ₗ Y'` that commutes with the endomorphisms of `B ⊗ W`, some
`φ : Y ⟶ Y'` satisfies `‖ξ - W ⊴ₗ φ‖² ≤ K * ‖B ⊴ₗ ξ - ζ‖²`.

## Main results

* `TensorCat.exists_trace_le_mul_trace_bend`: the map `η ↦ v ⊵ₗ Y ≫ αₗ ≫ B ⊴ₗ η` is bounded
  below in the trace norms.
* `TensorCat.exists_stability_const`: the stability estimate.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory
open scoped ComplexOrder

universe w v₁ u₁ v₂ u₂

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-! ### Differences in a bilinear action -/

section Linear

variable [ActionLinear ℂ C M]

/-- A bilinear action commutes with differences of morphisms of the acting category. -/
theorem ActionLinear.sub_actionHomLeft {c c' : C} (f g : c ⟶ c') (m : M) :
    (f - g) ⊵ₗ m = f ⊵ₗ m - g ⊵ₗ m := by
  rw [sub_eq_add_neg, ActionLinear.add_actionHomLeft (k := ℂ),
    ActionLinear.neg_actionHomLeft (k := ℂ), ← sub_eq_add_neg]

/-- A bilinear action commutes with differences of morphisms of the module category. -/
theorem ActionLinear.actionHomRight_sub (c : C) {m m' : M} (f g : m ⟶ m') :
    c ⊴ₗ (f - g) = c ⊴ₗ f - c ⊴ₗ g := by
  rw [sub_eq_add_neg, ActionLinear.actionHomRight_add (k := ℂ),
    ActionLinear.actionHomRight_neg (k := ℂ), ← sub_eq_add_neg]

end Linear

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [DaggerCategory M]
  [IsUnitaryModuleCategory C M]

/-! ### Trace norms -/

section Trace

variable (tr : ∀ m : M, (m ⟶ m) →ₗ[ℂ] ℂ)

/-- The trace form `(f, g) ↦ tr (g ≫ f†)` on a morphism space of `M`, conjugate-linear in `f`
and linear in `g`. -/
noncomputable def traceForm (X X' : M) : (X ⟶ X') →ₗ⋆[ℂ] (X ⟶ X') →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => tr X (g ≫ dagger f))
    (fun f₁ f₂ g => by rw [map_add, Preadditive.comp_add, map_add])
    (fun c f g => by rw [dagger_smul, Linear.comp_smul, map_smul])
    (fun f g₁ g₂ => by rw [Preadditive.add_comp, map_add])
    (fun c f g => by rw [Linear.smul_comp, map_smul]; rfl)

omit [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [MonoidalLeftAction C M]
  [IsUnitaryModuleCategory C M] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] in
/-- The trace form of `f` and `g` is `tr X (g ≫ f†)`. -/
theorem traceForm_apply (X X' : M) (f g : X ⟶ X') :
    traceForm tr X X' f g = tr X (g ≫ dagger f) :=
  rfl

variable (htr_comm : ∀ {m m' : M} (f : m ⟶ m') (g : m' ⟶ m), tr m (f ≫ g) = tr m' (g ≫ f))

include htr_comm in
/-- The trace norm of `f ⊵ₗ m ≫ h` is the trace of `h ≫ h†` cut down by `f† ≫ f`. -/
theorem trace_actionHomLeft_comp {c c' : C} (f : c ⟶ c') {m X : M} (h : c' ⊙ₗ m ⟶ X) :
    tr _ ((f ⊵ₗ m ≫ h) ≫ dagger (f ⊵ₗ m ≫ h)) =
      tr _ (h ≫ dagger h ≫ (dagger f ≫ f) ⊵ₗ m) := by
  rw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, Category.assoc,
    htr_comm (f ⊵ₗ m) (h ≫ dagger h ≫ dagger f ⊵ₗ m), comp_actionHomLeft]
  simp only [Category.assoc]

omit [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [MonoidalLeftAction C M]
  [IsUnitaryModuleCategory C M] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] in
/-- Composing with an isometry does not change the trace norm. -/
theorem trace_comp_isometry {X X' X'' : M} (g : X ⟶ X') {V : X' ⟶ X''}
    (hV : V ≫ dagger V = 𝟙 X') :
    tr _ ((g ≫ V) ≫ dagger (g ≫ V)) = tr _ (g ≫ dagger g) := by
  rw [dagger_comp, Category.assoc, reassoc_of% hV]

/-- **Bending is bounded below.** For a simple object `S` and a nonzero `v : 𝟙 ⟶ B ⊗ S` the
injective linear map `η ↦ v ⊵ₗ Y ≫ αₗ ≫ B ⊴ₗ η` on the morphisms `S ⊙ₗ Y ⟶ S ⊙ₗ Y'` is bounded
below for the norms of a positive faithful family of traces. -/
theorem exists_trace_le_mul_trace_bend
    (htr_pos : ∀ {m m' : M} (f : m ⟶ m'), 0 ≤ tr m (f ≫ dagger f))
    (htr_faithful : ∀ {m m' : M} (f : m ⟶ m'), tr m (f ≫ dagger f) = 0 → f = 0)
    {B S : C} [Simple S] {v : 𝟙_ C ⟶ B ⊗ S} (hv : v ≠ 0) (Y Y' : M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : S ⊙ₗ Y ⟶ S ⊙ₗ Y',
      (tr _ (η ≫ dagger η)).re ≤
        K * (tr _ ((v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ η) ≫
          dagger (v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ η))).re := by
  have hmod : IsModuleCategory ℂ C M := IsUnitaryModuleCategory.toIsModuleCategory
  have hfin : FiniteDimensional ℂ (S ⊙ₗ Y ⟶ S ⊙ₗ Y') :=
    hmod.toIsLocallyFinite.finite_hom _ _
  let L : (S ⊙ₗ Y ⟶ S ⊙ₗ Y') →ₗ[ℂ] (𝟙_ C ⊙ₗ Y ⟶ B ⊙ₗ S ⊙ₗ Y') :=
    { toFun := fun η => v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ η
      map_add' := fun η₁ η₂ => by
        rw [ActionLinear.actionHomRight_add (k := ℂ), Preadditive.comp_add,
          Preadditive.comp_add]
      map_smul' := fun c η => by
        rw [ActionLinear.actionHomRight_smul (k := ℂ), Linear.comp_smul, Linear.comp_smul]
        rfl }
  have hL : Function.Injective L := by
    intro η₁ η₂ h
    have h0 : v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ (η₁ - η₂) = 0 := by
      have h' : L (η₁ - η₂) = 0 := by rw [map_sub, h, sub_self]
      exact h'
    exact sub_eq_zero.1 (eq_zero_of_actionHomLeft_comp_actionHomRight_eq_zero hv _ h0)
  exact exists_forall_re_le_mul_re_of_injective (traceForm tr _ _) (traceForm tr _ _)
    (fun x => htr_pos x) (fun x hx => htr_faithful x hx) L hL

end Trace

/-- **The stability estimate.** Let `tr` be a cyclic, positive, faithful family of traces on
the endomorphism algebras of `M`, `S` a finite family of simple objects of `C` and `B` an object
with `Hom(𝟙, B ⊗ S i) ≠ 0` for all `i`. There is a constant `K` such that, for every object `W`
with an orthonormal decomposition `e` into members of `S`, every `ξ : W ⊙ₗ Y ⟶ W ⊙ₗ Y'`
commuting with the endomorphisms of `W` and every `ζ` commuting with the endomorphisms of
`B ⊗ W`, some `φ : Y ⟶ Y'` has `‖ξ - W ⊴ₗ φ‖² ≤ K ‖B ⊴ₗ ξ - ζ‖²` in the trace norms. -/
theorem exists_stability_const
    (tr : ∀ m : M, (m ⟶ m) →ₗ[ℂ] ℂ)
    (htr_comm : ∀ {m m' : M} (f : m ⟶ m') (g : m' ⟶ m), tr m (f ≫ g) = tr m' (g ≫ f))
    (htr_pos : ∀ {m m' : M} (f : m ⟶ m'), 0 ≤ tr m (f ≫ dagger f))
    (htr_faithful : ∀ {m m' : M} (f : m ⟶ m'), tr m (f ≫ dagger f) = 0 → f = 0)
    {I : Type*} [Finite I] (S : I → C) [∀ i, Simple (S i)]
    (B : C) (hB : ∀ i, ∃ v : 𝟙_ C ⟶ B ⊗ S i, v ≠ 0) (Y Y' : M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (W : C) {J : Type w} [Fintype J] (i : J → I) (e : ∀ a, S (i a) ⟶ W),
      (∀ a, e a ≫ dagger (e a) = 𝟙 _) → (∀ a b, a ≠ b → e a ≫ dagger (e b) = 0) →
      ∑ a, dagger (e a) ≫ e a = 𝟙 W →
      ∀ ξ : W ⊙ₗ Y ⟶ W ⊙ₗ Y', (∀ x : W ⟶ W, x ⊵ₗ Y ≫ ξ = ξ ≫ x ⊵ₗ Y') →
      ∀ ζ : (B ⊗ W) ⊙ₗ Y ⟶ (B ⊗ W) ⊙ₗ Y',
        (∀ x : B ⊗ W ⟶ B ⊗ W, x ⊵ₗ Y ≫ ζ = ζ ≫ x ⊵ₗ Y') →
      ∃ φ : Y ⟶ Y',
        (tr _ ((ξ - W ⊴ₗ φ) ≫ dagger (ξ - W ⊴ₗ φ))).re ≤
          K * (tr _ (((αₗ B W Y).hom ≫ B ⊴ₗ ξ ≫ (αₗ B W Y').inv - ζ) ≫
            dagger ((αₗ B W Y).hom ≫ B ⊴ₗ ξ ≫ (αₗ B W Y').inv - ζ))).re := by
  classical
  have := Fintype.ofFinite I
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit (k := ℂ) C
  have hmod : IsModuleCategory ℂ C M := IsUnitaryModuleCategory.toIsModuleCategory
  have hlin : ActionLinear ℂ C M := hmod.toActionLinear
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have hre : ∀ {m m' : M} (f : m ⟶ m'), 0 ≤ (tr m (f ≫ dagger f)).re := fun f =>
    (Complex.nonneg_iff.1 (htr_pos f)).1
  -- isometries `v i : 𝟙 ⟶ B ⊗ S i`
  have hv : ∀ i, ∃ v : 𝟙_ C ⟶ B ⊗ S i, v ≫ dagger v = 𝟙 _ := fun i => by
    obtain ⟨v₀, hv₀⟩ := hB i
    obtain ⟨c, -, hc⟩ := exists_smul_isometry_of_ne_zero hv₀
    exact ⟨c • v₀, hc⟩
  choose v hv using hv
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by
    have h1 := hv i
    rw [h, Limits.zero_comp] at h1
    exact id_nonzero (𝟙_ C) h1.symm
  -- the constants of the bending maps
  choose K hK0 hK using fun i =>
    exists_trace_le_mul_trace_bend tr htr_pos htr_faithful (hv0 i) Y Y'
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK0 i, ?_⟩
  intro W J _ i e he1 he0 hsum ξ hξ ζ hζ
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨a₀⟩⟩
  · -- no summand: `W` is zero
    have hW : 𝟙 W = 0 := by rw [← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    have hξ0 : ξ = 0 := by
      rw [← Category.id_comp ξ, ← id_actionHomLeft, hW, ActionLinear.zero_actionHomLeft (k := ℂ),
        Limits.zero_comp]
    refine ⟨0, ?_⟩
    rw [hξ0, ActionLinear.actionHomRight_zero (k := ℂ), sub_zero, Limits.zero_comp, map_zero,
      Complex.zero_re]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hK0 i) (hre _)
  -- the isometries `u a : 𝟙 ⟶ B ⊗ W`
  set u : ∀ a, 𝟙_ C ⟶ B ⊗ W := fun a => v (i a) ≫ B ◁ e a with hu
  have hudag : ∀ a, dagger (u a) = B ◁ dagger (e a) ≫ dagger (v (i a)) := fun a => by
    rw [hu, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft]
  have hu1 : ∀ a, u a ≫ dagger (u a) = 𝟙 _ := fun a => by
    rw [hudag, hu]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, he1 a, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, hv]
  have hu0 : ∀ a b, a ≠ b → u a ≫ dagger (u b) = 0 := fun a b hab => by
    rw [hudag, hu]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, he0 a b hab,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  -- the morphism `φ`
  refine ⟨(λₗ Y).inv ≫ u a₀ ⊵ₗ Y ≫ ζ ≫ dagger (u a₀) ⊵ₗ Y' ≫ (λₗ Y').hom, ?_⟩
  set φ : Y ⟶ Y' := (λₗ Y).inv ≫ u a₀ ⊵ₗ Y ≫ ζ ≫ dagger (u a₀) ⊵ₗ Y' ≫ (λₗ Y').hom with hφ
  set η : W ⊙ₗ Y ⟶ W ⊙ₗ Y' := ξ - W ⊴ₗ φ with hη
  set Δ : (B ⊗ W) ⊙ₗ Y ⟶ (B ⊗ W) ⊙ₗ Y' :=
    (αₗ B W Y).hom ≫ B ⊴ₗ ξ ≫ (αₗ B W Y').inv - ζ with hΔ
  -- `η` commutes with the endomorphisms of `W`
  have F1 : ∀ x : W ⟶ W, x ⊵ₗ Y ≫ η = η ≫ x ⊵ₗ Y' := fun x => by
    rw [hη, Preadditive.comp_sub, Preadditive.sub_comp, hξ x, action_exchange]
  -- `𝟙 ⊴ₗ φ` in terms of `ζ`
  have F2 : (𝟙_ C) ⊴ₗ φ = u a₀ ⊵ₗ Y ≫ ζ ≫ dagger (u a₀) ⊵ₗ Y' := by
    rw [unit_actionHomRight, hφ]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have F3 : ∀ a, u a ⊵ₗ Y ≫ ζ = (𝟙_ C) ⊴ₗ φ ≫ u a ⊵ₗ Y' := fun a => by
    rw [F2]
    simp only [Category.assoc]
    rw [← comp_actionHomLeft, ← hζ, ← comp_actionHomLeft_assoc, reassoc_of% (hu1 a₀)]
  have F4 : ∀ a, u a ⊵ₗ Y ≫ Δ = u a ⊵ₗ Y ≫ (αₗ B W Y).hom ≫ B ⊴ₗ η ≫ (αₗ B W Y').inv :=
    fun a => by
    have h1 : u a ⊵ₗ Y ≫ ζ =
        u a ⊵ₗ Y ≫ (αₗ B W Y).hom ≫ B ⊴ₗ W ⊴ₗ φ ≫ (αₗ B W Y').inv := by
      rw [← tensor_actionHomRight, ← action_exchange, F3]
    rw [hΔ, hη, Preadditive.comp_sub, h1, ActionLinear.actionHomRight_sub,
      Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]
  -- the components of `η`
  have F5 : ∀ a, e a ⊵ₗ Y ≫ η =
      (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y') ≫ e a ⊵ₗ Y' := fun a => by
    simp only [Category.assoc]
    rw [← comp_actionHomLeft, ← F1, ← comp_actionHomLeft_assoc, reassoc_of% (he1 a)]
  have F6 : ∀ a, u a ⊵ₗ Y ≫ Δ =
      (v (i a) ⊵ₗ Y ≫ (αₗ B (S (i a)) Y).hom ≫
        B ⊴ₗ (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y')) ≫
      (B ⊴ₗ (e a ⊵ₗ Y') ≫ (αₗ B W Y').inv) := fun a => by
    rw [F4, hu, comp_actionHomLeft, whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp_assoc, F5 a, actionHomRight_comp_assoc]
  have F7 : ∀ a, (B ⊴ₗ (e a ⊵ₗ Y') ≫ (αₗ B W Y').inv) ≫
      dagger (B ⊴ₗ (e a ⊵ₗ Y') ≫ (αₗ B W Y').inv) = 𝟙 _ := fun a => by
    rw [dagger_comp, IsUnitaryModuleCategory.dagger_actionAssocIso_inv,
      IsUnitaryModuleCategory.dagger_actionHomRight,
      IsUnitaryModuleCategory.dagger_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, ← comp_actionHomLeft, he1 a, id_actionHomLeft,
      actionHomRight_id]
  -- the projection `P = ∑ (u a)† ≫ u a` and its complement
  set P : B ⊗ W ⟶ B ⊗ W := ∑ a, dagger (u a) ≫ u a with hP
  have hPP : P ≫ P = P := by
    rw [hP, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [Category.assoc, reassoc_of% (hu1 a)]
    · intro b _ hb
      rw [Category.assoc, reassoc_of% (hu0 a b (Ne.symm hb)), Limits.zero_comp,
        Limits.comp_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hPdag : dagger P = P := by
    rw [hP, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [dagger_comp, dagger_dagger]
  have hQQ : dagger (𝟙 (B ⊗ W) - P) ≫ (𝟙 (B ⊗ W) - P) = 𝟙 (B ⊗ W) - P := by
    rw [map_sub, dagger_id, hPdag, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id, Category.id_comp, hPP]
    abel
  -- the three trace identities
  have T1 : ∀ a, tr _ ((e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y') ≫
      dagger (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y')) =
      tr _ (η ≫ dagger η ≫ (dagger (e a) ≫ e a) ⊵ₗ Y) := fun a => by
    have hiso : e a ⊵ₗ Y' ≫ dagger (e a ⊵ₗ Y') = 𝟙 _ := by
      rw [IsUnitaryModuleCategory.dagger_actionHomLeft, ← comp_actionHomLeft, he1 a,
        id_actionHomLeft]
    rw [← trace_comp_isometry tr _ hiso, ← F5 a, trace_actionHomLeft_comp tr htr_comm]
  have T2 : ∀ a, tr _ ((v (i a) ⊵ₗ Y ≫ (αₗ B (S (i a)) Y).hom ≫
        B ⊴ₗ (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y')) ≫
      dagger (v (i a) ⊵ₗ Y ≫ (αₗ B (S (i a)) Y).hom ≫
        B ⊴ₗ (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y'))) =
      tr _ (Δ ≫ dagger Δ ≫ (dagger (u a) ≫ u a) ⊵ₗ Y) := fun a => by
    rw [← trace_comp_isometry tr _ (F7 a), ← F6 a, trace_actionHomLeft_comp tr htr_comm]
  have T3 : tr _ (Δ ≫ dagger Δ) - tr _ (Δ ≫ dagger Δ ≫ P ⊵ₗ Y) =
      tr _ (((𝟙 (B ⊗ W) - P) ⊵ₗ Y ≫ Δ) ≫ dagger ((𝟙 (B ⊗ W) - P) ⊵ₗ Y ≫ Δ)) := by
    rw [trace_actionHomLeft_comp tr htr_comm, hQQ, ActionLinear.sub_actionHomLeft,
      id_actionHomLeft, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
    exact (map_sub (tr _) _ _).symm
  have S1 : tr _ (η ≫ dagger η) =
      ∑ a, tr _ (η ≫ dagger η ≫ (dagger (e a) ≫ e a) ⊵ₗ Y) := by
    rw [← map_sum]
    simp only [← Preadditive.comp_sum]
    rw [← ActionLinear.sum_actionHomLeft, hsum, id_actionHomLeft, Category.comp_id]
  have S2 : tr _ (Δ ≫ dagger Δ ≫ P ⊵ₗ Y) =
      ∑ a, tr _ (Δ ≫ dagger Δ ≫ (dagger (u a) ≫ u a) ⊵ₗ Y) := by
    rw [← map_sum]
    simp only [← Preadditive.comp_sum]
    rw [← ActionLinear.sum_actionHomLeft]
  have hPle : (tr _ (Δ ≫ dagger Δ ≫ P ⊵ₗ Y)).re ≤ (tr _ (Δ ≫ dagger Δ)).re := by
    have h := hre ((𝟙 (B ⊗ W) - P) ⊵ₗ Y ≫ Δ)
    rw [← T3, Complex.sub_re] at h
    linarith
  -- the estimate
  calc (tr _ (η ≫ dagger η)).re
      = ∑ a, (tr _ ((e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y') ≫
          dagger (e a ⊵ₗ Y ≫ η ≫ dagger (e a) ⊵ₗ Y'))).re := by
        rw [S1, Complex.re_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [T1 a]
    _ ≤ ∑ a, (∑ i, K i) * (tr _ (Δ ≫ dagger Δ ≫ (dagger (u a) ≫ u a) ⊵ₗ Y)).re := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← T2 a]
        exact (hK (i a) _).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ (i a))) (hre _))
    _ = (∑ i, K i) * (tr _ (Δ ≫ dagger Δ ≫ P ⊵ₗ Y)).re := by
        rw [S2, Complex.re_sum, Finset.mul_sum]
    _ ≤ (∑ i, K i) * (tr _ (Δ ≫ dagger Δ)).re :=
        mul_le_mul_of_nonneg_left hPle (Finset.sum_nonneg fun i _ => hK0 i)

end TensorCat
