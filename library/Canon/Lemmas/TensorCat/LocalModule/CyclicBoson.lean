import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.Lemmas.TensorCat.CyclicAlgebraComm
import Canon.Lemmas.TensorCat.CyclicAlgebraConnected
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
import Canon.Lemmas.TensorCat.LocalModule.FreeCentralize
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Condensable
import Canon.TensorCat.LocalModule
import Canon.TensorCat.Ribbon

/-!
# The cyclic algebra of a boson and its local modules

Let `z` be an object of a braided fusion category with an isomorphism `φ : z^{⊗(m+1)} ≅ 𝟙`, and
let `A = 𝟙 ⊕ z ⊕ ⋯ ⊕ z^{⊗m}` be its cyclic algebra.

* `TensorCat.CyclicAlgebra.centralize_obj`: an object that centralizes `z` centralizes `A`.
* `TensorCat.CyclicAlgebra.twist_app_obj`: a twist with `θ_z = 𝟙` has `θ_A = 𝟙`, when `z`
  centralizes itself.
* `TensorCat.CyclicAlgebra.isCondensable`: `A` is condensable when the braiding of `z` with itself
  is the identity and no `z^{⊗i}` with `0 < i ≤ m` is trivial.
* `TensorCat.CyclicAlgebra.centralize_localMod`: the local `A`-modules centralize `z`.

* `TensorCat.CyclicAlgebra.simple_free`: the free module `S ⊗ A` on a simple object `S` that
  centralizes `z` is simple, when `S` is not isomorphic to `S ⊗ z^{⊗i}` for `0 < i ≤ m`.
* `TensorCat.CyclicAlgebra.nonempty_free_iso_free_iff`: two such free modules are isomorphic
  exactly when the objects are isomorphic up to a power of `z`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur
  BraidedCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring with an object `Y` with `Y ⊗ Y' ≅ 𝟙` is faithful. -/
theorem eq_of_whiskerRight_eq_of_tensor_iso {Y Y' : C} (φ : Y ⊗ Y' ≅ 𝟙_ C) {V W : C}
    {f g : V ⟶ W} (h : f ▷ Y = g ▷ Y) : f = g := by
  have h2 : f ▷ (Y ⊗ Y') = g ▷ (Y ⊗ Y') := by
    rw [← cancel_epi (α_ V Y Y').hom, ← associator_naturality_left,
      ← associator_naturality_left, h]
  have h3 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (V ◁ φ.hom), whisker_exchange, whisker_exchange, h2]
  rw [← cancel_epi (ρ_ V).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, h3]

/-- A non-zero object that centralizes `z` receives a non-zero morphism from a simple object that
centralizes `z`. -/
theorem exists_simpleClass_hom_ne_zero (k : Type w) [Field k] [BraidedCategory C] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {z Y : C} (hY : 𝟙 Y ≠ 0)
    (hYz : Centralize Y z) :
    ∃ (a : SimpleClass C) (g : a.out ⟶ Y), Centralize a.out z ∧ g ≠ 0 := by
  obtain ⟨dec⟩ := nonempty_decomposition_out k Y
  obtain ⟨j⟩ : Nonempty (Fin dec.n) := by
    by_contra hj
    rw [not_nonempty_iff] at hj
    exact hY (by rw [← dec.total, Fintype.sum_empty])
  exact ⟨dec.idx j, dec.ι j, hYz.of_retract ⟨dec.ι j, dec.π j, dec.ι_π j⟩, fun h0 =>
    id_nonzero (dec.idx j).out (by rw [← dec.ι_π j, h0, zero_comp])⟩

namespace LocalMod

open MonObj

variable [BraidedCategory C] {A : C} [MonObj A] {X Y Y' : C} (x : X ⟶ A) (y : Y ⟶ A)
  (φ : X ⊗ Y ≅ 𝟙_ C) (hxy : (x ⊗ₘ y) ≫ μ[A] = φ.hom ≫ η[A]) (ψ : Y ⊗ Y' ≅ 𝟙_ C)
  (N : LocalMod A)

include hxy in
/-- Acting through `x : X ⟶ A` and then through `y : Y ⟶ A` is the isomorphism `φ : X ⊗ Y ≅ 𝟙`
when the product of `x` and `y` is `φ` followed by the unit of `A`. -/
theorem whiskerLeft_act_whiskerLeft_act_of_mul_eq :
    (N.X ◁ x ≫ N.act) ▷ Y ≫ N.X ◁ y ≫ N.act =
      (α_ N.X X Y).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom := by
  have h1 : N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act := by
    rw [N.act_mul, Iso.hom_inv_id_assoc]
  rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, h1,
    ← N.act_one, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hxy, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_right_assoc, associator_naturality_middle_assoc]

include hxy ψ in
/-- The underlying object of a local `A`-module centralizes every object `X` that maps to `A` by a
morphism with an inverse `Y ⟶ A`. -/
theorem centralize_of_mul_eq_of_iso : Centralize N.X X := by
  have : Mono (N.X ◁ x ≫ N.act) := ⟨fun f g h => eq_of_whiskerRight_eq_of_tensor_iso ψ (by
    have hw := whiskerLeft_act_whiskerLeft_act_of_mul_eq x y φ hxy N
    have h2 : f ▷ Y ≫ (α_ N.X X Y).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom =
        g ▷ Y ≫ (α_ N.X X Y).hom ≫ N.X ◁ φ.hom ≫ (ρ_ N.X).hom := by
      rw [← hw, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
    exact (cancel_mono _).1 h2)⟩
  unfold Centralize
  rw [← cancel_mono (N.X ◁ x ≫ N.act), Category.id_comp, Category.assoc,
    ← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc, N.act_local]

/-- Module maps out of a free local module are the morphisms out of the generating object. -/
def freeHomLinearEquiv (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsCommMonObj A] (h : Centralize X A) (N : LocalMod A) :
    (free A X h ⟶ N) ≃ₗ[k] (X ⟶ N.X) where
  toFun f := freeGen X h ≫ f.1
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _
  invFun g := freeDesc h N g
  left_inv f := (eq_freeDesc h f).symm
  right_inv g := freeGen_freeDesc h N g

end LocalMod

namespace CyclicAlgebra

section Braided

variable [BraidedCategory C]

/-- An object that centralizes `z` centralizes its tensor powers. -/
theorem centralize_tensorPow {X z : C} (h : Centralize X z) : ∀ n, Centralize X (tensorPow z n)
  | 0 => centralize_unit_right X
  | n + 1 => h.tensor_right (centralize_tensorPow h n)

/-- The twist of the tensor powers of an object `z` that centralizes itself is trivial when the
twist of `z` is. -/
theorem twist_app_tensorPow {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {z : C} (hz : θ.hom.app z = 𝟙 z)
    (hzz : Centralize z z) : ∀ n, θ.hom.app (tensorPow z n) = 𝟙 (tensorPow z n)
  | 0 => hθ.app_unit
  | n + 1 => by
    have h : (β_ z (tensorPow z n)).hom ≫ (β_ (tensorPow z n) z).hom = 𝟙 _ :=
      centralize_tensorPow hzz n
    refine (hθ z (tensorPow z n)).trans ?_
    rw [hz, twist_app_tensorPow hθ hz hzz n, reassoc_of% h]
    exact id_tensorHom_id _ _

end Braided

variable [Preadditive C] [HasFiniteBiproducts C]

section Sum

variable [MonoidalPreadditive C] [BraidedCategory C]

/-- An object that centralizes `z` centralizes the sum of its tensor powers. -/
theorem centralize_obj {X z : C} (h : Centralize X z) (m : ℕ) : Centralize X (obj z m) :=
  (Centralize.of_sum_comp_eq_id (proj z m) (incl z m) (sum_proj_incl z m) fun i =>
    (centralize_tensorPow h i).symm).symm

omit [MonoidalPreadditive C] in
/-- The twist is trivial on the cyclic algebra of an object that centralizes itself and has
trivial twist. -/
theorem twist_app_obj {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {z : C} (hz : θ.hom.app z = 𝟙 z)
    (hzz : Centralize z z) (m : ℕ) : θ.hom.app (obj z m) = 𝟙 (obj z m) := by
  refine (hom_ext_incl z m fun i => ?_)
  have h : incl z m i ≫ θ.hom.app (obj z m) = θ.hom.app (tensorPow z i) ≫ incl z m i :=
    θ.hom.naturality (incl z m i)
  rw [h, twist_app_tensorPow hθ hz hzz, Category.comp_id]
  exact Category.id_comp _

/-- The underlying object of a local module over the cyclic algebra of `z`, for an isomorphism
`z^{⊗(m+1)} ≅ 𝟙`, centralizes `z`. -/
theorem centralize_localMod (z : C) (m : ℕ) (φ : tensorPow z (m + 1) ≅ 𝟙_ C)
    (hφ : φ.hom ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom) :
    letI := monObj z m φ.hom hφ
    ∀ N : LocalMod (obj z m), Centralize N.X z := by
  intro N
  let _ := monObj z m φ.hom hφ
  exact LocalMod.centralize_of_mul_eq_of_iso (gen z m φ.hom) (pow z m φ.hom m) φ
    ((pow_succ_eq_tensorHom_mul z m φ.hom hφ m).symm.trans (pow_last z m φ.hom))
    (tensorPowShift z m ≪≫ φ) N

end Sum

section Simple

omit [Preadditive C] [HasFiniteBiproducts C] in
/-- An object with a trivial tensor power is invertible. -/
theorem isInvertible_of_iso {z : C} {m : ℕ} (φ : tensorPow z (m + 1) ≅ 𝟙_ C) : IsInvertible z :=
  (exists_exactPairing_isIso_iff z).2 ⟨tensorPow z m, ⟨φ⟩, ⟨tensorPowShift z m ≪≫ φ⟩⟩

/-- A morphism to `T ⊗ A` is the sum of its components. -/
theorem eq_sum_components [MonoidalPreadditive C] (z : C) (m : ℕ) {S T : C}
    (f : S ⟶ T ⊗ obj z m) : f = ∑ i, (f ≫ T ◁ proj z m i) ≫ T ◁ incl z m i := by
  have h : T ◁ (∑ i, proj z m i ≫ incl z m i) = 𝟙 (T ⊗ obj z m) := by
    rw [sum_proj_incl, MonoidalCategory.whiskerLeft_id]
  conv_lhs => rw [← Category.comp_id f, ← h, whiskerLeft_sum, Preadditive.comp_sum]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

include k in
omit [HasFiniteBiproducts C] in
/-- A non-zero morphism `S ⟶ T ⊗ z^{⊗i}`, with `S` and `T` simple and `z` invertible, is an
isomorphism. -/
theorem isIso_of_ne_zero {z : C} (hz : IsInvertible z) {S T : C} [Simple S] [Simple T] (i : ℕ)
    {f : S ⟶ T ⊗ tensorPow z i} (hf : f ≠ 0) : IsIso f := by
  have := IsInvertible.simple_tensor_right k (hz.tensorPow k i) T
  have := IsLocallyFinite.hasKernels k C
  exact isIso_of_hom_simple hf

variable [MonoidalPreadditive C]

include k in
/-- A non-zero morphism `S ⟶ T ⊗ A` of simple objects `S` and `T` makes `S` isomorphic to
`T ⊗ z^{⊗i}` for some `i ≤ m`. -/
theorem nonempty_iso_of_ne_zero {z : C} (hz : IsInvertible z) (m : ℕ) {S T : C} [Simple S]
    [Simple T] {f : S ⟶ T ⊗ obj z m} (hf : f ≠ 0) :
    ∃ i : ℕ, i < m + 1 ∧ Nonempty (S ≅ T ⊗ tensorPow z i) := by
  by_contra h
  push Not at h
  refine hf ((eq_sum_components z m f).trans (Finset.sum_eq_zero fun i _ => ?_))
  by_cases h0 : f ≫ T ◁ proj z m i = 0
  · rw [h0, zero_comp]
  · have := isIso_of_ne_zero k hz i h0
    exact ((h i i.2).false (asIso (f ≫ T ◁ proj z m i))).elim

/-- If the simple object `S` is not isomorphic to `S ⊗ z^{⊗i}` for `0 < i ≤ m`, the morphisms
`S ⟶ S ⊗ A` form a line. -/
theorem finrank_hom_tensor_obj {z : C} (hz : IsInvertible z) (m : ℕ) (S : C) [Simple S]
    (hS : ∀ i, 0 < i → i < m + 1 → IsEmpty (S ≅ S ⊗ tensorPow z i)) :
    Module.finrank k (S ⟶ S ⊗ obj z m) = 1 := by
  let p₀ : obj z m ⟶ 𝟙_ C := proj z m 0
  have h1 : unit z m ≫ p₀ = 𝟙 (𝟙_ C) := incl_proj_self z m 0
  let u : S ⟶ S ⊗ obj z m := (ρ_ S).inv ≫ S ◁ unit z m
  have hu : u ≫ S ◁ p₀ ≫ (ρ_ S).hom = 𝟙 S := by
    simp only [u, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  have hu0 : u ≠ 0 := fun h => id_nonzero S (by rw [← hu, h, zero_comp])
  rw [finrank_eq_one_iff_of_nonzero' u hu0]
  intro f
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S inferInstance
    (f ≫ S ◁ p₀ ≫ (ρ_ S).hom)
  refine ⟨c, ?_⟩
  rw [eq_sum_components z m f, Finset.sum_eq_single 0]
  · change c • u = (f ≫ S ◁ p₀) ≫ S ◁ unit z m
    rw [← Category.id_comp u, ← Linear.smul_comp, ← hc]
    simp [u]
  · intro i _ hi
    by_cases h0 : f ≫ S ◁ proj z m i = 0
    · rw [h0, zero_comp]
    · have := isIso_of_ne_zero k hz i h0
      exact ((hS i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)) i.2).false
        (asIso (f ≫ S ◁ proj z m i))).elim
  · simp

variable [BraidedCategory C] [MonoidalLinear k C]

/-- **The cyclic algebra of a boson is condensable**: it is commutative because the braiding of `z`
with itself is the identity, separable because `m + 1` is invertible, and connected because no
`z^{⊗i}` with `0 < i ≤ m` is trivial. -/
theorem isCondensable {z : C} {m : ℕ} (φ : tensorPow z (m + 1) ≅ 𝟙_ C)
    (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) (hm : ((m + 1 : ℕ) : k) ≠ 0)
    (hz : ∀ i, 0 < i → i < m + 1 → IsEmpty (𝟙_ C ≅ 𝟙_ C ⊗ tensorPow z i))
    (hφ : φ.hom ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom) :
    letI := monObj z m φ.hom hφ
    IsCondensable k (obj z m) := by
  have hs : Simple (𝟙_ C) := IsFusion.simple_unit k C
  refine ⟨isCommMonObj z m φ.hom hβ hφ, isSeparableAlgebra z m φ.hom k hφ hm, ?_⟩
  rw [← finrank_hom_tensor_obj k (isInvertible_of_iso φ) m (𝟙_ C) hz]
  exact (Linear.homCongr k (Iso.refl _) (λ_ _).symm).finrank_eq

section Free

variable {z : C} {m : ℕ} [MonObj (obj z m)] [IsCommMonObj (obj z m)] (hz : IsInvertible z)

include hz

/-- The free local module on a simple object `S` is simple, when `S` is not isomorphic to
`S ⊗ z^{⊗i}` for `0 < i ≤ m`. -/
theorem simple_free [IsLocallyFinite k (LocalMod (obj z m))] [IsSemisimple (LocalMod (obj z m))]
    {S : C} [Simple S] (h : Centralize S (obj z m))
    (hS : ∀ i, 0 < i → i < m + 1 → IsEmpty (S ≅ S ⊗ tensorPow z i)) :
    Simple (LocalMod.free (obj z m) S h) := by
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [(LocalMod.freeHomLinearEquiv k h _).finrank_eq]
  exact finrank_hom_tensor_obj k hz m S hS

include k in
omit [MonoidalLinear k C] in
/-- The free local modules on two simple objects `S` and `T`, when they are simple, are isomorphic
exactly when `T` is isomorphic to `S ⊗ z^{⊗i}` for some `i ≤ m`. -/
theorem nonempty_free_iso_free_iff [HasKernels (LocalMod (obj z m))] {S T : C} [Simple S]
    [Simple T] (hS : Centralize S (obj z m)) (hT : Centralize T (obj z m))
    [Simple (LocalMod.free (obj z m) S hS)] [Simple (LocalMod.free (obj z m) T hT)] :
    Nonempty (LocalMod.free (obj z m) S hS ≅ LocalMod.free (obj z m) T hT) ↔
      ∃ i, i < m + 1 ∧ Nonempty (T ≅ S ⊗ tensorPow z i) := by
  constructor
  · rintro ⟨e⟩
    have h0 : LocalMod.freeGen T hT ≫ e.inv.1 ≠ 0 := fun h0 => by
      have h1 : e.inv = 0 := LocalMod.free_hom_ext hT (h0.trans comp_zero.symm)
      exact id_nonzero (LocalMod.free (obj z m) S hS) (by rw [← e.hom_inv_id, h1, comp_zero])
    exact nonempty_iso_of_ne_zero k hz m (S := T) (T := S) h0
  · rintro ⟨i, hi, ⟨f⟩⟩
    have hg : f.hom ≫ S ◁ incl z m ⟨i, hi⟩ ≠ 0 := fun h0 => by
      have h1 : f.hom = (f.hom ≫ S ◁ incl z m ⟨i, hi⟩) ≫ S ◁ proj z m ⟨i, hi⟩ := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, incl_proj_self,
          MonoidalCategory.whiskerLeft_id]
        exact (Category.comp_id _).symm
      rw [h0, zero_comp] at h1
      exact id_nonzero T (by rw [← f.hom_inv_id, h1, zero_comp])
    obtain ⟨g⟩ := LocalMod.nonempty_free_iso hT (LocalMod.free (obj z m) S hS) hg
    exact ⟨g.symm⟩

end Free

end Simple

end CyclicAlgebra

end TensorCat
