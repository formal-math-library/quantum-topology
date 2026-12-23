/-
Functors over the centre of a connected multifusion category form a finite semisimple category.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Generator
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Limits
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Basic

/-!
# Functors over the centre of a connected multifusion category

Let `D` be a multifusion category over an algebraically closed field in whose centre the unit
object has only scalar endomorphisms, and `P : Z(D) ⥤ Z(C)` a linear monoidal functor.

* `TensorCat.exists_coevaluation_retraction`: objects `m`, `m'` and maps as
  `TensorCat.ModFunctor.shiftRetractGenerator` needs them;
* `TensorCat.ModFunctor.nonempty_retractGenerator`: the retraction generator;
* `TensorCat.ModFunctor.exists_not_isZero`: for a faithful `P` some functor over the centre is
  not zero.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Semisimple
open CenterInduction (IsSplitSemisimple)
open DrinfeldCenter (forget)

variable (k : Type w) [Field k] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

omit [MonoidalPreadditive D] [MonoidalLinear k D] [Linear k D] in
/-- The summands of the unit object over a split semisimple family of simple objects have
different indices. -/
theorem decomposition_idx_injective {ι : Type*} {X : ι → D}
    (hX : ∀ i, 𝟙 (X i) ≠ 0) (U : Decomposition X (𝟙_ D)) : Function.Injective U.idx := by
  intro j l hjl
  by_contra hne
  apply hX (U.idx j)
  rw [← U.ι_π j, MoritaCentre.Decomposition.ι_eq_zero_of_idx_eq U hne hjl, zero_comp]

variable [IsAlgClosed k] [IsMultifusion k D]

/-- In a connected multifusion category some object `m'` with dual `m` has, for every summand
`e` of the unit object, the coevaluation followed by `(m' · e) ▷ m` split by one morphism. -/
theorem exists_coevaluation_retraction
    (hD : ∀ f : 𝟙_ (DrinfeldCenter D) ⟶ 𝟙_ (DrinfeldCenter D), ∃ t : k, f = t • 𝟙 _)
    (U : Decomposition (fun a : SimpleClass D => a.out) (𝟙_ D)) :
    ∃ (m m' : D) (s : 𝟙_ D ⟶ m' ⊗ m) (r : m' ⊗ m ⟶ 𝟙_ D),
      ∀ j, s ≫ unitRightMul (U.π j ≫ U.ι j) m' ▷ m ≫ r = 𝟙 _ := by
  classical
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have h := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k D
  let e : Fin U.n → (𝟙_ D ⟶ 𝟙_ D) := fun j => U.π j ≫ U.ι j
  have hee : ∀ j, e j ≫ e j = e j := fun j => by simp [e, reassoc_of% U.ι_π j]
  have hel : ∀ j l, j ≠ l → e j ≫ e l = 0 := fun j l hjl => by
    simp [e, reassoc_of% U.ι_π_ne j l hjl]
  have hne : ∀ a : SimpleClass D, 𝟙 a.out ≠ (0 : a.out ⟶ a.out) := fun a =>
    id_nonzero a.out
  have he0 : ∀ j, e j ≠ 0 := fun j h0 => hne (U.idx j) (by
    rw [← U.ι_π j, ← Category.comp_id (U.π j), ← U.ι_π j, ← Category.assoc (U.π j)]
    change U.ι j ≫ e j ≫ U.π j = 0
    rw [h0, zero_comp, comp_zero])
  choose y hy using fun p : Fin U.n × Fin U.n =>
    exists_unitMul_ne_zero k hD (he0 p.1) (he0 p.2)
  let m' : D := ⨁ y
  have hm' : ∀ i j, unitLeftMul (e i) m' ≫ unitRightMul (e j) m' ≠ 0 := by
    intro i j h0
    apply hy (i, j)
    calc unitLeftMul (e i) (y (i, j)) ≫ unitRightMul (e j) (y (i, j))
        = biproduct.ι y (i, j) ≫ (unitLeftMul (e i) m' ≫ unitRightMul (e j) m') ≫
            biproduct.π y (i, j) := by
          rw [Category.assoc, ← unitLeftMul_naturality_assoc, ← unitRightMul_naturality_assoc,
            biproduct.ι_π_self, Category.comp_id]
      _ = 0 := by rw [h0, zero_comp, comp_zero]
  let P : Fin U.n → (m' ⊗ m'ᘁ ⟶ m' ⊗ m'ᘁ) := fun j => unitRightMul (e j) m' ▷ m'ᘁ
  have hsplit : ∀ j, ∃ r : m' ⊗ m'ᘁ ⟶ 𝟙_ D, η_ m' m'ᘁ ≫ P j ≫ r = 𝟙 _ := by
    intro j
    have hne' : ∀ i, U.ι i ≫ η_ m' m'ᘁ ≫ P j ≠ 0 := by
      intro i h0
      refine hm' i j (eq_zero_of_coevaluation_whiskerRight m' m'ᘁ _ ?_)
      rw [comp_whiskerRight, reassoc_of% coevaluation_unitLeftMul (e i) m' m'ᘁ]
      change (U.π i ≫ U.ι i) ≫ η_ m' m'ᘁ ≫ P j = 0
      rw [Category.assoc, h0, comp_zero]
    have hg : ∀ i, ∃ g : m' ⊗ m'ᘁ ⟶ (U.idx i).out,
        (U.ι i ≫ η_ m' m'ᘁ ≫ P j) ≫ g = 𝟙 _ := by
      intro i
      obtain ⟨g, hg⟩ :=
        SemisimpleAbelian.exists_regular_of_isSemisimple k (U.ι i ≫ η_ m' m'ᘁ ≫ P j)
      obtain ⟨t, ht⟩ := h.scalar _ ((U.ι i ≫ η_ m' m'ᘁ ≫ P j) ≫ g)
      have ht1 : t = 1 := by
        by_contra hn
        apply hne' i
        have h1 : (t - 1) • (U.ι i ≫ η_ m' m'ᘁ ≫ P j) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]
          conv_rhs => rw [← hg, ← Category.assoc, ht, Linear.smul_comp, Category.id_comp]
        exact (smul_eq_zero_iff_right (sub_ne_zero.2 hn)).1 h1
      exact ⟨g, by rw [ht, ht1, one_smul]⟩
    choose g hg using hg
    refine ⟨∑ i, g i ≫ U.ι i, ?_⟩
    calc η_ m' m'ᘁ ≫ P j ≫ ∑ i, g i ≫ U.ι i
        = ∑ i, ∑ l, U.π l ≫ ((U.ι l ≫ η_ m' m'ᘁ ≫ P j) ≫ g i) ≫ U.ι i := by
          conv_lhs => rw [← Category.id_comp (η_ m' m'ᘁ ≫ _), ← U.total]
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = ∑ i, U.π i ≫ U.ι i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [hg i, Category.id_comp]
          · intro l _ hl
            rw [h.orth.eq_zero (fun e' => hl (decomposition_idx_injective hne U e'))
              ((U.ι l ≫ η_ m' m'ᘁ ≫ P j) ≫ g i), zero_comp, comp_zero]
          · exact fun hi => absurd (Finset.mem_univ i) hi
      _ = 𝟙 _ := U.total
  choose r hr using hsplit
  refine ⟨m'ᘁ, m', η_ m' m'ᘁ, ∑ l, P l ≫ r l, fun j => ?_⟩
  change η_ m' m'ᘁ ≫ P j ≫ (∑ l, P l ≫ r l) = _
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp only [P, ← comp_whiskerRight_assoc, ← unitRightMul_comp, hee]
    exact hr j
  · intro l _ hl
    simp only [P, ← comp_whiskerRight_assoc, ← unitRightMul_comp, hel j l hl.symm]
    simp [unitRightMul]
  · exact fun hj => absurd (Finset.mem_univ j) hj

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal] [P.Additive] [P.Linear k]

/-- The functors over the centre of a connected multifusion category have a retraction
generator. -/
theorem nonempty_retractGenerator
    (hD : ∀ f : 𝟙_ (DrinfeldCenter D) ⟶ 𝟙_ (DrinfeldCenter D), ∃ t : k, f = t • 𝟙 _) :
    Nonempty (RetractGenerator k C (ModFunctor k P)) := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have h := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k D
  obtain ⟨U⟩ := h.decomp (𝟙_ D)
  obtain ⟨m, m', s, r, hr⟩ := exists_coevaluation_retraction k hD U
  exact ⟨shiftRetractGenerator (fun a : SimpleClass D => (a.outᘁ : D)) h U m m' s r hr⟩

/-- Over a nonzero category, for a faithful functor of centres some functor over the centre is
not zero. -/
theorem exists_not_isZero [P.Faithful] (h1 : ¬ IsZero (𝟙_ D)) :
    ∃ G : ModFunctor k P, ¬ IsZero G := by
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have h := MoritaCentre.isSplitSemisimple_out_of_isMultifusion k D
  obtain ⟨U⟩ := h.decomp (𝟙_ D)
  let X' : SimpleClass D → D := fun a => a.outᘁ
  refine ⟨freeShift X' h (𝟙_ D), not_isZero_of_not_isZero_obj (x := 𝟙_ D) fun hz => h1 ?_⟩
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  have hJ : 𝟙 (MoritaCentre.indCenter X' h (𝟙_ D ⊗ 𝟙_ D)) = 0 := by
    apply P.map_injective
    apply (forget C).map_injective
    rw [P.map_zero, Functor.map_zero, P.map_id, CategoryTheory.Functor.map_id]
    exact hz
  have h2 : 𝟙 (𝟙_ D ⊗ 𝟙_ D) = (0 : 𝟙_ D ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ 𝟙_ D) := by
    have heq := MoritaCentre.sum_unitLeftMul_unitRightMul_eq_id U (V := 𝟙_ D ⊗ 𝟙_ D)
      fun e => by rw [unitLeftMul_tensorObj, unitLeftMul_tensorUnit, unitRightMul_tensorObj,
        unitRightMul_tensorUnit]; monoidal
    rw [← heq, ← MoritaCentre.inductionUnit_diagCounit X' h U]
    change centreUnit X' h _ ≫ centreCounit X' h U _ = 0
    rw [← Category.comp_id (centreUnit X' h _), ← CategoryTheory.Functor.map_id (forget D), hJ,
      Functor.map_zero, comp_zero, zero_comp]
  rw [← (λ_ (𝟙_ D)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ D)).hom, h2, zero_comp, comp_zero]

end ModFunctor

end TensorCat
