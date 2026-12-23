import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.LinearCombination

/-!
# Changing bases of fusion spaces

Rescaling the bases changes the 6j-symbols by a gauge transformation, carrying them along a
linear monoidal equivalence does not change them, and two choices of bases on isomorphic simple
objects have the same fusion rules and gauge equivalent 6j-symbols.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v v' u u' w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)

theorem mem_fusion_iff (x y z : L) :
    z ∈ fusion x y ↔ ∃ f : B.obj z ⟶ B.obj x ⊗ B.obj y, f ≠ 0 := by
  refine ⟨fun h => ⟨B.incl x y z, fun e => B.isSplittingFamily.id_ne_zero z ?_⟩, ?_⟩
  · rw [← B.incl_proj x y z h, e, zero_comp]
  · rintro ⟨f, hf⟩
    by_contra h
    refine hf ?_
    rw [← Category.comp_id f, ← B.total x y, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun z' hz' => ?_
    rw [← Category.assoc, B.isSplittingFamily.eq_zero z z' (fun e => h (by rwa [e]))
      (f ≫ B.proj x y z'), zero_comp]

/-- A morphism into a product of two members is a multiple of the basis vector. -/
theorem eq_coeff_smul {x y z : L} (f : B.obj z ⟶ B.obj x ⊗ B.obj y) :
    f = B.isSplittingFamily.coeff (f ≫ B.proj x y z) • B.incl x y z := by
  conv_lhs => rw [← Category.comp_id f, ← B.total x y, Preadditive.comp_sum]
  by_cases h : z ∈ fusion x y
  · rw [Finset.sum_eq_single_of_mem z h]
    · conv_lhs => rw [← Category.assoc, ← B.isSplittingFamily.coeff_smul_id (f ≫ B.proj x y z)]
      rw [Linear.smul_comp, Category.id_comp]
    · intro z' _ hne
      rw [← Category.assoc, B.isSplittingFamily.eq_zero z z' hne.symm (f ≫ B.proj x y z'),
        zero_comp]
  · rw [B.incl_eq_zero h, smul_zero]
    refine Finset.sum_eq_zero fun z' hz' => ?_
    rw [← Category.assoc, B.isSplittingFamily.eq_zero z z' (fun e => h (by rwa [e]))
      (f ≫ B.proj x y z'), zero_comp]

/-- The bases multiplied by scalars which are one at the unit. -/
@[simps obj incl proj unitIso]
def rescale (u : L → L → L → kˣ) (hl : ∀ x, u unit x x = 1) (hr : ∀ x, u x unit x = 1) :
    FusionBases k C fusion unit where
  obj := B.obj
  incl x y z := (u x y z : k) • B.incl x y z
  proj x y z := ((u x y z)⁻¹ : kˣ).val • B.proj x y z
  isSplittingFamily := B.isSplittingFamily
  incl_proj x y z hz := by simp [smul_smul, B.incl_proj x y z hz]
  total x y := by simp [smul_smul, B.total x y]
  unitIso := B.unitIso
  incl_unit_left x := by simp [hl, B.incl_unit_left]
  incl_unit_right x := by simp [hr, B.incl_unit_right]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

open scoped Classical in
/-- Rescaling the bases changes the 6j-symbols by a gauge transformation. -/
theorem symbol_rescale (u : L → L → L → kˣ) (hl : ∀ x, u unit x x = 1) (hr : ∀ x, u x unit x = 1)
    (x y z w p q : L) :
    (B.rescale u hl hr).symbol x y z w p q =
      (u p z w : k) * u x y p * ((u y z q)⁻¹ : kˣ).val * ((u x q w)⁻¹ : kˣ).val *
        B.symbol x y z w p q := by
  by_cases h : q ∈ fusion y z ∧ w ∈ fusion x q
  · refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
    refine ((B.rescale u hl hr).inclLeft_projRight h.1 h.2).symm.trans ?_
    rw [mul_smul, ← B.inclLeft_projRight h.1 h.2]
    simp only [inclLeft, projRight, rescale, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      Category.assoc]
    congr 1
    ring
  · rw [symbol, symbol, if_neg h, if_neg h, mul_zero]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Two choices of bases on isomorphic objects have the same fusion rules. -/
theorem mem_fusion_iff_of_iso {L' : Type*} {fusion' : L' → L' → Finset L'} {unit' : L'}
    (B' : FusionBases k C fusion' unit') (σ : L → L') (e : ∀ x, B.obj x ≅ B'.obj (σ x))
    (x y z : L) : σ z ∈ fusion' (σ x) (σ y) ↔ z ∈ fusion x y := by
  rw [B.mem_fusion_iff, B'.mem_fusion_iff]
  refine ⟨fun ⟨f, hf⟩ => ⟨(e z).hom ≫ f ≫ ((e x).inv ⊗ₘ (e y).inv), fun h => hf ?_⟩,
    fun ⟨f, hf⟩ => ⟨(e z).inv ≫ f ≫ ((e x).hom ⊗ₘ (e y).hom), fun h => hf ?_⟩⟩
  · rwa [← cancel_epi (e z).hom, ← cancel_mono ((e x).inv ⊗ₘ (e y).inv), comp_zero, zero_comp,
      Category.assoc]
  · rwa [← cancel_epi (e z).inv, ← cancel_mono ((e x).hom ⊗ₘ (e y).hom), comp_zero, zero_comp,
      Category.assoc]

/-- Two choices of bases on the same objects, up to isomorphism, have gauge equivalent 6j-symbols,
with a gauge that vanishes nowhere on the fusion rules. -/
theorem exists_gauge {L' : Type*} {fusion' : L' → L' → Finset L'} {unit' : L'}
    (B' : FusionBases k C fusion' unit') (σ : L → L') (hσ : Function.Injective σ)
    (e : ∀ x, B.obj x ≅ B'.obj (σ x)) :
    ∃ u : L → L → L → k, (∀ x y z, z ∈ fusion x y → u x y z ≠ 0) ∧
      ∀ x y z w p q,
        u x q w * u y z q * B.symbol x y z w p q =
          u p z w * u x y p * B'.symbol (σ x) (σ y) (σ z) (σ w) (σ p) (σ q) := by
  classical
  let f : ∀ x y z, B'.obj (σ z) ⟶ B'.obj (σ x) ⊗ B'.obj (σ y) := fun x y z =>
    (e z).inv ≫ B.incl x y z ≫ ((e x).hom ⊗ₘ (e y).hom)
  let u : L → L → L → k := fun x y z =>
    B'.isSplittingFamily.coeff (f x y z ≫ B'.proj (σ x) (σ y) (σ z))
  have hu : ∀ x y z, B.incl x y z =
      u x y z • ((e z).hom ≫ B'.incl (σ x) (σ y) (σ z) ≫ ((e x).inv ⊗ₘ (e y).inv)) := by
    intro x y z
    have h := congrArg (fun g => (e z).hom ≫ g ≫ ((e x).inv ⊗ₘ (e y).inv))
      (B'.eq_coeff_smul (f x y z))
    simpa [f, u, tensorHom_comp_tensorHom] using h
  have hu' : ∀ x y z, z ∈ fusion x y → u x y z ≠ 0 := fun x y z hz h0 =>
    B.isSplittingFamily.id_ne_zero z (by rw [← B.incl_proj x y z hz, hu, h0, zero_smul, zero_comp])
  refine ⟨u, hu', fun x y z w p q => ?_⟩
  have hmem := B.mem_fusion_iff_of_iso B' σ e
  by_cases h : q ∈ fusion y z ∧ w ∈ fusion x q
  · let P : B.obj x ⊗ B.obj y ⊗ B.obj z ⟶ B'.obj (σ w) :=
      ((e x).hom ⊗ₘ ((e y).hom ⊗ₘ (e z).hom)) ≫ B'.projRight (σ x) (σ y) (σ z) (σ w) (σ q)
    have hR : ∀ q', B.inclRight x y z w q' ≫ P = (u x q' w * u y z q') • ((e w).hom ≫
        B'.inclRight (σ x) (σ y) (σ z) (σ w) (σ q') ≫
          B'.projRight (σ x) (σ y) (σ z) (σ w) (σ q)) := by
      intro q'
      simp only [inclRight, P, hu x q' w, hu y z q', MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul]
      simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, mul_comm]
    have hL : B.inclLeft x y z w p ≫ (α_ _ _ _).hom ≫ P = (u p z w * u x y p) • ((e w).hom ≫
        B'.inclLeft (σ x) (σ y) (σ z) (σ w) (σ p) ≫ (α_ _ _ _).hom ≫
          B'.projRight (σ x) (σ y) (σ z) (σ w) (σ q)) := by
      simp only [inclLeft, P, hu p z w, hu x y p, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        Category.assoc, ← associator_naturality_assoc]
      simp [mul_comm]
    have hq' : σ q ∈ fusion' (σ y) (σ z) := (hmem y z q).2 h.1
    have hw' : σ w ∈ fusion' (σ x) (σ q) := (hmem x q w).2 h.2
    rw [B'.inclLeft_projRight hq' hw', reassoc_of% B.inclLeft_associator,
      Preadditive.sum_comp] at hL
    rw [Finset.sum_eq_single_of_mem q h.1] at hL
    · rw [Linear.smul_comp, hR, B'.inclRight_projRight hq' hw'] at hL
      simp only [Category.comp_id, Linear.comp_smul, smul_smul] at hL
      have := congrArg (fun g => (e w).inv ≫ g) hL
      simp only [Linear.comp_smul, Iso.inv_hom_id] at this
      linear_combination B'.isSplittingFamily.eq_of_smul_id_eq (i := σ w) this
    · intro q' _ hne
      rw [Linear.smul_comp, hR, B'.inclRight_projRight_of_ne]
      · simp
      · exact fun h' => hne (hσ h')
  · rw [B.symbol_eq_zero _ _ _ _ _ _ (fun e => h e.2.2), B'.symbol_eq_zero]
    · simp
    · exact fun e => h ⟨(hmem y z q).1 e.2.2.1, (hmem x q w).1 e.2.2.2⟩

end Canon.FusionBases
