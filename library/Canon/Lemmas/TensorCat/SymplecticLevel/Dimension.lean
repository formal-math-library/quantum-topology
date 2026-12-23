/-
The Frobenius–Perron dimensions of a category labelled by a square box.
-/
import Canon.Lemmas.BoxRule.SimpleBiproduct
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.FPdimUnique
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.SymplecticLevel.DimensionSign
import Canon.Lemmas.TensorCat.SymplecticLevel.Exponents
import Canon.Lemmas.TensorCat.SymplecticLevel.Labelled

/-!
# Frobenius–Perron dimensions at equal rank and level

* `TensorCat.SymplecticLevel.FPdim_eq_weight`: the dimension of the object of a diagram is its
  weight;
* `TensorCat.SymplecticLevel.FPdimCat_eq`: the dimension of the category is `2 * evenPartDim N`;
* `TensorCat.SymplecticLevel.FPdimCat_component_one`: that of the even part is `evenPartDim N`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits KazhdanWenzl TubaWenzl

namespace TensorCat.SymplecticLevel

universe w v u

variable {N : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] {X : YoungDiagram → C}

omit [Linear ℂ C] [BraidedCategory C] [IsFusion ℂ C] in
/-- The labels of the classes of simple objects. -/
theorem exists_classLabel (hX : IsBoxRuleLabelling (symplecticLabels N N) X) :
    ∃ e : SimpleClass C ≃ symplecticLabels N N, ∀ a, Nonempty (a.out ≅ X (e a).1) := by
  choose f hf huniq using fun a : SimpleClass C => hX.2.2.2.2.1 a.out inferInstance
  refine ⟨Equiv.ofBijective (fun a => ⟨f a, (hf a).1⟩) ⟨fun a b hab => ?_, fun μ => ?_⟩,
    fun a => (hf a).2⟩
  · have h : f a = f b := congrArg Subtype.val hab
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨(hf a).2.some ≪≫ eqToIso (congrArg X h) ≪≫ (hf b).2.some.symm⟩
  · have := hX.2.2.2.1 μ.1 μ.2
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (X μ.1)
    exact ⟨SimpleClass.mk (X μ.1), Subtype.ext (huniq _ μ.1 ⟨μ.2, ⟨e⟩⟩).symm⟩

/-- **The dimension of the object of a diagram is its weight.** -/
theorem FPdim_eq_weight (hX : IsBoxRuleLabelling (symplecticLabels N N) X) {μ : YoungDiagram}
    (hμ : μ ∈ symplecticLabels N N) : FPdim (X μ) = weight N μ := by
  classical
  have : HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have : HasFiniteBiproducts C := by
    let := IsLocallyFinite.toAbelian ℂ C
    exact Abelian.hasFiniteBiproducts
  have : ∀ Y W : C, FiniteDimensional ℂ (Y ⟶ W) := IsLocallyFinite.finite_hom
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_classLabel hX
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass ℂ (C := C)
  let g : GrothendieckRing C →ₗ[ℤ] ℝ := b.constr ℤ fun a => weight N (e a).1
  have hg : ∀ a, g (b a) = weight N (e a).1 := fun a => b.constr_basis ℤ _ a
  have hgX : ∀ ν (hν : ν ∈ symplecticLabels N N),
      g (GrothendieckRing.mk (X ν)) = weight N ν := by
    intro ν hν
    obtain ⟨i⟩ := he (e.symm ⟨ν, hν⟩)
    rw [e.apply_symm_apply] at i
    rw [← GrothendieckRing.mk_eq_of_iso i, ← hb, hg, e.apply_symm_apply]
  have hbox : oneBox ∈ symplecticLabels N N := hX.2.1
  have key : ∀ x : GrothendieckRing C,
      g (x * GrothendieckRing.mk (X oneBox)) = boxValue N * g x := by
    intro x
    refine ZPlusRingB.addMonoidHom_ext_basis b
      (f := g.toAddMonoidHom.comp (AddMonoidHom.mulRight (GrothendieckRing.mk (X oneBox))))
      (g := (AddMonoidHom.mulLeft (boxValue N)).comp g.toAddMonoidHom) (fun a => ?_) x
    change g (b a * GrothendieckRing.mk (X oneBox)) = boxValue N * g (b a)
    obtain ⟨i⟩ := he a
    obtain ⟨_, ⟨j⟩⟩ := hX.2.2.2.2.2 (e a).1 (e a).2
    rw [hg, hb, GrothendieckRing.mk_eq_of_iso i, ← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_of_iso j]
    have : Finite {ν // ν ∈ symplecticLabels N N ∧ Adjacent (e a).1 ν} :=
      ((finite_labels N N).subset fun ν hν => hν.1).to_subtype
    let _ : Fintype {ν // ν ∈ symplecticLabels N N ∧ Adjacent (e a).1 ν} := Fintype.ofFinite _
    rw [GrothendieckRing.mk_biproduct, finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_congr rfl fun ν _ => hgX ν.1 ν.2.1,
      ← sum_weight_adjacent (e a).2
        (s := (Finset.univ : Finset {ν // ν ∈ symplecticLabels N N ∧ Adjacent (e a).1 ν}).map
          (Function.Embedding.subtype _)) (fun ν => ?_), Finset.sum_map]
    · rfl
    · simp
  have hgen : ∀ Z : C, Simple Z →
      ∃ (n : ℕ) (f : Z ⟶ (fun Y : C => X oneBox ⊗ Y)^[n] (𝟙_ C)), f ≠ 0 := by
    intro Z hZ
    obtain ⟨m, ⟨r⟩⟩ := exists_retract_lpow ℂ hX (isConnectedBelow_symplecticLabels N N) Z hZ
    have hit : ∀ n, Nonempty (lpow (X oneBox) n ≅ (fun Y : C => X oneBox ⊗ Y)^[n] (𝟙_ C)) := by
      intro n
      induction n with
      | zero => exact ⟨Iso.refl _⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨lpowSuccIso _ n ≪≫ whiskerLeftIso _ ih.some⟩
    obtain ⟨i⟩ := hit m
    refine ⟨m, r.i ≫ i.hom, fun h => id_nonzero Z ?_⟩
    rw [← r.retract, ← Category.comp_id r.i, ← i.hom_inv_id, ← Category.assoc r.i, h,
      zero_comp, zero_comp]
  have h := FrobeniusPerron.eq_mul_FPdim_of_map_tensor_right ℂ (X oneBox) hgen
    (fun Y => g (GrothendieckRing.mk Y))
    (fun Y W hYW => by rw [GrothendieckRing.mk_eq_of_iso hYW.some])
    (fun S hS => by rw [GrothendieckRing.mk_shortExact hS, map_add])
    (fun Z hZ => by
      obtain ⟨ν, ⟨hν, ⟨i⟩⟩, -⟩ := hX.2.2.2.2.1 Z hZ
      rw [GrothendieckRing.mk_eq_of_iso i, hgX ν hν]
      exact (weight_pos hν).le)
    (fun Y => by rw [GrothendieckRing.mk_tensor]; exact key _) (X μ)
  have h1 : g (GrothendieckRing.mk (𝟙_ C)) = 1 := by
    rw [GrothendieckRing.mk_eq_of_iso hX.2.2.1.some, hgX ⊥ hX.1, weight_bot]
  simp only [hgX μ hμ, h1, one_mul] at h
  exact h.symm

/-- **The dimension of the category.** -/
theorem FPdimCat_eq (hX : IsBoxRuleLabelling (symplecticLabels N N) X) :
    FPdimCat ℂ C = 2 * evenPartDim N := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_classLabel hX
  rw [FPdimCat, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun a _ => by
      rw [FrobeniusPerron.FPdim_eq_of_iso (he a).some, FPdim_eq_weight hX (e a).2]]
  let _ : Fintype (symplecticLabels N N) := (finite_labels N N).fintype
  have hs : ∀ ν, ν ∈ (finite_labels N N).toFinset ↔ ν ∈ symplecticLabels N N :=
    fun ν => Set.Finite.mem_toFinset _
  rw [show ∑ a, weight N (e a).1 ^ 2 =
      ∑ ν ∈ (finite_labels N N).toFinset, weight N ν ^ 2 by
    rw [Finset.sum_subtype _ hs fun ν => weight N ν ^ 2]
    exact e.sum_comp fun ν => weight N ν.1 ^ 2, sum_weight_sq hs, evenPartDim]
  have := sineDet_succ_ne_zero N
  field_simp

/-- **The dimension of the even part.** -/
theorem FPdimCat_component_one (hX : IsBoxRuleLabelling (symplecticLabels N N) X)
    (γ : Grading (Multiplicative (ZMod 2)) C)
    (hγ : ∀ μ ∈ symplecticLabels N N, γ.component (boxParity μ) (X μ))
    [IsFusion ℂ (γ.component 1).FullSubcategory] :
    FPdimCat ℂ (γ.component 1).FullSubcategory = evenPartDim N := by
  have hf : γ.IsFaithful := by
    intro g
    rcases eq_or_ne g 1 with rfl | hg
    · have := simple_unit_of_isSemisimple ℂ (C := C)
      exact ⟨𝟙_ C, γ.unit_mem, Simple.not_isZero _⟩
    · have h := hγ oneBox hX.2.1
      rw [show boxParity oneBox = Multiplicative.ofAdd 1 by decide] at h
      have hg' : g = Multiplicative.ofAdd 1 := by revert hg; revert g; decide
      have := hX.2.2.2.1 oneBox hX.2.1
      exact ⟨X oneBox, hg' ▸ h, Simple.not_isZero _⟩
  have h := γ.card_mul_FPdimCat_component_one ℂ hf
  rw [FPdimCat_eq hX, Nat.card_eq_fintype_card,
    show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl] at h
  push_cast at h
  linarith

end TensorCat.SymplecticLevel
