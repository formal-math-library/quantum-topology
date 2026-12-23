import Canon.Lemmas.TensorCat.LaxImage
import Canon.Lemmas.TensorCat.UniversalGrading.AdjointSubcategory

/-!
# Gradings and the adjoint subcategory through direct sums and summands

Let `C` be a fusion category over a field `k`.

* `TensorCat.exists_grading_iff_unique_summands`: a family of classes of objects is the family of
  components of a grading exactly when each class is closed under finite direct sums and direct
  summands, the classes multiply, and every object is a direct sum of homogeneous objects of
  distinct degrees, with summands that are unique up to isomorphism.
* `TensorCat.adjointSubcategory_iff_forall`: for `k` algebraically closed, the adjoint subcategory
  is the least class closed under direct sums, direct summands and tensor products that contains
  every `Y ⊗ Yᘁ`, `Y` simple.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject

universe w w' v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

section Grading

omit [Linear k C] [IsFusion k C] in
/-- Summands of distinct degrees are determined by their sum. -/
theorem Grading.nonempty_iso_of_bicone {G : Type w'} [Group G] (γ : Grading G C) {s : Finset G}
    {Y Z : s → C} {b : Bicone Y} {c : Bicone Z} (hb : b.IsBilimit) (hc : c.IsBilimit)
    (hY : ∀ g : s, γ.component g (Y g)) (hZ : ∀ g : s, γ.component g (Z g)) (e : b.pt ≅ c.pt)
    (g : s) : Nonempty (Y g ≅ Z g) := by
  have key {Y Z : s → C} {b : Bicone Y} {c : Bicone Z} (hc : c.IsBilimit)
      (hY : ∀ g : s, γ.component g (Y g)) (hZ : ∀ g : s, γ.component g (Z g)) (e : b.pt ≅ c.pt) :
      (b.ι g ≫ e.hom ≫ c.π g) ≫ c.ι g ≫ e.inv ≫ b.π g = 𝟙 (Y g) := by
    have h (h : s) (hh : h ≠ g) : b.ι g ≫ e.hom ≫ c.π h = 0 :=
      γ.eq_zero_of_ne (fun h' ↦ hh (Subtype.ext h'.symm)) (hY g) (hZ h) _
    have h₁ : b.ι g ≫ e.hom ≫ (∑ h, c.π h ≫ c.ι h) ≫ e.inv ≫ b.π g = 𝟙 (Y g) := by
      rw [IsBilimit.total hc]
      simp
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single g (fun j _ hj ↦ by simp [reassoc_of% h j hj]) (by simp)] at h₁
    simpa using h₁
  exact ⟨⟨_, _, key hc hY hZ e, key hb hZ hY e.symm⟩⟩

include k in
/-- **Gradings through direct sums.** In a fusion category a family of classes of objects is the
family of components of a grading exactly when each class is closed under finite direct sums and
direct summands, objects of degrees `g` and `h` have a tensor product of degree `g * h`, and every
object is a direct sum of homogeneous objects of distinct degrees, with summands that are unique up
to isomorphism. -/
theorem exists_grading_iff_unique_summands {G : Type w'} [Group G] (P : G → ObjectProperty C) :
    (∃ γ : Grading G C, γ.component = P) ↔
      (∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
        (∀ i, P g (Y i)) → P g b.pt) ∧
      (∀ g, (P g).IsStableUnderRetracts) ∧
      (∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y)) ∧
      (∀ X : C, ∃ (s : Finset G) (Y : s → C) (b : Bicone Y), (∀ g : s, P g (Y g)) ∧
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) ∧
      ∀ (s : Finset G) (Y Z : s → C) (b : Bicone Y) (c : Bicone Z), b.IsBilimit → c.IsBilimit →
        (∀ g : s, P g (Y g)) → (∀ g : s, P g (Z g)) → Nonempty (b.pt ≅ c.pt) →
          ∀ g, Nonempty (Y g ≅ Z g) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨fun g _ _ ↦ γ.biproduct_mem g, fun g ↦ ⟨fun r h ↦ γ.of_retract r.i r.r r.retract h⟩,
      γ.tensor_mem, fun X ↦ ?_, fun s Y Z b c hb hc hY hZ ⟨e⟩ ↦
        γ.nonempty_iso_of_bicone hb hc hY hZ e⟩
    obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
    let s : Finset G := Finset.univ.image d
    let d' : Fin n → s := fun i ↦ ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩
    have i₁ : (⨁ Y) ≅ ⨁ fun p : Σ g : s, { i // d' i = g } ↦ Y p.2 :=
      biproduct.whiskerEquiv (Equiv.sigmaFiberEquiv d').symm fun i ↦ Iso.refl (Y i)
    have i₂ : (⨁ fun p : Σ g : s, { i // d' i = g } ↦ Y p.2) ≅
        ⨁ fun g : s ↦ ⨁ fun i : { i // d' i = g } ↦ Y i :=
      (biproductBiproductIso (fun g : s ↦ { i // d' i = g }) fun g i ↦ Y i).symm
    refine ⟨s, fun g ↦ ⨁ fun i : { i // d' i = g } ↦ Y i, biproduct.bicone _, fun g ↦ ?_,
      ⟨biproduct.isBilimit _⟩, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫ i₁ ≪≫ i₂⟩⟩
    let t := Fintype.equivFin { i // d' i = g }
    refine γ.biproduct_mem g ((biproduct.bicone fun i : { i // d' i = g } ↦ Y i).whisker t.symm)
      ((Bicone.whiskerIsBilimitIff _ _).2 (biproduct.isBilimit _)) fun i ↦ ?_
    exact congrArg Subtype.val (t.symm i).2 ▸ hY _
  · rintro ⟨hsum, hret, htensor, hdec, huniq⟩
    have := IsMultitensor.monoidalPreadditiveB k (C := C)
    refine ⟨Grading.ofTensorAdditive P htensor (fun {g h} hgh {X Y} hX hY f ↦ ?_) (fun X ↦ ?_) hsum,
      rfl⟩
    · by_contra hf
      have := (inferInstance : IsMultifusion k C).toIsSemisimple
      have := hasZeroObject_of_hasFiniteBiproducts C
      obtain ⟨S, hS, ⟨r⟩, ⟨r'⟩⟩ := exists_simple_retract_of_ne_zero
        (IsSemisimple.isSemisimpleObject X) (IsSemisimple.isSemisimpleObject Y) f hf
      let s : Finset G := {g, h}
      let g' : s := ⟨g, by simp [s]⟩
      let h' : s := ⟨h, by simp [s]⟩
      have hne : g' ≠ h' := fun e ↦ hgh (congrArg Subtype.val e)
      have hzero (g : G) : P g (0 : C) := GradedFamily.of_isZero P hsum g (isZero_zero C)
      let V (i : s) : C := if i = g' then S else 0
      have hV (i : s) : P i (V i) := by
        by_cases hi : i = g'
        · subst hi
          simpa [V] using (hret g).of_retract r hX
        · simpa [V, hi] using hzero i
      have hV' (i : s) : P i (V (Equiv.swap g' h' i)) := by
        by_cases hi : i = h'
        · subst hi
          simpa [V] using (hret h).of_retract r' hY
        · have : Equiv.swap g' h' i ≠ g' := fun e ↦
            hi (by simpa using congrArg (Equiv.swap g' h') e)
          simpa [V, this] using hzero i
      obtain ⟨e⟩ := huniq s V (fun i ↦ V (Equiv.swap g' h' i)) _ _ (biproduct.isBilimit _)
        (biproduct.isBilimit _) hV hV' ⟨biproduct.whiskerEquiv (Equiv.swap g' h') fun i ↦
          eqToIso (by simp)⟩ g'
      refine Simple.not_isZero S ((isZero_zero C).of_iso ?_)
      exact eqToIso (by simp [V]) ≪≫ e ≪≫ eqToIso (by simp [V, hne.symm])
    · obtain ⟨s, Y, b, hY, ⟨hb⟩, e⟩ := hdec X
      exact ⟨_, fun i ↦ (s.equivFin.symm i : G), _, b.whisker s.equivFin.symm,
        fun i ↦ hY _, ⟨(Bicone.whiskerIsBilimitIff _ _).2 hb⟩, e⟩

end Grading

include k in
/-- **The adjoint subcategory is the least class of objects** that is closed under direct sums,
direct summands and tensor products and contains the product of every simple object with its
dual. -/
theorem adjointSubcategory_iff_forall [IsAlgClosed k] [RightRigidCategory C]
    [HasBinaryBiproducts C] (X : C) :
    adjointSubcategory C X ↔ ∀ P : ObjectProperty C, P.IsStableUnderRetracts →
      (∀ {Y Z : C}, P Y → P Z → P (Y ⊞ Z)) → (∀ {Y Z : C}, P Y → P Z → P (Y ⊗ Z)) →
      (∀ Y : C, Simple Y → P (Y ⊗ Yᘁ)) → P X := by
  constructor
  · intro hX P hret hsum htensor hgen
    have hunit : P (𝟙_ C) := by
      have := IsFusion.simple_unit k C
      refine hret.of_retract (Retract.ofIso ?_) (hgen (𝟙_ C) inferInstance)
      exact rightDualIso exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact ≪≫
        (λ_ _).symm
    have : IsThickMonoidal P :=
      { prop_unit := hunit
        prop_tensor := fun _ _ hY hZ => htensor hY hZ
        of_retract := hret.of_retract
        prop_biprod := fun b hb hY hZ =>
          hret.of_retract (Retract.ofIso (biprod.uniqueUpToIso _ _ hb)) (hsum hY hZ) }
    rw [adjointSubcategory_eq_adjointPart k] at hX
    refine (adjointPart_le_iff k P).2 (fun a => ?_) X hX
    obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a (a.out)ᘁ
    exact IsThickMonoidal.prop_of_iso P (whiskerLeftIso a.out e.symm) (hgen a.out inferInstance)
  · intro h P _ htensor _ hmono _ hsum hgen
    exact h P ⟨fun r => hmono r.i⟩ hsum htensor hgen

end TensorCat
