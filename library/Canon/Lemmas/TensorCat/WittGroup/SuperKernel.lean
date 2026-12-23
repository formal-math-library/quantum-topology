/-
The kernel of the homomorphism from the Witt group to the super Witt group.
-/
import Canon.Lemmas.TensorCat.WittGroup.ClassHom
import Canon.Lemmas.TensorCat.WittGroup.FermionFourPowers
import Canon.Lemmas.TensorCat.WittGroup.IsingRelativeCenter
import Canon.Lemmas.TensorCat.WittGroup.KernelRelativeCentre
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreRecognition
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.Lemmas.TensorCat.WittGroup.SuperWittHom

/-!
# The kernel of `[C] ↦ [C ⊠ sVec]`

Let `P` be a superization of a non-degenerate braided fusion category `C`.

* `TensorCat.of_superization_eq_one_of_isIsingBraided`: the super Witt class of `P` is neutral
  when `C` is an Ising braided category.
* `TensorCat.exists_isFermionFour_of_of_superization_eq_one`: when it is neutral, `C` has the
  Witt class of a category of dimension four with a fermion.
* `TensorCat.map_of_eq_one_iff_mem_zpowers`: the kernel of a homomorphism sending `[C]` to
  `[C ⊠ sVec]` consists of the powers of any Ising class.
-/

open CategoryTheory MonoidalCategory TensorCat.IsSuperWittEquivalent

universe v

noncomputable section

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : NondegenerateBraidedFusionCat.{v, v} k} {P : SuperBraidedFusionCat.{v, v} k}

/-- **The superization of an Ising braided category has neutral super Witt class.** -/
theorem of_superization_eq_one_of_isIsingBraided (hI : IsIsingBraided k C.Obj)
    (hP : IsSuperization k C.Obj P.emb) :
    (PresentedGroup.of P : SuperWittGroup.{v, v} k) = 1 := by
  obtain ⟨Z, _, _, _, _, _, hZ, f, _, _, _, _, _, -, hs, hr⟩ :=
    IsIsingBraided.exists_relativeCenter k hI
  have hr' : IsRelativeCenter k f := hr
  let W : SuperBraidedFusionCat.{v, v} k :=
    ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f,
      inferInstance, hZ, inferInstance, inferInstance, inferInstance, inferInstance,
      hr'.essImage_eq_mugerCenter⟩
  have hW : IsSuperization k C.Obj W.emb := hs
  have h : IsSuperWittEquivalent k P.emb W.emb :=
    isSuperWittEquivalent_of_isWittEquivalent k P.emb W.emb
      (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C)
      (NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C) hP hW
      (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1 rfl)
  rw [SuperBraidedFusionCat.of_eq_of_iff.2 h]
  exact SuperBraidedFusionCat.of_eq_one (C := W) hr'

/-- **A category whose superization has neutral super Witt class has the Witt class of a category
of dimension four with a fermion** (Davydov–Nikshych–Ostrik 2013, Proposition 5.14). -/
theorem exists_isFermionFour_of_of_superization_eq_one (hP : IsSuperization k C.Obj P.emb)
    (h : (PresentedGroup.of P : SuperWittGroup.{v, v} k) = 1) :
    ∃ M : NondegenerateBraidedFusionCat.{v, v} k, M.IsFermionFour ∧ M.wittClass = C.wittClass := by
  obtain ⟨V, hV, hVu⟩ := SuperBraidedFusionCat.exists_unit k
  rw [← SuperBraidedFusionCat.of_eq_one hV, SuperBraidedFusionCat.of_eq_of_iff] at h
  obtain ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
    P₁, _, _, _, _, _, P₂, _, _, _, _, _, hZ₁, hZ₂, h₁, h₂, he⟩ := h
  let W₁ : SuperBraidedFusionCat.{v, v} k :=
    ⟨Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₁,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ₁.essImage_eq_mugerCenter⟩
  let W₂ : SuperBraidedFusionCat.{v, v} k :=
    ⟨Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₂,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ₂.essImage_eq_mugerCenter⟩
  obtain ⟨Q₁, k₁⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct P W₁
  obtain ⟨Q₂, k₂⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct V W₂
  have e : IsBraidedEquivalent k Q₁.Obj W₂.Obj :=
    (((SuperBraidedFusionCat.isBraidedEquivalent_of_isSuperTensorProduct_obj k₁ h₁).trans he).trans
      (SuperBraidedFusionCat.isBraidedEquivalent_of_isSuperTensorProduct_obj k₂ h₂).symm).trans
      (hVu W₂ Q₂ (SuperBraidedFusionCat.isSuperTensorProduct_comm k₂)).symm
  exact NondegenerateBraidedFusionCat.exists_isFermionFour_of_isSuperTensorProduct C P W₁ W₂ Q₁
    hP hZ₁ hZ₂ k₁ e

/-- **The kernel.** A homomorphism sending the class of each category to the class of its
superizations is neutral on a class exactly when it is a power of any Ising class. -/
theorem map_of_eq_one_iff_mem_zpowers (S : WittGroup.{v, v} k →* SuperWittGroup.{v, v} k)
    (hS : ∀ (C : NondegenerateBraidedFusionCat.{v, v} k) (P : SuperBraidedFusionCat.{v, v} k),
      IsSuperization k C.Obj P.emb → S (WittGroup.mk C) = PresentedGroup.of P)
    {I₀ : NondegenerateBraidedFusionCat.{v, v} k} (hI : IsIsingBraided k I₀.Obj)
    (C : NondegenerateBraidedFusionCat.{v, v} k) :
    C.wittClass ∈ Subgroup.zpowers I₀.wittClass ↔ S (WittGroup.mk C) = 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    rw [← NondegenerateBraidedFusionCat.wittClassHom_mk, ← map_zpow,
      ← NondegenerateBraidedFusionCat.wittClassHom_mk C] at hn
    rw [← (NondegenerateBraidedFusionCat.wittClassHom_bijective k).1 hn, map_zpow]
    obtain ⟨Q, hQ⟩ := exists_superBraidedFusionCat_isSuperization I₀
    rw [hS I₀ Q hQ, of_superization_eq_one_of_isIsingBraided hI hQ, one_zpow]
  · intro h
    obtain ⟨Q, hQ⟩ := exists_superBraidedFusionCat_isSuperization C
    rw [hS C Q hQ] at h
    exact (NondegenerateBraidedFusionCat.mem_zpowers_iff_exists_isFermionFour hI _).2
      (exists_isFermionFour_of_of_superization_eq_one hQ h)

end TensorCat
