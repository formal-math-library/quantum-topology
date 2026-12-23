/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ClosedReach

/-!
# Lines of least degree along a closed immersion

Let `g : X ⟶ Y` be a closed immersion taking the part of dimension `m` into that of dimension `n`
and `M` a holonomic module living on that part. A line of classes of least degree `s` of `M` goes to
a line of least degree `s + n - m` of `g_* M`, which reaches what the first one does, and the
extensions of `g_* M` by `O_n` are those of `M` by `O_m` moved by `n - m`.

## Main results

* `SatakeTheory.exists_class_image_part`
* `SatakeTheory.subsingleton_ext_image_part`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  Opposite DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [IsProper X.hom] [IsProper Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {m n : ℕ} (hmn : dimensionLocus X m ≤ g.left ⁻¹ᵁ dimensionLocus Y n)
  (hm : dimensionLocus X m ≠ ⊥) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : IsHolonomicDModule M) {Z : Set X.left} (hZm : Z ⊆ dimensionLocus X m)
  (hsupp : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))

set_option maxHeartbeats 800000 in
include hmn hm hM hZm hsupp in
/-- **A spanning class of least degree of `M` gives one of `g_* M`, which reaches as it does.** -/
theorem exists_class_image_part (hZ : IsClosed Z) {s i : ℕ} (hsi : i + m = s + n)
    {v : Ext (structureModuleOfDim X m) M s} (hv : ∀ a, ∃ c : k, c • v = a)
    (hbelow : ∀ q < s, Subsingleton (Ext (structureModuleOfDim X m) M q))
    (hreach : Reaches hZ.isLocallyClosed v (structureModuleOfDim X m))
    (hlow : ∀ r < s, Subsingleton (Ext ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X m)) (structureModuleOfDim X m) r)) :
    ∃ v' : Ext (structureModuleOfDim Y n) ((pushforwardDModule g).obj M) i,
      (∀ a, ∃ c : k, c • v' = a) ∧
      (∀ q < i, Subsingleton
        (Ext (structureModuleOfDim Y n) ((pushforwardDModule g).obj M) q)) ∧
      Reaches (g.left.isClosedEmbedding.isClosedMap _ hZ).isLocallyClosed v'
        (structureModuleOfDim Y n) := by
  let _ := fun W : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  obtain ⟨σ, hσ⟩ := exists_partClass.{u + 1} g hmn hm
  let a : ℤ := (s : ℤ) - m
  have ha : a + (m : ℤ) = s := by simp [a]
  have ha' : a + (n : ℤ) = i := by simp only [a]; omega
  let f := (partEquiv M ha).symm v
  refine ⟨partEquiv ((pushforwardDModule g).obj M) ha'
    (σ ≫ (pushforwardDModule g).mapDerivedCategory.map f ≫ (imageShiftIso g M a).hom),
    fun z => ?_, fun q hq => ?_, reaches_image_part g hσ hZ hZm hsupp ha ha' f
      (by rwa [Equiv.apply_symm_apply]) hlow⟩
  · obtain ⟨z₀, rfl⟩ := (partEquiv _ ha').surjective z
    obtain ⟨f₀, rfl⟩ := (bijective_partPush g hσ hM hZm hsupp a).2 z₀
    obtain ⟨c, hc⟩ := hv (partEquiv M ha f₀)
    have hf : c • f = f₀ := (partEquiv M ha).injective
      (by rw [partEquiv_smul, Equiv.apply_symm_apply, hc])
    refine ⟨c, ?_⟩
    rw [← partEquiv_smul, ← hf]
    simp
  · rcases lt_or_ge ((q : ℤ) - n + m) 0 with hl | hl
    · have : Subsingleton (partSource X m ⟶ ((singleFunctor _ 0).obj M)⟦(q : ℤ) - n⟧) := by
        have := LanglandsStatement.subsingleton_hom_shift_of_neg (structureModuleOfDim X m) M hl
        exact (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (m : ℤ))).homEquiv).trans
          ((partSourceIso X m).homFromEquiv.trans
            (((shiftFunctorAdd' _ ((q : ℤ) - n) (m : ℤ) _ rfl).app _).symm).homToEquiv)).subsingleton
      exact ((Equiv.ofBijective _ (bijective_partPush g hσ hM hZm hsupp ((q : ℤ) - n))).trans
        (partEquiv _ (by omega))).symm.subsingleton
    · obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le hl
      have := hbelow l (by omega)
      exact ((partEquiv M (a := (q : ℤ) - n) (by omega : (q : ℤ) - n + m = l)).symm.trans
        ((Equiv.ofBijective _ (bijective_partPush g hσ hM hZm hsupp ((q : ℤ) - n))).trans
          (partEquiv _ (by omega)))).symm.subsingleton

set_option maxHeartbeats 800000 in
include hmn hm hM hZm hsupp in
/-- **The extensions of `g_* M` by `O_n` vanish where those of `M` by `O_m` do.** -/
theorem subsingleton_ext_image_part {q : ℕ}
    (h : ∀ l : ℕ, l + n = q + m → Subsingleton (Ext M (structureModuleOfDim X m) l)) :
    Subsingleton (Ext ((pushforwardDModule g).obj M) (structureModuleOfDim Y n) q) := by
  let _ := fun W : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  obtain ⟨σ, hσ⟩ := exists_partClass.{u + 1} g hmn hm
  obtain ⟨τ, hτ⟩ := exists_partTrace g σ hσ
  let e : ℤ := (q : ℤ) - n
  let K := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M
  have hKm : InPart m K := inPart_of_supported hZm fun i x hx =>
    (isZero_stalkAb_homology_shift (hsupp x hx) 0 i).of_iso
      ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso
        ((homologyFunctor _ i).mapIso ((shiftFunctorZero _ ℤ).app K).symm))
  have : Subsingleton (K ⟶ (partTarget X m)⟦e⟧) := by
    rcases lt_or_ge ((m : ℤ) + e) 0 with hl | hl
    · have := LanglandsStatement.subsingleton_hom_shift_of_neg M (structureModuleOfDim X m) hl
      exact ((shiftFunctorAdd' _ (m : ℤ) e _ rfl).app _).symm.homToEquiv.subsingleton
    · obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le hl
      have := h l (by simp only [e] at hl'; omega)
      have : Subsingleton (K ⟶ ((singleFunctor _ 0).obj (structureModuleOfDim X m))⟦(l : ℤ)⟧) :=
        Ext.homEquiv.symm.subsingleton
      exact (((shiftFunctorAdd' _ (m : ℤ) e (l : ℤ) hl').app _).symm.homToEquiv).subsingleton
  have := (Equiv.ofBijective _ (bijective_partTrace_shift g τ hτ e (holonomicComplexes_single hM)
    hKm)).symm.subsingleton
  exact @Equiv.subsingleton _ _ (Ext.homEquiv.trans
    (((shiftFunctorAdd' _ (n : ℤ) e (q : ℤ) (by simp only [e]; omega)).app _).homToEquiv.trans
      (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M).symm.homFromEquiv)) this

end SatakeTheory

end
