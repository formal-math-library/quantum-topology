import Canon.Lemmas.Checks.PointedModular
import Canon.Lemmas.Links3.Proofs.TensorCat.Rank
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Other.Proofs.Category.RankFour

/-!
# The three-fermion category

The three-fermion category is the pointed pre-modular category `C(G, q)` of the group
`G = ℤ/2 × ℤ/2` with the quadratic form `q` that is `1` at the unit and `-1` at the three other
elements. Some proofs describe it by the number, the squares, the dimensions and the twists of its
simple objects.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.ThreeFermion

/-- The quadratic form of the three-fermion category. -/
def form (g : Multiplicative (ZMod 2 × ZMod 2)) : ℂˣ :=
  if g = 1 then 1 else -1

variable {C : Type u} [Category.{v} C]

/-- An object of dimension one whose self-braiding and twist are scalars has the same scalar for
both. -/
theorem braiding_scalar_eq {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {X : C}
    (hX : ribbonDim θ X = 𝟙 (𝟙_ C)) {a b : k} (hβ : (β_ X X).hom = b • 𝟙 (X ⊗ X))
    (hθ : θ.hom.app X = a • 𝟙 X) : b = a := by
  have := hC.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have h := hC.2.ribbonTrace_eq_ribbonTrace_leftPartialTrace (β_ X X).hom
  rw [hC.2.leftPartialTrace_braiding_self, hβ, hθ, ribbonTrace_smul, ribbonTrace_smul] at h
  have h1 : ribbonTrace θ (𝟙 (X ⊗ X)) = 𝟙 (𝟙_ C) :=
    (ribbonDim_tensor hC.2.1 X X).trans (by rw [hX, Category.comp_id])
  rw [h1, show ribbonTrace θ (𝟙 X) = 𝟙 (𝟙_ C) from hX] at h
  exact smul_id_injective_of_simple _ h

theorem catDim_eq [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Canon.RibbonCategory C] (X : C) : Canon.catDim X = ribbonDim (otherTwist C) X := by
  have h := catDim_toOtherRibbonCategory (otherTwist C) (isRibbon_otherTwist C) X
  rwa [toOtherRibbonCategory_otherTwist] at h

variable [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]

/-- **The three-fermion category** of the proofs is the category `C(ℤ/2 × ℤ/2, q)`. -/
theorem isThreeFermionCategory_iff :
    Canon.IsThreeFermionCategory C ↔ IsPreMetricGroupCategory ℂ (otherTwist C) form := by
  constructor
  · intro h
    have := h.isFusion
    have hF : IsFusion ℂ C := IsFusion.of_otherFusionCategory ℂ C
    have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
    have hr : rank C = 4 := (CategoryRank.simpleRank_eq_rank C).symm.trans h.rank_eq
    have hC : IsPremodular ℂ (otherTwist C) := ⟨hF, isRibbon_otherTwist C⟩
    have hP : IsPointed C := fun X hX =>
      (exists_exactPairing_isIso_iff X).2 ⟨X, h.tensor_self X hX, h.tensor_self X hX⟩
    obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : C, Simple ψ ∧ IsEmpty (ψ ≅ 𝟙_ C) := by
      by_contra! hne
      have : Subsingleton (SimpleClass C) := ⟨fun a b => SimpleClass.eq_of_nonempty_out_iso
        ⟨(hne a.out inferInstance).some ≪≫ (hne b.out inferInstance).some.symm⟩⟩
      have h4 : rank C = 1 := Nat.card_of_subsingleton (SimpleClass.mk (𝟙_ C))
      omega
    obtain ⟨x, hx, -⟩ := (hP.exists_isGroupOfSimples_of_rank_eq_four h1 hr hψ hψ1
      (h.tensor_self ψ hψ)).1 h.tensor_self
    have ht : ∀ g, (otherTwist C).hom.app (x g) = (form g : ℂ) • 𝟙 (x g) := fun g => by
      by_cases hg : g = 1
      · subst hg
        refine app_eq_smul_of_iso _ (hx.unit_iso h1).some.symm ?_
        simp [form, hC.2.1.app_unit]
      · refine (h.twist_eq (x g) (hx.1 g) fun ⟨i⟩ => hg ?_).trans (by simp [form, hg])
        exact hx.eq_of_iso (i ≪≫ (hx.unit_iso h1).some.symm)
    refine ⟨hC, hP, x, hx.1, hx.2.1, hx.2.2.1, fun g => ?_, ht⟩
    obtain ⟨d, hd⟩ := simple_end_scalar_of_isAlgClosed ℂ _ (hx.simple_tensor (hx.1 g) (hx.1 g))
      (β_ (x g) (x g)).hom
    rw [hd, braiding_scalar_eq hC ((catDim_eq _).symm.trans (h.catDim_eq _ (hx.1 g))) hd (ht g)]
  · rintro ⟨hC, hP, x, hs, hu, hm, hβ, ht⟩
    have := hC.1
    have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
    have hx : IsGroupOfSimples x := ⟨hs, hu, hm, hP, inferInstance⟩
    refine ⟨fun S hS hS1 => ?_, fun S hS => ?_, ?_, fun S hS => ?_,
      IsFusion.toOtherFusionCategory ℂ C⟩
    · obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso S hS
      have hg : g ≠ 1 := fun h => hS1 ⟨i ≪≫ eqToIso (congrArg x h) ≪≫ (hx.unit_iso h1).some⟩
      exact (app_eq_smul_of_iso _ i.symm (ht g)).trans (by simp [form, hg])
    · obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso S hS
      exact (catDim_eq S).trans (Checks.PointedModular.ribbonDim_eq_id hC
        (braiding_self_eq_smul_of_iso i.symm (hβ g)) (app_eq_smul_of_iso _ i.symm (ht g)))
    · rw [CategoryRank.simpleRank_eq_rank, hx.rank_eq_card]
      simp
    · obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso S hS
      have hsq : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g * g = 1 := by decide
      exact ((hx.mul_self_eq_one_iff h1 g).1 (hsq g)).map fun j => (i ⊗ᵢ i) ≪≫ j

end Published3.Links.ThreeFermion
