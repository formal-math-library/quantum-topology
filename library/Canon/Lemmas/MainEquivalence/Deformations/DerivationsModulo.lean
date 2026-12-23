import Canon.Lemmas.MainEquivalence.Deformations.LeibnizIdentity
import Canon.Lemmas.MainEquivalence.Deformations.RepresentationDerivations

/-!
# Natural derivations up to a class of maps

Maps `M ⟶ M ⊗ Q` are chosen for all representations `M` of a linearly reductive group.  They are
natural and obey the Leibniz rule up to a class of maps with coefficients in `Q`, which is closed
under sums, compositions and tensor products.  The maps of the class are those that vanish after one
endomorphism of `Q`.  This endomorphism makes the chosen maps a natural derivation.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_comp_eq_zero_iff`: the class and the endomorphism.
* `SatakeTheory.MainEquivalence.exists_naturalDerivation_of_forall_mem`: the natural derivation.
-/

noncomputable section

open CategoryTheory Category FDComod Limits MonoidalCategory

universe u

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [TensorCat.IsSemisimple (FDComod.{u, u} k A)] {Q : FDComod.{u, u} k A}
  {K : ∀ M M' : FDComod.{u, u} k A, AddSubgroup (M ⟶ M' ⊗ Q)}
  (hK : ∀ {M M' N N' : FDComod.{u, u} k A} (f : N ⟶ M) {u : M ⟶ M' ⊗ Q} (g : M' ⟶ N'),
    u ∈ K M M' → f ≫ u ≫ g ▷ Q ∈ K N N')
  (hK' : ∀ (V : FDComod.{u, u} k A) {M M' : FDComod.{u, u} k A} {u : M ⟶ M' ⊗ Q},
    u ∈ K M M' → V ◁ u ≫ (α_ V M' Q).inv ∈ K (V ⊗ M) (V ⊗ M'))

include hK

/-- The maps to `Q` of the class are those that vanish after one endomorphism. -/
theorem exists_forall_comp_eq_zero_iff_unit : ∃ p : Q ⟶ Q, ∀ {N : FDComod.{u, u} k A} (h : N ⟶ Q),
    h ≫ p = 0 ↔ h ≫ (λ_ Q).inv ∈ K N (𝟙_ _) := by
  have : TensorCat.IsLocallyFinite k (FDComod k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have hK₁ {N N' : FDComod.{u, u} k A} (f : N ⟶ N') {h : N' ⟶ Q}
      (hh : h ≫ (λ_ Q).inv ∈ K N' (𝟙_ _)) : (f ≫ h) ≫ (λ_ Q).inv ∈ K N (𝟙_ _) := by
    simpa using hK f (𝟙 _) hh
  obtain ⟨_, ⟨R, f, hf, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstanceAs (IsNoetherian k Q)) {I | ∃ (R : FDComod.{u, u} k A) (f : R ⟶ Q),
      f ≫ (λ_ Q).inv ∈ K R (𝟙_ _) ∧ LinearMap.range (Hom.toLinearMap f) = I}
    ⟨_, Q, 0, by rw [zero_comp]; exact zero_mem _, rfl⟩
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
  refine ⟨𝟙 Q - g ≫ f, fun {N} h => ?_⟩
  rw [Preadditive.comp_sub, comp_id, sub_eq_zero]
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [hh, ← assoc h]
    exact hK₁ _ hf
  · have hd : biprod.desc f h ≫ (λ_ Q).inv ∈ K (R ⊞ N) (𝟙_ _) := by
      rw [biprod.desc_eq, Preadditive.add_comp]
      exact add_mem (hK₁ _ hf) (hK₁ _ hh)
    have hle {N' : FDComod.{u, u} k A} (i : N' ⟶ R ⊞ N) :
        LinearMap.range (Hom.toLinearMap (i ≫ biprod.desc f h)) ≤
          LinearMap.range (Hom.toLinearMap (biprod.desc f h)) := by
      rw [toLinearMap_comp]
      exact LinearMap.range_comp_le_range _ _
    have h₁ := hle biprod.inl
    have h₂ := hle biprod.inr
    rw [biprod.inl_desc] at h₁
    rw [biprod.inr_desc] at h₂
    have h₃ := eq_of_le_of_not_lt h₁ (hmax _ ⟨_, _, hd, rfl⟩)
    refine hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, hy⟩ := h₃.ge (h₂ ⟨x, rfl⟩)
    have h₄ := LinearMap.congr_fun (congrArg Hom.toLinearMap hg) y
    simp only [toLinearMap_comp, LinearMap.comp_apply] at h₄ ⊢
    rw [← hy, h₄]

include hK'

/-- **Closed classes of maps with coefficients** in `Q` are the maps that vanish after one
endomorphism of `Q`. -/
theorem exists_forall_comp_eq_zero_iff : ∃ p : Q ⟶ Q, ∀ {M M' : FDComod.{u, u} k A}
    (u : M ⟶ M' ⊗ Q), u ≫ M' ◁ p = 0 ↔ u ∈ K M M' := by
  obtain ⟨p, hp⟩ := exists_forall_comp_eq_zero_iff_unit hK
  refine ⟨p, fun {M M'} u => ?_⟩
  obtain ⟨_⟩ := nonempty_hasRightDual M'
  obtain ⟨h, rfl⟩ := (tensorLeftHomEquiv M M' (M'ᘁ) Q).surjective u
  rw [← tensorLeftHomEquiv_naturality]
  have h₀ : tensorLeftHomEquiv M M' (M'ᘁ) Q 0 = 0 := by simp [tensorLeftHomEquiv]
  rw [← h₀, (tensorLeftHomEquiv M M' (M'ᘁ) Q).injective.eq_iff, hp]
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have h₁ := hK ((λ_ M).inv ≫ η_ M' (M'ᘁ) ▷ M ≫ (α_ _ _ _).hom) (ρ_ M').hom (hK' M' hh)
    convert h₁ using 1
    simp [tensorLeftHomEquiv]
  · have h₁ := hK (𝟙 _) (ε_ M' (M'ᘁ)) (hK' (M'ᘁ) hh)
    rw [← (tensorLeftHomEquiv M M' (M'ᘁ) Q).symm_apply_apply h]
    convert h₁ using 1
    simp [tensorLeftHomEquiv]

/-- **Natural derivations up to a closed class of maps.** -/
theorem exists_naturalDerivation_of_forall_mem {w : ∀ M : FDComod.{u, u} k A, M ⟶ M ⊗ Q}
    (hw : ∀ {M M' : FDComod.{u, u} k A} (f : M ⟶ M'), f ≫ w M' - w M ≫ f ▷ Q ∈ K M M')
    (hw' : ∀ V M : FDComod.{u, u} k A,
      w (V ⊗ M) - leibniz (𝟙 V) (w V) (𝟙 M) (w M) ∈ K (V ⊗ M) (V ⊗ M)) :
    ∃ (p : Q ⟶ Q) (θ : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q),
      (∀ M, θ.app M = w M ≫ M ◁ p) ∧
        ∀ {M M' : FDComod.{u, u} k A} (u : M ⟶ M' ⊗ Q), u ≫ M' ◁ p = 0 ↔ u ∈ K M M' := by
  obtain ⟨p, hp⟩ := exists_forall_comp_eq_zero_iff hK hK'
  refine ⟨p, ⟨fun M => w M ≫ M ◁ p, fun {M M'} f => ?_, fun V M => ?_⟩, fun _ => rfl, hp⟩
  · have h := (hp _).2 (hw f)
    rw [Preadditive.sub_comp, sub_eq_zero, assoc, assoc, ← whisker_exchange] at h
    exact h.trans (assoc _ _ _).symm
  · have h := (hp _).2 (hw' V M)
    rw [Preadditive.sub_comp, sub_eq_zero, leibniz, Preadditive.add_comp,
      leibnizLeft_comp_whiskerLeft, leibnizRight_comp_whiskerLeft] at h
    change 𝟙 (V ⊗ M) ≫ _ = _ ≫ 𝟙 (V ⊗ M) ▷ Q
    rw [id_comp, id_whiskerRight, comp_id]
    exact h

end SatakeTheory.MainEquivalence
