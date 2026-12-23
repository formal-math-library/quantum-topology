import Canon.Other.Proofs.Category.RankFour
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer

/-!
# The two kinds of modular category with a fermion centralized only by super vector spaces

With one odd simple object the category has the Ising fusion rules and the twist of that object has
eighth power `-1`. With two odd simple objects the twists of both agree, their eighth power is one,
and the fusion and braiding of the category are determined by the twist.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

/-- The multiplicity in a sum of two objects is the sum of the multiplicities. -/
theorem multiplicity_biprod [IsFusionCategory ℂ C] (X Y : C) (s : SimpleClass C) :
    multiplicity ℂ (X ⊞ Y) s = multiplicity ℂ X s + multiplicity ℂ Y s := by
  classical simp [multiplicity, compositionFactors_biprod]

variable [BraidedCategory C] [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  {f : C} [Simple f]

namespace IsFermion

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f)
  (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))

include hpos hf hcent

section Ising

variable (σ : C) [Simple σ] (h1 : ¬ Nonempty (σ ≅ 𝟙_ C)) (h2 : ¬ Nonempty (σ ≅ f))
  (hd : qdim ℂ σ ^ 2 = 2)
  (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ σ))

include h1 h2 hd hall

/-- The square of the only odd simple object is the unit and the fermion. -/
theorem nonempty_tensor_self_iso : Nonempty (σ ⊗ σ ≅ 𝟙_ C ⊞ f) := by
  classical
  have := simple_unit ℂ (C := C)
  obtain ⟨eσ⟩ := SimpleClass.rep_mk σ
  obtain ⟨ef⟩ := SimpleClass.rep_mk f
  obtain ⟨eu⟩ := nonempty_unitClass_iso (k := ℂ) (C := C)
  set u := unitClass ℂ C with hu
  set w := SimpleClass.mk f with hw
  set s := SimpleClass.mk σ with hs
  have huw : u ≠ w := fun h => hf.not_nonempty_iso_unit hpos
    ⟨ef.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ eu⟩
  have hus : u ≠ s := fun h => h1 ⟨eσ.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ eu⟩
  have hws : w ≠ s := fun h => h2 ⟨eσ.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ ef⟩
  have hcases : ∀ t, t = u ∨ t = w ∨ t = s := fun t => by
    rcases hall t.rep inferInstance with h | h | h <;> rw [← SimpleClass.mk_rep t]
    · exact Or.inl (SimpleClass.mk_eq_mk_iff.2 h)
    · exact Or.inr (Or.inl (SimpleClass.mk_eq_mk_iff.2 h))
    · exact Or.inr (Or.inr (SimpleClass.mk_eq_mk_iff.2 h))
  have hsum : ∀ g : SimpleClass C → ℂ, ∑ t, g t = g u + g w + g s := fun g => by
    rw [show (Finset.univ : Finset (SimpleClass C)) = {u, w, s} by
      ext t; simpa using hcases t]
    rw [Finset.sum_insert (by simp [huw, hus]), Finset.sum_pair hws, add_assoc]
  have hdual : GrothendieckRing.dualClass ℂ s = s := by
    rcases hcases (GrothendieckRing.dualClass ℂ s) with h | h | h
    · have hd' := qdim_dualClass (k := ℂ) s
      rw [h, qdim_congr eu, qdim_tensorUnit, qdim_congr eσ] at hd'
      rw [← hd'] at hd
      norm_num at hd
    · have hd' := qdim_dualClass (k := ℂ) s
      rw [h, qdim_congr ef, hf.qdim_eq_one hpos, qdim_congr eσ] at hd'
      rw [← hd'] at hd
      norm_num at hd
    · exact h
  set P := σ ⊗ σ
  have hmu : multiplicity ℂ P u = 1 := by
    rw [← multiplicity_congr ℂ (eσ ⊗ᵢ eσ), multiplicity_unitClass, if_pos hdual]
  have hdim := qdim_eq_sum_multiplicity (k := ℂ) P
  have hlink := hopfLinkScalar_eq_sum_multiplicity (k := ℂ) f P
  rw [qdim_tensor, ← sq, hd, hsum, hmu, qdim_congr eu, qdim_congr ef, qdim_congr eσ,
    qdim_tensorUnit, hf.qdim_eq_one hpos] at hdim
  have hmul := hopfLinkScalar_mul (k := ℂ) f σ σ
  rw [hopfLinkScalar_comm f σ, hopfLinkScalar_eq_neg hpos hf hcent σ h1 h2,
    hf.qdim_eq_one hpos, one_mul, neg_mul_neg, ← sq, hd] at hmul
  rw [← hmul, hsum, hmu, hopfLinkScalar_congr (Iso.refl f) eu, hopfLinkScalar_unit_right,
    hopfLinkScalar_congr (Iso.refl f) ef, hopfLinkScalar_of_centralizes ℂ hf.centralizes_self,
    hopfLinkScalar_congr (Iso.refl f) eσ, hopfLinkScalar_comm f σ,
    hopfLinkScalar_eq_neg hpos hf hcent σ h1 h2, hf.qdim_eq_one hpos] at hlink
  have hms : multiplicity ℂ P s = 0 := by
    have h : (multiplicity ℂ P s : ℂ) * qdim ℂ σ = 0 := by linear_combination (hlink - hdim) / 2
    exact_mod_cast (mul_eq_zero.1 h).resolve_right (qdim_simple_ne_zero σ)
  have hmw : multiplicity ℂ P w = 1 := by
    rw [hms, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, mul_one] at hdim
    exact_mod_cast (by linear_combination -hdim : (multiplicity ℂ P w : ℂ) = 1)
  refine GrothendieckRing.nonempty_iso_of_classOf_eq ℂ
    ((GrothendieckRing.basis ℂ C).ext_elem fun t => ?_)
  rw [GrothendieckRing.repr_classOf, GrothendieckRing.repr_classOf, multiplicity_biprod,
    multiplicity_simple ℂ (𝟙_ C), multiplicity_simple ℂ f,
    show SimpleClass.mk (𝟙_ C) = u from rfl]
  rcases hcases t with rfl | rfl | rfl
  · rw [hmu, if_pos rfl, if_neg huw.symm]
  · rw [hmw, if_neg huw, if_pos rfl]
  · rw [hms, if_neg hus, if_neg hws]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [RibbonCategory C]
  [IsFusionCategory ℂ C] [Finite (SimpleClass C)] [Simple f] hpos hcent hd in
/-- Tensoring the only odd simple object with the fermion gives it back. -/
theorem nonempty_tensor_fermion_iso : Nonempty (σ ⊗ f ≅ σ) := by
  have := hf.isInvertibleObject.simple_tensor_right σ
  obtain ⟨c⟩ := hf.nonempty_tensor_tensor_iso σ
  obtain ⟨d⟩ := hf.tensor_self
  rcases hall (σ ⊗ f) inferInstance with hi | hi | h
  · exact absurd (hi.map fun i => c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ λ_ f) h2
  · exact absurd (hi.map fun i => c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ d) h1
  · exact h

/-- The category is an Ising category. -/
theorem isIsingCategory : IsIsingCategory C := by
  obtain ⟨e⟩ := nonempty_tensor_fermion_iso hf σ h1 h2 hall
  exact ⟨inferInstance, f, σ, inferInstance, inferInstance, hf.not_nonempty_iso_unit hpos, h1, h2,
    hall, hf.tensor_self, ⟨β_ f σ ≪≫ e⟩, ⟨e⟩,
    nonempty_tensor_self_iso hpos hf hcent σ h1 h2 hd hall⟩

/-- The twist of the only odd simple object has eighth power `-1`. -/
theorem twistScalar_odd_pow_eight : twistScalar ℂ σ ^ 8 = -1 := by
  have := simple_unit ℂ (C := C)
  obtain ⟨e⟩ := nonempty_tensor_self_iso hpos hf hcent σ h1 h2 hd hall
  refine twistScalar_pow_eight two_ne_zero hd (hf.qdim_eq_one hpos) (hf.twistScalar_eq hpos)
    (fun g => ?_) (fun g => ?_) e
  · by_contra h
    have := isIso_of_hom_simple h
    exact hf.not_nonempty_iso_unit hpos ⟨(asIso g).symm⟩
  · by_contra h
    have := isIso_of_hom_simple h
    exact hf.not_nonempty_iso_unit hpos ⟨asIso g⟩

end Ising

section Pointed

variable (a : C) [Simple a] (h1 : ¬ Nonempty (a ≅ 𝟙_ C)) (h2 : ¬ Nonempty (a ≅ f))
  (hd : qdim ℂ a = 1)

include hd

omit [Finite (SimpleClass C)] [Simple f] hcent hpos hf in
/-- The twist of the square of an odd object of dimension one is the fourth power of its twist. -/
theorem twistScalar_tensor_self [Simple (a ⊗ a)] :
    twistScalar ℂ (a ⊗ a) = twistScalar ℂ a ^ 4 := by
  have hdd : qdim ℂ (a ⊗ a) = 1 := by rw [qdim_tensor, hd, one_mul]
  have hβ := braiding_self_eq_smul (k := ℂ) a (by rw [hd]; exact one_ne_zero) (hdd.trans hd.symm)
  have hlink : hopfLinkScalar ℂ a a = twistScalar ℂ a ^ 2 := by
    rw [hopfLinkScalar, hβ, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
      catTrace_eq_smul_qdim, hdd, mul_one, sq]
  have h := endScalar_catTrace_twist_tensor (k := ℂ) a a
  rw [endScalar_catTrace_twist, hdd, mul_one, hlink] at h
  rw [h]
  ring

include h1 h2

/-- Tensoring with the fermion preserves the twist of an odd object of dimension one. -/
theorem twistScalar_tensor_fermion [Simple (a ⊗ f)] :
    twistScalar ℂ (a ⊗ f) = twistScalar ℂ a := by
  have h := endScalar_catTrace_twist_tensor (k := ℂ) a f
  rw [endScalar_catTrace_twist, qdim_tensor, hd, hf.qdim_eq_one hpos, one_mul, mul_one,
    hopfLinkScalar_eq_neg hpos hf hcent a h1 h2, hd, hf.twistScalar_eq hpos] at h
  rw [h]
  ring

/-- The square of an odd object of dimension one is the unit or the fermion. -/
theorem nonempty_tensor_self_iso_or :
    Nonempty (a ⊗ a ≅ 𝟙_ C) ∨ Nonempty (a ⊗ a ≅ f) := by
  have := (hpos.isInvertibleObject_of_qdim_eq_one a hd).simple_tensor a
  refine hcent (a ⊗ a) this (hf.centralizes_of_hopfLinkScalar_eq hpos _ ?_)
  have h := hopfLinkScalar_mul (k := ℂ) f a a
  rw [hopfLinkScalar_comm f a, hopfLinkScalar_eq_neg hpos hf hcent a h1 h2,
    hf.qdim_eq_one hpos, one_mul, hd] at h
  rw [hopfLinkScalar_comm, ← h, qdim_tensor, hd]
  ring

/-- The twist of an odd object of dimension one has eighth power one. -/
theorem twistScalar_pow_eight_eq_one : twistScalar ℂ a ^ 8 = 1 := by
  have := (hpos.isInvertibleObject_of_qdim_eq_one a hd).simple_tensor a
  have := simple_unit ℂ (C := C)
  have h := twistScalar_tensor_self a hd
  rw [show twistScalar ℂ a ^ 8 = (twistScalar ℂ a ^ 4) ^ 2 by ring, ← h]
  rcases nonempty_tensor_self_iso_or hpos hf hcent a h1 h2 hd with he | he <;>
    rw [twistScalar_congr he.some]
  · rw [twistScalar_tensorUnit, one_pow]
  · rw [hf.twistScalar_eq hpos, neg_one_sq]

/-- When the fourth power of the twist is one, the odd object squares to the unit. -/
theorem nonempty_tensor_self_iso_unit (hθ : twistScalar ℂ a ^ 4 = 1) :
    Nonempty (a ⊗ a ≅ 𝟙_ C) := by
  refine (nonempty_tensor_self_iso_or hpos hf hcent a h1 h2 hd).resolve_right ?_
  rintro ⟨e⟩
  have := (hpos.isInvertibleObject_of_qdim_eq_one a hd).simple_tensor a
  have h := twistScalar_tensor_self a hd
  rw [hθ, twistScalar_congr e, hf.twistScalar_eq hpos] at h
  norm_num at h

/-- The double braiding of the two odd objects when the first squares to the unit. -/
theorem monodromy_eq_neg [Simple (a ⊗ f)] (hθ : twistScalar ℂ a ^ 2 = 1) :
    (β_ a (a ⊗ f)).hom ≫ (β_ (a ⊗ f) a).hom = -𝟙 (a ⊗ (a ⊗ f)) := by
  have := (hpos.isInvertibleObject_of_qdim_eq_one a hd).simple_tensor (a ⊗ f)
  obtain ⟨e⟩ := nonempty_tensor_self_iso_unit hpos hf hcent a h1 h2 hd
    (by linear_combination (twistScalar ℂ a ^ 2 + 1) * hθ)
  let i : a ⊗ (a ⊗ f) ≅ f := (α_ a a f).symm ≪≫ whiskerRightIso e f ≪≫ λ_ f
  have hdim : qdim ℂ (a ⊗ (a ⊗ f)) = 1 := (qdim_congr i).trans (hf.qdim_eq_one hpos)
  rw [monodromy_eq_smul (k := ℂ) a (a ⊗ f) (c := -1) (by rw [hdim]; exact one_ne_zero) ?_,
    neg_one_smul]
  have h := endScalar_catTrace_twist_tensor (k := ℂ) a (a ⊗ f)
  rw [endScalar_catTrace_twist, twistScalar_congr i, hdim, hf.twistScalar_eq hpos,
    twistScalar_tensor_fermion hpos hf hcent a h1 h2 hd] at h
  rw [hdim]
  linear_combination -h - hopfLinkScalar ℂ a (a ⊗ f) * hθ

end Pointed

end IsFermion

end Canon
