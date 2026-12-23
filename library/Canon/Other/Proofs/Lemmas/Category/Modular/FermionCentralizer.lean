import Canon.Other.Proofs.Category.Modular.CentralCharge
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible

/-!
# Modular categories with a fermion centralized only by super vector spaces

In a modular category with positive dimensions and a fermion `f` whose centralizer contains no
simple objects but the unit and `f`, the other simple classes are one of squared dimension two or
two of dimension one, the dimension is four and the central charge is the twist of such a class.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- A fermion is invertible. -/
theorem IsFermion.isInvertibleObject {f : C} (hf : IsFermion f) : IsInvertibleObject f :=
  ⟨f, hf.tensor_self, hf.tensor_self⟩

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- Tensoring twice with a fermion changes nothing. -/
theorem IsFermion.nonempty_tensor_tensor_iso {f : C} (hf : IsFermion f) (X : C) :
    Nonempty ((X ⊗ f) ⊗ f ≅ X) :=
  hf.tensor_self.map fun e => α_ X f f ≪≫ whiskerLeftIso X e ≪≫ ρ_ X

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- A fermion braids trivially twice with itself. -/
theorem IsFermion.centralizes_self {f : C} (hf : IsFermion f) : Centralizes f f := by
  unfold Centralizes
  rw [hf.braiding_self]
  simp

variable [RibbonCategory C] [IsFusionCategory ℂ C] {f : C}

namespace IsFermion

/-- With positive dimensions a fermion has dimension one. -/
theorem qdim_eq_one [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C) (hf : IsFermion f) :
    qdim ℂ f = 1 := by
  have := hf.simple
  obtain ⟨e⟩ := hf.tensor_self
  exact hpos.qdim_eq_one_of_sq f (by rw [sq, ← qdim_tensor, qdim_congr e, qdim_tensorUnit])

/-- With positive dimensions a fermion has twist `-1`. -/
theorem twistScalar_eq [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C) (hf : IsFermion f)
    [Simple f] : twistScalar ℂ f = -1 := by
  obtain ⟨e⟩ := hf.tensor_self
  have h := endScalar_catTrace_braiding (k := ℂ) f
  rw [hf.braiding_self, ← neg_one_smul ℂ (𝟙 (f ⊗ f)), catTrace_eq_smul_qdim, qdim_congr e,
    qdim_tensorUnit, hf.qdim_eq_one hpos, mul_one, mul_one] at h
  exact h.symm

/-- A fermion is not the unit. -/
theorem not_nonempty_iso_unit [Finite (SimpleClass C)] (hpos : HasPositiveDimensions C)
    (hf : IsFermion f) : ¬ Nonempty (f ≅ 𝟙_ C) := by
  rintro ⟨e⟩
  have := hf.simple
  have := simple_unit ℂ (C := C)
  have h := twistScalar_congr (k := ℂ) e
  rw [hf.twistScalar_eq hpos, twistScalar_tensorUnit] at h
  norm_num at h

variable [Finite (SimpleClass C)]

/-- A simple object whose Hopf link with a fermion is its dimension centralizes it. -/
theorem centralizes_of_hopfLinkScalar_eq (hpos : HasPositiveDimensions C) (hf : IsFermion f)
    (X : C) [Simple X] (h : hopfLinkScalar ℂ X f = qdim ℂ X) : Centralizes X f := by
  have := hf.isInvertibleObject.simple_tensor_right X
  have hd : qdim ℂ (X ⊗ f) = qdim ℂ X := by rw [qdim_tensor, hf.qdim_eq_one hpos, mul_one]
  refine (monodromy_eq_smul (k := ℂ) X f (c := 1) ?_ ?_).trans (one_smul _ _)
  · rw [hd]; exact qdim_simple_ne_zero X
  · rw [hd, h, one_mul]

omit [Finite (SimpleClass C)] in
/-- The Hopf link of a simple object with a fermion is, up to sign, its dimension. -/
theorem hopfLinkScalar_eq_or (hf : IsFermion f) (X : C) [Simple X] :
    hopfLinkScalar ℂ X f = qdim ℂ X ∨ hopfLinkScalar ℂ X f = -qdim ℂ X := by
  obtain ⟨e⟩ := hf.tensor_self
  refine mul_self_eq_mul_self_iff.1 ?_
  rw [hopfLinkScalar_mul, hopfLinkScalar_congr (Iso.refl X) e, hopfLinkScalar_unit_right]

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f)
  (hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))

include hpos hf hcent

/-- A simple object other than the unit and the fermion is odd. -/
theorem hopfLinkScalar_eq_neg (X : C) [Simple X] (h1 : ¬ Nonempty (X ≅ 𝟙_ C))
    (h2 : ¬ Nonempty (X ≅ f)) : hopfLinkScalar ℂ X f = -qdim ℂ X :=
  (hf.hopfLinkScalar_eq_or X).resolve_left fun h =>
    not_or.2 ⟨h1, h2⟩ (hcent X inferInstance (hf.centralizes_of_hopfLinkScalar_eq hpos X h))

variable [Simple f]

open scoped Classical in
omit hcent in
/-- A sum over the simple classes, with the terms of the unit and the fermion split off. -/
theorem sum_eq_add_add_sum (g : SimpleClass C → ℂ) :
    ∑ s, g s = g (unitClass ℂ C) + g (SimpleClass.mk f) +
      ∑ s ∈ (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f), g s := by
  have hne : SimpleClass.mk f ≠ unitClass ℂ C := fun h => hf.not_nonempty_iso_unit hpos <| by
    have := simple_unit ℂ (C := C)
    exact SimpleClass.mk_eq_mk_iff.1 h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (unitClass ℂ C)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩), add_assoc]

open scoped Classical in
omit hpos hf hcent [RibbonCategory C] [BraidedCategory C] [Finite (SimpleClass C)] in
/-- The classes other than those of the unit and the fermion, in terms of representatives. -/
theorem mem_odd_iff [Finite (SimpleClass C)] {s : SimpleClass C} :
    s ∈ (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f) ↔
      ¬ Nonempty (s.rep ≅ 𝟙_ C) ∧ ¬ Nonempty (s.rep ≅ f) := by
  have := simple_unit ℂ (C := C)
  rw [Finset.mem_erase, Finset.mem_erase, and_iff_left (Finset.mem_univ _), and_comm]
  conv_lhs => rw [← SimpleClass.mk_rep s]
  exact Iff.and (not_congr SimpleClass.mk_eq_mk_iff) (not_congr SimpleClass.mk_eq_mk_iff)

open scoped Classical in
/-- The squared dimensions of the odd classes sum to two. -/
theorem sum_qdim_sq_odd (hS : IsUnit (sMatrix ℂ C)) :
    ∑ s ∈ (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f),
      qdim ℂ s.rep ^ 2 = 2 := by
  have := simple_unit ℂ (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_mk f
  have hne : SimpleClass.mk f ≠ unitClass ℂ C := fun h =>
    hf.not_nonempty_iso_unit hpos (SimpleClass.mk_eq_mk_iff.1 h)
  have hs : ∀ s, sMatrix ℂ C (SimpleClass.mk f) s = hopfLinkScalar ℂ s.rep f := fun s => by
    rw [sMatrix_comm, sMatrix, Matrix.of_apply]
    exact hopfLinkScalar_congr (Iso.refl _) e
  have h := sum_sMatrix_mul_qdim hS (SimpleClass.mk f)
  rw [if_neg hne, sum_eq_add_add_sum hpos hf] at h
  simp only [hs] at h
  rw [hopfLinkScalar_congr (nonempty_unitClass_iso (k := ℂ)).some (Iso.refl f),
    hopfLinkScalar_unit_left, qdim_unitClass, hopfLinkScalar_congr e (Iso.refl f),
    hopfLinkScalar_of_centralizes ℂ hf.centralizes_self, qdim_congr e, hf.qdim_eq_one hpos] at h
  have hodd : ∑ s ∈ (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f),
      hopfLinkScalar ℂ s.rep f * qdim ℂ s.rep =
      -∑ s ∈ (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f), qdim ℂ s.rep ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs' => ?_
    obtain ⟨h1, h2⟩ := mem_odd_iff.1 hs'
    rw [hopfLinkScalar_eq_neg hpos hf hcent s.rep h1 h2]
    ring
  rw [hodd] at h
  linear_combination -h

/-- The dimension is four. -/
theorem sphericalDim_eq_four (hS : IsUnit (sMatrix ℂ C)) : sphericalDim ℂ C = 4 := by
  rw [sphericalDim_eq_globalDim, globalDim_eq_sum_qdim_sq, sum_eq_add_add_sum hpos hf,
    sum_qdim_sq_odd hpos hf hcent hS, qdim_unitClass, qdim_congr (SimpleClass.rep_mk f).some,
    hf.qdim_eq_one hpos]
  norm_num

/-- The central charge is the common twist of the odd classes. -/
theorem multiplicativeCentralCharge_eq (hS : IsUnit (sMatrix ℂ C)) {θ : ℂ}
    (hθ : ∀ (X : C) [Simple X], ¬ Nonempty (X ≅ 𝟙_ C) → ¬ Nonempty (X ≅ f) →
      twistScalar ℂ X = θ) :
    multiplicativeCentralCharge C = θ := by
  classical
  have := simple_unit ℂ (C := C)
  have hg : gaussSum ℂ C = 2 * θ := by
    rw [gaussSum, sum_eq_add_add_sum hpos hf, qdim_unitClass,
      qdim_congr (SimpleClass.rep_mk f).some, hf.qdim_eq_one hpos,
      twistScalar_congr (nonempty_unitClass_iso (k := ℂ)).some, twistScalar_tensorUnit,
      twistScalar_congr (SimpleClass.rep_mk f).some, hf.twistScalar_eq hpos]
    rw [Finset.sum_congr rfl fun s hs => by
      rw [hθ s.rep (mem_odd_iff.1 hs).1 (mem_odd_iff.1 hs).2]]
    rw [← Finset.mul_sum, sum_qdim_sq_odd hpos hf hcent hS]
    ring
  rw [multiplicativeCentralCharge, sphericalDim_eq_four hpos hf hcent hS, hg,
    show Real.sqrt (4 : ℂ).re = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]
  push_cast
  ring

/-- Either there is one odd simple object, of squared dimension two, or there are two, of
dimension one, exchanged by the fermion. -/
theorem exists_odd (hS : IsUnit (sMatrix ℂ C)) :
    (simpleRank C = 3 ∧ ∃ σ : C, ∃ _ : Simple σ, ¬ Nonempty (σ ≅ 𝟙_ C) ∧ ¬ Nonempty (σ ≅ f) ∧
      qdim ℂ σ ^ 2 = 2 ∧
      ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ σ)) ∨
    (simpleRank C = 4 ∧ ∃ a : C, ∃ _ : Simple a, ¬ Nonempty (a ≅ 𝟙_ C) ∧ ¬ Nonempty (a ≅ f) ∧
      qdim ℂ a = 1 ∧
      ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨
        Nonempty (Y ≅ a ⊗ f)) := by
  classical
  have := simple_unit ℂ (C := C)
  set O := (Finset.univ.erase (unitClass ℂ C)).erase (SimpleClass.mk f) with hO
  have hsum := sum_qdim_sq_odd hpos hf hcent hS
  choose x hx hx1 hx2 using fun s : SimpleClass C => hpos.exists_qdim_sq_eq s
  have hxsum : ∑ s ∈ O, x s = 2 := by
    simp only [hx] at hsum
    exact_mod_cast hsum
  have hne : SimpleClass.mk f ≠ unitClass ℂ C := fun h =>
    hf.not_nonempty_iso_unit hpos (SimpleClass.mk_eq_mk_iff.1 h)
  have hrank : simpleRank C = O.card + 2 := by
    rw [simpleRank, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_erase_add_one (Finset.mem_univ (unitClass ℂ C)),
      ← Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
  have hcard : O.card ≤ 2 := by
    have h := Finset.card_nsmul_le_sum O x 1 fun s _ => hx1 s
    rw [hxsum, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hclass : ∀ Y : C, ∀ _ : Simple Y, ¬ Nonempty (Y ≅ 𝟙_ C) → ¬ Nonempty (Y ≅ f) →
      SimpleClass.mk Y ∈ O := fun Y _ h1 h2 => by
    obtain ⟨e⟩ := SimpleClass.rep_mk Y
    exact mem_odd_iff.2
      ⟨fun ⟨i⟩ => h1 ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ => h2 ⟨e.symm ≪≫ i⟩⟩
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hxsum
    norm_num at hxsum
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
    rw [hs, Finset.sum_singleton] at hxsum
    obtain ⟨hs1, hs2⟩ := mem_odd_iff.1 (hs ▸ Finset.mem_singleton_self s : s ∈ O)
    refine Or.inl ⟨by omega, s.rep, inferInstance, hs1, hs2, by rw [hx, hxsum]; simp,
      fun Y hY => ?_⟩
    by_contra! h
    have hm := hclass Y hY (not_nonempty_iff.2 h.1) (not_nonempty_iff.2 h.2.1)
    rw [hs, Finset.mem_singleton] at hm
    obtain ⟨e⟩ := SimpleClass.rep_mk Y
    exact h.2.2.false (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep hm))
  · obtain ⟨s, t, hst, hs⟩ := Finset.card_eq_two.1 h2
    rw [hs, Finset.sum_pair hst] at hxsum
    have hsx : x s = 1 := by linarith [hx1 s, hx1 t]
    obtain ⟨hs1, hs2⟩ := mem_odd_iff.1 (hs ▸ Finset.mem_insert_self s {t} : s ∈ O)
    have hds : qdim ℂ s.rep = 1 := hpos.qdim_eq_one_of_sq _ (by rw [hx, hsx]; simp)
    have hinv := hpos.isInvertibleObject_of_qdim_eq_one s.rep hds
    have := hf.isInvertibleObject.simple_tensor_right s.rep
    obtain ⟨c⟩ := hf.nonempty_tensor_tensor_iso s.rep
    obtain ⟨d⟩ := hf.tensor_self
    have hm := hclass (s.rep ⊗ f) this
      (fun ⟨i⟩ => hs2 ⟨c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ λ_ f⟩)
      (fun ⟨i⟩ => hs1 ⟨c.symm ≪≫ (i ⊗ᵢ Iso.refl f) ≪≫ d⟩)
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hm
    have ht : SimpleClass.mk (s.rep ⊗ f) = t := hm.resolve_left fun h => by
      obtain ⟨i⟩ := SimpleClass.rep_mk (s.rep ⊗ f)
      exact hf.not_nonempty_iso_unit hpos (hinv.nonempty_iso_of_tensor_iso
        (i.symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ (ρ_ _).symm))
    refine Or.inr ⟨by omega, s.rep, inferInstance, hs1, hs2, hds, fun Y hY => ?_⟩
    by_contra! h
    have hY' := hclass Y hY (not_nonempty_iff.2 h.1) (not_nonempty_iff.2 h.2.1)
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hY'
    obtain ⟨e⟩ := SimpleClass.rep_mk Y
    rcases hY' with hY' | hY'
    · exact h.2.2.1.false (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep hY'))
    · obtain ⟨i⟩ := SimpleClass.rep_mk (s.rep ⊗ f)
      exact h.2.2.2.false
        (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep (hY'.trans ht.symm)) ≪≫ i)

end IsFermion

end Canon
