import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Boson
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency

/-!
# The double centralizer of a boson

In a modular category with positive dimensions a boson takes, as a Hopf link with a simple object,
plus or minus the dimension of that object. Hence the simple objects centralizing the boson and
all that centralizes it are the unit and the boson alone.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.BosonData

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [IsFusionCategory ℂ C] [RibbonCategory C] [Finite (SimpleClass C)] (b : BosonData C)

omit [Finite (SimpleClass C)] in
/-- The Hopf link of a simple object with a boson is, up to sign, its dimension. -/
theorem hopfLinkScalar_eq_or (X : C) [Simple X] :
    hopfLinkScalar ℂ X b.obj = qdim ℂ X ∨ hopfLinkScalar ℂ X b.obj = -qdim ℂ X := by
  refine mul_self_eq_mul_self_iff.1 ?_
  rw [hopfLinkScalar_mul, hopfLinkScalar_congr (Iso.refl X) b.mulIso, hopfLinkScalar_unit_right]

omit [Finite (SimpleClass C)] in
/-- A simple object whose Hopf link with a boson is its dimension centralizes it. -/
theorem centralizes_of_hopfLinkScalar_eq (hpos : HasPositiveDimensions C) (X : C) [Simple X]
    (h : hopfLinkScalar ℂ X b.obj = qdim ℂ X) : Centralizes X b.obj := by
  have := b.simple_obj
  have := b.isInvertibleObject.simple_tensor_right X
  have hd : qdim ℂ (X ⊗ b.obj) = qdim ℂ X := by rw [qdim_tensor, b.qdim_obj hpos, _root_.mul_one]
  refine (monodromy_eq_smul (k := ℂ) X b.obj (c := 1) ?_ ?_).trans (one_smul _ _)
  · rw [hd]; exact qdim_simple_ne_zero X
  · rw [hd, h, _root_.one_mul]

/-- A simple object centralizing a boson and every simple object that centralizes it is the unit
or the boson. -/
theorem nonempty_iso_unit_or_obj (hS : IsUnit (sMatrix ℂ C)) (hpos : HasPositiveDimensions C)
    (X : C) [Simple X] (hX : ∀ Y : C, Simple Y → Centralizes Y b.obj → Centralizes X Y) :
    Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ b.obj) := by
  classical
  have := b.simple_obj
  have := simple_unit ℂ (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨eφ⟩ := SimpleClass.rep_mk b.obj
  obtain ⟨eX⟩ := SimpleClass.rep_mk X
  set t := SimpleClass.mk X
  set p := SimpleClass.mk b.obj
  by_contra h
  rw [not_or] at h
  have ht : t ≠ unitClass ℂ C := fun e => h.1 (SimpleClass.mk_eq_mk_iff.1 e)
  have hdual : GrothendieckRing.dualClass ℂ p = p := by
    by_contra hne
    have h1 := multiplicity_unitClass (k := ℂ) p p
    rw [if_neg hne, multiplicity_eq_finrank_hom,
      HomFinrank.finrank_hom_congr (nonempty_unitClass_iso (k := ℂ)).some
        ((eφ ⊗ᵢ eφ) ≪≫ b.mulIso), IsFusionCategory.finrank_end_unit] at h1
    exact one_ne_zero h1
  have hpt : GrothendieckRing.dualClass ℂ p ≠ t := fun e =>
    h.2 (SimpleClass.mk_eq_mk_iff.1 (e.symm.trans hdual))
  have hp : ∀ s, sMatrix ℂ C p s = hopfLinkScalar ℂ s.rep b.obj := fun s => by
    rw [sMatrix_comm, sMatrix, Matrix.of_apply]
    exact hopfLinkScalar_congr (Iso.refl _) eφ
  have hzero : ∑ s, sMatrix ℂ C t s * (qdim ℂ s.rep + hopfLinkScalar ℂ s.rep b.obj) = 0 := by
    have h1 := sum_sMatrix_mul_qdim hS t
    have h2 := sum_sMatrix_mul_sMatrix hS p t
    rw [if_neg ht] at h1
    rw [if_neg hpt] at h2
    simp only [mul_add, Finset.sum_add_distrib, h1, zero_add]
    rw [← h2]
    exact Finset.sum_congr rfl fun s _ => by rw [← hp, sMatrix_comm t s, mul_comm]
  choose r hr he using fun s : SimpleClass C => hpos.exists_qdim_eq s.rep
  let w : SimpleClass C → ℝ := fun s => if Centralizes s.rep b.obj then 2 * r s ^ 2 else 0
  have hterm : ∀ s, sMatrix ℂ C t s * (qdim ℂ s.rep + hopfLinkScalar ℂ s.rep b.obj) =
      (r t * w s : ℝ) := by
    intro s
    by_cases hs : Centralizes s.rep b.obj
    · rw [hopfLinkScalar_of_centralizes ℂ hs, b.qdim_obj hpos, sMatrix, Matrix.of_apply,
        hopfLinkScalar_of_centralizes ℂ
          (Centralizes.of_iso_left eX.symm (hX s.rep inferInstance hs))]
      simp only [w, if_pos hs, he]
      push_cast
      ring
    · rw [(b.hopfLinkScalar_eq_or s.rep).resolve_left fun e =>
        hs (b.centralizes_of_hopfLinkScalar_eq hpos s.rep e)]
      simp [w, if_neg hs]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    ← Finset.mul_sum, mul_eq_zero, or_iff_right (hr t).ne'] at hzero
  have hu := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by
    simp only [w]; split_ifs <;> positivity).1 hzero (unitClass ℂ C) (Finset.mem_univ _)
  have hc : Centralizes (unitClass ℂ C).rep b.obj :=
    Centralizes.of_iso_left (nonempty_unitClass_iso (k := ℂ)).some.symm
      (Centralizes.unit_right b.obj).symm
  simp only [w, if_pos hc] at hu
  nlinarith [hr (unitClass ℂ C)]

end Canon.BosonData
