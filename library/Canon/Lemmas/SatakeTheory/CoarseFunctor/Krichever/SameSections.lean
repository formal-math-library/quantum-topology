/-
Lemmas only: objects of a triangulated category that have the same sections in a common object.
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Objects with the same sections in a common object

Let homological functors `Γ j`, like the sections over the affine opens of a cover, read the degrees
of a t-structure.  Two objects in degree zero with maps to one object in degrees at least zero are
isomorphic, by exactly one isomorphism over that object, if the maps are injective on the sections
and have the same image there.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_iso_of_range_eq`
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (t : TStructure T) {J : Type*} (Γ : J → T ⥤ AddCommGrpCat.{w})

/-- The functors `Γ j` read the degrees of a t-structure: an object is in degrees at most zero,
resp. at least zero, if and only if the values at its shifts vanish in the other degrees. -/
structure ReadsDegrees : Prop where
  le_iff (X : T) : t.le 0 X ↔ ∀ j, ∀ m : ℤ, 0 < m → IsZero ((Γ j).obj (X⟦m⟧))
  ge_iff (X : T) : t.ge 0 X ↔ ∀ j, ∀ m : ℤ, m < 0 → IsZero ((Γ j).obj (X⟦m⟧))

variable {t Γ}

namespace ReadsDegrees

variable (h : ReadsDegrees t Γ)
include h

/-- An object without sections in all degrees is zero. -/
theorem isZero {X : T} (hX : ∀ j, (Γ j).homologicalKernel X) : IsZero X := by
  have h1 : t.IsLE X 0 := ⟨(h.le_iff X).2 fun j m _ => hX j m⟩
  have h2 : t.IsGE (X⟦(1 : ℤ)⟧) 0 := ⟨(h.ge_iff _).2 fun j m _ =>
    (hX j (1 + m)).of_iso ((Γ j).mapIso ((shiftFunctorAdd T 1 m).app X).symm)⟩
  have h3 : t.IsGE X 1 := t.isGE_of_shift X 1 1 0
  exact t.isZero X 0 1

/-- The sections of an object in degrees at least `n` vanish below `n`. -/
theorem isZero_of_isGE {X : T} (n : ℤ) (hX : t.IsGE X n) {m : ℤ} (hm : m < n) (j : J) :
    IsZero ((Γ j).obj (X⟦m⟧)) := by
  have h1 : t.IsGE (X⟦n⟧) 0 := t.isGE_shift X n n 0
  exact ((h.ge_iff _).1 h1.ge j (m - n) (by lia)).of_iso
    ((Γ j).mapIso ((shiftFunctorAdd' T n (m - n) m (by lia)).app X))

variable [∀ j, (Γ j).IsHomological]

/-- A map of an object in degree zero to an object in degrees at least zero is determined by its
effect on the sections. -/
theorem eq_zero {A C : T} (hA : t.IsLE A 0) (hA' : t.IsGE A 0) (hC : t.IsGE C 0) (g : A ⟶ C)
    (hg : ∀ j, (Γ j).map g = 0) : g = 0 := by
  let s : ∀ j, (Γ j).ShiftSequence ℤ := fun j => .tautological _ _
  obtain ⟨D, u, δ, hT⟩ := distinguished_cocone_triangle₁ g
  have hC' : t.IsGE (C⟦(-1 : ℤ)⟧) 1 := t.isGE_shift C 0 (-1) 1
  have hD : t.IsGE D 0 :=
    t.isGE₂ _ (inv_rot_of_distTriang _ hT) 0 (t.isGE_of_ge (C⟦(-1 : ℤ)⟧) 0 1) hA'
  let ι : (t.truncLE 0).obj D ⟶ D := (t.truncLEι 0).app D
  have hT' := t.triangleLEGT_distinguished 0 D
  have hD' : t.IsGE ((t.truncGT 0).obj D) 1 := t.isGE_truncGT_obj _ _ _
  have hD'' := t.isGE_shift ((t.truncGT 0).obj D) 1 (-1) 2
  have hι : t.IsGE ((t.truncLE 0).obj D) 0 := t.isGE₂ _ (inv_rot_of_distTriang _ hT') 0
    (t.isGE_of_ge (((t.truncGT 0).obj D)⟦(-1 : ℤ)⟧) 0 2) hD
  have h0 : u ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hv : IsIso (ι ≫ u) := by
    obtain ⟨E, p, q, hE⟩ := distinguished_cocone_triangle (ι ≫ u)
    refine (Triangle.isZero₃_iff_isIso₁ _ hE).1 (h.isZero fun j => ?_)
    refine (ObjectProperty.trW_iff_of_distinguished _ _ hE).1
      (((Γ j).mem_homologicalKernel_trW_iff _).2 fun n => ?_)
    show IsIso (((Γ j).shift n).map (ι ≫ u))
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact isIso_of_source_target_iso_zero _ (h.isZero_of_isGE 0 hι hn j).isoZero
        (h.isZero_of_isGE 0 hA' hn j).isoZero
    · have h1 : Mono (((Γ j).shift (0 : ℤ)).map ι) :=
        ((Γ j).homologySequence_mono_shift_map_mor₁_iff _ hT' (-1) 0 rfl).2
          ((h.isZero_of_isGE 1 hD' (by lia) j).eq_of_src _ _)
      have h2 : Epi (((Γ j).shift (0 : ℤ)).map ι) :=
        ((Γ j).homologySequence_epi_shift_map_mor₁_iff _ hT' 0).2
          ((h.isZero_of_isGE 1 hD' (by lia) j).eq_of_tgt _ _)
      have h3 : Mono (((Γ j).shift (0 : ℤ)).map u) :=
        ((Γ j).homologySequence_mono_shift_map_mor₁_iff _ hT (-1) 0 rfl).2
          ((h.isZero_of_isGE 0 hC (by lia) j).eq_of_src _ _)
      have h4 : Epi (((Γ j).shift (0 : ℤ)).map u) := by
        refine ((Γ j).homologySequence_epi_shift_map_mor₁_iff _ hT 0).2 ?_
        refine (cancel_mono (((Γ j).isoShiftZero ℤ).hom.app C)).1 ?_
        exact (((Γ j).isoShiftZero ℤ).hom.naturality g).trans
          ((congrArg _ (hg j)).trans (comp_zero.trans zero_comp.symm))
      rw [Functor.map_comp]
      exact isIso_of_mono_of_epi _
    · exact isIso_of_source_target_iso_zero _
        ((h.le_iff _).1 (t.le_of_isLE ((t.truncLE 0).obj D) 0) j n hn).isoZero
        ((h.le_iff _).1 hA.le j n hn).isoZero
  exact (cancel_epi (ι ≫ u)).1 (by rw [Category.assoc, h0, comp_zero, comp_zero])

/-- Maps to an object whose sections are injective in those of another one are determined by the
maps to the other one. -/
theorem eq_of_comp_eq {A B I : T} (hA : t.IsLE A 0) (hA' : t.IsGE A 0) (hB : t.IsGE B 0)
    {b : B ⟶ I} (hb : ∀ j, Function.Injective ((Γ j).map b)) {f g : A ⟶ B} (hfg : f ≫ b = g ≫ b) :
    f = g := by
  refine sub_eq_zero.1 (h.eq_zero hA hA' hB _ fun j => ?_)
  have := ConcreteCategory.mono_of_injective _ (hb j)
  rw [← cancel_mono ((Γ j).map b), ← Functor.map_comp, Preadditive.sub_comp, hfg, sub_self,
    Functor.map_zero, zero_comp]

/-- A map factors through another one if its sections do. -/
theorem exists_comp_eq {A B I : T} (hA : t.IsLE A 0) (hA' : t.IsGE A 0) (hB : t.IsGE B 0)
    (hI : t.IsGE I 0) (a : A ⟶ I) {b : B ⟶ I} (hb : ∀ j, Function.Injective ((Γ j).map b))
    (hab : ∀ j, Set.range ((Γ j).map a) ⊆ Set.range ((Γ j).map b)) : ∃ f : A ⟶ B, f ≫ b = a := by
  let s : ∀ j, (Γ j).ShiftSequence ℤ := fun j => .tautological _ _
  obtain ⟨C, p, q, hT⟩ := distinguished_cocone_triangle b
  have h0 : b ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hC : t.IsGE C 0 := ⟨(h.ge_iff C).2 fun j m hm => by
    refine ((Γ j).homologySequence_exact₃ _ hT m (m + 1) rfl).isZero_of_both_zeros
      ((h.isZero_of_isGE 0 hI hm j).eq_of_src _ _) ?_
    rcases (show m + 1 ≤ 0 by lia).lt_or_eq with hm' | hm'
    · exact (h.isZero_of_isGE 0 hB hm' j).eq_of_tgt _ _
    · refine ((Γ j).homologySequence_mono_shift_map_mor₁_iff _ hT m (m + 1) rfl).1 ?_
      rw [hm']
      have := ConcreteCategory.mono_of_injective _ (hb j)
      exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso ((Γ j).isoShiftZero ℤ)).app (Arrow.mk b))).2 this⟩
  have h1 : a ≫ p = 0 := h.eq_zero hA hA' hC _ fun j => by
    ext x
    obtain ⟨y, hy⟩ := hab j ⟨x, rfl⟩
    have h2 : (Γ j).map b ≫ (Γ j).map p = 0 := by
      rw [← Functor.map_comp, h0, Functor.map_zero]
    have h3 := ConcreteCategory.congr_hom h2 y
    rw [ConcreteCategory.comp_apply, hy] at h3
    rw [Functor.map_comp, ConcreteCategory.comp_apply, h3]
    rfl
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT a h1
  exact ⟨f, hf.symm⟩

end ReadsDegrees

variable [∀ j, (Γ j).IsHomological]

/-- **Objects with the same sections in a common object are isomorphic over it.** -/
theorem existsUnique_iso_of_range_eq (h : ReadsDegrees t Γ) {A B I : T} (hA : t.le 0 A)
    (hA' : t.ge 0 A) (hB : t.le 0 B) (hB' : t.ge 0 B) (hI : t.ge 0 I) (a : A ⟶ I) (b : B ⟶ I)
    (ha : ∀ j, Function.Injective ((Γ j).map a)) (hb : ∀ j, Function.Injective ((Γ j).map b))
    (hab : ∀ j, Set.range ((Γ j).map a) = Set.range ((Γ j).map b)) :
    ∃! f : A ≅ B, f.hom ≫ b = a := by
  obtain ⟨f, hf⟩ := h.exists_comp_eq ⟨hA⟩ ⟨hA'⟩ ⟨hB'⟩ ⟨hI⟩ a hb fun j => (hab j).le
  obtain ⟨g, hg⟩ := h.exists_comp_eq ⟨hB⟩ ⟨hB'⟩ ⟨hA'⟩ ⟨hI⟩ b ha fun j => (hab j).ge
  refine ⟨⟨f, g, ?_, ?_⟩, hf, fun f' hf' => Iso.ext ?_⟩
  · exact h.eq_of_comp_eq ⟨hA⟩ ⟨hA'⟩ ⟨hA'⟩ ha (by rw [Category.assoc, hg, hf, Category.id_comp])
  · exact h.eq_of_comp_eq ⟨hB⟩ ⟨hB'⟩ ⟨hB'⟩ hb (by rw [Category.assoc, hf, hg, Category.id_comp])
  · exact h.eq_of_comp_eq ⟨hA⟩ ⟨hA'⟩ ⟨hB'⟩ hb (hf'.trans hf.symm)

end SatakeTheory.CoarseFunctor

end
