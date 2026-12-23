/-
Lemmas only: an object in degree zero as the truncation of another one.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SameSections

/-!
# Comparing an object with a truncation by sections

Let homological functors `Γ j`, like the sections over the affine opens of a cover, read the degrees
of a t-structure.  An object `A` in degree zero is then the truncation to degree zero of an object
`B`, if `A` and `B` have the same sections in one object in degrees at least zero.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_iso_trunc_of_range_map_eq`
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated Function

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {t : TStructure T} {J : Type*} {Γ : J → T ⥤ AddCommGrpCat.{w}} [∀ j, (Γ j).IsHomological]

/-- The first map of a triangle is bijective on sections if the third object has no sections in the
degrees `0` and `-1`. -/
theorem bijective_map_mor₁ {D : Triangle T} (hD : D ∈ distTriang T) (j : J)
    (h₀ : IsZero ((Γ j).obj D.obj₃)) (h₁ : IsZero ((Γ j).obj (D.obj₃⟦(-1 : ℤ)⟧))) :
    Bijective ((Γ j).map D.mor₁) := by
  have : Epi ((Γ j).map D.mor₁) := ((Γ j).map_distinguished_exact _ hD).epi_f (h₀.eq_of_tgt _ _)
  have : Mono ((Γ j).map D.mor₁) :=
    ((Γ j).map_distinguished_exact _ (inv_rot_of_distTriang _ hD)).mono_g (h₁.eq_of_src _ _)
  have := isIso_of_mono_of_epi ((Γ j).map D.mor₁)
  exact ConcreteCategory.bijective_of_isIso _

namespace ReadsDegrees

variable (h : ReadsDegrees t Γ)
include h

/-- The part in degrees at most zero has the same sections. -/
theorem bijective_map_truncLEι (B : T) (j : J) :
    Bijective ((Γ j).map ((t.truncLEι 0).app B)) := by
  have h₁ : t.IsGE ((t.truncGT 0).obj B) 1 := t.isGE_truncGT_obj _ _ _
  exact bijective_map_mor₁ (t.triangleLEGT_distinguished 0 B) j
    ((h.isZero_of_isGE 1 h₁ one_pos j).of_iso
      ((Γ j).mapIso ((shiftFunctorZero T ℤ).app _).symm)) (h.isZero_of_isGE 1 h₁ (by lia) j)

/-- The part in degrees at least zero has the same sections. -/
theorem bijective_map_truncGEπ (B : T) (j : J) :
    Bijective ((Γ j).map ((t.truncGEπ 0).app B)) := by
  have h₁ : t.IsLE ((t.truncLT 0).obj B) (-1) := t.isLE_truncLT_obj _ _ _
  have h₂ : t.IsLE (((t.truncLT 0).obj B)⟦(-1 : ℤ)⟧) 0 := t.isLE_shift _ (-1) (-1) 0
  have h₃ := (h.le_iff _).1 h₂.le j
  exact bijective_map_mor₁ (rot_of_distTriang _ (t.triangleLTGE_distinguished 0 B)) j
    ((h₃ 2 (by lia)).of_iso ((Γ j).mapIso ((shiftFunctorAdd' T (-1) 2 1 (by lia)).app _)))
    ((h₃ 1 (by lia)).of_iso ((Γ j).mapIso (shiftComm _ 1 (-1))))

end ReadsDegrees

/-- **An object in degree zero with the same sections as `B`**, in a common object in degrees at
least zero, is the truncation of `B` to degree zero. -/
theorem existsUnique_iso_trunc_of_range_map_eq (h : ReadsDegrees t Γ) {I : T} (hI : t.IsGE I 0)
    {A B : T} (hA : t.IsLE A 0) (hA' : t.IsGE A 0) (a : A ⟶ I) (b : B ⟶ I)
    (ha : ∀ j, Injective ((Γ j).map a)) (hb : ∀ j, Injective ((Γ j).map b))
    (hab : ∀ j, Set.range ((Γ j).map a) = Set.range ((Γ j).map b)) :
    ∃ b' : (t.truncGE 0).obj ((t.truncLE 0).obj B) ⟶ I,
      (t.truncGEπ 0).app _ ≫ b' = (t.truncLEι 0).app B ≫ b ∧
        ∃! f : A ≅ (t.truncGE 0).obj ((t.truncLE 0).obj B), f.hom ≫ b' = a := by
  let B₀ := (t.truncLE 0).obj B
  have hB₀ : t.IsLE B₀ 0 := inferInstance
  let b' : (t.truncGE 0).obj B₀ ⟶ I := t.descTruncGE ((t.truncLEι 0).app B ≫ b) 0
  have hb' : (t.truncGEπ 0).app B₀ ≫ b' = (t.truncLEι 0).app B ≫ b := t.π_descTruncGE _ _
  have hcomp : ∀ j, (Γ j).map b' ∘ (Γ j).map ((t.truncGEπ 0).app B₀) =
      (Γ j).map b ∘ (Γ j).map ((t.truncLEι 0).app B) := fun j => by
    ext x
    simp only [comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hb']
  have hlt : t.IsLE ((t.truncLT 0).obj B₀) (-1) := t.isLE_truncLT_obj _ _ _
  have hlt' := t.isLE_shift ((t.truncLT 0).obj B₀) (-1) 1 (-2)
  have hB' : t.IsLE ((t.truncGE 0).obj B₀) 0 :=
    t.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished 0 B₀)) 0 hB₀
      (t.isLE_of_le (((t.truncLT 0).obj B₀)⟦(1 : ℤ)⟧) (-2) 0)
  refine ⟨b', hb', existsUnique_iso_of_range_eq h hA.le hA'.ge hB'.le (t.ge_of_isGE _ 0) hI.ge a b'
    ha (fun j => ?_) fun j => ?_⟩
  · refine (Injective.of_comp_iff' _ (h.bijective_map_truncGEπ _ j)).1 ?_
    rw [hcomp]
    exact (hb j).comp (h.bijective_map_truncLEι B j).1
  · have h1 := congrArg Set.range (hcomp j)
    rw [(h.bijective_map_truncGEπ _ j).2.range_comp,
      (h.bijective_map_truncLEι B j).2.range_comp] at h1
    rw [h1, hab]

end SatakeTheory.CoarseFunctor

end
