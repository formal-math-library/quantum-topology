import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalColimit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CompactDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.ExactTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Exact functors and truncations

An exact functor commutes with the truncations of an object as soon as it keeps the degrees of these
truncations.  If it keeps degrees for a second t-structure on the target, it is enough that both
t-structures have the same truncations of the image.  In the target this is tested on truncations to
single degrees: a homological functor that preserves coproducts and vanishes on them vanishes on the
truncations from below.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_map_truncGE`: homological functors.
* `SatakeTheory.CoarseFunctor.exists_iso_truncGELE_map`: exact functors that keep degrees.
* `SatakeTheory.CoarseFunctor.exists_iso_truncGELE_of_same`: a second t-structure.
-/

universe w v v' u

open CategoryTheory Category Limits Pretriangulated Triangulated Triangulated.CompactThick
  Triangulated.HomologicalColimit

namespace SatakeTheory.CoarseFunctor

section Vanishing

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)

/-- A homological functor that vanishes on the truncation of an object to one degree is injective on
the step between its truncations from below. -/
theorem injective_map_natTransTruncGEOfLE (H : C ⥤ AddCommGrpCat.{v'}) [H.IsHomological] {M : C}
    {n m : ℤ} (hm : n + 1 = m) (h : IsZero (H.obj ((t.truncGELE n n).obj M))) :
    Function.Injective (H.map ((t.natTransTruncGEOfLE n m (by omega)).app M)) := by
  subst hm
  refine (injective_iff_map_eq_zero (H.map _).hom).2 fun x hx => ?_
  have e : (t.natTransTruncGEOfLE n (n + 1) (by omega)).app M ≫
      (t.truncGE (n + 1)).map ((t.truncGEπ n).app M) =
        (t.truncGEπ (n + 1)).app ((t.truncGE n).obj M) :=
    t.from_truncGE_obj_ext (by
      rw [← assoc, t.π_natTransTruncGEOfLE_app]
      exact ((t.truncGEπ (n + 1)).naturality _).symm)
  have hx' : H.map ((t.natTransTruncGEOfLE n (n + 1) (by omega)).app M ≫
      (t.truncGE (n + 1)).map ((t.truncGEπ n).app M)) x = 0 := by
    rw [H.map_comp]
    exact (congrArg _ hx).trans (map_zero (H.map _).hom)
  rw [e] at hx'
  obtain ⟨y, hy⟩ := exists_of_map_mor₂_eq_zero H
    (t.triangleLTGE_distinguished (n + 1) ((t.truncGE n).obj M)) x hx'
  have h' := ((H.mapIso ((t.truncGELEIsoLEGE n n).app M)).isZero_iff.1 h).eq_of_src
    (H.map ((t.truncLTι (n + 1)).app ((t.truncGE n).obj M))) 0
  exact hy.symm.trans (congrArg (fun f => f.hom y) h')

/-- **A homological functor that vanishes on the truncations to single degrees** of an object
vanishes on its truncations from below, if it preserves countable coproducts. -/
theorem isZero_map_truncGE [HasCoproducts.{w} C]
    [(t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (h : ∀ X, (∀ n, t.ge n X) → IsZero X) (H : C ⥤ AddCommGrpCat.{v'}) [H.IsHomological]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) H] {M : C} {n : ℤ}
    (hM : ∀ m, n ≤ m → IsZero (H.obj ((t.truncGELE m m).obj M))) :
    IsZero (H.obj ((t.truncGE n).obj M)) := by
  let W (m : ℕ) : C := (t.truncGE (n + m)).obj M
  let s (m : ℕ) : W m ⟶ W (m + 1) := (t.natTransTruncGEOfLE _ (n + (m + 1 : ℕ)) (by lia)).app M
  have := isIso_telescopeMap_of_isGE.{w} t h W s fun m => t.isGE_truncGE_obj M _ _ le_rfl
  obtain ⟨Z, a, δ, hT⟩ := distinguished_cocone_triangle (telescopeMap.{w} W s)
  have hZ : IsZero Z := (Triangle.isZero₃_iff_isIso₁ _ hT).2 ‹_›
  have hinj (m : ℕ) : Function.Injective (H.map (stepTo W s 0 m)) := by
    induction m with
    | zero =>
      rw [stepTo_self, H.map_id]
      exact Function.injective_id
    | succ m ih =>
      rw [← stepTo_comp W s m.zero_le, H.map_comp]
      exact (injective_map_natTransTruncGEOfLE t H (by push_cast; omega) (hM _ (by omega))).comp ih
  have h₀ : IsZero (H.obj (W 0)) := by
    have : Subsingleton (H.obj (W 0)) := subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨m, -, hm⟩ := exists_map_step_eq_zero hT H (n := 0) (y := x)
        (by rw [hZ.eq_of_tgt (_ ≫ a) 0, H.map_zero]; rfl)
      exact hinj m (hm.trans (map_zero _).symm)
    exact AddCommGrpCat.isZero_of_subsingleton _
  simpa [W] using h₀

end Vanishing

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D)
  [F.CommShift ℤ] [F.IsTriangulated] (T : TStructure C) (t : TStructure D) {Y : C}

/-- **An exact functor that keeps the degrees of the truncations of an object** commutes with its
truncation to one degree. -/
theorem exists_iso_truncGELE_map [IsTriangulated C]
    (h₁ : ∀ n, t.IsLE (F.obj ((T.truncLT n).obj Y)) (n - 1))
    (h₂ : ∀ n, t.IsGE (F.obj ((T.truncGE n).obj Y)) n) (n : ℤ) :
    ∃ (e : F.obj ((T.truncLE n).obj Y) ≅ (t.truncLE n).obj (F.obj Y))
      (e' : F.obj ((T.truncGELE n n).obj Y) ≅ (t.truncGELE n n).obj (F.obj Y)),
      e.hom ≫ (t.truncLEι n).app _ = F.map ((T.truncLEι n).app Y) ∧
        F.map ((T.truncGEπ n).app _) ≫ e'.hom = e.hom ≫ (t.truncGEπ n).app _ := by
  have h₀ : t.IsLE (F.obj ((T.truncLE n).obj Y)) n := by
    have := h₁ (n + 1)
    rwa [add_sub_cancel_right] at this
  obtain ⟨e, he⟩ := t.triangle_iso_exists
    (F.map_distinguished _ (T.triangleLTGE_distinguished (n + 1) Y))
    (t.triangleLTGE_distinguished (n + 1) (F.obj Y)) (Iso.refl _) n (n + 1) h₀ (h₂ _)
    (t.isLE_truncLT_obj _ _ _) (t.isGE_truncGE_obj _ _ _)
  let i : F.obj ((T.truncLE n).obj Y) ≅ (t.truncLE n).obj (F.obj Y) := Triangle.π₁.mapIso e
  have h₃ : t.IsLE (F.obj ((T.truncLT n).obj ((T.truncLE n).obj Y))) (n - 1) := by
    have := T.isIso_truncLT_map_truncLTι_app n (n + 1) (by omega) Y
    have := h₁ n
    exact t.isLE_of_iso (X := F.obj ((T.truncLT n).obj Y))
      (F.mapIso (asIso ((T.truncLT n).map ((T.truncLTι (n + 1)).app Y)))).symm _
  have h₄ : t.IsGE (F.obj ((T.truncGELE n n).obj Y)) n := by
    have := T.isIso_truncGE_map_truncGEπ_app (n + 1) n (by omega) Y
    have := h₂ (n + 1)
    have h₅ : t.IsGE (F.obj ((T.truncGE (n + 1)).obj ((T.truncGE n).obj Y))) (n + 1) :=
      t.isGE_of_iso (X := F.obj ((T.truncGE (n + 1)).obj Y))
        (F.mapIso (asIso ((T.truncGE (n + 1)).map ((T.truncGEπ n).app Y)))) _
    have := t.isGE_shift (F.obj ((T.truncGE (n + 1)).obj ((T.truncGE n).obj Y))) (n + 1) (-1)
      (n + 2)
    have h₆ := t.isGE_of_ge ((F.obj ((T.truncGE (n + 1)).obj ((T.truncGE n).obj Y)))⟦(-1 : ℤ)⟧) n
      (n + 2)
    have : t.IsGE (F.obj ((T.truncLEGE n n).obj Y)) n :=
      t.isGE₂ _ (inv_rot_of_distTriang _ (F.map_distinguished _
        (T.triangleLTGE_distinguished (n + 1) ((T.truncGE n).obj Y)))) n h₆ (h₂ n)
    exact t.isGE_of_iso (F.mapIso ((T.truncGELEIsoLEGE n n).app Y)).symm _
  obtain ⟨e', he'⟩ := t.triangle_iso_exists
    (F.map_distinguished _ (T.triangleLTGE_distinguished n ((T.truncLE n).obj Y)))
    (t.triangleLTGE_distinguished n ((t.truncLE n).obj (F.obj Y))) i (n - 1) n h₃ h₄
    (t.isLE_truncLT_obj _ _ _) (t.isGE_truncGE_obj _ _ _)
  refine ⟨i, Triangle.π₃.mapIso e', ?_, ?_⟩
  · exact e.hom.comm₁.symm.trans ((congrArg (_ ≫ ·) he).trans (comp_id _))
  · exact e'.hom.comm₂.trans (congrArg (· ≫ _) he')

/-- **An exact functor that keeps degrees for a second t-structure** commutes with the truncation of
an object if the truncations of its image are the same for both. -/
theorem exists_iso_truncGELE_of_same [IsTriangulated C] (s : TStructure D)
    (hle : ∀ X, T.le 0 X → s.le 0 (F.obj X)) (hge : ∀ X, T.ge 0 X → s.ge 0 (F.obj X))
    (h₁ : ∀ n, s.IsLE ((t.truncLT n).obj (F.obj Y)) (n - 1))
    (h₂ : ∀ n, s.IsGE ((t.truncGE n).obj (F.obj Y)) n) (n : ℤ) :
    ∃ (e : F.obj ((T.truncLE n).obj Y) ≅ (t.truncLE n).obj (F.obj Y))
      (e' : F.obj ((T.truncGELE n n).obj Y) ≅ (t.truncGELE n n).obj (F.obj Y)),
      e.hom ≫ (t.truncLEι n).app _ = F.map ((T.truncLEι n).app Y) ∧
        F.map ((T.truncGEπ n).app _) ≫ e'.hom = e.hom ≫ (t.truncGEπ n).app _ := by
  have key (m : ℤ) : Nonempty (F.mapTriangle.obj ((T.triangleLTGE m).obj Y) ≅
      (t.triangleLTGE m).obj (F.obj Y)) :=
    have h := (le_iff_le_zero T _ _).1 (T.isLE_truncLT_obj Y m (m - 1)).le
    have h' := (ge_iff_ge_zero T _ _).1 (T.isGE_truncGE_obj Y m m).ge
    let ⟨e, _⟩ := s.triangle_iso_exists (F.map_distinguished _ (T.triangleLTGE_distinguished m Y))
      (t.triangleLTGE_distinguished m (F.obj Y)) (Iso.refl _) (m - 1) m
      ⟨(le_map_iff s F _ _).2 (hle _ h)⟩ ⟨(ge_map_iff s F _ _).2 (hge _ h')⟩ (h₁ m) (h₂ m)
    ⟨e⟩
  refine exists_iso_truncGELE_map F T t (fun m => ?_) (fun m => ?_) n
  · have := t.isLE_truncLT_obj (F.obj Y) m (m - 1)
    exact t.isLE_of_iso (X := (t.truncLT m).obj (F.obj Y)) (Triangle.π₁.mapIso (key m).some).symm _
  · have := t.isGE_truncGE_obj (F.obj Y) m m
    exact t.isGE_of_iso (X := (t.truncGE m).obj (F.obj Y)) (Triangle.π₃.mapIso (key m).some).symm _

end Exact

end SatakeTheory.CoarseFunctor
