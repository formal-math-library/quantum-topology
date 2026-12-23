import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Exact functors and cohomology

Let `F` be an exact functor from the derived category of an abelian category to a triangulated
category with a t-structure.  Its value at a bounded complex is in degrees at least `b` if the
values at the cohomology, each in its degree, are so.  Conversely a bound for the value at the
complex gives one for the value at its lowest cohomology, if the values at the higher cohomology
have a bound that is lower by one.

## Main results

* `SatakeTheory.MainEquivalence.exists_triangle_lowest`
* `SatakeTheory.MainEquivalence.ge_obj_of_homology`
* `SatakeTheory.MainEquivalence.ge_lowest`
-/

universe w v u

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **The lowest cohomology splits off**: with it in its degree, a complex forms a triangle whose
third object has the same cohomology in higher degrees and no other. -/
theorem exists_triangle_lowest (R : DerivedCategory A) (i : ℤ) [R.IsGE i] :
    ∃ (H Y : DerivedCategory A) (f : H ⟶ R) (g : R ⟶ Y) (h : Y ⟶ H⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory A) ∧
      Nonempty (H ≅ (singleFunctor A i).obj ((homologyFunctor A i).obj R)) ∧
      Y.IsGE (i + 1) ∧ ∀ j > i, IsIso ((homologyFunctor A j).map g) := by
  obtain ⟨H, Y, hH, hY, f, g, h, hT⟩ := TStructure.t.exists_triangle R i (i + 1) rfl
  have : H.IsLE i := ⟨hH⟩
  have : Y.IsGE (i + 1) := ⟨hY⟩
  have hg (j : ℤ) (hj : j > i) : IsIso ((homologyFunctor A j).map g) := by
    have : Mono ((homologyFunctor A j).map g) :=
      (HomologySequence.mono_homologyMap_mor₂_iff _ hT j).2
        ((isZero_of_isLE H i j hj).eq_of_src _ _)
    have : Epi ((homologyFunctor A j).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT j (j + 1) rfl).2
        ((isZero_of_isLE H i (j + 1) (by lia)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hf (j : ℤ) (hj : j ≤ i) : IsIso ((homologyFunctor A j).map f) := by
    have : Epi ((homologyFunctor A j).map f) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ hT j).2
        ((isZero_of_isGE Y (i + 1) j (by lia)).eq_of_tgt _ _)
    have : Mono ((homologyFunctor A j).map f) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (j - 1) j (by lia)).2
        ((isZero_of_isGE Y (i + 1) (j - 1) (by lia)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  have : H.IsGE i := (isGE_iff _ _).2 fun j hj =>
    have := hf j hj.le
    (isZero_of_isGE R i j hj).of_iso (asIso ((homologyFunctor A j).map f))
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE H i
  have := hf i le_rfl
  exact ⟨H, Y, f, g, h, hT, ⟨e ≪≫ (singleFunctor A i).mapIso
    (((singleFunctorCompHomologyFunctorIso A i).app M).symm ≪≫ (homologyFunctor A i).mapIso e.symm
      ≪≫ asIso ((homologyFunctor A i).map f))⟩, ‹_›, hg⟩

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] {t : TStructure B}
  {F : DerivedCategory A ⥤ B} [F.CommShift ℤ] {b : ℤ}

/-- The values at a module in two degrees. -/
theorem ge_obj_single_iff (M : A) (n : ℤ) : t.ge (b + n) (F.obj ((singleFunctor A n).obj M)) ↔
    t.ge b (F.obj ((singleFunctor A 0).obj M)) := by
  let e : (F.obj ((singleFunctor A n).obj M))⟦n⟧ ≅ F.obj ((singleFunctor A 0).obj M) :=
    ((F.commShiftIso n).app _).symm ≪≫
      F.mapIso (((singleFunctors A).shiftIso n 0 n (add_zero n)).app M)
  rw [← (t.ge b).prop_iff_of_iso e]
  have := t.isGE_shift_iff (F.obj ((singleFunctor A n).obj M)) (b + n) n b (by lia)
  exact ⟨fun h => (this.2 ⟨h⟩).ge, fun h => (this.1 ⟨h⟩).ge⟩

variable [F.IsTriangulated] {R : DerivedCategory A} {i m : ℤ}

theorem ge_homology_of_isIso {Y : DerivedCategory A} [Y.IsGE (i + 1)] {g : R ⟶ Y}
    (hg : ∀ j > i, IsIso ((homologyFunctor A j).map g))
    (h : ∀ n > i, t.ge b (F.obj ((singleFunctor A n).obj ((homologyFunctor A n).obj R)))) (n : ℤ) :
    t.ge b (F.obj ((singleFunctor A n).obj ((homologyFunctor A n).obj Y))) := by
  by_cases hn : n > i
  · have := hg n hn
    exact (t.ge b).prop_of_iso (F.mapIso ((singleFunctor A n).mapIso
      (asIso ((homologyFunctor A n).map g)))) (h n hn)
  · exact (t.isGE_of_isZero (F.map_isZero ((singleFunctor A n).map_isZero
      (isZero_of_isGE Y (i + 1) n (by lia)))) b).ge

theorem isLE_of_isIso [R.IsLE m] {Y : DerivedCategory A} [Y.IsGE (i + 1)] {g : R ⟶ Y}
    (hg : ∀ j > i, IsIso ((homologyFunctor A j).map g)) : Y.IsLE m :=
  (isLE_iff _ _).2 fun j hj => by
    by_cases h : j > i
    · have := hg j h
      exact (isZero_of_isLE R m j hj).of_iso (asIso ((homologyFunctor A j).map g)).symm
    · exact isZero_of_isGE Y (i + 1) j (by lia)

/-- **The value of an exact functor at a bounded complex** is in degrees at least `b` if the values
at its cohomology, each in its degree, are so. -/
theorem ge_obj_of_homology [R.IsGE i] [R.IsLE m]
    (h : ∀ n, t.ge b (F.obj ((singleFunctor A n).obj ((homologyFunctor A n).obj R)))) :
    t.ge b (F.obj R) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m < i + n := ⟨(m - i + 1).toNat, by lia⟩
  induction n generalizing R i with
  | zero =>
    exact (t.isGE_of_isZero (F.map_isZero (TStructure.t.isZero R m i (by simpa using hn))) b).ge
  | succ n ih =>
    obtain ⟨H, Y, f, g, d, hT, ⟨e⟩, hY, hg⟩ := exists_triangle_lowest R i
    have := isLE_of_isIso (m := m) hg
    exact (t.isGE₂ _ (F.map_distinguished _ hT) b ⟨(t.ge b).prop_of_iso (F.mapIso e.symm) (h i)⟩
      ⟨ih (R := Y) (i := i + 1) (ge_homology_of_isIso hg fun n _ => h n) (by lia)⟩).ge

/-- **The value at the lowest cohomology of a bounded complex**, from the value at the complex and
those at its higher cohomology. -/
theorem ge_lowest [R.IsGE i] [R.IsLE m] (hR : t.ge b (F.obj R))
    (h : ∀ n > i, t.ge (b - 1) (F.obj ((singleFunctor A n).obj ((homologyFunctor A n).obj R)))) :
    t.ge b (F.obj ((singleFunctor A i).obj ((homologyFunctor A i).obj R))) := by
  obtain ⟨H, Y, f, g, d, hT, ⟨e⟩, hY, hg⟩ := exists_triangle_lowest R i
  have := isLE_of_isIso (m := m) hg
  have hY' : t.ge (b - 1) (F.obj Y) :=
    ge_obj_of_homology (i := i + 1) (m := m) (ge_homology_of_isIso hg h)
  exact (t.ge b).prop_of_iso (F.mapIso e) (t.isGE₂ _ (inv_rot_of_distTriang _
    (F.map_distinguished _ hT)) b ⟨t.ge_shift (b - 1) (-1) b (by lia) _ hY'⟩ ⟨hR⟩).ge

end SatakeTheory.MainEquivalence
