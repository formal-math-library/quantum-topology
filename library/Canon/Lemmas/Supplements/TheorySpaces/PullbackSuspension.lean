import Canon.AlgebraicTopology.StableHomotopy.HermitianLine
import Canon.Lemmas.Supplements.TheorySpaces.FixedPointSuspension

/-!
# Positive definite Hermitian lines and suspensions

The pullback map `A → A_H` of Freed–Hopkins, (6.44), commutes with suspensions: as `Σᵐ (A_H)` is
`(Σᵐ A)_H`, its `m`-th suspension is the pullback map of `Σᵐ A`. So if `A_pos` is the image of the
first map, then `Σᵐ (A_pos)` is the image of the second one, `(Σᵐ A)_pos`.

## Main definitions

* `Supplements.TheorySpaces.suspendClass m u`: the `m`-th suspension of a class `u`.

## Main statements

* `Supplements.TheorySpaces.exists_isPullbackToHermitian_suspendClass`: the suspensions of the
  pullback map are pullback maps.
* `Supplements.TheorySpaces.exists_isPullbackImage_suspendClass`: the suspensions of the inclusion
  of `A_pos` in `A_H` are inclusions of the same kind.
-/

open CategoryTheory GSpectrum FurtherNotions.ReflectionComparison FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

/-- If `p` corresponds to the isomorphism `e` under the universal map `ev` out of the values of `t`,
then so do their images under functors `S` and `S'` that commute with `t`. -/
theorem map_comp_eq {C D : Type*} [Category C] [Category D] {t : C ⥤ D} {S : C ⥤ C} {S' : D ⥤ D}
    (θ : t ⋙ S' ≅ S ⋙ t) {A F : C} {X Y : D} {p : A ⟶ F} {ev : t.obj F ⟶ X} (e : t.obj A ≅ X)
    (h : t.map p ≫ ev = e.hom) (i : t.obj (S.obj A) ⟶ Y) :
    t.map (S.map p) ≫ (θ.inv.app F ≫ S'.map ev) ≫ S'.map e.inv ≫ θ.hom.app A ≫ i = i := by
  have n := θ.inv.naturality p
  simp only [Functor.comp_map] at n
  have h' : S'.map (t.map p) ≫ S'.map ev ≫ S'.map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp_assoc, h, ← Functor.map_comp, e.hom_inv_id, S'.map_id]
  simp [reassoc_of% n, reassoc_of% h']

/-- The suspension of the pullback map (6.44) of a spectrum is that of its suspension. -/
theorem isPullbackToHermitian_suspendEval {A F : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)}
    {p : SequentialSpectrum.HomotopyClasses A F} (h : IsPullbackToHermitian ev p) :
    IsPullbackToHermitian (suspendEval ev) (SequentialSpectrum.hoSuspension.map p) :=
  let Q := SequentialSpectrum.toHomotopyCategory.{0}
  ⟨isHomotopyFixedPointSpectrum_suspendEval h.1, map_comp_eq hoTrivialSuspension (A := Q.obj A)
    (F := Q.obj F) (X := (toBorelHomotopyCategory ℤˣ).obj (barStarTwist A))
    (toDeltaGamma.app ((trivial ℤˣ).obj A)) h.2 (barStarClass A.suspension)⟩

/-- The suspension of the image of a split map is the image of its suspension. -/
theorem isImageOfSplit_suspension {J F P : SequentialSpectrum.{0}}
    {f : SequentialSpectrum.HomotopyClasses J F} {i : SequentialSpectrum.HomotopyClasses P F}
    (h : IsImageOfSplit f i) : IsImageOfSplit (J := J.suspension) (F := F.suspension)
      (P := P.suspension) (SequentialSpectrum.hoSuspension.map f)
        (SequentialSpectrum.hoSuspension.map i) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨SequentialSpectrum.hoSuspension.mapIso e, SequentialSpectrum.hoSuspension.map_comp _ _⟩

/-- The `m`-th suspension of a class of maps of spectra. -/
def suspendClass : ∀ (m : ℕ) {X Y : SequentialSpectrum.{0}},
    SequentialSpectrum.HomotopyClasses X Y → SequentialSpectrum.HomotopyClasses
      (SequentialSpectrum.suspension^[m] X) (SequentialSpectrum.suspension^[m] Y)
  | 0, _, _, u => u
  | m + 1, _, _, u => suspendClass m (SequentialSpectrum.hoSuspension.map u)

/-- **The pullback map (6.44) commutes with suspensions**: the `m`-th suspension of the map
`A → A_H` is the map `Σᵐ A → (Σᵐ A)_H`. -/
theorem exists_isPullbackToHermitian_suspendClass : ∀ (m : ℕ) {A F : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)}
    {p : SequentialSpectrum.HomotopyClasses A F}, IsPullbackToHermitian ev p →
      ∃ ev' : BorelHomotopyClasses ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[m] F))
        (barStarTwist (SequentialSpectrum.suspension^[m] A)),
          IsPullbackToHermitian ev' (suspendClass m p)
  | 0, _, _, _, _, h => ⟨_, h⟩
  | m + 1, _, _, _, _, h => exists_isPullbackToHermitian_suspendClass m
      (isPullbackToHermitian_suspendEval h)

/-- Suspensions preserve the images of split maps. -/
theorem isImageOfSplit_suspendClass : ∀ (m : ℕ) {J F P : SequentialSpectrum.{0}}
    {f : SequentialSpectrum.HomotopyClasses J F} {i : SequentialSpectrum.HomotopyClasses P F},
    IsImageOfSplit f i → IsImageOfSplit (suspendClass m f) (suspendClass m i)
  | 0, _, _, _, _, _, h => h
  | m + 1, _, _, _, _, _, h => isImageOfSplit_suspendClass m (isImageOfSplit_suspension h)

/-- **The positive definite lines commute with suspensions**: if `i` is the inclusion of `A_pos` in
`A_H`, then its `m`-th suspension is the inclusion of `(Σᵐ A)_pos` in `(Σᵐ A)_H`. -/
theorem exists_isPullbackImage_suspendClass (m : ℕ) {A F P : SequentialSpectrum.{0}}
    {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (barStarTwist A)}
    {i : SequentialSpectrum.HomotopyClasses P F} (h : IsPullbackImage ev i) :
    ∃ ev' : BorelHomotopyClasses ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[m] F))
      (barStarTwist (SequentialSpectrum.suspension^[m] A)),
        IsPullbackImage ev' (suspendClass m i) := by
  obtain ⟨p, hp, hi⟩ := h
  obtain ⟨ev', h'⟩ := exists_isPullbackToHermitian_suspendClass m hp
  exact ⟨ev', suspendClass m p, h', isImageOfSplit_suspendClass m hi⟩

end Supplements.TheorySpaces
