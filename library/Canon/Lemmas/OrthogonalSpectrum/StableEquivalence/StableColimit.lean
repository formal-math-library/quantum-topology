import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.Delooping

/-!
# Colimits of shifts

A map `b : X → Y` of orthogonal spectra is a shift when `π_d(Yₙ)` is `π_{d+1}(Xₙ₊₁)` in such a way
that `b` is the stabilisation. Shifts are bijective on stable homotopy groups. In a sequence of
shifts the stabilisations become bijective in the colimit.

## Main results

* `OrthogonalSpectrum.isShift_toLoopSpectrum`: the map `X → RX` is a shift.
* `OrthogonalSpectrum.IsStableColimit.bijective_stabMap`: stabilisations of a colimit of shifts.
* `OrthogonalSpectrum.IsStableColimit.bijective_naiveMap`: stable homotopy groups of this colimit.
-/

open CategoryTheory FurtherTheory ComplementaryLemmas.OrthogonalPairing

namespace OrthogonalSpectrum

variable {X Y X' Y' : OrthogonalSpectrum.{0}}

/-- A map `b : X → Y` is a shift if there are bijections `π_d(Yₙ) → π_{d+1}(Xₙ₊₁)` that commute with
stabilisations and turn `b` into the stabilisation. -/
def IsShift (b : X ⟶ Y) : Prop :=
  ∃ ε : ∀ {d n : ℕ}, LevelClass Y d n → LevelClass X (d + 1) (n + 1),
    (∀ {d n : ℕ}, Function.Bijective (ε : LevelClass Y d n → _)) ∧
      (∀ {d n : ℕ} (x : LevelClass X d n), ε (levelMap b x) = stabMap x) ∧
        ∀ {d n : ℕ} (y : LevelClass Y d n), ε (stabMap y) = stabMap (ε y)

theorem isShift_toLoopSpectrum (X : OrthogonalSpectrum.{0}) : IsShift (toLoopSpectrum X) :=
  ⟨deloop, bijective_deloop, deloop_levelMap, deloop_stabMap⟩

/-- A map that is bijective on all sets `π_d(Xₙ)`. -/
def IsLevelBijective (f : X ⟶ Y) : Prop :=
  ∀ d n : ℕ, Function.Bijective (levelMap f : LevelClass X d n → _)

theorem IsShift.of_square {b : X ⟶ Y} (hb : IsShift b) {b' : X' ⟶ Y'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    (h : b' ≫ g = f ≫ b) (hf : IsLevelBijective f) (hg : IsLevelBijective g) : IsShift b' := by
  obtain ⟨ε, hε, hb, hs⟩ := hb
  let e (d n : ℕ) := Equiv.ofBijective _ (hf d n)
  have he {d n : ℕ} (x : LevelClass X d n) : levelMap f ((e d n).symm x) = x :=
    (e d n).apply_symm_apply x
  refine ⟨fun {d n} y => (e (d + 1) (n + 1)).symm (ε (levelMap g y)),
    (Equiv.bijective _).comp (hε.comp (hg _ _)), fun x => (hf _ _).1 ?_, fun y => (hf _ _).1 ?_⟩
  · rw [he, ← levelMap_comp, h, levelMap_comp, hb, levelMap_stabMap]
  · rw [he, levelMap_stabMap, levelMap_stabMap, he, hs]

/-- A shift is bijective on stable homotopy groups. -/
theorem IsShift.bijective_naiveMap {b : X ⟶ Y} (hb : IsShift b) (k : ℤ) :
    Function.Bijective (naiveMap b k) := by
  obtain ⟨ε, hε, hb, hs⟩ := hb
  refine (bijective_naiveMap_iff b).2 ⟨fun d n y => ⟨1, ε y, hε.1 ?_⟩, fun d n x x' h => ⟨1, ?_⟩⟩ k
  · exact (hb _).trans (hs y).symm
  · exact (hb x).symm.trans ((congrArg ε h).trans (hb x'))

/-- A spectrum `T` with maps from a sequence of spectra, whose sets `π_d(Tₙ)` are the colimits. -/
structure IsStableColimit (W : ℕ ⥤ OrthogonalSpectrum.{0}) {T : OrthogonalSpectrum.{0}}
    (ι : ∀ k, W.obj k ⟶ T) : Prop where
  map_eq {k l : ℕ} (h : k ≤ l) {d n : ℕ} (x : LevelClass (W.obj k) d n) :
    levelMap (ι l) (levelMap (W.map (homOfLE h)) x) = levelMap (ι k) x
  exists_eq {d n : ℕ} (y : LevelClass T d n) : ∃ k x, levelMap (ι k) x = y
  exists_map_eq {k d n : ℕ} (x x' : LevelClass (W.obj k) d n) :
    levelMap (ι k) x = levelMap (ι k) x' → ∃ (l : ℕ) (h : k ≤ l),
      levelMap (W.map (homOfLE h)) x = levelMap (W.map (homOfLE h)) x'

namespace IsStableColimit

variable {W : ℕ ⥤ OrthogonalSpectrum.{0}} {T : OrthogonalSpectrum.{0}} {ι : ∀ k, W.obj k ⟶ T}

/-- The stabilisations of a colimit of shifts are bijective. -/
theorem bijective_stabMap (hT : IsStableColimit W ι)
    (hW : ∀ k, IsShift (W.map (homOfLE (Nat.le_succ k)))) (d n : ℕ) :
    Function.Bijective (stabMap : LevelClass T d n → _) := by
  refine ⟨fun y y' h => ?_, fun z => ?_⟩
  · obtain ⟨k, x, rfl⟩ := hT.exists_eq y
    obtain ⟨k', x', rfl⟩ := hT.exists_eq y'
    rw [← hT.map_eq (le_max_left k k'), ← hT.map_eq (le_max_right k k')] at h ⊢
    generalize levelMap (W.map (homOfLE (le_max_left k k'))) x = x at h ⊢
    generalize levelMap (W.map (homOfLE (le_max_right k k'))) x' = x' at h ⊢
    rw [← levelMap_stabMap, ← levelMap_stabMap] at h
    obtain ⟨l, hl, h⟩ := hT.exists_map_eq _ _ h
    rw [levelMap_stabMap, levelMap_stabMap] at h
    obtain ⟨ε, hε, hb, -⟩ := hW l
    rw [← hT.map_eq hl, ← hT.map_eq hl x', ← hT.map_eq (Nat.le_succ l),
      ← hT.map_eq (Nat.le_succ l) (levelMap _ x')]
    exact congrArg _ (hε.1 ((hb _).trans (h.trans (hb _).symm)))
  · obtain ⟨k, x, rfl⟩ := hT.exists_eq z
    obtain ⟨ε, hε, hb, hs⟩ := hW k
    obtain ⟨g, rfl⟩ := hε.2 x
    refine ⟨levelMap (ι (k + 1)) g, ?_⟩
    rw [← levelMap_stabMap, ← hT.map_eq (Nat.le_succ k)]
    exact congrArg _ (hε.1 ((hs g).trans (hb _).symm))

/-- The map from the start of a sequence of shifts to its colimit is bijective on stable homotopy
groups. -/
theorem bijective_naiveMap (hT : IsStableColimit W ι)
    (hW : ∀ k, IsShift (W.map (homOfLE (Nat.le_succ k)))) (k : ℤ) :
    Function.Bijective (naiveMap (ι 0) k) := by
  have h (l : ℕ) (k : ℤ) : Function.Bijective (naiveMap (W.map (homOfLE (Nat.zero_le l))) k) := by
    induction l with
    | zero =>
      have e : naiveMap (W.map (homOfLE (Nat.zero_le 0))) k = AddMonoidHom.id _ :=
        AddMonoidHom.ext fun x => (congrArg (naiveMap · k x) (W.map_id 0)).trans (naiveMap_id x)
      rw [e]
      exact Function.bijective_id
    | succ l ih =>
      have e : ⇑(naiveMap (W.map (homOfLE (Nat.zero_le (l + 1)))) k) =
          naiveMap (W.map (homOfLE (Nat.le_succ l))) k ∘
            naiveMap (W.map (homOfLE (Nat.zero_le l))) k := funext fun x =>
        (congrArg (naiveMap · k x) (W.map_comp (homOfLE (Nat.zero_le l))
          (homOfLE (Nat.le_succ l)))).trans (naiveMap_comp _ _ x)
      rw [e]
      exact ((hW l).bijective_naiveMap k).comp ih
  refine (bijective_naiveMap_iff _).2 ⟨fun d n y => ?_, fun d n x x' hx => ?_⟩ k
  · obtain ⟨l, x, rfl⟩ := hT.exists_eq y
    obtain ⟨i, z, hz⟩ := ((bijective_naiveMap_iff _).1 (h l)).1 d n x
    exact ⟨i, z, by rw [← hT.map_eq (Nat.zero_le l), hz, levelMap_stabs]⟩
  · obtain ⟨l, hl, h'⟩ := hT.exists_map_eq _ _ hx
    exact ((bijective_naiveMap_iff _).1 (h l)).2 d n x x' h'

end IsStableColimit

end OrthogonalSpectrum
