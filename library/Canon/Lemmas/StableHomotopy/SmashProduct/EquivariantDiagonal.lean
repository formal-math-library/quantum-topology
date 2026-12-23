import Canon.Lemmas.StableHomotopy.EquivariantLoop
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.SmashProduct.Diagonal

/-!
# The homotopy colimit of a sequence of naive equivariant spectra

The homotopy colimit of a sequence of naive `G`-spectra has that of the underlying spectra as its
underlying spectrum. The iterated loop spectra preserve the comparison of two sequences on homotopy
groups.

## Main definitions

* `GSpectrum.diagonal E e`: the homotopy colimit of a sequence of naive `G`-spectra.
* `GSpectrum.diagonalMap φ hφ`, `GSpectrum.toDiagonal e`: the maps of homotopy colimits, and the map
  from the first spectrum.
* `GSpectrum.iterateLoopMap m j`: the map `Ω^m X → Ω^m Y` of a map `j : X → Y`.
-/

universe u

open CategoryTheory

noncomputable section

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The homotopy colimit of a sequence `E 0 → E 1 → E 2 → ⋯` of naive `G`-spectra: its `n`-th space
is the `n`-th space of `E n`. -/
def diagonal (E : ℕ → GSpectrum.{u} G) (e : ∀ m, E m ⟶ E (m + 1)) : GSpectrum.{u} G where
  toSequentialSpectrum :=
    SequentialSpectrum.diagonal (fun m => (E m).toSequentialSpectrum) fun m => (e m).hom
  act n := (E n).act n
  act_one n := (E n).act_one n
  act_mul n := (E n).act_mul n
  continuous_act n := (E n).continuous_act n
  act_base n := (E n).act_base n
  act_structMap n g t x := ((e n).hom_act _ _ _).symm.trans
    (congrArg _ ((E n).act_structMap n g t x))

variable {E E' : ℕ → GSpectrum.{u} G} {e : ∀ m, E m ⟶ E (m + 1)} {e' : ∀ m, E' m ⟶ E' (m + 1)}

/-- The map of homotopy colimits induced by a map of sequences of naive `G`-spectra. -/
def diagonalMap (φ : ∀ m, E m ⟶ E' m) (hφ : ∀ m, φ m ≫ e' m = e m ≫ φ (m + 1)) :
    diagonal E e ⟶ diagonal E' e' :=
  ⟨SequentialSpectrum.diagonalMap (fun m => (φ m).hom) fun m => congrArg Hom.hom (hφ m),
    fun n => (φ n).hom_act n⟩

variable (e) in
/-- The map from the first naive `G`-spectrum of a sequence to the homotopy colimit. -/
def toDiagonal : E 0 ⟶ diagonal E e :=
  ⟨SequentialSpectrum.toDiagonal fun m => (e m).hom, fun n => by
    have h (m : ℕ) : ∃ f : E 0 ⟶ E m,
        f.hom = SequentialSpectrum.sequenceMap (fun m => (e m).hom) (Nat.zero_le m) := by
      induction m with
      | zero => exact ⟨𝟙 _, (SequentialSpectrum.sequenceMap_refl (e := fun m => (e m).hom) 0).symm⟩
      | succ m ih =>
        obtain ⟨f, hf⟩ := ih
        refine ⟨f ≫ e m, ?_⟩
        rw [← SequentialSpectrum.sequenceMap_trans (Nat.zero_le m) (Nat.le_succ m),
          SequentialSpectrum.sequenceMap_succ, ← hf]
        rfl
    obtain ⟨f, hf⟩ := h n
    have := f.hom_act n
    rw [hf] at this
    exact this⟩

/-- The map `Ω^m X → Ω^m Y` of a map `X → Y`. -/
def iterateLoopMap : (m : ℕ) → {X Y : GSpectrum.{u} G} → (X ⟶ Y) → (loop^[m] X ⟶ loop^[m] Y)
  | 0, _, _, j => j
  | m + 1, _, _, j => iterateLoopMap m (loopMap j)

variable {X Y W : GSpectrum.{u} G}

theorem iterateLoopMap_comp (m : ℕ) (j : X ⟶ Y) (k : Y ⟶ W) :
    iterateLoopMap m (j ≫ k) = iterateLoopMap m j ≫ iterateLoopMap m k := by
  induction m generalizing X Y W with
  | zero => rfl
  | succ m ih => exact ih (loopMap j) (loopMap k)

theorem borelWeakEquivalences_iterateLoopMap (m : ℕ) {j : X ⟶ Y} (h : borelWeakEquivalences G j) :
    borelWeakEquivalences G (iterateLoopMap m j) := by
  induction m generalizing X Y with
  | zero => exact h
  | succ m ih => exact ih ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 h)

end GSpectrum

namespace SequentialSpectrum

variable {X Y W : SequentialSpectrum.{u}}

theorem loopMap_eq_one {j : X ⟶ Y} {k : X ⟶ W}
    (h : ∀ n z, j.homotopyGroupMap n z = 1 → k.homotopyGroupMap n z = 1) (n : ℤ)
    (z : X.loop.homotopyGroup n) (hz : (loopMap j).homotopyGroupMap n z = 1) :
    (loopMap k).homotopyGroupMap n z = 1 := by
  refine (W.loopHomotopyGroupEquiv n).injective ?_
  rw [loopHomotopyGroupEquiv_homotopyGroupMap, map_one]
  refine h _ _ ?_
  rw [← loopHomotopyGroupEquiv_homotopyGroupMap, hz, map_one]

theorem exists_loopMap_eq {j : X ⟶ Y} {k : W ⟶ Y}
    (h : ∀ n z, ∃ w, j.homotopyGroupMap n w = k.homotopyGroupMap n z) (n : ℤ)
    (z : W.loop.homotopyGroup n) :
    ∃ w, (loopMap j).homotopyGroupMap n w = (loopMap k).homotopyGroupMap n z := by
  obtain ⟨w, hw⟩ := h (n + 1) (W.loopHomotopyGroupEquiv n z)
  refine ⟨(X.loopHomotopyGroupEquiv n).symm w, (Y.loopHomotopyGroupEquiv n).injective ?_⟩
  rw [loopHomotopyGroupEquiv_homotopyGroupMap, loopHomotopyGroupEquiv_homotopyGroupMap,
    MulEquiv.apply_symm_apply, hw]

end SequentialSpectrum

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] {X Y W : GSpectrum.{u} G}

/-- When each class killed by one map is killed by another, this holds for the maps of iterated loop
spectra. -/
theorem iterateLoopMap_eq_one (m : ℕ) {j : X ⟶ Y} {k : X ⟶ W}
    (h : ∀ n z, j.hom.homotopyGroupMap n z = 1 → k.hom.homotopyGroupMap n z = 1) (n : ℤ) (z)
    (hz : (iterateLoopMap m j).hom.homotopyGroupMap n z = 1) :
    (iterateLoopMap m k).hom.homotopyGroupMap n z = 1 := by
  induction m generalizing X Y W with
  | zero => exact h n z hz
  | succ m ih => exact ih (SequentialSpectrum.loopMap_eq_one h) z hz

/-- When the values of one map are in the image of another, this holds for the maps of iterated loop
spectra. -/
theorem exists_iterateLoopMap_eq (m : ℕ) {j : X ⟶ Y} {k : W ⟶ Y}
    (h : ∀ n z, ∃ w, j.hom.homotopyGroupMap n w = k.hom.homotopyGroupMap n z) (n : ℤ) (z) :
    ∃ w, (iterateLoopMap m j).hom.homotopyGroupMap n w =
      (iterateLoopMap m k).hom.homotopyGroupMap n z := by
  induction m generalizing X Y W with
  | zero => exact h n z
  | succ m ih => exact ih (SequentialSpectrum.exists_loopMap_eq h) z

end GSpectrum
