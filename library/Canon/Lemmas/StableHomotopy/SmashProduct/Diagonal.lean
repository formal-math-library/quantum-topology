import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The homotopy colimit of a sequence of spectra

For a sequence `E 0 → E 1 → E 2 → ⋯` of spectra, the spectrum whose `n`-th space is the `n`-th
space of `E n` is a model of the homotopy colimit: its homotopy groups are the colimits of those
of the `E m`. So a map of sequences induces a weak equivalence as soon as the two sequences are
interleaved on homotopy groups, and `E 0` is equivalent to the homotopy colimit when all the maps
of the sequence are weak equivalences.

## Main definitions

* `SequentialSpectrum.diagonal E e`: the homotopy colimit of the sequence.

## Main statements

* `SequentialSpectrum.weakEquivalences_diagonalMap`: the criterion for a map of sequences.
* `SequentialSpectrum.weakEquivalences_toDiagonal`: a sequence of weak equivalences.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

variable (E : ℕ → SequentialSpectrum.{u}) (e : ∀ m, E m ⟶ E (m + 1))

/-- The homotopy colimit of a sequence `E 0 → E 1 → E 2 → ⋯` of spectra: its `n`-th space is the
`n`-th space of `E n`, and its structure maps are those of the `E n` followed by the maps of the
sequence. -/
abbrev diagonal : SequentialSpectrum.{u} where
  space n := (E n).space n
  base n := (E n).base n
  structMap n := (Hom.app (e n) (n + 1)).comp ((E n).structMap n)
  structMap_zero n x := (congrArg _ ((E n).structMap_zero n x)).trans ((e n).app_base _)
  structMap_one n x := (congrArg _ ((E n).structMap_one n x)).trans ((e n).app_base _)
  structMap_base n t := (congrArg _ ((E n).structMap_base n t)).trans ((e n).app_base _)

variable {E e}

/-- The suspension homomorphisms of the homotopy colimit. -/
theorem suspensionHom_diagonal (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) ((E k).space k) ((E k).base k)) :
    (diagonal E e).suspensionHom k m x =
      (e k).mapHomotopyGroup (k + 1) (m + 1) ((E k).suspensionHom k m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- The composite `E i → E j` of the maps of a sequence of spectra. -/
abbrev sequenceMap (e : ∀ m, E m ⟶ E (m + 1)) {i j : ℕ} (h : i ≤ j) : E i ⟶ E j :=
  (Functor.ofSequence e).map (homOfLE h)

theorem sequenceMap_refl (i : ℕ) : sequenceMap e (le_refl i) = 𝟙 (E i) :=
  (Functor.ofSequence e).map_id i

theorem sequenceMap_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    sequenceMap e h ≫ sequenceMap e h' = sequenceMap e (h.trans h') :=
  ((Functor.ofSequence e).map_comp (homOfLE h) (homOfLE h')).symm

theorem sequenceMap_succ (i : ℕ) : sequenceMap e (Nat.le_succ i) = e i :=
  Functor.ofSequence_map_homOfLE_succ e i

/-- The bonding maps of the homotopy colimit, on a class from the space `(E N) N` with
`N = b + i`: apply the bonding maps of `E N`, then the maps of the sequence. -/
theorem bonding_diagonal (a b : ℕ) {i j : ℕ} (h : i ≤ j)
    (x : HomotopyGroup (Fin (a + 2 + i)) ((E (b + i)).space (b + i)) ((E (b + i)).base (b + i))) :
    (diagonal E e).bonding a b i j h x =
      (sequenceMap e (Nat.add_le_add_left h b)).mapHomotopyGroup (b + j) (a + 2 + j)
        ((E (b + i)).bonding a b i j h x) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [bonding_self, bonding_self]
    exact ((congrArg (fun f => Hom.mapHomotopyGroup f (b + i) (a + 2 + i) x)
      (sequenceMap_refl (e := e) (b + i))).trans (Hom.mapHomotopyGroup_id _ _ x)).symm
  | succ j h ih =>
    rw [bonding_succ _ _ _ h, bonding_succ _ _ _ h, ih]
    refine (suspensionHom_diagonal (b + j) (a + 2 + j) _).trans ?_
    rw [← Hom.mapHomotopyGroup_suspensionHom, ← Hom.mapHomotopyGroup_comp]
    refine congrArg (fun f => Hom.mapHomotopyGroup f (b + (j + 1)) (a + 2 + (j + 1)) _) ?_
    exact (congrArg (_ ≫ ·) (sequenceMap_succ (e := e) (b + j)).symm).trans (sequenceMap_trans _ _)

section Map

variable {E' : ℕ → SequentialSpectrum.{u}} {e' : ∀ m, E' m ⟶ E' (m + 1)}
  (φ : ∀ m, E m ⟶ E' m) (hφ : ∀ m, φ m ≫ e' m = e m ≫ φ (m + 1))

/-- The map of homotopy colimits induced by a map of sequences of spectra. -/
def diagonalMap : diagonal E e ⟶ diagonal E' e' where
  app n := Hom.app (φ n) n
  app_base n := (φ n).app_base n
  app_structMap n t x := by
    refine (congrArg (fun f => Hom.app f (n + 1) ((E n).structMap n (t, x))) (hφ n)).symm.trans ?_
    exact congrArg (Hom.app (e' n) (n + 1)) ((φ n).app_structMap n t x)

theorem mapHomotopyGroup_diagonalMap (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) ((E k).space k) ((E k).base k)) :
    (diagonalMap φ hφ).mapHomotopyGroup k m x = (φ k).mapHomotopyGroup k m x :=
  rfl

include hφ in
/-- A map of sequences commutes with the composites of the maps of the sequences. -/
theorem comp_sequenceMap {i j : ℕ} (h : i ≤ j) :
    φ i ≫ sequenceMap e' h = sequenceMap e h ≫ φ j := by
  induction j, h using Nat.le_induction with
  | base => rw [sequenceMap_refl, sequenceMap_refl, Category.comp_id, Category.id_comp]
  | succ j h ih =>
    rw [← sequenceMap_trans h (Nat.le_succ j), ← sequenceMap_trans h (Nat.le_succ j),
      sequenceMap_succ, sequenceMap_succ, ← Category.assoc, ih, Category.assoc, hφ, Category.assoc]

/-- A map of sequences of spectra induces a weak equivalence of the homotopy colimits when each
class that it kills is killed by the next map of the sequence, and the next map of the other
sequence takes each class into its image. -/
theorem weakEquivalences_diagonalMap
    (hker : ∀ m n z, (φ m).homotopyGroupMap n z = 1 → (e m).homotopyGroupMap n z = 1)
    (himg : ∀ m n z, ∃ w, (φ (m + 1)).homotopyGroupMap n w = (e' m).homotopyGroupMap n z) :
    weakEquivalences (diagonalMap φ hφ) := by
  intro n
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
    rw [Hom.homotopyGroupMap_of] at hz
    obtain ⟨l, hl, h⟩ := (homotopyGroupOf_eq_one_iff _ n j _).1 hz
    rw [← Hom.mapHomotopyGroup_bonding, mapHomotopyGroup_diagonalMap] at h
    rw [← homotopyGroupOf_bonding _ n hl]
    generalize (diagonal E e).bonding n.toNat ((-n).toNat + 2) j l hl x = y at h
    let y' : (E ((-n).toNat + 2 + l)).Stage n.toNat ((-n).toNat + 2) l := y
    have h1 := hker _ n ((E ((-n).toNat + 2 + l)).homotopyGroupOf n l y')
      (by
        rw [Hom.homotopyGroupMap_of]
        exact (congrArg _ h).trans (map_one _))
    rw [Hom.homotopyGroupMap_of] at h1
    obtain ⟨k, hk, h2⟩ := (homotopyGroupOf_eq_one_iff _ n l _).1 h1
    refine (homotopyGroupOf_eq_one_iff _ n l _).2 ⟨k + 1, hk.trans (Nat.le_succ k), ?_⟩
    refine (bonding_diagonal _ _ _ _).trans ?_
    rw [← sequenceMap_trans (Nat.le_succ ((-n).toNat + 2 + l))
        (Nat.succ_le_succ (Nat.add_le_add_left hk _)), sequenceMap_succ, Hom.mapHomotopyGroup_comp,
      Hom.mapHomotopyGroup_bonding, bonding_succ _ _ _ hk]
    exact (congrArg _ ((congrArg _ h2).trans (map_one _))).trans (map_one _)
  · obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    let y' : (E' ((-n).toNat + 2 + j)).Stage n.toNat ((-n).toNat + 2) j := y
    obtain ⟨v, hv⟩ := himg _ n ((E' ((-n).toNat + 2 + j)).homotopyGroupOf n j y')
    obtain ⟨i, x, rfl⟩ := exists_homotopyGroupOf n v
    rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of] at hv
    obtain ⟨l, hi, hj, h⟩ := (homotopyGroupOf_eq_iff n _ _).1 hv
    have hl : (-n).toNat + 2 + j + 1 ≤ (-n).toNat + 2 + (l + 1) :=
      Nat.succ_le_succ (Nat.add_le_add_left hj _)
    refine ⟨(diagonal E e).homotopyGroupOf n (l + 1) ((sequenceMap e hl).mapHomotopyGroup _ _
      ((E _).bonding n.toNat ((-n).toNat + 2) i (l + 1) (hi.trans (Nat.le_succ l)) x)), ?_⟩
    rw [Hom.homotopyGroupMap_of]
    rw [← homotopyGroupOf_bonding _ n (hj.trans (Nat.le_succ l)) y]
    refine congrArg _ ?_
    refine ((mapHomotopyGroup_diagonalMap φ hφ _ _ _).trans ?_).trans
      (bonding_diagonal _ _ _ y').symm
    rw [← Hom.mapHomotopyGroup_comp, ← comp_sequenceMap φ hφ hl, Hom.mapHomotopyGroup_comp,
      Hom.mapHomotopyGroup_bonding, bonding_succ _ _ _ hi, h,
      ← bonding_succ _ _ _ hj, ← Hom.mapHomotopyGroup_bonding, ← Hom.mapHomotopyGroup_comp]
    refine congrArg (fun f => Hom.mapHomotopyGroup f _ _ _) ?_
    rw [← sequenceMap_succ (e := e'), sequenceMap_trans]

end Map

/-- A spectrum is the homotopy colimit of the constant sequence. -/
def toDiagonalConst (X : SequentialSpectrum.{u}) : X ⟶ diagonal (fun _ => X) fun _ => 𝟙 X where
  app _ := ContinuousMap.id _
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable (e) in
/-- The map from the first spectrum of a sequence to the homotopy colimit. -/
def toDiagonal : E 0 ⟶ diagonal E e :=
  toDiagonalConst (E 0) ≫ diagonalMap (fun m => sequenceMap e (Nat.zero_le m)) fun m =>
    (congrArg (_ ≫ ·) (sequenceMap_succ m).symm).trans
      ((sequenceMap_trans _ _).trans (Category.id_comp _).symm)

/-- When the maps of a sequence of spectra are weak equivalences, so is the map from the first
spectrum to the homotopy colimit. -/
theorem weakEquivalences_toDiagonal (he : ∀ m, weakEquivalences (e m)) :
    weakEquivalences (toDiagonal e) := by
  have h (m : ℕ) : weakEquivalences (sequenceMap e (Nat.zero_le m)) := by
    induction m with
    | zero => exact (sequenceMap_refl (e := e) 0).symm ▸ weakEquivalences.id_mem _
    | succ m ih =>
      rw [← sequenceMap_trans (Nat.zero_le m) (Nat.le_succ m), sequenceMap_succ]
      exact weakEquivalences.comp_mem _ _ ih (he m)
  have : IsIso (toDiagonalConst (E 0)) :=
    ⟨⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl⟩
  refine weakEquivalences.comp_mem _ _ (weakEquivalences_of_isIso _)
    (weakEquivalences_diagonalMap _ _ (fun m n z hz => ?_) fun m n z => (h (m + 1) n).2 _)
  rw [(injective_iff_map_eq_one _).1 (h m n).1 z hz, map_one]

end SequentialSpectrum
