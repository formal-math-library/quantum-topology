import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.StableHomotopy.Loop
import Canon.Lemmas.StableHomotopy.StageShift

/-!
# The homotopy groups of a loop spectrum

The homotopy groups of the loop spectrum `ΩZ` are those of `Z` shifted by one:
`π_n (ΩZ) ≃ π_{n+1} (Z)`.  On each level a cube of loops of `Z_k` is a cube of one more
dimension, the time of the loops being the last coordinate; this commutes with the suspension
homomorphisms, which use the first coordinate.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

variable (Z : SequentialSpectrum.{u})

/-- Making a cube of loops of `Z_k` a cube of one more dimension commutes with the suspension of
cubes. -/
theorem ofLoops_suspendLoop (k m : ℕ)
    (γ : GenLoop (Fin m) (Z.loop.space k) (Z.loop.base k)) :
    GenLoop.ofLoops (Z.loop.suspendLoop k m γ) = Z.suspendLoop k (m + 1) (GenLoop.ofLoops γ) :=
  GenLoop.ext _ _ fun _ => rfl

/-- The isomorphisms `π_m (Ω(Z_k)) ≃ π_{m+1} (Z_k)` commute with the suspension
homomorphisms. -/
theorem loopsEquiv_suspensionHom (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (Z.loop.space k) (Z.loop.base k)) :
    HomotopyGroup.loopsEquiv (m + 1) (Z.loop.suspensionHom k m x) =
      Z.suspensionHom k (m + 1) (HomotopyGroup.loopsEquiv m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (Z.ofLoops_suspendLoop k m γ)

/-- The number of steps by which the stages of `π_{n+1} (Z)` are ahead of those of `π_n (ΩZ)`:
one for negative `n`, zero otherwise. -/
def loopStageShift (n : ℤ) : ℕ := (-n).toNat - (-(n + 1)).toNat

/-- The isomorphism from the `j`-th stage of `π_n (ΩZ)` to a stage of `π_{n+1} (Z)`. -/
def loopStageEquiv (n : ℤ) (j : ℕ) :
    Z.loop.Stage n.toNat ((-n).toNat + 2) j ≃*
      Z.Stage (n + 1).toNat ((-(n + 1)).toNat + 2) (loopStageShift n + j) :=
  (HomotopyGroup.loopsEquiv (n.toNat + 2 + j)).trans
    (Z.castLevel (k := (-n).toNat + 2 + j) (k' := (-(n + 1)).toNat + 2 + (loopStageShift n + j))
      (m := n.toNat + 2 + j + 1) (m' := (n + 1).toNat + 2 + (loopStageShift n + j))
      (by unfold loopStageShift; omega) (by unfold loopStageShift; omega))

/-- The isomorphisms of stages commute with the suspension homomorphisms. -/
theorem loopStageEquiv_suspensionHom (n : ℤ) (j : ℕ)
    (x : Z.loop.Stage n.toNat ((-n).toNat + 2) j) :
    Z.loopStageEquiv n (j + 1)
        (Z.loop.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
      Z.suspensionHom ((-(n + 1)).toNat + 2 + (loopStageShift n + j))
        ((n + 1).toNat + 2 + (loopStageShift n + j)) (Z.loopStageEquiv n j x) :=
  (congrArg (Z.castLevel (k := (-n).toNat + 2 + j + 1)
      (k' := (-(n + 1)).toNat + 2 + (loopStageShift n + j) + 1)
      (m := n.toNat + 2 + j + 1 + 1) (m' := (n + 1).toNat + 2 + (loopStageShift n + j) + 1)
      (by unfold loopStageShift; omega) (by unfold loopStageShift; omega))
    (Z.loopsEquiv_suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x)).trans
    (Z.suspensionHom_castLevel (k := (-n).toNat + 2 + j)
      (k' := (-(n + 1)).toNat + 2 + (loopStageShift n + j))
      (m := n.toNat + 2 + j + 1) (m' := (n + 1).toNat + 2 + (loopStageShift n + j))
      (by unfold loopStageShift; omega) (by unfold loopStageShift; omega)
      (HomotopyGroup.loopsEquiv (n.toNat + 2 + j) x)).symm

/-- The homotopy groups of a loop spectrum are those of the spectrum, shifted by one:
`π_n (ΩZ) ≃ π_{n+1} (Z)`. -/
def loopHomotopyGroupEquiv (n : ℤ) : Z.loop.homotopyGroup n ≃* Z.homotopyGroup (n + 1) :=
  stageShift n (n + 1) (loopStageShift n) (Z.loopStageEquiv n) (Z.loopStageEquiv_suspensionHom n)

variable {Z} {Z' : SequentialSpectrum.{u}} (f : Z ⟶ Z')

/-- Making a cube of loops a cube of one more dimension commutes with the maps induced by a map
of spectra. -/
theorem ofLoops_mapLoop_loopMap (k m : ℕ)
    (γ : GenLoop (Fin m) (Z.loop.space k) (Z.loop.base k)) :
    GenLoop.ofLoops ((loopMap f).mapLoop k γ) = f.mapLoop k (GenLoop.ofLoops γ) :=
  GenLoop.ext _ _ fun _ => rfl

/-- The isomorphisms `π_m (Ω(Z_k)) ≃ π_{m+1} (Z_k)` commute with the homomorphisms induced by a
map of spectra. -/
theorem loopsEquiv_mapHomotopyGroup (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (Z.loop.space k) (Z.loop.base k)) :
    HomotopyGroup.loopsEquiv m ((loopMap f).mapHomotopyGroup k m x) =
      f.mapHomotopyGroup k (m + 1) (HomotopyGroup.loopsEquiv m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (ofLoops_mapLoop_loopMap f k m γ)

/-- The isomorphisms of stages commute with the homomorphisms induced by a map of spectra. -/
theorem loopStageEquiv_mapHomotopyGroup (n : ℤ) (j : ℕ)
    (x : Z.loop.Stage n.toNat ((-n).toNat + 2) j) :
    Z'.loopStageEquiv n j
        ((loopMap f).mapHomotopyGroup ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
      f.mapHomotopyGroup ((-(n + 1)).toNat + 2 + (loopStageShift n + j))
        ((n + 1).toNat + 2 + (loopStageShift n + j)) (Z.loopStageEquiv n j x) :=
  (congrArg (Z'.castLevel (k := (-n).toNat + 2 + j)
      (k' := (-(n + 1)).toNat + 2 + (loopStageShift n + j))
      (m := n.toNat + 2 + j + 1) (m' := (n + 1).toNat + 2 + (loopStageShift n + j))
      (by unfold loopStageShift; omega) (by unfold loopStageShift; omega))
    (loopsEquiv_mapHomotopyGroup f ((-n).toNat + 2 + j) (n.toNat + 2 + j) x)).trans
    (castLevel_mapHomotopyGroup f (k := (-n).toNat + 2 + j)
      (k' := (-(n + 1)).toNat + 2 + (loopStageShift n + j))
      (m := n.toNat + 2 + j + 1) (m' := (n + 1).toNat + 2 + (loopStageShift n + j))
      (by unfold loopStageShift; omega) (by unfold loopStageShift; omega)
      (HomotopyGroup.loopsEquiv (n.toNat + 2 + j) x))

/-- The isomorphisms `π_n (ΩZ) ≃ π_{n+1} (Z)` are natural in the spectrum `Z`. -/
theorem loopHomotopyGroupEquiv_homotopyGroupMap (n : ℤ) (z : Z.loop.homotopyGroup n) :
    Z'.loopHomotopyGroupEquiv n ((loopMap f).homotopyGroupMap n z) =
      f.homotopyGroupMap (n + 1) (Z.loopHomotopyGroupEquiv n z) :=
  stageShift_homotopyGroupMap n (n + 1) (loopStageShift n) (Z.loopStageEquiv n)
    (Z.loopStageEquiv_suspensionHom n) (Z'.loopStageEquiv n) (Z'.loopStageEquiv_suspensionHom n)
    (loopMap f) f (loopStageEquiv_mapHomotopyGroup f n) z

/-- A map of spectra is a weak equivalence if and only if the induced map of loop spectra is
one. -/
theorem weakEquivalences_loopMap_iff : weakEquivalences (loopMap f) ↔ weakEquivalences f := by
  have key (n : ℤ) : ⇑(f.homotopyGroupMap (n + 1)) ∘ ⇑(Z.loopHomotopyGroupEquiv n) =
      ⇑(Z'.loopHomotopyGroupEquiv n) ∘ ⇑((loopMap f).homotopyGroupMap n) :=
    funext fun z => (loopHomotopyGroupEquiv_homotopyGroupMap f n z).symm
  constructor
  · intro h n
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    refine (Function.Bijective.of_comp_iff _ (Z.loopHomotopyGroupEquiv m).bijective).1 ?_
    rw [key]
    exact (Z'.loopHomotopyGroupEquiv m).bijective.comp (h m)
  · intro h n
    refine (Function.Bijective.of_comp_iff' (Z'.loopHomotopyGroupEquiv n).bijective _).1 ?_
    rw [← key]
    exact (h (n + 1)).comp (Z.loopHomotopyGroupEquiv n).bijective

end SequentialSpectrum
