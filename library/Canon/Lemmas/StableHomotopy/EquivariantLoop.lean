import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.CategoryTheory.Localization.LoopStructure
import Canon.Lemmas.StableHomotopy.EquivariantHomotopy
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.LoopSuspension

/-!
# The homotopy category of naive equivariant spectra is preadditive

For a naive `G`-spectrum `Z` the maps of spectra that concatenate and reverse the loops of the
loop spectrum `ΩZ` are equivariant, and so are the homotopies that make `ΩZ` a group object up to
homotopy; the map `X → Ω(X ∧ S¹)` is equivariant and a Borel weak equivalence.  These data form a
loop structure for the Borel weak equivalences, so the homotopy category `ho Sh_G` is
preadditive: the sets `[X, Y]^{hG}` are abelian groups and composition is additive in both
variables.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

section Loop

variable {Z Z' : GSpectrum.{u} G}

/-- The map of loop spectra induced by a map of naive `G`-spectra. -/
def loopMap (j : Z ⟶ Z') : Z.loop ⟶ Z'.loop :=
  ⟨SequentialSpectrum.loopMap j.hom, fun n γ (p : Path (Z.base n) (Z.base n)) =>
    Path.ext (funext fun t => j.hom_act n γ (p t))⟩

variable (Z)

/-- The unique map from the point `G`-spectrum to a naive `G`-spectrum. -/
def fromPoint : point G ⟶ Z :=
  ⟨SequentialSpectrum.fromPoint Z.toSequentialSpectrum, fun n γ _ => (Z.act_base n γ).symm⟩

/-- The action of `G` on loops commutes with the concatenation of loops. -/
theorem loop_act_trans (n : ℕ) (γ : G) (p q : Path (Z.base n) (Z.base n)) :
    (Z.loop.act n γ p : Path (Z.base n) (Z.base n)).trans (Z.loop.act n γ q) =
      Z.loop.act n γ (p.trans q) :=
  Path.ext (funext fun t => by
    refine (Path.trans_apply _ _ t).trans ?_
    refine Eq.trans ?_ (congrArg (Z.act n γ) (Path.trans_apply p q t).symm)
    split_ifs <;> rfl)

/-- Concatenation of loops, a map of naive `G`-spectra `ΩZ × ΩZ → ΩZ`. -/
def loopMul : prod Z.loop Z.loop ⟶ Z.loop :=
  ⟨SequentialSpectrum.loopMul Z.toSequentialSpectrum,
    fun n γ (q : Path (Z.base n) (Z.base n) × Path (Z.base n) (Z.base n)) =>
      Z.loop_act_trans n γ q.1 q.2⟩

/-- Reversal of loops, a map of naive `G`-spectra `ΩZ → ΩZ`. -/
def loopInv : Z.loop ⟶ Z.loop :=
  ⟨SequentialSpectrum.loopInv Z.toSequentialSpectrum, fun _ _ _ => Path.ext (funext fun _ => rfl)⟩

end Loop

variable [LocallyCompactSpace G]

/-- The map of suspensions induced by a map of naive `G`-spectra. -/
def suspensionMap {X Y : GSpectrum.{u} G} (j : X ⟶ Y) : X.suspension ⟶ Y.suspension :=
  ⟨SequentialSpectrum.suspensionMap j.hom, fun n γ => Quot.ind fun p =>
    congrArg (Quot.mk _) (Prod.ext (j.hom_act n γ p.1) rfl)⟩

/-- The map `X → Ω(X ∧ S¹)` of naive `G`-spectra sending a point `x` to the loop `u ↦ [x, u]`. -/
def loopUnit (X : GSpectrum.{u} G) : X ⟶ X.suspension.loop :=
  ⟨X.toSequentialSpectrum.loopUnit, fun _ _ _ => Path.ext (funext fun _ => rfl)⟩

/-- The loop structure for the Borel weak equivalences of naive `G`-spectra: products and loop
spectra with the concatenation of loops, suspensions, and the maps `X → Ω(X ∧ S¹)`. -/
def loopStructure : (borelWeakEquivalences.{u} G).LoopStructure where
  prod := prod
  fst := prodFst
  snd := prodSnd
  lift := prodLift
  lift_fst := prodLift_fst
  lift_snd := prodLift_snd
  isLimit := prodIsLimitHo
  point := point G
  toPoint := toPoint
  isTerminal := pointIsTerminalHo G
  loop := loop
  loopMap := loopMap
  susp := suspension
  suspMap := suspensionMap
  unit := loopUnit
  unit_mem X := X.toSequentialSpectrum.weakEquivalences_loopUnit
  unit_naturality j := hom_ext (SequentialSpectrum.loopUnit_naturality j.hom).symm
  mul := loopMul
  mul_loopMap j := hom_ext (SequentialSpectrum.loopMul_loopMap j.hom)
  one Z := fromPoint Z.loop
  inv := loopInv
  map_mul_one Z := (eq_in_ho_of_homotopy
    (SequentialSpectrum.loopMulReflHomotopy Z.toSequentialSpectrum)
    fun _ _ _ => ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl)).symm
  map_mul_inv Z := (eq_in_ho_of_homotopy
    (SequentialSpectrum.loopMulInvHomotopy Z.toSequentialSpectrum)
    fun _ _ _ => ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl)).symm
  map_mul_assoc Z := (eq_in_ho_of_homotopy
    (SequentialSpectrum.loopMulAssocHomotopy Z.toSequentialSpectrum)
    fun n γ (x : (Path (Z.base n) (Z.base n) × Path (Z.base n) (Z.base n)) ×
        Path (Z.base n) (Z.base n)) =>
      ContinuousMap.ext fun _ => Path.ext (funext fun _ => by
        show ((Z.loop.act n γ x.1.1 : Path (Z.base n) (Z.base n)).trans
            ((Z.loop.act n γ x.1.2 : Path (Z.base n) (Z.base n)).trans
              (Z.loop.act n γ x.2))) _ = Z.act n γ ((x.1.1.trans (x.1.2.trans x.2)) _)
        exact congrArg (fun P : Path (Z.base n) (Z.base n) => P _)
          ((congrArg (Path.trans (Z.loop.act n γ x.1.1 : Path (Z.base n) (Z.base n)))
            (Z.loop_act_trans n γ x.1.2 x.2)).trans
              (Z.loop_act_trans n γ x.1.1 (x.1.2.trans x.2))))).symm

/-- The structure of preadditive category on the homotopy category of naive `G`-spectra, for a
locally compact group `G`: the sum of two classes of maps into `Y` is given by the concatenation
of loops under the isomorphism of `Y` with `Ω(Y ∧ S¹)`. -/
abbrev borelPreadditive : Preadditive (BorelHomotopyCategory.{u} G) :=
  (loopStructure (G := G)).preadditive

end GSpectrum
