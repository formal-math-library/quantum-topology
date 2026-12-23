/-
The shaded planar algebra of a calculus of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.CalculusSubfactor
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Subfactor

/-!
# The shaded planar algebra of a calculus

In a calculus of cups, caps and insertions with the properties of a subfactor planar algebra every
shaded tangle is an operation on boxes. These operations form a subfactor planar algebra, whose
levels are the algebras of boxes.

## Main definitions and results

* `PresentedBoxes.operations`: the operations.
* `PresentedBoxes.isSubfactor_operations`: they form a subfactor planar algebra.
* `PresentedBoxes.boxesEquiv`: its levels are the algebras of boxes.
* `PresentedBoxes.boxesEquiv_jonesProjection`: the Jones projection in the algebra of boxes.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarEmbedding
open ShadedPlanar (Colour Operations IsSubfactor)

universe u

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W)

/-- The operations of shaded tangles on the boxes of a calculus. -/
def operations : Operations fun c : Colour => K.gr c.1 (2 * c.2) where
  act {_ X Y} T z := ⟨K.eval (fun i => ((z i).1 : W (X i).1)) T.word (K.unit Y.1),
    K.eval_mem (fun i => (z i).2) T.valid (K.unit_mem Y.1)⟩
  star z := ⟨K.adj z, K.adj_mem z.2⟩

/-- They form a subfactor planar algebra. -/
theorem isSubfactor_operations : IsSubfactor (operations K) K.δ :=
  K.isSubfactor (operations K) (fun c => (K.gr c.1 (2 * c.2)).subtype)
    (fun _ => Subtype.val_injective) (fun _ z => z.2) (fun _ _ => rfl) fun _ _ => rfl

/-- An element on `n` strings as a box of the calculus. -/
def boxesEquiv (n : ℕ) : K.gr false (2 * n) ≃ₗ[ℂ] K.EndBox n :=
  LinearEquiv.ofEq _ _ (congrArg (K.gr false) (two_mul n))

/-- The products agree. -/
theorem boxesEquiv_mul {n : ℕ} (x y : K.gr false (2 * n)) :
    boxesEquiv K n ((operations K).mul (s := false) x y) = boxesEquiv K n x * boxesEquiv K n y := by
  refine SubfactorCalculus.EndBox.ext ?_
  have hx : (x : W false) ∈ K.gr false (n + n) := by rw [← two_mul]; exact x.2
  have hy : (y : W false) ∈ K.gr false (n + n) := by rw [← two_mul]; exact y.2
  show K.eval (fun b => (((bif b then y else x : K.gr false (2 * n))) : W false))
    (ShadedPlanar.Slice.disc 0 false :: ShadedPlanar.Slice.disc (2 * n) true ::
      ShadedPlanar.maxes n n) (K.unit false) = K.contract n n (K.ins 0 (x : W false) y)
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons,
    SliceCalculus.eval_maxes (X := fun _ : Bool => ((false, n) : Colour))]
  refine congrArg _ ?_
  show K.ins (2 * n) (y : W false) (K.ins 0 (x : W false) (K.unit false)) = _
  have e := K.ins_zero_comm hx hy ⟨n, rfl⟩
  rw [← two_mul] at e
  rw [K.ins_unit hx]
  exact e.symm

/-- The units agree. -/
theorem boxesEquiv_unit (n : ℕ) : boxesEquiv K n ((operations K).unit false n) = 1 := by
  refine SubfactorCalculus.EndBox.ext ?_
  show K.eval _ (ShadedPlanar.mins 0 n) (K.unit false) = K.idn false n
  rw [K.eval_mins le_rfl (K.unit_mem _), shade_zero, K.ins_unit (K.idn_mem n)]

/-- The adjoints agree. -/
theorem boxesEquiv_star {n : ℕ} (x : K.gr false (2 * n)) :
    boxesEquiv K n ((operations K).star (c := (false, n)) x) = star (boxesEquiv K n x) := rfl

/-- The inclusions agree. -/
theorem boxesEquiv_incl {n : ℕ} (x : K.gr false (2 * n)) :
    boxesEquiv K (n + 1) ((operations K).incl (s := false) x) =
      K.stringHom n (boxesEquiv K n x) := by
  refine SubfactorCalculus.EndBox.ext ?_
  show K.cup n (K.ins 0 (x : W false) (K.unit false)) = K.cup n (x : W false)
  rw [K.ins_unit x.2]

/-- The Jones projection is a multiple of two cups side by side. -/
theorem boxesEquiv_jonesProjection (m : ℕ) :
    SubfactorCalculus.EndBox.val (boxesEquiv K (m + 2) ((operations K).jonesProjection m)) =
      (K.δ : ℂ)⁻¹ • K.doubleCup m := by
  rw [Operations.jonesProjection, map_smul, map_smul,
    (operations K).loopParameter_of_isSubfactor (isSubfactor_operations K)]
  congr 1
  show K.eval _ (ShadedPlanar.mins 0 m ++
    [ShadedPlanar.Slice.min m, ShadedPlanar.Slice.min (m + 2)]) (K.unit false) = K.doubleCup m
  rw [SliceCalculus.eval_append, K.eval_mins le_rfl (K.unit_mem _), shade_zero,
    K.ins_unit (K.idn_mem m)]
  show K.cup (m + 2) (K.cup m (K.idn false m)) = K.cup m (K.cup m (K.idn false m))
  have hI := K.idn_mem (s := false) m
  have hc := K.cup_mem hI (p := m) (by omega)
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  rw [K.cup_eq_ins hc (p := m) (by omega), K.cup_eq_ins hI (p := m) (by omega),
    K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hI le_rfl (by omega),
    ← K.cup_eq_ins hI (by omega), K.cup_eq_ins hc (p := m + 2) (by omega), shade_add_two]

end SharedLemmas.PresentedBoxes

end
