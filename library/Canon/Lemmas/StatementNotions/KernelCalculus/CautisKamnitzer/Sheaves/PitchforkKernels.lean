/-
The pitchforks of the elementary kernels.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingRelations
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkCapPair
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.PitchforkCupPair

/-!
# The pitchforks of the elementary kernels

A crossing on the right of a cap is the crossing of the opposite height with one orientation turned
on the left of the cap moved one place to the right, and likewise for a cup below a crossing.  In
degree zero these are the pitchforks of `O_Z` and of the twisted sheaf; the shifts and twists of
the kernels are equal on both sides.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_crossingKernel_pitchfork`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N n i : ℕ} {w : Fin 2 → ℤ}

/-- Composites of kernels that differ from objects related up to a twist by shifts and twists
making up for it are isomorphic. -/
theorem nonempty_kernelComp_of_forms {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    {K A K' A' : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L B L' B' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {s m s₁ m₁ s' m' s₁' m₁' r : ℤ} (k : K ≅ (shiftTwist _ s m).obj A)
    (l : L ≅ (shiftTwist _ s₁ m₁).obj B) (k' : K' ≅ (shiftTwist _ s' m').obj A')
    (l' : L' ≅ (shiftTwist _ s₁' m₁').obj B') (hs : s₁ + s = s₁' + s')
    (hm : r + (m₁ + m) = m₁' + m')
    (h : Nonempty (kernelComp A B ≅
      (((chartDiagram ha 2 w).prod (chartDiagram hc 2 w)).derivedTwist r).obj
        (kernelComp A' B'))) :
    Nonempty (kernelComp K L ≅ kernelComp K' L') :=
  ⟨((kernelConvolution ha hb hc 2 w).mapIso k).app _ ≪≫
    ((kernelConvolution ha hb hc 2 w).obj _).mapIso l ≪≫ kernelShiftTwistIso rfl rfl _ _ ≪≫
    (shiftTwist _ (s₁ + s) (m₁ + m)).mapIso (h.some ≪≫
      (derivedTwist _ r).mapIso ((shiftFunctorZero _ ℤ).app _).symm) ≪≫
    (shiftTwistAddIso _ ((zero_add _).trans hs) hm).app _ ≪≫
    (kernelShiftTwistIso rfl rfl _ _).symm ≪≫
    ((kernelConvolution ha hb hc 2 w).obj _).mapIso l'.symm ≪≫
    ((kernelConvolution ha hb hc 2 w).mapIso k'.symm).app _⟩

variable (w) in
/-- The crossing of type 1 by its sheaf. -/
def crossingKernelZeroSheafIso (hn₂ : n + 2 ≤ N) (j : Fin (n + 1)) :
    crossingKernel w hn₂ 0 j ≅ (shiftTwist _ 1 (-1)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf 2 w hn₂ j)) :=
  derivedTwistSingleShiftIso _ (crossingSheaf 2 w hn₂ j) (-1) (-1)

variable (w) in
/-- The crossing of type 2 by the twisted sheaf itself. -/
def crossingKernelOneSheafIso (hn₂ : n + 2 ≤ N) (j : Fin (n + 1)) :
    crossingKernel w hn₂ 1 j ≅ (shiftTwist _ (-1) 3).obj
      ((DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf 2 w hn₂ j)) :=
  derivedTwistSingleShiftIso _ (twistedCrossingSheaf 2 w hn₂ j) 1 3

variable (w) in
/-- The crossing of type 3 by its sheaf. -/
def crossingKernelTwoSheafIso (hn₂ : n + 2 ≤ N) (j : Fin (n + 1)) :
    crossingKernel w hn₂ 2 j ≅ (shiftTwist _ (-1) 2).obj
      ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf 2 w hn₂ j)) :=
  derivedTwistSingleShiftIso _ (crossingSheaf 2 w hn₂ j) 1 2

variable (w) in
/-- The crossing of type 4 by the twisted sheaf itself. -/
def crossingKernelThreeSheafIso (hn₂ : n + 2 ≤ N) (j : Fin (n + 1)) :
    crossingKernel w hn₂ 3 j ≅ (shiftTwist _ 1 0).obj
      ((DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf 2 w hn₂ j)) :=
  derivedTwistSingleShiftIso _ (twistedCrossingSheaf 2 w hn₂ j) (-1) 0

/-- An isomorphism is one with the twist by zero. -/
theorem nonempty_iso_twist_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {A B : DerivedCategory X.Modules} (h : Nonempty (A ≅ B)) :
    Nonempty (A ≅ (X.derivedTwist 0).obj B) :=
  h.map fun e => e ≪≫ (derivedTwistZeroIso X).symm.app B

section OfSheaves

variable (hn : n ≤ N) (hn₂ : n + 2 ≤ N) {p q p' q' : Fin (n + 1)}

/-- The four pitchforks of a cap and a crossing, from the two of sheaves. -/
theorem nonempty_pitchfork_cap_of_sheaves (hpq : (p : ℕ) = q + 1) (hp : (p' : ℕ) = p)
    (hq : (q' : ℕ) = q)
    (h : Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (crossingSheaf 2 w hn₂ p :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn 2 w hn₂ q :)) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf 2 w hn₂ q :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn 2 w hn₂ p :))))
    (h' : Nonempty ((((chartDiagram hn 2 w).prod (chartDiagram hn₂ 2 w)).derivedTwist 2).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
          (twistedCrossingSheaf 2 w hn₂ p' :))
          ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn 2 w hn₂ q' :))) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf 2 w hn₂ q' :))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hn 2 w hn₂ p' :))))
    (z x o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn₂ (crossingType z x o) p) (capKernel w hn hn₂ q) ≅
      kernelComp (crossingKernel w hn₂ (crossingType (!x) z (!o)) q) (capKernel w hn hn₂ p)) := by
  obtain rfl : p = p' := Fin.ext hp.symm
  obtain rfl : q = q' := Fin.ext hq.symm
  have h₁ := nonempty_iso_twist_zero h
  have h₂ := h'.map Iso.symm
  cases z <;> cases x <;> cases o
  all_goals first
    | exact nonempty_kernelComp_of_forms (crossingKernelZeroSheafIso w hn₂ p)
        (capKernelIso w hn₂ hn q) (crossingKernelThreeSheafIso w hn₂ q) (capKernelIso w hn₂ hn p)
        (by omega) (by rw [hpq]; push_cast; ring) h₁
    | exact nonempty_kernelComp_of_forms (crossingKernelTwoSheafIso w hn₂ p)
        (capKernelIso w hn₂ hn q) (crossingKernelOneSheafIso w hn₂ q) (capKernelIso w hn₂ hn p)
        (by omega) (by rw [hpq]; push_cast; ring) h₁
    | exact (nonempty_kernelComp_of_forms (crossingKernelZeroSheafIso w hn₂ q)
        (capKernelIso w hn₂ hn p) (crossingKernelThreeSheafIso w hn₂ p) (capKernelIso w hn₂ hn q)
        (by omega) (by rw [hpq]; push_cast; ring) h₂).map Iso.symm
    | exact (nonempty_kernelComp_of_forms (crossingKernelTwoSheafIso w hn₂ q)
        (capKernelIso w hn₂ hn p) (crossingKernelOneSheafIso w hn₂ p) (capKernelIso w hn₂ hn q)
        (by omega) (by rw [hpq]; push_cast; ring) h₂).map Iso.symm

/-- The four pitchforks of a cup and a crossing, from the two of sheaves. -/
theorem nonempty_pitchfork_cup_of_sheaves (hpq : (p : ℕ) = q + 1) (hp : (p' : ℕ) = p)
    (hq : (q' : ℕ) = q)
    (h : Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (cupSheaf hn 2 w hn₂ p :))
        ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf 2 w hn₂ q :)) ≅
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn 2 w hn₂ q :))
        ((DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf 2 w hn₂ p :))))
    (h₂ : Nonempty (kernelComp ((DerivedCategory.singleFunctor _ 0).obj
        (cupSheaf hn 2 w hn₂ p' :))
        ((DerivedCategory.singleFunctor _ 0).obj (twistedCrossingSheaf 2 w hn₂ q' :)) ≅
      (((chartDiagram hn₂ 2 w).prod (chartDiagram hn 2 w)).derivedTwist (-2)).obj
        (kernelComp ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hn 2 w hn₂ q' :))
          ((DerivedCategory.singleFunctor _ 0).obj (crossingSheaf 2 w hn₂ p' :)))))
    (z x o : Bool) :
    Nonempty (kernelComp (cupKernel w hn₂ hn p) (crossingKernel w hn₂ (crossingType z x o) q) ≅
      kernelComp (cupKernel w hn₂ hn q)
        (crossingKernel w hn₂ (crossingType (!x) z (!o)) p)) := by
  obtain rfl : p = p' := Fin.ext hp.symm
  obtain rfl : q = q' := Fin.ext hq.symm
  have h₁ := nonempty_iso_twist_zero h
  cases z <;> cases x <;> cases o
  all_goals first
    | exact nonempty_kernelComp_of_forms (cupKernelIso w hn₂ hn p)
        (crossingKernelZeroSheafIso w hn₂ q) (cupKernelIso w hn₂ hn q)
        (crossingKernelThreeSheafIso w hn₂ p) (by omega) (by rw [hpq]; push_cast; ring) h₁
    | exact nonempty_kernelComp_of_forms (cupKernelIso w hn₂ hn p)
        (crossingKernelTwoSheafIso w hn₂ q) (cupKernelIso w hn₂ hn q)
        (crossingKernelOneSheafIso w hn₂ p) (by omega) (by rw [hpq]; push_cast; ring) h₁
    | exact nonempty_kernelComp_of_forms (cupKernelIso w hn₂ hn p)
        (crossingKernelThreeSheafIso w hn₂ q) (cupKernelIso w hn₂ hn q)
        (crossingKernelZeroSheafIso w hn₂ p) (by omega) (by rw [hpq]; push_cast; ring) h₂
    | exact nonempty_kernelComp_of_forms (cupKernelIso w hn₂ hn p)
        (crossingKernelOneSheafIso w hn₂ q) (cupKernelIso w hn₂ hn q)
        (crossingKernelTwoSheafIso w hn₂ p) (by omega) (by rw [hpq]; push_cast; ring) h₂

end OfSheaves

variable (hi : i < n) (hn : n ≤ N) (hn₂ : n + 2 ≤ N)

include hi in
/-- **Both pitchforks of the elementary kernels**, for all orientations. -/
theorem nonempty_crossingKernel_pitchfork (z x o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn₂ (crossingType z x o) ⟨i + 1, by omega⟩)
        (capKernel w hn hn₂ ⟨i, by omega⟩) ≅
      kernelComp (crossingKernel w hn₂ (crossingType (!x) z (!o)) ⟨i, by omega⟩)
        (capKernel w hn hn₂ ⟨i + 1, by omega⟩)) ∧
    Nonempty (kernelComp (cupKernel w hn₂ hn ⟨i + 1, by omega⟩)
        (crossingKernel w hn₂ (crossingType z x o) ⟨i, by omega⟩) ≅
      kernelComp (cupKernel w hn₂ hn ⟨i, by omega⟩)
        (crossingKernel w hn₂ (crossingType (!x) z (!o)) ⟨i + 1, by omega⟩)) :=
  ⟨(nonempty_pitchfork_cap_of_sheaves hn hn₂ (by rfl) (by rfl) (by rfl)
      (nonempty_pitchfork_crossingSheaf (hi : i + 1 ≤ n) hn hn₂ 2 w)
      (nonempty_pitchfork_twistedCrossingSheaf (hi : i + 1 ≤ n) hn hn₂ 2 w) z x o :),
    (nonempty_pitchfork_cup_of_sheaves hn hn₂ (by rfl) (by rfl) (by rfl)
      (nonempty_pitchforkCup_crossingSheaf (hi : i + 1 ≤ n) hn hn₂ 2 w)
      (nonempty_pitchforkCup_twistedCrossingSheaf (hi : i + 1 ≤ n) hn hn₂ 2 w) z x o :)⟩

end KernelCalculus.CautisKamnitzer

end
