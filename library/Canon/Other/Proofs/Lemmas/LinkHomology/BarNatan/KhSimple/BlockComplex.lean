import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Block
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Equivalence

/-!
# Cancelling a strip inside a block of a wider one

If two strips cancel, so do the wider strips that have them in a block of neighbouring strands:
stacked blocks are the block of the stack and a straight block is straight. So the crossing of two
neighbouring strands of a strip is cancelled by the opposite one as soon as this holds for two
strands.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob ArcCode

variable {R : Type*} [CommRing R] {n m a : ℕ} (h : a + n ≤ m)

/-- The complex of a strip with the complex `C` in a block of its strands. -/
abbrev blockComplex (C : CochainComplex (Mat_ (UndottedCob R (n + n))) ℤ)
    [Finite (Σ s, (C.X s).ι)] : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ :=
  ((block h).cobFunctor R).tensorComplex (fun _ : Fin 1 => C)

variable {A A' B : CochainComplex (Mat_ (UndottedCob R (n + n))) ℤ}
  [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (A'.X s).ι)] [Finite (Σ s, (B.X s).ι)]

/-- Equivalent complexes give equivalent blocks. -/
theorem AreEquivalentInDegreeZero.blockComplex (e : AreEquivalentInDegreeZero A A') :
    AreEquivalentInDegreeZero (Canon.BarNatan.blockComplex h A)
      (Canon.BarNatan.blockComplex h A') :=
  AreEquivalentInDegreeZero.tensorComplex (block h) fun _ => e

variable (A B) in
/-- The two strips in their blocks. -/
def blockedComplexes : ∀ (_ : Fin 2) (_ : Fin 1),
    CochainComplex (Mat_ (UndottedCob R (n + n))) ℤ
  | 0 => fun _ => A
  | 1 => fun _ => B

instance finite_blockedComplexes : ∀ i j, Finite (Σ s, ((blockedComplexes A B i j).X s).ι)
  | 0 => fun _ => ‹_›
  | 1 => fun _ => ‹_›

variable (A B) in
/-- The stack of the two strips, for one block. -/
def stackedBlock : ∀ (_ : Fin 1) j, CochainComplex (Mat_ (UndottedCob R (stackHoles n j))) ℤ :=
  fun _ => stackFamily A B

instance finite_stackedBlock : ∀ i j, Finite (Σ s, ((stackedBlock A B i j).X s).ι) :=
  fun _ => finite_stackFamily A B

variable (A B) in
/-- The blocks as the fillings of the stack. -/
def blockedInnerIso : ∀ i,
    Functor.innerComplexes (fun i => (blockInner h i).cobFunctor R) (blockedComplexes A B) i ≅
      stackFamily (Canon.BarNatan.blockComplex h A) (Canon.BarNatan.blockComplex h B) i
  | 0 => Iso.refl _
  | 1 => Iso.refl _

variable (A B) in
/-- Two blocks stacked are the block of the stack. -/
theorem areEquivalentInDegreeZero_stack_block :
    AreEquivalentInDegreeZero
      (stackComplex (blockComplex h A) (blockComplex h B))
      (blockComplex h (stackComplex A B)) := by
  let F := (stack m).cobFunctor R
  let s₁ := Functor.tensorComplexSubstitution (blockedComplexes A B)
    ((stack m).compFunctorIso (blockInner h) R)
  let s₂ := Functor.tensorComplexSubstitution (stackedBlock A B)
    ((block h).compFunctorIso (stackInner n) R)
  have hs₁ := isHomogeneousMap_substitution (K := blockedComplexes A B)
    ((stack m).compFunctorIso (blockInner h) R) (compFunctorIso_mem_homDegree _ _)
  have hs₂ := isHomogeneousMap_substitution (K := stackedBlock A B)
    ((block h).compFunctorIso (stackInner n) R) (compFunctorIso_mem_homDegree _ _)
  have : ∀ p : Fin (∑ _ : Fin 2, 1),
      Finite (Σ s, ((Functor.flattenComplexes (stackedBlock A B) p).X s).ι) :=
    fun p => finite_stackedBlock _ _
  let c := codeEqIso (R := R) (k := compHoles fun (_ : Fin 2) (_ : Fin 1) => n + n)
    (k' := (compHoles (fun _ : Fin 1 => stackHoles n) :))
    (D' := (block h).comp (stackInner n)) compHoles_blockInner (stack_comp_block h).1
    (fun x => (stack_comp_block h).2 x)
    (K := Functor.flattenComplexes (blockedComplexes A B))
    (K' := Functor.flattenComplexes (stackedBlock A B)) fun p => by
      fin_cases p <;> exact HEq.rfl
  have hc : IsHomogeneousMap 0 c.hom ∧ IsHomogeneousMap 0 c.inv :=
    isHomogeneousMap_codeEqIso _ _ _ _
  have hi₁ := IsHomogeneousMap.tensorMap (stack m) (fun _ => (0 : ℤ))
    (f := fun i => (blockedInnerIso h A B i).hom) fun
      | 0 => isHomogeneousMap_id _
      | 1 => isHomogeneousMap_id _
  have hi₂ := IsHomogeneousMap.tensorMap (stack m) (fun _ => (0 : ℤ))
    (f := fun i => (blockedInnerIso h A B i).inv) fun
      | 0 => isHomogeneousMap_id _
      | 1 => isHomogeneousMap_id _
  have e₁ : AreEquivalentInDegreeZero _ _ :=
    .ofIso (F.tensorMapIso (blockedInnerIso h A B)) (by simpa [F] using hi₁)
      (by simpa [F] using hi₂)
  exact e₁.symm.trans ((AreEquivalentInDegreeZero.ofIso s₁ hs₁.1 hs₁.2).symm.trans
    ((AreEquivalentInDegreeZero.ofIso c hc.1 hc.2).trans (.ofIso s₂ hs₂.1 hs₂.2)))

variable (R) in
/-- A straight block leaves the straight strip. -/
theorem areEquivalentInDegreeZero_block_straight :
    AreEquivalentInDegreeZero (blockComplex h (straightComplex R n)) (straightComplex R m) := by
  let K : ∀ (_ : Fin 1) p, CochainComplex (Mat_ (UndottedCob R (noHoles p))) ℤ :=
    fun _ => noComplexes R
  have : ∀ i p, Finite (Σ s, ((K i p).X s).ι) := fun _ => finite_noComplexes
  let s := Functor.tensorComplexSubstitution K
    ((block h).compFunctorIso (straightBlockInner n) R)
  have hs := isHomogeneousMap_substitution (K := K)
    ((block h).compFunctorIso (straightBlockInner n) R) (compFunctorIso_mem_homDegree _ _)
  have : ∀ p : Fin (∑ _ : Fin 1, 0), Finite (Σ s, ((noComplexes R p).X s).ι) :=
    fun p => finite_noComplexes p
  let c := codeEqIso (R := R) (k := compHoles fun _ : Fin 1 => noHoles)
    (k' := fun p : Fin (∑ _ : Fin 1, 0) => noHoles p) (D' := straight m)
    (fun p => (show Fin 0 from p).elim0) (block_comp_straight h).1
    (fun x => by
      rcases x with ⟨p, j⟩ | o
      · exact (show Fin 0 from p).elim0
      · rw [(block_comp_straight h).2 o]
        rfl)
    (K := Functor.flattenComplexes K) (K' := noComplexes R)
    fun p => (show Fin 0 from p).elim0
  have hc : IsHomogeneousMap 0 c.hom ∧ IsHomogeneousMap 0 c.inv :=
    isHomogeneousMap_codeEqIso _ _ _ _
  exact (AreEquivalentInDegreeZero.ofIso s hs.1 hs.2).symm.trans (.ofIso c hc.1 hc.2)

/-- Cancelling strips cancel inside a block of wider ones. -/
theorem AreEquivalentInDegreeZero.straightComplex_stack_block
    (e : AreEquivalentInDegreeZero (straightComplex R n) (stackComplex A B)) :
    AreEquivalentInDegreeZero (straightComplex R m)
      (stackComplex (Canon.BarNatan.blockComplex h A) (Canon.BarNatan.blockComplex h B)) :=
  (areEquivalentInDegreeZero_block_straight R h).symm.trans
    ((e.blockComplex h).trans (areEquivalentInDegreeZero_stack_block h A B).symm)

end Canon.BarNatan

end
