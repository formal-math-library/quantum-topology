import Canon.Other.Proofs.FiniteType.ChordDiagram
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Spaces of chord diagrams

The module spanned by chord diagrams modulo the four-term relations, and its quotient by the
one-term relations, over a commutative ring.

## Main definitions

* `Canon.FiniteType.SatisfiesFourTerm`, `Canon.FiniteType.SatisfiesOneTerm`.
* `Canon.FiniteType.FramedChordSpace`: diagrams modulo 4T.
* `Canon.FiniteType.ChordSpace`: diagrams modulo 4T and 1T.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- A function on chord diagrams satisfies the four-term relations: for every choice of a fixed
chord and of a moving chord, the values with the travelling end just after either end of the
fixed chord, less those with it just before either end, sum to zero.




-/
def SatisfiesFourTerm (f : ChordDiagram X n → M) : Prop :=
  ∀ T : FourTermData X n, ∑ p ∈ T.fixedEnds, (f (T.insertAfter p) - f (T.insertBefore p)) = 0

/-- A function on chord diagrams satisfies the one-term relations: it vanishes on every diagram
with an isolated chord.

-/
def SatisfiesOneTerm (f : ChordDiagram X n → M) : Prop :=
  ∀ D : ChordDiagram X n, D.HasIsolatedChord → f D = 0

variable (R)

/-- The four-term combination of a choice of a fixed and a moving chord. -/
def fourTerm (T : FourTermData X n) : ChordDiagram X n →₀ R :=
  ∑ p ∈ T.fixedEnds, (Finsupp.single (T.insertAfter p) 1 - Finsupp.single (T.insertBefore p) 1)

variable (X n)

/-- The submodule spanned by the four-term combinations of diagrams with `n` chords. -/
def fourTermSubmodule : Submodule R (ChordDiagram X n →₀ R) :=
  Submodule.span R (Set.range (fourTerm R))

/-- The submodule spanned by the diagrams with `n` chords that have an isolated chord. -/
def oneTermSubmodule : Submodule R (ChordDiagram X n →₀ R) :=
  Submodule.span R ((fun D => Finsupp.single D (1 : R)) '' {D | D.HasIsolatedChord})

/-- The space of chord diagrams of order `n` on the skeleton `X` over `R`: the free module on
the diagrams modulo the four-term relations (framed chord diagrams).


-/
abbrev FramedChordSpace : Type _ := (ChordDiagram X n →₀ R) ⧸ fourTermSubmodule R X n

/-- The space of unframed chord diagrams of order `n` on the skeleton `X` over `R`: the free
module on the diagrams modulo the four-term and the one-term relations.

-/
abbrev ChordSpace : Type _ :=
  (ChordDiagram X n →₀ R) ⧸ (fourTermSubmodule R X n ⊔ oneTermSubmodule R X n)

/-- The monoid structure of the space of framed chord diagrams. -/
instance : AddCommMonoid (FramedChordSpace R X n) := Submodule.Quotient.addCommMonoid _

/-- The group structure of the space of framed chord diagrams. -/
instance : AddCommGroup (FramedChordSpace R X n) := Submodule.Quotient.addCommGroup _

/-- Scalars that map to the coefficient ring act on the space of framed chord diagrams. -/
instance {S : Type*} [CommSemiring S] [Algebra S R] : Module S (FramedChordSpace R X n) :=
  Submodule.Quotient.module' _

/-- The module structure of the space of framed chord diagrams. -/
instance : Module R (FramedChordSpace R X n) := Submodule.Quotient.module _

/-- The monoid structure of the space of unframed chord diagrams. -/
instance : AddCommMonoid (ChordSpace R X n) := Submodule.Quotient.addCommMonoid _

/-- The group structure of the space of unframed chord diagrams. -/
instance : AddCommGroup (ChordSpace R X n) := Submodule.Quotient.addCommGroup _

/-- The module structure of the space of unframed chord diagrams. -/
instance : Module R (ChordSpace R X n) := Submodule.Quotient.module _

/-- Scalars that map to the coefficient ring act on the space of unframed chord diagrams. -/
instance {S : Type*} [CommSemiring S] [Algebra S R] : Module S (ChordSpace R X n) :=
  Submodule.Quotient.module' _

variable {X n}

namespace FramedChordSpace

/-- The class of a chord diagram modulo the four-term relations.

-/
def ofDiagram (D : ChordDiagram X n) : FramedChordSpace R X n :=
  Submodule.Quotient.mk (Finsupp.single D 1)

theorem satisfiesFourTerm_ofDiagram :
    SatisfiesFourTerm (ofDiagram R : ChordDiagram X n → FramedChordSpace R X n) := fun T => by
  simp only [ofDiagram, ← Submodule.mkQ_apply, ← map_sub, ← map_sum]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨T, rfl⟩)

variable {R}

theorem fourTermSubmodule_le_ker {f : ChordDiagram X n → M} (hf : SatisfiesFourTerm f) :
    fourTermSubmodule R X n ≤ LinearMap.ker (Finsupp.linearCombination R f) :=
  Submodule.span_le.2 fun _ ⟨T, hT⟩ => by
    simpa [← hT, fourTerm, smul_sub] using hf T

/-- The linear map on the space of framed diagrams given by its values on the diagrams. -/
def lift (f : ChordDiagram X n → M) (hf : SatisfiesFourTerm f) :
    FramedChordSpace R X n →ₗ[R] M :=
  Submodule.liftQ _ (Finsupp.linearCombination R f) (fourTermSubmodule_le_ker hf)

@[simp] theorem lift_ofDiagram (f : ChordDiagram X n → M) (hf : SatisfiesFourTerm f)
    (D : ChordDiagram X n) : lift f hf (ofDiagram R D) = f D := by
  simp [lift, ofDiagram]

@[ext high] theorem linearMap_ext {f g : FramedChordSpace R X n →ₗ[R] M}
    (h : ∀ D, f (ofDiagram R D) = g (ofDiagram R D)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (h D))

theorem span_range_ofDiagram :
    Submodule.span R (Set.range (ofDiagram R : ChordDiagram X n → _)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  clear * - x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => exact Submodule.Quotient.mk_add (p := fourTermSubmodule R X n) ▸ add_mem hx hy
  | single D r =>
    rw [show Finsupp.single D r = r • Finsupp.single D (1 : R) by simp, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

/-- To prove a property of all framed chord diagram classes it is enough that it holds for the
classes of diagrams and is preserved by linear combinations. -/
theorem induction_on {P : FramedChordSpace R X n → Prop} (x : FramedChordSpace R X n)
    (diagram : ∀ D, P (ofDiagram R D)) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) (x), P x → P (r • x)) : P x := by
  have hx : x ∈ Submodule.span R (Set.range (ofDiagram R : ChordDiagram X n → _)) := by
    simp [span_range_ofDiagram]
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨D, rfl⟩ := hy; exact diagram D
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => exact smul r x hx

end FramedChordSpace

namespace ChordSpace

/-- The class of a chord diagram modulo the four-term and one-term relations.

-/
def ofDiagram (D : ChordDiagram X n) : ChordSpace R X n :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The quotient map from framed to unframed chord diagrams. -/
def ofFramed : FramedChordSpace R X n →ₗ[R] ChordSpace R X n :=
  Submodule.factor (le_sup_left (b := oneTermSubmodule R X n))

@[simp] theorem ofFramed_ofDiagram (D : ChordDiagram X n) :
    ofFramed R (FramedChordSpace.ofDiagram R D) = ofDiagram R D := rfl

theorem ofFramed_surjective : Function.Surjective (ofFramed R : _ → ChordSpace R X n) :=
  Submodule.factor_surjective le_sup_left

theorem satisfiesFourTerm_ofDiagram :
    SatisfiesFourTerm (ofDiagram R : ChordDiagram X n → ChordSpace R X n) := fun T => by
  simpa only [map_sum, map_sub, ofFramed_ofDiagram, map_zero] using
    congrArg (ofFramed R) (FramedChordSpace.satisfiesFourTerm_ofDiagram R T)

theorem satisfiesOneTerm_ofDiagram :
    SatisfiesOneTerm (ofDiagram R : ChordDiagram X n → ChordSpace R X n) := fun D hD =>
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨D, hD, rfl⟩))

variable {R}

theorem relations_le_ker {f : ChordDiagram X n → M} (hf : SatisfiesFourTerm f)
    (hf' : SatisfiesOneTerm f) :
    fourTermSubmodule R X n ⊔ oneTermSubmodule R X n ≤
      LinearMap.ker (Finsupp.linearCombination R f) :=
  sup_le (FramedChordSpace.fourTermSubmodule_le_ker hf)
    (Submodule.span_le.2 fun _ ⟨D, hD, hx⟩ => by simp [← hx, hf' D hD])

/-- The linear map on the space of unframed diagrams given by its values on the diagrams. -/
def lift (f : ChordDiagram X n → M) (hf : SatisfiesFourTerm f)
    (hf' : SatisfiesOneTerm f) : ChordSpace R X n →ₗ[R] M :=
  Submodule.liftQ _ (Finsupp.linearCombination R f) (relations_le_ker hf hf')

@[simp] theorem lift_ofDiagram (f : ChordDiagram X n → M) (hf : SatisfiesFourTerm f)
    (hf' : SatisfiesOneTerm f) (D : ChordDiagram X n) :
    lift f hf hf' (ofDiagram R D) = f D := by
  simp [lift, ofDiagram]

@[ext high] theorem linearMap_ext {f g : ChordSpace R X n →ₗ[R] M}
    (h : ∀ D, f (ofDiagram R D) = g (ofDiagram R D)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (h D))

end ChordSpace

end Canon.FiniteType
