import Canon.Other.Proofs.Lemmas.Algebra.EigenInterpolation
import Canon.Other.Proofs.Lemmas.Algebra.LoopCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorProjection
import Mathlib.Algebra.FreeAlgebra

/-!
# The projection on a sector as a word

The letters of a word are the loop of the first of `N` places round a fixed strand, the exchanges
of neighbouring places and given operators at one place. The projection on a sector is written in
them once for all representations: a weight of the first places is cut out by interpolation in
their full loop, after the colours at these places.

## Main definitions

* `Canon.TwistLetter`, `Canon.TwistLetter.value`: the letters and their values.
* `Canon.prefixWord`: the interpolation projection on a weight of the first places.
* `Canon.WeightRepresentation.slotWord`, `Canon.WeightRepresentation.sectorWord`: the words of
  the projections on slots and on a sector.

## Main results

* `Canon.lift_prefixWord`, `Canon.WeightRepresentation.map_sectorWord`: evaluation.
* `Canon.WeightRepresentation.Summands.sectorProjection_eq_sectorWord`
-/

noncomputable section

open CategoryTheory

namespace Canon

/-- Letters on `N` places: the loop of the first round a fixed strand, the exchanges of the places
`i`, `i + 1`, and operators at one place. -/
inductive TwistLetter (N : ℕ) (U : Type)
  /-- The loop of the first place round the fixed strand. -/
  | loop
  /-- The exchange of the places `i`, `i + 1`. -/
  | pair (i : Fin (N - 1))
  /-- The operator `u` at the place `j`. -/
  | place (j : Fin N) (u : U)

namespace TwistLetter

variable {N : ℕ} {A : Type*}

/-- The value of a letter for given operators. -/
def value {U : Type} (l : A) (P : ℕ → A) (g : U → ℕ → A) : TwistLetter N U → A
  | loop => l
  | pair i => P i
  | place j u => g u j

variable {K : Type*} [CommSemiring K] {U : Type}

/-- The exchange of the places `i`, `i + 1` as a word, `1` out of range. -/
def freePair (K : Type*) [CommSemiring K] (N : ℕ) (U : Type) (i : ℕ) :
    FreeAlgebra K (TwistLetter N U) :=
  if h : i < N - 1 then FreeAlgebra.ι K (pair ⟨i, h⟩) else 1

/-- The operator `u` at the place `j` as a word, `1` out of range. -/
def freePlace (K : Type*) [CommSemiring K] (N : ℕ) (u : U) (j : ℕ) :
    FreeAlgebra K (TwistLetter N U) :=
  if h : j < N then FreeAlgebra.ι K (place ⟨j, h⟩ u) else 1

variable [Semiring A] [Algebra K A] {l : A} {P : ℕ → A} {g : U → ℕ → A}

/-- The value of an exchange. -/
theorem lift_freePair (hP : ∀ i, N - 1 ≤ i → P i = 1) (i : ℕ) :
    FreeAlgebra.lift K (value (N := N) l P g) (freePair K N U i) = P i := by
  rcases lt_or_ge i (N - 1) with h | h
  · simp [freePair, h, value]
  · simp [freePair, h.not_gt, hP i h]

/-- The value of an operator at one place. -/
theorem lift_freePlace (hg : ∀ u j, N ≤ j → g u j = 1) (u : U) (j : ℕ) :
    FreeAlgebra.lift K (value (N := N) l P g) (freePlace K N u j) = g u j := by
  rcases lt_or_ge j N with h | h
  · simp [freePlace, h, value]
  · simp [freePlace, h.not_gt, hg u j h]

end TwistLetter

section Prefix

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {W R : Type*} [Fintype R]

/-- The product of the colours `r` at the first `m` places. -/
def colourProduct (col : R → ℕ → A) {m : ℕ} (r : Fin m → R) : A :=
  (List.ofFn fun j : Fin m => col (r j) j).prod

open Classical in
/-- The interpolation projection on the label `ν` among `s m` of the first `m` places, by the
eigenvalues `θ` of their full loop for each choice of colours. -/
def prefixWord (s : ℕ → Finset W) (θ : ∀ m, (Fin m → R) → W → K) (l : A) (P : ℕ → A)
    (col : R → ℕ → A) (m : ℕ) (ν : W) : A :=
  if ν ∈ s m then interpolationProjection (s m) (θ m) (fullLoop l P m) (colourProduct col) ν else 0

/-- An algebra map carries the projection to that of the images. -/
theorem map_prefixWord (φ : A →ₐ[K] B) (s : ℕ → Finset W) (θ : ∀ m, (Fin m → R) → W → K) (l : A)
    (P : ℕ → A) (col : R → ℕ → A) (m : ℕ) (ν : W) :
    φ (prefixWord s θ l P col m ν) =
      prefixWord s θ (φ l) (fun i => φ (P i)) (fun r j => φ (col r j)) m ν := by
  classical
  simp only [prefixWord, apply_ite φ, map_zero, map_interpolationProjection, map_fullLoop,
    colourProduct, map_list_prod, List.map_ofFn, Function.comp_def]
  rfl

variable {N : ℕ} {U : Type} {g : U → ℕ → A} {l : A} {P : ℕ → A}

/-- The value of the projection written in the letters. -/
theorem lift_prefixWord (hP : ∀ i, N - 1 ≤ i → P i = 1) (hg : ∀ u j, N ≤ j → g u j = 1)
    (s : ℕ → Finset W) (θ : ∀ m, (Fin m → R) → W → K) (d : R → U) (m : ℕ) (ν : W) :
    FreeAlgebra.lift K (TwistLetter.value l P g)
        (prefixWord s θ (FreeAlgebra.ι K TwistLetter.loop) (TwistLetter.freePair K N U)
          (fun r j => TwistLetter.freePlace K N (d r) j) m ν) =
      prefixWord s θ l P (fun r j => g (d r) j) m ν := by
  rw [map_prefixWord]
  simp [TwistLetter.lift_freePair hP, TwistLetter.lift_freePlace hg, TwistLetter.value]

end Prefix

namespace WeightRepresentation

variable {I : Type} {K A B R : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- The word of a projection on slots: colours everywhere, weights of the first places where
given. -/
def slotWord (pfx : ℕ → (I → ℤ) → A) (col : R → ℕ → A) : List (R × Option (I → ℤ)) → A
  | [] => 1
  | (r, o) :: σ => o.elim 1 (fun ν => pfx (σ.length + 1) ν) * col r σ.length * slotWord pfx col σ

/-- An algebra map carries the word to that of the images. -/
theorem map_slotWord (φ : A →ₐ[K] B) (pfx : ℕ → (I → ℤ) → A) (col : R → ℕ → A) :
    ∀ σ : List (R × Option (I → ℤ)), φ (slotWord pfx col σ) =
      slotWord (fun m ν => φ (pfx m ν)) (fun r j => φ (col r j)) σ
  | [] => map_one φ
  | (r, o) :: σ => by
    cases o <;> simp [slotWord, map_slotWord φ pfx col σ]

open Classical in
/-- The word of the projection on a sector with tokens along `η`, in colours of highest weights
`wt`. -/
def sectorWord {R : Type} [Fintype R] (pfx : ℕ → (I → ℤ) → A) (col : R → ℕ → A)
    (wt : R → I → ℤ) (tok : I → R) (η : List I) (V : Set R) {m : ℕ} (colours : Fin m → I → ℤ)
    (μ : I → ℤ) : A :=
  pfx (η.length + m) ((η.map fun i => wt (tok i)).sum + μ) *
    ∑ r ∈ Finset.univ.filter (fun r : Fin m → R =>
      (∀ j, r j ∈ V) ∧ ((List.ofFn r).map wt).Perm (List.ofFn colours)),
      slotWord pfx col
        (Summands.cumulate ((η.map fun i => wt (tok i)).sum + μ)
            (η.map fun i => (tok i, wt (tok i))) ++
          ((List.ofFn r).map (fun s => (s, none)) ++
            Summands.cumulate 0 (η.map fun i => (tok i, wt (tok i)))))

/-- An algebra map carries the word to that of the images. -/
theorem map_sectorWord {R : Type} [Fintype R] (φ : A →ₐ[K] B) (pfx : ℕ → (I → ℤ) → A)
    (col : R → ℕ → A) (wt : R → I → ℤ) (tok : I → R) (η : List I) (V : Set R) {m : ℕ}
    (colours : Fin m → I → ℤ) (μ : I → ℤ) :
    φ (sectorWord pfx col wt tok η V colours μ) =
      sectorWord (fun m ν => φ (pfx m ν)) (fun r j => φ (col r j)) wt tok η V colours μ := by
  simp [sectorWord, map_slotWord]

namespace Summands

variable {k : Type*} [Field k] {q : kˣ} {D : CartanDatum I}
  {Z : WeightRepresentation D.weightLattice q} {R : Type} (S : Summands Z R)

/-- The projection on slots is the word in the weight projections and the colours. -/
theorem slotProjection_eq_slotWord (n : ℕ) : ∀ σ : List (R × Option (I → ℤ)),
    S.slotProjection n σ = slotWord (fun m ν => prefixProj Z m ν n)
      (fun r j => if h : j < n then (powerSingle (S.proj r ≫ S.incl r) n j h).toLinearMap else 1) σ
  | [] => rfl
  | (r, o) :: σ => by
    simp only [slotProjection, slotWord, slotProjection_eq_slotWord n σ]

/-- The projection on a sector is the word in the weight projections and the colours. -/
theorem sectorProjection_eq_sectorWord [Fintype R] (tok : I → R) (n : ℕ) (η : List I) (V : Set R)
    {m : ℕ} (colours : Fin m → I → ℤ) (μ : I → ℤ) :
    S.sectorProjection tok n η V colours μ = sectorWord (fun m ν => prefixProj Z m ν n)
      (fun r j => if h : j < n then (powerSingle (S.proj r ≫ S.incl r) n j h).toLinearMap else 1)
      S.wt tok η V colours μ := by
  simp only [sectorProjection, sectorWord, sectorSlots, slotProjection_eq_slotWord]

end Summands

end WeightRepresentation

end Canon

end
