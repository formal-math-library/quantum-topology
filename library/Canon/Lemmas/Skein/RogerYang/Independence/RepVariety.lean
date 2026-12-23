/-
Polynomial functions on the relative representations of a punctured surface.
-/
import Canon.CharacterVariety.InvariantRing
import Canon.Lemmas.Skein.RogerYang.Independence.RelativeCone
import Canon.Lemmas.Skein.RogerYang.Independence.RelativeLine
import Canon.Lemmas.Surface.SurfaceRelator

/-!
# Polynomial functions on the relative representations

Let `ψ` identify a group `Γ` with the free group on `a_i`, `b_i` (`i < g`) and `p_j` (`j < m`), as
for the fundamental group of a surface of genus `g` with `m + 1` punctures.  The slice consists of
the representations of `Γ` in `SL₂ℂ` in which all the `p_j` and the word `∏ [a_i, b_i] ∏ p_j` have
trace `-2`.  Of two polynomial functions with product zero on the slice, the first is zero as soon
as the second is not and takes equal values at representations of the slice that differ by signs.

Route: in coordinates the slice is the zero set of one irreducible equation, a quadratic form in
the last `b_i` (`RelativeQuadric`, `RelativeCone`), or in genus zero one of degree one in the
scale of a parabolic (`RelativeLine`).

## Main results

* `eq_zero_of_mul_eq_zero_of_mem_sliceReps`: the statement above.
-/

open Matrix MvPolynomial
open scoped commutatorElement MatrixGroups
open CharacterVariety (coordinateRing)

namespace Skein.RogerYang.RelativeVariety

/-- The free generators `a_i`, `b_i` and `p_j`. -/
abbrev SurfaceGen (g m : ℕ) := (Fin g ⊕ Fin g) ⊕ Fin m

variable {g m : ℕ}

/-- The word `∏ [a_i, b_i] ∏ p_j` in the matrices `ρ`. -/
def lastWord {G : Type*} [Group G] (ρ : SurfaceGen g m → G) : G :=
  (List.ofFn fun i => ⁅ρ (.inl (.inl i)), ρ (.inl (.inr i))⁆).prod *
    (List.ofFn fun j => ρ (.inr j)).prod

/-- The tuples in which the `p_j` and the last word have trace `-2`. -/
def sliceTuples (g m : ℕ) : Set (SurfaceGen g m → SL(2, ℂ)) :=
  {ρ | (∀ j, Matrix.trace (ρ (.inr j)).1 = -2) ∧ Matrix.trace (lastWord ρ).1 = -2}

/-- The matrix entries of a tuple. -/
def entryVal {α : Type*} (ρ : α → SL(2, ℂ)) : α × Fin 2 × Fin 2 → ℂ :=
  fun p => (ρ p.1).1 p.2.1 p.2.2

/-- Evaluating a composite polynomial. -/
theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ)
    (y : τ → ℂ) : eval y (aeval f p) = eval (fun i => eval y (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]

section PositiveGenus

variable {l : ℕ}

/-- The matrix entries of a tuple in positive genus, by the parameters and the last matrix. -/
def handleEntry {S : Type*} [CommRing S] (v : Fin 4 → S) (x : HandleParam m l → S) :
    SurfaceGen (m + 1) l × Fin 2 × Fin 2 → S
  | (.inl (.inl i), a, b) => (handleA x i).1 a b
  | (.inl (.inr i), a, b) =>
      (Fin.lastCases (motive := fun _ => Matrix (Fin 2) (Fin 2) S) (matOfVec v)
        (fun i => (handleB x i).1) i) a b
  | (.inr j, a, b) => (handleP x j).1 a b

/-- Ring homomorphisms respect the entries. -/
theorem map_handleEntry {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin 4 → R)
    (x : HandleParam m l → R) (p : SurfaceGen (m + 1) l × Fin 2 × Fin 2) :
    f (handleEntry v x p) = handleEntry (f ∘ v) (f ∘ x) p := by
  obtain ⟨(i | i) | j, a, b⟩ := p
  · exact congrArg (fun L : SpecialLinearGroup (Fin 2) S => L.1 a b) (map_handleA f x i)
  · induction i using Fin.lastCases with
    | last => fin_cases a <;> fin_cases b <;> simp [handleEntry, matOfVec]
    | cast i =>
      simp only [handleEntry, Fin.lastCases_castSucc]
      exact congrArg (fun L : SpecialLinearGroup (Fin 2) S => L.1 a b) (map_handleB f x i)
  · exact congrArg (fun L : SpecialLinearGroup (Fin 2) S => L.1 a b) (map_handleP f x j)

/-- The matrix of a point with determinant one. -/
def pointMatrix (y : Fin 4 ⊕ HandleParam m l → ℂ) (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    SL(2, ℂ) :=
  ⟨_, hy⟩

/-- The coordinates of `pointMatrix`. -/
theorem coe_pointMatrix (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    (pointMatrix y hy : Matrix (Fin 2) (Fin 2) ℂ) = matOfVec (y ∘ Sum.inl) := rfl

/-- The tuple of a point with determinant one. -/
def handleTuple (y : Fin 4 ⊕ HandleParam m l → ℂ) (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    SurfaceGen (m + 1) l → SL(2, ℂ)
  | .inl (.inl i) => handleA (y ∘ Sum.inr) i
  | .inl (.inr i) => Fin.lastCases (motive := fun _ => SL(2, ℂ)) (pointMatrix y hy)
      (handleB (y ∘ Sum.inr)) i
  | .inr j => handleP (y ∘ Sum.inr) j

/-- The last `b` of `handleTuple` is the matrix of the point. -/
theorem handleTuple_last (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    handleTuple y hy (.inl (.inr (Fin.last m))) = pointMatrix y hy :=
  Fin.lastCases_last (motive := fun _ => SL(2, ℂ))

/-- The other `b` of `handleTuple` come from the parameters. -/
theorem handleTuple_castSucc (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) (i : Fin m) :
    handleTuple y hy (.inl (.inr i.castSucc)) = handleB (y ∘ Sum.inr) i :=
  Fin.lastCases_castSucc (motive := fun _ => SL(2, ℂ)) i

/-- The entries of `handleTuple`. -/
theorem entryVal_handleTuple (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    entryVal (handleTuple y hy) = handleEntry (y ∘ Sum.inl) (y ∘ Sum.inr) := by
  funext ⟨i, a, b⟩
  rcases i with (i | i) | j
  · rfl
  · induction i using Fin.lastCases with
    | last =>
      simp only [entryVal, handleTuple_last, handleEntry, Fin.lastCases_last, coe_pointMatrix]
    | cast i => simp only [entryVal, handleTuple_castSucc, handleEntry, Fin.lastCases_castSucc]
  · rfl

/-- A point of determinant one gives a tuple of the slice exactly on the zero set. -/
theorem handleTuple_mem_sliceTuples_iff (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    handleTuple y hy ∈ sliceTuples (m + 1) l ↔ eval y (handleEquation m l) = 0 := by
  have hc : ∀ i : Fin m, handleTuple y hy (.inl (.inl i.castSucc)) =
      handleA (y ∘ Sum.inr) i.castSucc := fun _ => rfl
  have hw : lastWord (handleTuple y hy) =
      (List.ofFn fun i => ⁅handleA (y ∘ Sum.inr) i.castSucc, handleB (y ∘ Sum.inr) i⁆).prod *
        ⁅handleA (y ∘ Sum.inr) (Fin.last m), (pointMatrix y hy)⁆ *
          (List.ofFn (handleP (y ∘ Sum.inr))).prod := by
    rw [lastWord, List.ofFn_succ', List.prod_concat]
    simp only [hc, handleTuple_castSucc, handleTuple_last]
    rfl
  have ht : Matrix.trace (lastWord (handleTuple y hy)).1 =
      Matrix.trace (handlePrefix (y ∘ Sum.inr) *
        ⁅handleA (y ∘ Sum.inr) (Fin.last m), (pointMatrix y hy)⁆).1 := by
    rw [hw, handlePrefix]
    simp only [SpecialLinearGroup.coe_mul]
    rw [trace_mul_comm, Matrix.mul_assoc]
  have he : eval y (handleEquation m l) = Matrix.trace (lastWord (handleTuple y hy)).1 + 2 := by
    rw [eval_handleEquation, ht]
    exact commForm_coe (handlePrefix (y ∘ Sum.inr)) (handleA (y ∘ Sum.inr) (Fin.last m))
      (pointMatrix y hy)
  refine ⟨fun h => by rw [he, h.2]; norm_num, fun h => ⟨fun j => trace_negUnipotent _ _, ?_⟩⟩
  rw [he] at h
  linear_combination h

/-- Negating the matrix negates the last `b`. -/
theorem handleTuple_negMatrix (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (hy : det (matOfVec (y ∘ Sum.inl)) = 1) (hy' : det (matOfVec (negMatrix y ∘ Sum.inl)) = 1) :
    handleTuple (negMatrix y) hy' =
      Function.update (handleTuple y hy) (.inl (.inr (Fin.last m)))
        (-handleTuple y hy (.inl (.inr (Fin.last m)))) := by
  have hr : negMatrix y ∘ Sum.inr = y ∘ Sum.inr := rfl
  funext i
  rcases i with (i | i) | j
  · rw [Function.update_of_ne (by simp)]
    show handleA (negMatrix y ∘ Sum.inr) i = handleA (y ∘ Sum.inr) i
    rw [hr]
  · induction i using Fin.lastCases with
    | last =>
      rw [Function.update_self]
      apply Subtype.ext
      ext a b
      rw [handleTuple_last, handleTuple_last, SpecialLinearGroup.coe_neg, coe_pointMatrix,
        coe_pointMatrix]
      fin_cases a <;> fin_cases b <;> simp [negMatrix, matOfVec]
    | cast i =>
      rw [Function.update_of_ne (by simp [Fin.castSucc_ne_last])]
      rw [handleTuple_castSucc, handleTuple_castSucc, hr]
  · rw [Function.update_of_ne (by simp)]
    show handleP (negMatrix y ∘ Sum.inr) j = handleP (y ∘ Sum.inr) j
    rw [hr]

/-- Every tuple of the slice comes from the normalised zero set. -/
theorem exists_handleTuple_eq {ρ : SurfaceGen (m + 1) l → SL(2, ℂ)}
    (hρ : ρ ∈ sliceTuples (m + 1) l) :
    ∃ (y : Fin 4 ⊕ HandleParam m l → ℂ) (hy : det (matOfVec (y ∘ Sum.inl)) = 1),
      y ∈ normalisedZeros m l ∧ handleTuple y hy = ρ := by
  choose va hva using fun i => exists_fourElementary_eq (ρ (.inl (.inl i)))
  choose vb hvb using fun i : Fin m => exists_fourElementary_eq (ρ (.inl (.inr i.castSucc)))
  choose u hu using fun j => exists_negUnipotent_eq (ρ (.inr j)) (hρ.1 j)
  set B := ρ (.inl (.inr (Fin.last m))) with hB
  let y : Fin 4 ⊕ HandleParam m l → ℂ := Sum.elim ![B.1 0 0, B.1 0 1, B.1 1 0, B.1 1 1]
    (Sum.elim (fun p => va p.1 p.2) (Sum.elim (fun p => vb p.1 p.2) fun p => u p.1 p.2))
  have hm : matOfVec (y ∘ Sum.inl) = B.1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [y, matOfVec]
  have hy : det (matOfVec (y ∘ Sum.inl)) = 1 := by rw [hm]; exact B.2
  have he : handleTuple y hy = ρ := by
    funext i
    rcases i with (i | i) | j
    · exact hva i
    · induction i using Fin.lastCases with
      | last => rw [handleTuple_last]; exact Subtype.ext hm
      | cast i => rw [handleTuple_castSucc]; exact hvb i
    · exact hu j
  exact ⟨y, hy, ⟨(handleTuple_mem_sliceTuples_iff y hy).1 (he ▸ hρ), hy⟩, he⟩

/-- Positive genus, in coordinates. -/
theorem eval_eq_zero_of_handle (pf pG : MvPolynomial (SurfaceGen (m + 1) l × Fin 2 × Fin 2) ℂ)
    (heven : ∀ ρ ∈ sliceTuples (m + 1) l,
      eval (entryVal (Function.update ρ (.inl (.inr (Fin.last m)))
        (-ρ (.inl (.inr (Fin.last m)))))) pG = eval (entryVal ρ) pG)
    (h : ∀ ρ ∈ sliceTuples (m + 1) l, eval (entryVal ρ) pf * eval (entryVal ρ) pG = 0)
    {ρ₀ : SurfaceGen (m + 1) l → SL(2, ℂ)} (hρ₀ : ρ₀ ∈ sliceTuples (m + 1) l)
    (hne : eval (entryVal ρ₀) pG ≠ 0) :
    ∀ ρ ∈ sliceTuples (m + 1) l, eval (entryVal ρ) pf = 0 := by
  set cmp : MvPolynomial (SurfaceGen (m + 1) l × Fin 2 × Fin 2) ℂ →ₐ[ℂ]
      MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ :=
    aeval (handleEntry (fun i => X (.inl i)) (fun i => X (.inr i))) with hcmp
  have hval : ∀ p y (hy : det (matOfVec (y ∘ Sum.inl)) = 1),
      eval y (cmp p) = eval (entryVal (handleTuple y hy)) p := by
    intro p y hy
    rw [hcmp, eval_aeval_eq, entryVal_handleTuple]
    refine congrArg (fun f => eval f p) (funext fun q => ?_)
    rw [map_handleEntry]
    congr 1 <;> funext i <;> simp
  set tau : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ →ₐ[ℂ]
      MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ :=
    aeval (Sum.elim (fun i => -X (.inl i)) fun i => X (.inr i)) with htau
  have htv : ∀ p y, eval y (tau p) = eval (negMatrix y) p := by
    intro p y
    rw [htau, eval_aeval_eq]
    refine congrArg (fun f => eval f p) (funext fun i => ?_)
    cases i <;> simp [negMatrix]
  have hnn : ∀ y : Fin 4 ⊕ HandleParam m l → ℂ, negMatrix (negMatrix y) = y := fun y => by
    funext i; cases i <;> simp [negMatrix]
  have hZ : ∀ y ∈ normalisedZeros m l, negMatrix y ∈ normalisedZeros m l := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [show negMatrix y = Sum.elim ((-1 : ℂ) • (y ∘ Sum.inl)) (y ∘ Sum.inr) by
        simp [negMatrix], eval_handleEquation_smul, hy.1, mul_zero]
    · rw [← hy.2]
      simp [negMatrix, matOfVec, det_fin_two]
  have hG : ∀ y ∈ normalisedZeros m l, eval (negMatrix y) (cmp pG) = eval y (cmp pG) := by
    intro y hy
    rw [hval pG _ (hZ y hy).2, hval pG _ hy.2, handleTuple_negMatrix y hy.2]
    exact heven _ ((handleTuple_mem_sliceTuples_iff y hy.2).2 hy.1)
  have hprod : ∀ y ∈ normalisedZeros m l, eval y (cmp pf) * eval y (cmp pG) = 0 := by
    intro y hy
    rw [hval pf _ hy.2, hval pG _ hy.2]
    exact h _ ((handleTuple_mem_sliceTuples_iff y hy.2).2 hy.1)
  have hprod' : ∀ y ∈ normalisedZeros m l,
      eval (negMatrix y) (cmp pf) * eval y (cmp pG) = 0 := by
    intro y hy
    rw [← hG y hy]
    exact hprod _ (hZ y hy)
  obtain ⟨y₀, hy₀, hy₀Z, he₀⟩ := exists_handleTuple_eq hρ₀
  have hne' : eval y₀ (cmp pG) ≠ 0 := by rwa [hval pG _ hy₀, he₀]
  have hsum : ∀ y ∈ normalisedZeros m l, eval y (cmp pf + tau (cmp pf)) = 0 := by
    refine eq_zero_on_normalised (fun y _ => ?_) hG (fun y hy => ?_) hy₀Z hne'
    · rw [map_add, map_add, htv, htv, hnn, add_comm]
    · rw [map_add, htv, add_mul, hprod y hy, hprod' y hy, add_zero]
  have hdiff : ∀ y ∈ normalisedZeros m l, eval y ((cmp pf - tau (cmp pf)) ^ 2) = 0 := by
    refine eq_zero_on_normalised (fun y _ => ?_) hG (fun y hy => ?_) hy₀Z hne'
    · simp only [map_pow, map_sub, htv, hnn]
      ring
    · simp only [map_pow, map_sub, htv]
      linear_combination (eval y (cmp pf) - eval (negMatrix y) (cmp pf)) *
        (hprod y hy) - (eval y (cmp pf) - eval (negMatrix y) (cmp pf)) * hprod' y hy
  intro ρ hρ
  obtain ⟨y, hy, hyZ, rfl⟩ := exists_handleTuple_eq hρ
  rw [← hval pf y hy]
  have h1 := hsum y hyZ
  have h2 := hdiff y hyZ
  simp only [map_pow, map_sub, map_add, htv] at h1 h2
  linear_combination h1 / 2 + (pow_eq_zero_iff two_ne_zero).1 h2 / 2

end PositiveGenus

section GenusZero

variable {k : ℕ}

/-- The parabolics of a tuple in genus zero, by the parameters. -/
def sphereTuple {S : Type*} [CommRing S] (x : SphereParam k → S) :
    SurfaceGen 0 (k + 2) → SpecialLinearGroup (Fin 2) S
  | .inl (.inl i) => i.elim0
  | .inl (.inr i) => i.elim0
  | .inr j => Fin.cases (motive := fun _ => SpecialLinearGroup (Fin 2) S)
      (negUnipotent (x none) (sphereVec x 0)) (fun i => negUnipotent 1 (sphereVec x i.succ)) j

/-- Ring homomorphisms respect `sphereTuple`. -/
theorem map_sphereTuple {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : SphereParam k → R) (i : SurfaceGen 0 (k + 2)) :
    SpecialLinearGroup.map f (sphereTuple x i) = sphereTuple (f ∘ x) i := by
  rcases i with (i | i) | j
  · exact i.elim0
  · exact i.elim0
  · induction j using Fin.cases <;> simp [sphereTuple, map_negUnipotent] <;> rfl

/-- The parameters give a tuple of the slice exactly on the zero set. -/
theorem sphereTuple_mem_sliceTuples_iff (y : SphereParam k → ℂ) :
    sphereTuple y ∈ sliceTuples 0 (k + 2) ↔ eval y (sphereEquation k) = 0 := by
  have hw : lastWord (sphereTuple y) =
      negUnipotent (y none) (sphereVec y 0) * sphereTail y := by
    simp [lastWord, sphereTuple, sphereTail, List.ofFn_succ]
  have he : eval y (sphereEquation k) = Matrix.trace (lastWord (sphereTuple y)).1 + 2 := by
    rw [eval_sphereEquation, hw]
  refine ⟨fun h => by rw [he, h.2]; norm_num, fun h => ⟨fun j => ?_, ?_⟩⟩
  · induction j using Fin.cases <;> simp [sphereTuple, trace_negUnipotent]
  · rw [he] at h
    linear_combination h

/-- Every tuple of the slice in genus zero has parameters. -/
theorem exists_sphereTuple_eq {ρ : SurfaceGen 0 (k + 2) → SL(2, ℂ)}
    (hρ : ρ ∈ sliceTuples 0 (k + 2)) :
    ∃ y : SphereParam k → ℂ, eval y (sphereEquation k) = 0 ∧ sphereTuple y = ρ := by
  choose u hu using fun j => exists_negUnipotent_eq (ρ (.inr j)) (hρ.1 j)
  let y : SphereParam k → ℂ := fun i => match i with
    | none => 1
    | some (j, c) => u j c
  have he : sphereTuple y = ρ := by
    funext i
    rcases i with (i | i) | j
    · exact i.elim0
    · exact i.elim0
    · induction j using Fin.cases with
      | zero => exact hu 0
      | succ i => exact hu i.succ
  exact ⟨y, (sphereTuple_mem_sliceTuples_iff y).1 (he ▸ hρ), he⟩

/-- Genus zero, in coordinates. -/
theorem eval_eq_zero_of_sphere (pf pG : MvPolynomial (SurfaceGen 0 (k + 2) × Fin 2 × Fin 2) ℂ)
    (h : ∀ ρ ∈ sliceTuples 0 (k + 2), eval (entryVal ρ) pf * eval (entryVal ρ) pG = 0)
    {ρ₀ : SurfaceGen 0 (k + 2) → SL(2, ℂ)} (hρ₀ : ρ₀ ∈ sliceTuples 0 (k + 2))
    (hne : eval (entryVal ρ₀) pG ≠ 0) :
    ∀ ρ ∈ sliceTuples 0 (k + 2), eval (entryVal ρ) pf = 0 := by
  set cmp : MvPolynomial (SurfaceGen 0 (k + 2) × Fin 2 × Fin 2) ℂ →ₐ[ℂ]
      MvPolynomial (SphereParam k) ℂ :=
    aeval fun p => (sphereTuple X p.1).1 p.2.1 p.2.2 with hcmp
  have hval : ∀ p y, eval y (cmp p) = eval (entryVal (sphereTuple y)) p := by
    intro p y
    rw [hcmp, eval_aeval_eq]
    refine congrArg (fun f => eval f p) (funext fun q => ?_)
    have hy : eval y ∘ (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) = y := by
      funext i; simp
    have := congrArg (fun L : SL(2, ℂ) => L.1 q.2.1 q.2.2) (map_sphereTuple (eval y) X q.1)
    rw [hy] at this
    exact this
  have hdvd : sphereEquation k ∣ cmp pf * cmp pG := by
    refine dvd_of_prime_of_forall_eval_eq_zero (irreducible_sphereEquation k).prime fun y hy => ?_
    rw [map_mul, hval, hval]
    exact h _ ((sphereTuple_mem_sliceTuples_iff y).2 hy)
  rcases (irreducible_sphereEquation k).prime.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · intro ρ hρ
    obtain ⟨y, hy, rfl⟩ := exists_sphereTuple_eq hρ
    rw [← hval, hq, map_mul, hy, zero_mul]
  · obtain ⟨y, hy, rfl⟩ := exists_sphereTuple_eq hρ₀
    exact absurd (by rw [← hval, hq, map_mul, hy, zero_mul]) hne

end GenusZero

/-- In coordinates: of two polynomial functions with product zero on the slice, the second even in
every `b_i` and not zero, the first is zero. -/
theorem eval_eq_zero_of_mul_eq_zero (hgm : 1 < 2 * g + m)
    (pf pG : MvPolynomial (SurfaceGen g m × Fin 2 × Fin 2) ℂ)
    (heven : ∀ ρ ∈ sliceTuples g m, ∀ i : Fin g,
      eval (entryVal (Function.update ρ (.inl (.inr i)) (-ρ (.inl (.inr i))))) pG =
        eval (entryVal ρ) pG)
    (h : ∀ ρ ∈ sliceTuples g m, eval (entryVal ρ) pf * eval (entryVal ρ) pG = 0)
    {ρ₀ : SurfaceGen g m → SL(2, ℂ)} (hρ₀ : ρ₀ ∈ sliceTuples g m)
    (hne : eval (entryVal ρ₀) pG ≠ 0) :
    ∀ ρ ∈ sliceTuples g m, eval (entryVal ρ) pf = 0 := by
  rcases g with _ | g
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    exact eval_eq_zero_of_sphere pf pG h hρ₀ hne
  · exact eval_eq_zero_of_handle pf pG (fun ρ hρ => heven ρ hρ _) h hρ₀ hne

section Group

variable {Γ : Type*} [Group Γ]

/-- The representations of `Γ` with all the `p_j` and the last word of trace `-2`. -/
def sliceReps (ψ : Γ ≃* FreeGroup (SurfaceGen g m)) : Set (Γ →* SL(2, ℂ)) :=
  {r | (∀ j, Matrix.trace (r (ψ.symm (FreeGroup.of (.inr j)))).1 = -2) ∧
    Matrix.trace (r (ψ.symm (FreeGroup.map Sum.inl (Surface.surfaceRelator g) *
      (List.ofFn fun j => FreeGroup.of (Sum.inr j)).prod))).1 = -2}

/-- Every word has entries polynomial in those of the generators. -/
theorem exists_polynomial_lift {α : Type*} (w : FreeGroup α) :
    ∃ Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) ℂ),
      ∀ ρ : α → SL(2, ℂ), (FreeGroup.lift ρ w).1 = Q.map (eval (entryVal ρ)) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, fun ρ => by simp⟩
  | of x => exact ⟨Matrix.of fun a b => X (x, a, b), fun ρ => by ext a b; simp [entryVal]⟩
  | inv_of x hx =>
    obtain ⟨Q, hQ⟩ := hx
    refine ⟨adjugate Q, fun ρ => ?_⟩
    rw [map_inv, SpecialLinearGroup.coe_inv, hQ, ← RingHom.mapMatrix_apply,
      ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨Q₁, hQ₁⟩ := h₁
    obtain ⟨Q₂, hQ₂⟩ := h₂
    exact ⟨Q₁ * Q₂, fun ρ => by
      rw [map_mul, SpecialLinearGroup.coe_mul, hQ₁, hQ₂, Matrix.map_mul]⟩

/-- A polynomial function on representations is polynomial in the entries of free generators. -/
theorem exists_polynomial_of_mem_coordinateRing {α : Type*} (ψ : Γ ≃* FreeGroup α)
    {f : (Γ →* SL(2, ℂ)) → ℂ} (hf : f ∈ coordinateRing Γ) :
    ∃ p : MvPolynomial (α × Fin 2 × Fin 2) ℂ,
      ∀ ρ : α → SL(2, ℂ), f ((FreeGroup.lift ρ).comp ψ.toMonoidHom) = eval (entryVal ρ) p := by
  choose Q hQ using fun γ : Γ => exists_polynomial_lift (ψ γ)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact ⟨Q q.1 q.2.1 q.2.2, fun ρ => by simp [hQ]⟩
  | algebraMap c => exact ⟨C c, fun ρ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun ρ => by rw [Pi.add_apply, hp, hq, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun ρ => by rw [Pi.mul_apply, hp, hq, map_mul]⟩

/-- Changing the sign of a generator changes each word at most by a sign. -/
theorem lift_update_neg {α : Type*} [DecidableEq α] (ρ : α → SL(2, ℂ)) (i : α) (w : FreeGroup α) :
    FreeGroup.lift (Function.update ρ i (-ρ i)) w = FreeGroup.lift ρ w ∨
      FreeGroup.lift (Function.update ρ i (-ρ i)) w = -FreeGroup.lift ρ w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => by_cases hx : x = i <;> simp [hx]
  | inv_of x hx =>
    rcases hx with e | e <;> rw [map_inv, map_inv, e]
    · exact Or.inl rfl
    · exact Or.inr (inv_neg ..)
  | mul w₁ w₂ h₁ h₂ =>
    rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂ <;> rw [map_mul, map_mul, e₁, e₂] <;> simp

/-- The tuple of a representation lies in the slice exactly when the representation does. -/
theorem mem_sliceTuples_iff (ψ : Γ ≃* FreeGroup (SurfaceGen g m))
    (ρ : SurfaceGen g m → SL(2, ℂ)) :
    (FreeGroup.lift ρ).comp ψ.toMonoidHom ∈ sliceReps ψ ↔ ρ ∈ sliceTuples g m := by
  simp [sliceReps, sliceTuples, lastWord, Surface.surfaceRelator, map_list_prod, List.map_ofFn,
    Function.comp_def, commutatorElement_def]

/-- Changing the sign of a `b_i` keeps a tuple in the slice. -/
theorem update_neg_mem_sliceTuples {ρ : SurfaceGen g m → SL(2, ℂ)} (hρ : ρ ∈ sliceTuples g m)
    (i : Fin g) :
    Function.update ρ (.inl (.inr i)) (-ρ (.inl (.inr i))) ∈ sliceTuples g m := by
  have h : lastWord (Function.update ρ (.inl (.inr i)) (-ρ (.inl (.inr i)))) = lastWord ρ := by
    simp only [lastWord]
    congr 3
    · funext k
      by_cases hk : k = i
      · subst hk
        simp [commutatorElement_def]
      · simp [hk]
  refine ⟨fun j => ?_, by rw [h]; exact hρ.2⟩
  rw [Function.update_of_ne (by simp)]
  exact hρ.1 j

/-- **Polynomial functions on the slice.**  If `f G = 0` on the slice, `G` is not zero somewhere
on it and takes equal values at two representations of the slice that differ by signs, then `f`
is zero on the slice. -/
theorem eq_zero_of_mul_eq_zero_of_mem_sliceReps (ψ : Γ ≃* FreeGroup (SurfaceGen g m))
    (hgm : 1 < 2 * g + m) {f G : (Γ →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ coordinateRing Γ) (hG : G ∈ coordinateRing Γ)
    (heven : ∀ r ∈ sliceReps ψ, ∀ r' ∈ sliceReps ψ,
      (∀ γ, r' γ = r γ ∨ r' γ = -r γ) → G r' = G r)
    (h : ∀ r ∈ sliceReps ψ, f r * G r = 0) (hne : ∃ r ∈ sliceReps ψ, G r ≠ 0) :
    ∀ r ∈ sliceReps ψ, f r = 0 := by
  obtain ⟨pf, hpf⟩ := exists_polynomial_of_mem_coordinateRing ψ hf
  obtain ⟨pG, hpG⟩ := exists_polynomial_of_mem_coordinateRing ψ hG
  have hr : ∀ r : Γ →* SL(2, ℂ),
      (FreeGroup.lift fun x => r (ψ.symm (FreeGroup.of x))).comp ψ.toMonoidHom = r := by
    intro r
    have : FreeGroup.lift (fun x => r (ψ.symm (FreeGroup.of x))) = r.comp ψ.symm.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rw [this]
    ext γ : 1
    simp
  obtain ⟨r₀, hr₀, hne₀⟩ := hne
  intro r hmem
  rw [← hr r, hpf]
  refine eval_eq_zero_of_mul_eq_zero hgm pf pG (fun ρ hρ i => ?_) (fun ρ hρ => ?_)
    (ρ₀ := fun x => r₀ (ψ.symm (FreeGroup.of x))) ?_ ?_ _ ?_
  · rw [← hpG, ← hpG]
    exact heven _ ((mem_sliceTuples_iff ψ ρ).2 hρ) _
      ((mem_sliceTuples_iff ψ _).2 (update_neg_mem_sliceTuples hρ i))
      fun γ => lift_update_neg ρ (.inl (.inr i)) (ψ γ)
  · rw [← hpf, ← hpG]
    exact h _ ((mem_sliceTuples_iff ψ ρ).2 hρ)
  · exact (mem_sliceTuples_iff ψ _).1 (by rwa [hr])
  · rwa [← hpG, hr]
  · exact (mem_sliceTuples_iff ψ _).1 (by rwa [hr])

end Group

end Skein.RogerYang.RelativeVariety
