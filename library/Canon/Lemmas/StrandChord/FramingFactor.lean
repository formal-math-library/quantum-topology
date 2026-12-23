/-
An element built from isolated chords that respects the hexagon relation and not the pentagon
relation.
-/
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The framing factor

Let `θ_i` be half the chord with both end points on the strand `i` of three strands and
`y = θ₀ θ₁ θ₂ (θ₀ - θ₂)`.  The exponential `E = exp y` is central, deleting any strand sends it
to `1`, its image under the exchange of the first and the last strand is its inverse, and
`E^{231} E = E^{213}`.  So multiplying an element by `E` keeps strong invertibility, skew symmetry
and the hexagon relation.  It does not keep the pentagon relation: on five strands, sending each
chord to `X` in power series, the two sides differ in degree four.

## Main definitions

* `StrandChord.CompletedChordAlgebra.framingCubic`: the element `y`.
* `StrandChord.CompletedChordAlgebra.framingFactor`: the element `E`.
-/

namespace StrandChord

namespace CompletedChordAlgebra

open Diagram GradedCompletion

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `θ₀ θ₁ θ₂ (θ₀ - θ₂)`, for `θ_i` half the chord with both end points on the strand `i`. -/
noncomputable def framingCubic : CompletedChordAlgebra R (Fin 3) :=
  halfChord R 0 0 * halfChord R 1 1 * halfChord R 2 2 * (halfChord R 0 0 - halfChord R 2 2)

/-- The exponential of `framingCubic`. -/
noncomputable def framingFactor : CompletedChordAlgebra R (Fin 3) :=
  GradedCompletion.exp (framingCubic R)

/-- A cabling map commutes with the exponential. -/
theorem pull_exp [Fintype κ] (f : κ → Option ι) (x : CompletedChordAlgebra R ι) :
    pull R f (GradedCompletion.exp x) = GradedCompletion.exp (pull R f x) :=
  GradedCompletion.map_exp _ _ _

theorem component_zero_framingCubic :
    component (ChordAlgebra.degreePart R (Fin 3)) 0 (framingCubic R) = 0 := by
  rw [framingCubic, component_zero_mul, component_zero_mul, component_zero_mul,
    component_zero_halfChord, zero_mul, zero_mul, zero_mul]

theorem framingCubic_mem_center :
    framingCubic R ∈ Subalgebra.center R (CompletedChordAlgebra R (Fin 3)) := by
  have h : ∀ i : Fin 3, halfChord R i i ∈ Subalgebra.center R _ := fun i =>
    Subalgebra.mem_center_iff.2 fun y => (commute_halfChord_self R i y).eq.symm
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (h 0) (h 1)) (h 2))
    (Subalgebra.sub_mem _ (h 0) (h 2))

/-- The framing factor is central. -/
theorem commute_framingFactor (x : CompletedChordAlgebra R (Fin 3)) :
    Commute (framingFactor R) x :=
  Subtype.ext <| by
    show (GradedCompletion.exp (framingCubic R) : PowerSeries (ChordAlgebra R (Fin 3))) *
        (x : PowerSeries (ChordAlgebra R (Fin 3))) =
        (x : PowerSeries (ChordAlgebra R (Fin 3))) * GradedCompletion.exp (framingCubic R)
    rw [coe_exp]
    exact commute_evalSeries_left
      (constantCoeff_coe_of_component_zero (component_zero_framingCubic R))
      (congrArg Subtype.val (Subalgebra.mem_center_iff.1 (framingCubic_mem_center R) x).symm)
      (PowerSeries.exp ℚ)

/-- Deleting a strand sends the framing factor to `1`. -/
theorem delete_framingFactor (i : Fin 3) : delete R i (framingFactor R) = 1 := by
  have hz : delete R i (halfChord R i i) = 0 := by
    unfold delete
    rw [pull_halfChord, Finset.filter_false_of_mem fun a _ h =>
      Fin.succAbove_ne i a (Option.some_injective _ h), Finset.sum_empty]
  have hy : delete R i (framingCubic R) = 0 := by
    fin_cases i <;> simp [framingCubic, map_mul] at hz ⊢ <;> simp [hz]
  exact (pull_exp R _ _).trans ((congrArg GradedCompletion.exp hy).trans
    GradedCompletion.exp_zero)

/-- A permutation of the strands moves an isolated chord with its strand. -/
theorem permute_halfChord_self (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permute R σ (halfChord R i i) = halfChord R (σ i) (σ i) := by
  unfold permute
  rw [pull_halfChord,
    show (Finset.univ.filter fun a => some (σ.symm a) = some i) = {σ i} by
      ext a; simp [Equiv.symm_apply_eq],
    Finset.sum_singleton, Finset.sum_singleton]

/-- The image of the framing factor under the exchange of the outer strands is its inverse. -/
theorem framingFactor_mul_permute :
    framingFactor R * permute R (Equiv.swap 0 2) (framingFactor R) = 1 := by
  have hy : permute R (Equiv.swap 0 2) (framingCubic R) = -framingCubic R := by
    simp only [framingCubic, map_mul, map_sub, permute_halfChord_self]
    have h : ∀ i : Fin 3, halfChord R i i ∈ Subalgebra.center R _ := fun i =>
      Subalgebra.mem_center_iff.2 fun y => (commute_halfChord_self R i y).eq.symm
    let z (i : Fin 3) : Subalgebra.center R (CompletedChordAlgebra R (Fin 3)) := ⟨_, h i⟩
    let _ : CommRing (Subalgebra.center R (CompletedChordAlgebra R (Fin 3))) :=
      { (Subalgebra.center R (CompletedChordAlgebra R (Fin 3))).toRing with
        mul_comm := fun a b => Subtype.ext (Subalgebra.mem_center_iff.1 b.2 a) }
    exact congrArg Subtype.val
      (show z 2 * z 1 * z 0 * (z 2 - z 0) = -(z 0 * z 1 * z 2 * (z 0 - z 2)) by ring)
  rw [framingFactor, show permute R (Equiv.swap 0 2) (GradedCompletion.exp (framingCubic R)) =
    GradedCompletion.exp (-framingCubic R) from
      (pull_exp R _ _).trans (congrArg GradedCompletion.exp hy),
    GradedCompletion.exp_mul_exp_neg (component_zero_framingCubic R)]

/-- `E^{231} E = E^{213}` for the framing factor `E`. -/
theorem permute_finRotate_framingFactor_mul :
    permute R (finRotate 3) (framingFactor R) * framingFactor R =
      permute R (Equiv.swap 0 1) (framingFactor R) := by
  have hy : permute R (finRotate 3) (framingCubic R) + framingCubic R =
      permute R (Equiv.swap 0 1) (framingCubic R) := by
    simp only [framingCubic, map_mul, map_sub, permute_halfChord_self]
    have h : ∀ i : Fin 3, halfChord R i i ∈ Subalgebra.center R _ := fun i =>
      Subalgebra.mem_center_iff.2 fun y => (commute_halfChord_self R i y).eq.symm
    let z (i : Fin 3) : Subalgebra.center R (CompletedChordAlgebra R (Fin 3)) := ⟨_, h i⟩
    let _ : CommRing (Subalgebra.center R (CompletedChordAlgebra R (Fin 3))) :=
      { (Subalgebra.center R (CompletedChordAlgebra R (Fin 3))).toRing with
        mul_comm := fun a b => Subtype.ext (Subalgebra.mem_center_iff.1 b.2 a) }
    exact congrArg Subtype.val
      (show z 1 * z 2 * z 0 * (z 1 - z 0) + z 0 * z 1 * z 2 * (z 0 - z 2) =
        z 1 * z 0 * z 2 * (z 1 - z 2) by ring)
  have e (σ : Equiv.Perm (Fin 3)) : permute R σ (framingFactor R) =
      GradedCompletion.exp (permute R σ (framingCubic R)) := pull_exp R _ _
  rw [e, e, ← hy, GradedCompletion.exp_add _ (component_zero_framingCubic R)
    (Subalgebra.mem_center_iff.1 (framingCubic_mem_center R) _)]
  · rfl
  · show component _ 0 (pull R _ (framingCubic R)) = 0
    rw [component_pull, component_zero_framingCubic, map_zero]

/-- A central element commutes past the hexagon relation: multiplying by the framing factor keeps
it. -/
theorem hexagon_mul_framingFactor {Φ P Q S : CompletedChordAlgebra R (Fin 3)}
    (h : permute R (finRotate 3) Φ * P * Φ = Q * permute R (Equiv.swap 0 1) Φ * S) :
    permute R (finRotate 3) (Φ * framingFactor R) * P * (Φ * framingFactor R) =
      Q * permute R (Equiv.swap 0 1) (Φ * framingFactor R) * S := by
  have hc : ∀ (σ : Equiv.Perm (Fin 3)) (x : CompletedChordAlgebra R (Fin 3)),
      Commute (permute R σ (framingFactor R)) x := fun σ x => by
    have hx : x = permute R σ (permute R σ⁻¹ x) := by
      unfold permute
      rw [pull_pull]
      convert (pull_some R x).symm using 3
      funext c
      simp [Equiv.Perm.inv_def]
    rw [hx]
    exact (commute_framingFactor R _).map (permute R σ)
  rw [map_mul, map_mul, ← permute_finRotate_framingFactor_mul]
  generalize permute R (finRotate 3) Φ = a at h ⊢
  generalize permute R (Equiv.swap 0 1) Φ = b at h ⊢
  have hA := hc (finRotate 3)
  generalize permute R (finRotate 3) (framingFactor R) = A at hA ⊢
  have hB := commute_framingFactor R
  generalize framingFactor R = B at hB ⊢
  calc a * A * P * (Φ * B) = a * (A * (P * Φ)) * B := by simp only [mul_assoc]
    _ = a * P * Φ * (A * B) := by rw [(hA _).eq]; simp only [mul_assoc]
    _ = Q * b * (S * (A * B)) := by rw [h]; simp only [mul_assoc]
    _ = Q * (b * (A * B)) * S := by
      rw [← (((hA S).mul_left (hB S))).eq]; simp only [mul_assoc]

/-- Skew symmetry is kept by the framing factor. -/
theorem mul_framingFactor_permute {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : Φ * permute R (Equiv.swap 0 2) Φ = 1) :
    Φ * framingFactor R * permute R (Equiv.swap 0 2) (Φ * framingFactor R) = 1 := by
  rw [map_mul, mul_assoc, ← mul_assoc (framingFactor R), (commute_framingFactor R _).eq,
    mul_assoc, framingFactor_mul_permute, mul_one, h]

/-- Skew symmetry on the other side is kept by the framing factor. -/
theorem permute_mul_framingFactor {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : permute R (Equiv.swap 0 2) Φ * Φ = 1) :
    permute R (Equiv.swap 0 2) (Φ * framingFactor R) * (Φ * framingFactor R) = 1 := by
  rw [map_mul, ← (commute_framingFactor R Φ).eq, mul_assoc,
    ← mul_assoc (permute R _ (framingFactor R)), ← (commute_framingFactor R _).eq,
    framingFactor_mul_permute, one_mul, h]

section Charge

/-- The power series of an element with every chord sent to `X`. -/
noncomputable def chargeSeries : CompletedChordAlgebra R ι →+* PowerSeries R :=
  (PowerSeries.map (ChordAlgebra.augmentation R ι).toRingHom).comp
    (GradedCompletion (ChordAlgebra.degreePart R ι)).val.toRingHom

omit [Algebra ℚ R] in
theorem coeff_chargeSeries (d : ℕ) (x : CompletedChordAlgebra R ι) :
    PowerSeries.coeff d (chargeSeries R x) =
      ChordAlgebra.augmentation R ι (component (ChordAlgebra.degreePart R ι) d x) :=
  PowerSeries.coeff_map _ d _

/-- Half a chord goes to `X / 2`. -/
theorem chargeSeries_halfChord (a b : ι) :
    chargeSeries R (halfChord R a b) =
      PowerSeries.C (algebraMap ℚ R 2⁻¹) * PowerSeries.X := by
  ext d
  rw [coeff_chargeSeries, component_halfChord, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp [ChordAlgebra.augmentation_of]

/-- On five strands the framing factor has, in degree four, a multiple given by the numbers of
copies of the three strands. -/
theorem coeff_chargeSeries_pull_framingFactor (f : Fin 5 → Option (Fin 3)) (n : Fin 3 → ℕ)
    (hn : ∀ i, (Finset.univ.filter fun a => f a = some i).card = n i) (d : ℕ) (hd : d ≤ 4) :
    PowerSeries.coeff d (chargeSeries R (pull R f (framingFactor R))) =
      if d = 0 then 1 else if d = 4 then algebraMap ℚ R ((2 : ℚ)⁻¹ ^ 4 *
        ((n 0) ^ 2 * (n 1) ^ 2 * (n 2) ^ 2 * ((n 0) ^ 2 - (n 2) ^ 2))) else 0 := by
  set a := algebraMap ℚ R ((2 : ℚ)⁻¹ ^ 4 *
        ((n 0) ^ 2 * (n 1) ^ 2 * (n 2) ^ 2 * ((n 0) ^ 2 - (n 2) ^ 2)))
  have hy : chargeSeries R (pull R f (framingCubic R)) =
      PowerSeries.C a * PowerSeries.X ^ 4 := by
    simp only [framingCubic, map_mul, map_sub, pull_halfChord, map_sum, chargeSeries_halfChord,
      Finset.sum_const, hn, nsmul_eq_mul, a, map_pow, map_natCast]
    ring
  have hp (m : ℕ) : PowerSeries.coeff d ((chargeSeries R (pull R f (framingCubic R))) ^ m) =
      if d = 4 * m then a ^ m else 0 := by
    rw [hy, mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [coeff_chargeSeries, framingFactor, show pull R f (GradedCompletion.exp (framingCubic R)) =
    GradedCompletion.exp (pull R f (framingCubic R)) from pull_exp R _ _,
    GradedCompletion.component_exp, map_sum]
  simp only [map_smul, ← coeff_chargeSeries, map_pow, hp]
  interval_cases d <;> simp [Finset.sum_range_succ]

/-- Multiplying by the framing factor does not keep the pentagon relation. -/
theorem not_pentagon_mul_framingFactor [Nontrivial R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ) :
    addStrand R 0 (Φ * framingFactor R) * double R 1 (Φ * framingFactor R) *
        addStrand R 3 (Φ * framingFactor R) ≠
      double R 2 (Φ * framingFactor R) * double R 0 (Φ * framingFactor R) := by
  intro h'
  let c : CompletedChordAlgebra R (Fin 4) →+* PowerSeries R :=
    (chargeSeries R).comp (double R (2 : Fin 4)).toRingHom
  have hc (f : Fin 4 → Option (Fin 3)) : c (pull R f (framingFactor R)) =
      chargeSeries R (pull R (fun b => (some ((2 : Fin 4).predAbove b)).bind f)
        (framingFactor R)) :=
    congrArg (chargeSeries R) (pull_pull R _ _ _)
  have hu (f : Fin 4 → Option (Fin 3)) : IsUnit (c (pull R f Φ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    show IsUnit (PowerSeries.coeff 0 (chargeSeries R (pull R _ (pull R f Φ))))
    rw [coeff_chargeSeries, component_pull, component_pull, h0, map_one, map_one, map_one]
    exact isUnit_one
  have e := congrArg c h
  have e' := congrArg c h'
  simp only [map_mul] at e e'
  have hE : c (addStrand R 0 (framingFactor R)) * c (double R 1 (framingFactor R)) *
      c (addStrand R 3 (framingFactor R)) =
      c (double R 2 (framingFactor R)) * c (double R 0 (framingFactor R)) := by
    refine ((hu _).mul (hu _)).mul_left_cancel
      (a := c (double R 2 Φ) * c (double R 0 Φ)) ?_
    linear_combination e' - (c (addStrand R 0 (framingFactor R)) *
      c (double R 1 (framingFactor R)) * c (addStrand R 3 (framingFactor R))) * e
  unfold addStrand double at hE
  rw [hc, hc, hc, hc, hc] at hE
  have v (f : Fin 5 → Option (Fin 3)) (n : Fin 3 → ℕ)
      (hn : ∀ i, (Finset.univ.filter fun a => f a = some i).card = n i) :=
    coeff_chargeSeries_pull_framingFactor R f n hn
  -- the five maps of strands, with the numbers of copies of the three strands
  have key : ∀ {a b a' b' : PowerSeries R} {x y : R},
      (∀ d ≤ 4, PowerSeries.coeff d a = if d = 0 then 1 else if d = 4 then x else 0) →
      (∀ d ≤ 4, PowerSeries.coeff d b = if d = 0 then 1 else if d = 4 then y else 0) →
      a * b = a' * b' → ∀ d ≤ 4, PowerSeries.coeff d (a' * b') =
        if d = 0 then 1 else if d = 4 then x + y else 0 := by
    intro a b a' b' x y ha hb hab d hd
    rw [← hab, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    interval_cases d <;> simp [Finset.sum_range_succ, ha, hb, add_comm]
  -- the maps of the five strands to the three, through the four
  let g : (Fin 4 → Option (Fin 3)) → Fin 5 → Option (Fin 3) :=
    fun f b => (some ((2 : Fin 4).predAbove b)).bind f
  have v₁ := key (v (g (Fin.insertNth 0 none fun a => some a)) ![1, 2, 1] (by decide))
    (v (g fun a => some ((1 : Fin 3).predAbove a)) ![1, 3, 1] (by decide)) rfl
  have v₂ := key v₁
    (v (g (Fin.insertNth 3 none fun a => some a)) ![1, 1, 2] (by decide)) hE 4 le_rfl
  have v₃ := key (v (g fun a => some ((2 : Fin 3).predAbove a)) ![1, 1, 3] (by decide))
    (v (g fun a => some ((0 : Fin 3).predAbove a)) ![2, 2, 1] (by decide)) rfl 4 le_rfl
  have h4 := v₂.symm.trans v₃
  simp only [if_neg (show (4 : ℕ) ≠ 0 by decide), if_true, ← map_add] at h4
  have h5 := (algebraMap ℚ R).injective h4
  simp only [show ∀ a b c : ℕ, ![a, b, c] 2 = c from fun _ _ _ => rfl] at h5
  norm_num at h5

end Charge

end CompletedChordAlgebra

end StrandChord
