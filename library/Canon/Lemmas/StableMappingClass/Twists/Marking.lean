/-
The branch points of the double cover in a free group.
-/
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.StableMappingClass.Twists.Words

/-!
# The marking of the surface by branch points

The surface of genus `g` with one boundary circle is the double cover of the disc branched at
`2 g + 2` points, with one of the two circles over the boundary filled in. In the free group on
`a k`, `b k`, with `A k = a 0 ⋯ a (k - 1)`, the lifts of the points are
`A (k + 1) b k`, `A (k + 1) b k a k`, …, `A g` and the surface word: their lower word is trivial
and their upper word is the surface word.

## Main definitions

* `StableMappingClass.Twists.stdPoints g`: the lifts.
* `StableMappingClass.Twists.markingHom g T`: the homomorphism which carries them to `T`.
-/

open scoped commutatorElement

namespace StableMappingClass.Twists

open Surface Surface.Johnson
open Torelli (HandleFree handleA handleB handleA_coe handleB_coe handleA_of_le handleB_of_le
  seg seg_of_le seg_succ seg_zero_eq)

variable {g : ℕ} {G H : Type*} [Group G] [Group H]

/-- The product `a 0 ⋯ a (k - 1)`. -/
def aPrefix (g : ℕ) : ℕ → HandleFree g
  | 0 => 1
  | k + 1 => aPrefix g k * handleA g k

/-- The lifts of the branch points. -/
def stdPoints (g i : ℕ) : HandleFree g :=
  if i = 2 * g + 1 then surfaceRelator g
  else aPrefix g (i / 2 + 1) * handleB g (i / 2) * (if i % 2 = 1 then handleA g (i / 2) else 1)

/-- The even points. -/
theorem stdPoints_even (k : ℕ) : stdPoints g (2 * k) = aPrefix g (k + 1) * handleB g k := by
  simp [stdPoints, show 2 * k ≠ 2 * g + 1 by omega, show 2 * k / 2 = k by omega]

/-- The odd points. -/
theorem stdPoints_odd {k : ℕ} (hk : k ≠ g) :
    stdPoints g (2 * k + 1) = stdPoints g (2 * k) * handleA g k := by
  rw [stdPoints_even, stdPoints, if_neg (by omega), show (2 * k + 1) / 2 = k by omega,
    if_pos (by omega)]

/-- The last but one point is the product of the `a k`. -/
theorem stdPoints_two_mul (g : ℕ) : stdPoints g (2 * g) = aPrefix g g := by
  simp [stdPoints_even, aPrefix, handleA_of_le, handleB_of_le]

/-- The last point is the surface word. -/
theorem stdPoints_last (g : ℕ) : stdPoints g (2 * g + 1) = surfaceRelator g := if_pos rfl

/-- The upper words of the first points. -/
theorem upperWord_stdPoints {k : ℕ} (hk : k ≤ g) :
    upperWord (stdPoints g) 0 k = aPrefix g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upperWord_succ, ih (by omega), zero_add, stdPoints_odd (by omega), inv_mul_cancel_left]
    rfl

/-- The lower words of the first points. -/
theorem lowerWord_stdPoints {k : ℕ} (hk : k ≤ g) :
    lowerWord (stdPoints g) 0 k * aPrefix g k = seg g 0 k := by
  induction k with
  | zero => simp [aPrefix, seg_of_le]
  | succ k ih =>
    rw [lowerWord_succ, zero_add, stdPoints_odd (by omega), stdPoints_even,
      seg_succ (Nat.zero_le k), ← ih (by omega)]
    simp only [aPrefix, commutatorElement_def]
    group

/-- The upper word of all points is the surface word. -/
theorem upperWord_stdPoints_top (g : ℕ) :
    upperWord (stdPoints g) 0 (g + 1) = surfaceRelator g := by
  rw [upperWord_succ, upperWord_stdPoints le_rfl, zero_add, stdPoints_two_mul, stdPoints_last,
    mul_inv_cancel_left]

/-- The lower word of all points is trivial. -/
theorem lowerWord_stdPoints_top (g : ℕ) : lowerWord (stdPoints g) 0 (g + 1) = 1 := by
  rw [lowerWord_succ, zero_add, stdPoints_two_mul, stdPoints_last, ← mul_assoc,
    lowerWord_stdPoints le_rfl, seg_zero_eq, mul_inv_cancel]

/-- The images of the generators that points `T` prescribe. -/
def generatorImages (g : ℕ) (T : ℕ → G) : Fin g ⊕ Fin g → G :=
  Sum.elim (fun k => (T (2 * k))⁻¹ * T (2 * k + 1)) fun k =>
    (upperWord T 0 ((k : ℕ) + 1))⁻¹ * (upperWord T 0 g * (T (2 * g))⁻¹) * T (2 * k)

/-- The homomorphism that carries the standard points to `T`, up to translation. -/
def markingHom (g : ℕ) (T : ℕ → G) : HandleFree g →* G := FreeGroup.lift (generatorImages g T)

/-- The prescribed images are natural. -/
theorem map_generatorImages (f : G →* H) (T : ℕ → G) (x : Fin g ⊕ Fin g) :
    f (generatorImages g T x) = generatorImages g (fun i => f (T i)) x := by
  rcases x with k | k <;> simp [generatorImages, map_upperWord]

/-- The standard points prescribe the generators. -/
theorem generatorImages_stdPoints (x : Fin g ⊕ Fin g) :
    generatorImages g (stdPoints g) x = FreeGroup.of x := by
  rcases x with k | k
  · simp [generatorImages, stdPoints_odd k.2.ne, handleA_coe]
  · simp [generatorImages, upperWord_stdPoints (g := g) (k := k + 1) k.2,
      upperWord_stdPoints le_rfl, stdPoints_two_mul, stdPoints_even, handleB_coe]

/-- A homomorphism is determined by the images of the points. -/
theorem markingHom_map_stdPoints (f : HandleFree g →* G) :
    markingHom g (fun i => f (stdPoints g i)) = f :=
  FreeGroup.ext_hom _ _ fun x => by
    rw [markingHom, FreeGroup.lift_apply_of, ← map_generatorImages, generatorImages_stdPoints]

/-- A translation does not change the homomorphism. -/
theorem markingHom_congr {T T' : ℕ → G} (h : Same (2 * g + 2) T T') :
    markingHom g T' = markingHom g T := by
  obtain ⟨c, hc⟩ := h
  refine FreeGroup.ext_hom _ _ fun x => ?_
  have hu : ∀ k ≤ g, upperWord T' 0 k = upperWord T 0 k := fun k hk => by
    rw [← upperWord_mul_left c T 0 k]
    exact upperWord_congr fun i _ _ => hc i (by omega)
  rcases x with k | k
  · simp [markingHom, generatorImages, hc (2 * k) (by omega), hc (2 * k + 1) (by omega),
      mul_assoc]
  · simp [markingHom, generatorImages, hu g le_rfl, hu ((k : ℕ) + 1) k.2,
      hc (2 * k) (by omega), hc (2 * g) (by omega), mul_assoc]

/-- The homomorphism carries the standard points to `T`, up to translation. -/
theorem same_markingHom {T : ℕ → G} (hT : lowerWord T 0 (g + 1) = 1) :
    Same (2 * g + 2) T fun i => markingHom g T (stdPoints g i) := by
  set f := markingHom g T with hf
  set c := upperWord T 0 g * (T (2 * g))⁻¹ with hc
  have ha : ∀ k < g, f (handleA g k) = (T (2 * k))⁻¹ * T (2 * k + 1) := fun k hk => by
    simp [hf, markingHom, handleA, hk, generatorImages]
  have hA : ∀ k ≤ g, f (aPrefix g k) = upperWord T 0 k := by
    intro k hk
    induction k with
    | zero => simp [aPrefix]
    | succ k ih =>
      rw [aPrefix, map_mul, ih (by omega), ha k hk, upperWord_succ, zero_add]
  have he : ∀ k ≤ g, f (stdPoints g (2 * k)) = c * T (2 * k) := by
    intro k hk
    rcases hk.lt_or_eq with hk' | rfl
    · rw [stdPoints_even, map_mul, hA _ hk', show handleB g k = genB ⟨k, hk'⟩ from dif_pos hk', hf,
        markingHom, FreeGroup.lift_apply_of]
      simp [generatorImages, hc, mul_assoc]
    · rw [stdPoints_two_mul, hA _ le_rfl, hc, inv_mul_cancel_right]
  have ho : ∀ k < g, f (stdPoints g (2 * k + 1)) = c * T (2 * k + 1) := fun k hk => by
    rw [stdPoints_odd hk.ne, map_mul, he k hk.le, ha k hk, mul_assoc, mul_inv_cancel_left]
  have hlow : ∀ i < 2 * g + 1, f (stdPoints g i) = c * T i := fun i hi => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · exact he k (by omega)
    · exact ho k (by omega)
  refine ⟨c, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i (2 * g + 1) with hi' | hi'
  · exact hlow i hi'
  obtain rfl : i = 2 * g + 1 := by omega
  have h₁ : lowerWord (fun i => f (stdPoints g i)) 0 (g + 1) = 1 := by
    rw [← map_lowerWord, lowerWord_stdPoints_top, map_one]
  have h₂ : lowerWord (fun i => c * T i) 0 (g + 1) = 1 := by simp [hT]
  rw [lowerWord_succ, lowerWord_congr (P := fun i => c * T i) (fun i _ h => hlow i (by omega)),
    zero_add, he g le_rfl] at h₁
  rw [lowerWord_succ, zero_add, ← h₁] at h₂
  exact inv_injective (mul_left_cancel (mul_left_cancel h₂)).symm

end StableMappingClass.Twists
