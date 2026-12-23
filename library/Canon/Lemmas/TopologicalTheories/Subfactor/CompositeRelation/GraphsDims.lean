/-
Unit multiplicities of the alternating products for a coincidence of length at most three.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.FreeCount
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.LongExclusion

/-!
# Box dimensions of a composite with a coincidence

The multiplicity of the unit in `((1 + τ) (1 + g)) ^ n` depends only on the first coincidence of
the alternating words: on labels it is a power of an explicit `4 K × 4 K` natural matrix.  For
`K ≤ 3` the first thirteen values are computed.

## Main definitions

* `FarTopology.Subfactor.CompositeWord.boxStep`: the step on coefficient lists of labels.

## Main results

* `FarTopology.Subfactor.WordData.boxCount_eq_getD`: the multiplicity is computed on labels.
* `FarTopology.Subfactor.WordData.map_boxCount_one`, `map_boxCount_two`, `map_boxCount_three`:
  the values for a first coincidence at `1`, `2`, `3`.
-/

namespace FarTopology.Subfactor

open Finset

namespace CompositeWord

/-- One more factor `(1 + τ) (1 + g)` on the coefficients of the labels below `4 * K`. -/
def boxStep (K : ℕ) (v : List ℕ) : List ℕ :=
  let w := (List.range (4 * K)).map fun z =>
    v.getD z 0 + ∑ x ∈ range (4 * K), v.getD x 0 * (gLeft x).count z
  (List.range (4 * K)).map fun z =>
    w.getD z 0 + ∑ x ∈ range (4 * K), w.getD x 0 * (tLeft K x).count z

/-- An entry of a list given by a function on a range. -/
theorem getD_map_range (f : ℕ → ℕ) {N z : ℕ} (hz : z < N) :
    ((List.range N).map f).getD z 0 = f z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hz]

end CompositeWord

open CompositeWord

noncomputable section

namespace WordData

variable {I : Type*} (W : WordData I) [Fintype I] {k : ℕ} (hk : W.NoCoincidence (k + 1))
  (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1)))
include hk heq

/-- The coefficient of a product by `g` at a label. -/
theorem mapDomain_G_word (v : I →₀ ℕ) {z : ℕ} (hz : z < 4 * (k + 1)) :
    v.mapDomain W.G (W.word z) =
      ∑ x ∈ range (4 * (k + 1)), v (W.word x) * (gLeft x).count z := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp), W.sum_word hk heq]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finsupp.smul_single_one (W.G (W.word x)) (v (W.word x)), Finsupp.smul_apply,
    W.single_G_word x, W.listVec_word hk heq (fun y hy => ?_) hz, smul_eq_mul]
  simp only [gLeft, List.mem_singleton] at hy
  simp only [mem_range] at hx
  split_ifs at hy <;> omega

/-- The coefficient of a product by `τ` at a label. -/
theorem sum_T_word (v : I →₀ ℕ) {z : ℕ} (hz : z < 4 * (k + 1)) :
    (v.sum fun y c => c • W.T y) (W.word z) =
      ∑ x ∈ range (4 * (k + 1)), v (W.word x) * (tLeft (k + 1) x).count z := by
  rw [Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp), W.sum_word hk heq]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [mem_range] at hx
  rw [Finsupp.smul_apply, W.T_word hk heq hx, W.listVec_word hk heq (fun y hy => ?_) hz,
    smul_eq_mul]
  simp only [tLeft] at hy
  split_ifs at hy <;> simp at hy <;> omega

/-- One step of the count is one step on the labels. -/
theorem step_word (v : I →₀ ℕ) (u : List ℕ)
    (hu : ∀ x, x < 4 * (k + 1) → v (W.word x) = u.getD x 0) {z : ℕ} (hz : z < 4 * (k + 1)) :
    ((v + W.gVec v) + W.tauVec (v + W.gVec v)) (W.word z) =
      (CompositeWord.boxStep (k + 1) u).getD z 0 := by
  have hτ : ∀ v, W.tauVec v = v.sum fun y c => c • W.T y := fun v => by
    rw [tauVec, Finsupp.liftAddHom_apply]
    rfl
  let h : ℕ → ℕ := fun z =>
    u.getD z 0 + ∑ x ∈ range (4 * (k + 1)), u.getD x 0 * (gLeft x).count z
  have hw : ∀ x, x < 4 * (k + 1) → (v + W.gVec v) (W.word x) =
      ((List.range (4 * (k + 1))).map h).getD x 0 := fun x hx => by
    rw [getD_map_range h hx, Finsupp.add_apply, hu x hx, gVec,
      Finsupp.mapDomain.addMonoidHom_apply, W.mapDomain_G_word hk heq _ hx]
    exact congrArg _ (Finset.sum_congr rfl fun y hy => by rw [hu y (mem_range.1 hy)])
  rw [CompositeWord.boxStep, getD_map_range _ hz, Finsupp.add_apply, hw z hz, hτ,
    W.sum_T_word hk heq _ hz]
  exact congrArg _ (Finset.sum_congr rfl fun x hx => by rw [hw x (mem_range.1 hx)])

/-- The box dimensions are computed on the labels. -/
theorem boxCount_eq_getD (n : ℕ) :
    W.boxCount n = ((CompositeWord.boxStep (k + 1))^[n] [1]).getD 0 0 := by
  suffices h : ∀ x, x < 4 * (k + 1) →
      (((fun v => v + W.tauVec v) ∘ fun v => v + W.gVec v)^[n] (Finsupp.single W.e 1))
          (W.word x) =
        ((CompositeWord.boxStep (k + 1))^[n] [1]).getD x 0 by
    rw [boxCount, ← h 0 (by omega), word_zero]
  induction n with
  | zero =>
    intro z hz
    simp only [Function.iterate_zero_apply]
    rcases z with _ | z
    · simp [word_zero]
    · rw [Finsupp.single_eq_of_ne fun h =>
        absurd (W.word_injective hk heq (x := z + 1) (y := 0) hz (by omega)
          (((W.word_zero).trans h.symm).symm)) (by omega)]
      simp
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact W.step_word hk heq _ _ ih hz

omit hk heq in
/-- The values for a first coincidence at `1`: a tensor product. -/
theorem map_boxCount_one (hk : W.NoCoincidence 1) (heq : W.a 2 = W.b 2) :
    (List.range 13).map W.boxCount = [1, 1, 4, 20, 104, 544, 2848, 14912, 78080, 408832, 2140672,
      11208704, 58689536] := by
  rw [List.map_congr_left (g := fun n => ((CompositeWord.boxStep 1)^[n] [1]).getD 0 0) fun n _ =>
    W.boxCount_eq_getD (k := 0) hk heq n]
  decide +kernel

omit hk heq in
/-- The values for a first coincidence at `2`. -/
theorem map_boxCount_two (hk : W.NoCoincidence 2) (heq : W.a 4 = W.b 4) :
    (List.range 13).map W.boxCount = [1, 1, 3, 11, 45, 199, 933, 4559, 22893, 116935, 603477,
      3133439, 16327677] := by
  rw [List.map_congr_left (g := fun n => ((CompositeWord.boxStep 2)^[n] [1]).getD 0 0) fun n _ =>
    W.boxCount_eq_getD (k := 1) hk heq n]
  decide +kernel

omit hk heq in
/-- The values for a first coincidence at `3`. -/
theorem map_boxCount_three (hk : W.NoCoincidence 3) (heq : W.a 6 = W.b 6) :
    (List.range 13).map W.boxCount = [1, 1, 3, 11, 44, 184, 792, 3488, 15680, 71872, 335616,
      1594880, 7702016] := by
  rw [List.map_congr_left (g := fun n => ((CompositeWord.boxStep 3)^[n] [1]).getD 0 0) fun n _ =>
    W.boxCount_eq_getD (k := 2) hk heq n]
  decide +kernel

end WordData

end

end FarTopology.Subfactor
