/-
The Gauss linking integral over the corners of a family of curves that unfolds double points.
-/
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.Vassiliev.Cube

/-!
# The Gauss linking integral on the corners of an unfolding

Let `G u`, `u ∈ ℝ ^ k`, be a smooth family of `n` closed curves of period `2π` in Euclidean
3-space whose coincidences are those of an unfolding of a singular link with `k` double points:
the two parameter points `br j true`, `br j false` have the same image exactly on the wall
`u j = 0`, where the two branches cross each other at non-zero speed.  Everything is stated for
plain functions, with the conditions written out, so that the results can be used to test the
notions of singular link, of complete resolution and of Vassiliev invariant.

## Main results

* `Vassiliev.linkingIntegral_update_sub_of_mixed`: along a line in the direction of the `j`-th
  coordinate, the Gauss linking integral of two different components joined by the `j`-th double
  point jumps by `4π` times the sign of the triple product of the two velocities and the velocity
  of separation.
* `Vassiliev.linkingIntegral_update_eq_of_not_mixed`: it does not change if the `j`-th double
  point does not join the two components.
* `Vassiliev.sum_linkingIntegral_corner_eq_zero`: for `k ≥ 2` the alternating sum of the Gauss
  linking integral of two different components over the `2 ^ k` corners `(± 1, …, ± 1)` vanishes:
  the linking number is a Vassiliev invariant of order at most one.
* `Vassiliev.sum_eval_linkingIntegral_corner_eq_zero`: more generally, the alternating sum over
  the corners of the values of a real polynomial of degree less than `k` at the Gauss linking
  integrals vanishes: polynomials of degree at most `d` in the linking number have order at most
  `d`.
* `Vassiliev.linkingIntegral_corner_sub_of_mixed`,
  `Vassiliev.linkingIntegral_corner_eq_of_not_mixed`: for `k = 1` the difference of the values at
  the two corners is `± 4π` if the double point joins the two components, with the sign of the
  triple product, and `0` otherwise.
-/

open Function Finset
open scoped ContDiff

noncomputable section

namespace Vassiliev

variable {n k : ℕ}

/-! ### The cube -/

/-- If the difference of a function on the vertices of a cube in one direction is constant and the
cube has another direction, the alternating sum of the function over the vertices vanishes. -/
theorem Cube.sum_eq_zero_of_diff_const {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [AddCommGroup A] (f : (ι → Bool) → A) {m l : ι} (hl : l ≠ m) (c : A)
    (h : ∀ ε, f (update ε m true) - f (update ε m false) = c) :
    ∑ η : ι → Bool, (-1 : ℤ) ^ (univ.filter fun i => η i = false).card • f η = 0 := by
  have h1 := Cube.faceSum_univ f fun _ => true
  have h2 : Cube.diff m f = fun _ => c := funext fun ε => h ε
  have h3 : (univ : Finset ι) = insert m (univ.erase m) := (insert_erase (mem_univ m)).symm
  rw [h3, Cube.faceSum_insert_eq_diff f (notMem_erase m univ), h2,
    Cube.faceSum_const c ⟨l, mem_erase.2 ⟨hl, mem_univ l⟩⟩] at h1
  exact h1.symm

/-- If the alternating sums of a function over all faces with `m` directions vanish, so do its
alternating sums over all faces with at least `m` directions. -/
theorem Cube.faceSum_eq_zero_of_card_le {ι : Type*} [DecidableEq ι] {A : Type*} [AddCommGroup A]
    {f : (ι → Bool) → A} {m : ℕ} (hf : ∀ t : Finset ι, t.card = m → ∀ ε, Cube.faceSum f t ε = 0)
    (s : Finset ι) (hs : m ≤ s.card) (ε : ι → Bool) : Cube.faceSum f s ε = 0 := by
  induction' hn : s.card - m with N ih generalizing s ε
  · exact hf s (by omega) ε
  · have hpos : 0 < s.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    have hc : (s.erase i).card = s.card - 1 := Finset.card_erase_of_mem hi
    rw [← Finset.insert_erase hi, Cube.faceSum_insert f (Finset.notMem_erase i s),
      ih (s.erase i) (by omega) _ (by omega), ih (s.erase i) (by omega) _ (by omega), sub_zero]

/-- A function on the vertices of a cube whose difference in every direction is constant has
vanishing alternating sums over all faces with two directions. -/
theorem Cube.faceSum_eq_zero_of_forall_diff_const {ι : Type*} [DecidableEq ι] {A : Type*}
    [AddCommGroup A] {f : (ι → Bool) → A}
    (h : ∀ m : ι, ∃ c : A, ∀ ε, f (update ε m true) - f (update ε m false) = c)
    (t : Finset ι) (ht : t.card = 2) (ε : ι → Bool) : Cube.faceSum f t ε = 0 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht
  obtain ⟨c, hc⟩ := h a
  have h2 : Cube.diff a f = fun _ => c := funext fun ε => hc ε
  rw [Cube.faceSum_insert_eq_diff f (by simpa using hab), h2]
  exact Cube.faceSum_const c (Finset.singleton_nonempty b) ε

/-- If the alternating sums of a function with values in a commutative ring over all faces with
two directions vanish, the alternating sums of its `d`-th power over all faces with `d + 1`
directions vanish. -/
theorem Cube.faceSum_pow_eq_zero {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (f : (ι → Bool) → R) (hf : ∀ t : Finset ι, t.card = 2 → ∀ ε, Cube.faceSum f t ε = 0) (d : ℕ) :
    ∀ s : Finset ι, s.card = d + 1 → ∀ ε, Cube.faceSum (f ^ d) s ε = 0 := by
  induction d with
  | zero =>
    intro s hs ε
    rw [pow_zero]
    exact Cube.faceSum_const (1 : R) (Finset.card_pos.1 (by omega)) ε
  | succ d ih =>
    intro s hs ε
    rw [pow_succ]
    exact Cube.faceSum_mul_eq_zero d 1 s (f ^ d) f hs (fun t _ htc => ih t htc)
      (fun t _ htc => hf t htc) ε

/-- If the alternating sums of a function with values in a commutative ring over all faces with
two directions vanish, the alternating sum of a polynomial in the function over a face with more
directions than the degree of the polynomial vanishes. -/
theorem Cube.faceSum_eval_eq_zero {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (f : (ι → Bool) → R) (hf : ∀ t : Finset ι, t.card = 2 → ∀ ε, Cube.faceSum f t ε = 0)
    (p : Polynomial R) (s : Finset ι) (hs : p.natDegree < s.card) (ε : ι → Bool) :
    Cube.faceSum (fun η => p.eval (f η)) s ε = 0 := by
  have h1 : ∀ j ∈ Finset.range (p.natDegree + 1), Cube.faceSum (f ^ j) s ε = 0 := fun j hj =>
    Cube.faceSum_eq_zero_of_card_le (Cube.faceSum_pow_eq_zero f hf j) s
      (by have := Finset.mem_range.1 hj; omega) ε
  unfold Cube.faceSum at h1 ⊢
  simp only [Polynomial.eval_eq_sum_range, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h2 := h1 j hj
  simp only [Pi.pow_apply] at h2
  simp only [zsmul_eq_mul] at h2 ⊢
  calc ∑ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card - t.card) : ℤ) *
        (p.coeff j * f (Cube.vertex s t ε) ^ j)
      = p.coeff j * ∑ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card - t.card) : ℤ) *
          f (Cube.vertex s t ε) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = 0 := by rw [h2, mul_zero]

/-- Changing one entry of a sequence of truth values changes one coordinate of its corner. -/
theorem corner_update (ε : Fin k → Bool) (m : Fin k) (b : Bool) :
    (fun j => if update ε m b j then (1 : ℝ) else -1) =
      update (fun j => if ε j then (1 : ℝ) else -1) m (if b then 1 else -1) := by
  funext j
  by_cases hj : j = m
  · subst hj
    simp
  · simp [update_of_ne hj]

/-! ### The triple product on a wall -/

/-- The triple product of the velocities of the two branches of the member `G u` of a family of
curves at the two parameter points `br j true`, `br j false`, and of the velocity at which the
first of the two points moves away from the second one as the `j`-th coordinate of `u` varies. -/
def wallTriple (G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (br : Fin k → Bool → Fin n × ℝ) (j : Fin k) (u : Fin k → ℝ) : ℝ :=
  Knot.tripleProduct (deriv (G u (br j true).1) (br j true).2)
    (deriv (G u (br j false).1) (br j false).2)
    (deriv (fun s => G (update u j s) (br j true).1 (br j true).2) 0 -
      deriv (fun s => G (update u j s) (br j false).1 (br j false).2) 0)

variable {G : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {br : Fin k → Bool → Fin n × ℝ}

/-- Exchanging the first two vectors and reversing the third one does not change the triple
product. -/
theorem tripleProduct_swap_neg_right (x y z : EuclideanSpace ℝ (Fin 3)) :
    Knot.tripleProduct y x (-z) = Knot.tripleProduct x y z := by
  simp only [tripleProduct_eq, PiLp.neg_apply]
  ring

/-- The velocity of a member of a smooth family of curves is the derivative of the family in the
direction of the parameter of the curve. -/
theorem deriv_unfolding_eq_fderiv
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (u : Fin k → ℝ) (i : Fin n)
    (t : ℝ) :
    deriv (G u i) t = fderiv ℝ (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (u, t) (0, 1) := by
  have h1 : HasFDerivAt (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
      (fderiv ℝ (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (u, t)) (u, t) :=
    ((hG i).differentiable (by simp) (u, t)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (u, s)) ((0 : Fin k → ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  exact (h1.comp_hasDerivAt t h2).deriv

/-- The velocity of a point of a smooth family of curves as one coordinate of the parameter of the
family varies is the derivative of the family in the direction of that coordinate. -/
theorem deriv_update_eq_fderiv
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (u : Fin k → ℝ) (j : Fin k)
    (i : Fin n) (t : ℝ) :
    deriv (fun s => G (update u j s) i t) 0 =
      fderiv ℝ (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (update u j 0, t) (Pi.single j 1, 0) := by
  have h1 : HasFDerivAt (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
      (fderiv ℝ (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (update u j 0, t)) (update u j 0, t) :=
    ((hG i).differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (update u j s, t)) ((Pi.single j 1 : Fin k → ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_update u j 0).prodMk (hasDerivAt_const 0 t)
  exact (h1.comp_hasDerivAt 0 h2).deriv

/-- The triple product on a wall depends continuously on the parameter of the family. -/
theorem continuous_wallTriple
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (j : Fin k) :
    Continuous fun u => wallTriple G br j (update u j 0) := by
  have hc : ∀ i, Continuous (fderiv ℝ (fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)) := fun i =>
    (hG i).continuous_fderiv (by simp)
  have hu : Continuous fun u : Fin k → ℝ => update u j (0 : ℝ) :=
    continuous_id.update j continuous_const
  have hv : ∀ (i : Fin n) (t : ℝ), Continuous fun u : Fin k → ℝ =>
      deriv (G (update u j 0) i) t := fun i t => by
    simp only [deriv_unfolding_eq_fderiv hG]
    exact ((hc i).comp (hu.prodMk continuous_const)).clm_apply continuous_const
  have hw : ∀ (i : Fin n) (t : ℝ), Continuous fun u : Fin k → ℝ =>
      deriv (fun s => G (update (update u j 0) j s) i t) 0 := fun i t => by
    simp only [deriv_update_eq_fderiv hG, update_idem]
    exact ((hc i).comp (hu.prodMk continuous_const)).clm_apply continuous_const
  exact continuous_tripleProduct (hv _ _) (hv _ _) ((hw _ _).sub (hw _ _))

/-- The sign of the triple product is the same at all points of a wall, if it vanishes at none
of them. -/
theorem sign_wallTriple_eq
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (j : Fin k)
    (hD : ∀ u : Fin k → ℝ, u j = 0 → wallTriple G br j u ≠ 0) {u u' : Fin k → ℝ} (hu : u j = 0)
    (hu' : u' j = 0) :
    Real.sign (wallTriple G br j u) = Real.sign (wallTriple G br j u') := by
  have hcont := continuous_wallTriple (br := br) hG j
  have hne : ∀ v : Fin k → ℝ, wallTriple G br j (update v j 0) ≠ 0 := fun v =>
    hD _ (update_self j 0 v)
  have e : update u j 0 = u := by rw [← hu, update_eq_self]
  have e' : update u' j 0 = u' := by rw [← hu', update_eq_self]
  have key : ∀ v v' : Fin k → ℝ, 0 < wallTriple G br j (update v j 0) →
      0 < wallTriple G br j (update v' j 0) := by
    intro v v' hv
    by_contra hv'
    have hlt : wallTriple G br j (update v' j 0) < 0 := lt_of_le_of_ne (not_lt.1 hv') (hne v')
    obtain ⟨w, hw⟩ := intermediate_value_univ v' v hcont ⟨hlt.le, hv.le⟩
    exact hne w hw
  rcases lt_or_gt_of_ne (hne u) with h | h
  · have h' : wallTriple G br j (update u' j 0) < 0 := by
      by_contra h'
      have := key u' u (lt_of_le_of_ne (not_lt.1 h') (hne u').symm)
      exact lt_asymm h this
    rw [e] at h
    rw [e'] at h'
    rw [Real.sign_of_neg h, Real.sign_of_neg h']
  · have h' := key u u' h
    rw [e] at h
    rw [e'] at h'
    rw [Real.sign_of_pos h, Real.sign_of_pos h']

/-! ### Coordinate lines -/

/-- A line in the direction of one coordinate is a smooth family. -/
theorem contDiff_family_update
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2) (u : Fin k → ℝ) (j : Fin k)
    (i : Fin n) : ContDiff ℝ 2 fun p : ℝ × ℝ => G (update u j p.1) i p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (update u j p.1, p.2) :=
    ((contDiff_update ∞ u j).comp contDiff_fst).prodMk contDiff_snd
  exact ((hG i).comp h1).of_le (by norm_cast)

/-- **The Gauss linking integral along a coordinate line through a crossing.**  In a family of
curves whose coincidences are those of an unfolding, let the `j`-th double point join the
components `i ≠ i'`, and let `u` be a point none of whose other coordinates vanishes.  As the
`j`-th coordinate goes from `a < 0` to `b > 0`, the Gauss linking integral of the components `i`
and `i'` increases by `4π` times the sign of the triple product on the wall. -/
theorem linkingIntegral_update_sub_of_mixed
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    {i i' : Fin n} (hi : i ≠ i') (j : Fin k) (c : Bool) (hc : (br j c).1 = i)
    (hc' : (br j !c).1 = i') (u : Fin k → ℝ) (hu : ∀ l, l ≠ j → u l ≠ 0)
    (hD : wallTriple G br j (update u j 0) ≠ 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Knot.linkingIntegral (G (update u j b) i) (G (update u j b) i') -
        Knot.linkingIntegral (G (update u j a) i) (G (update u j a) i') =
      4 * Real.pi * Real.sign (wallTriple G br j (update u j 0)) := by
  have hper : ∀ (i : Fin n) (v s : ℝ), G (update u j v) i (s + 2 * Real.pi) =
      G (update u j v) i s := fun i v s =>
    (heq (update u j v) (i, s + 2 * Real.pi) (i, s)).2 (Or.inl ⟨rfl, 1, by simp⟩)
  have h0 : G (update u j 0) i (br j c).2 = G (update u j 0) i' (br j !c).2 := by
    have := (heq (update u j 0) (br j c) (br j !c)).2
      (Or.inr ⟨j, c, update_self j 0 u, ⟨rfl, 0, by simp⟩, ⟨rfl, 0, by simp⟩⟩)
    rwa [hc, hc'] at this
  have honly : ∀ v ∈ Set.Icc a b, ∀ s t, G (update u j v) i s = G (update u j v) i' t →
      v = 0 ∧ (∃ m : ℤ, s = (br j c).2 + m * (2 * Real.pi)) ∧
        ∃ m : ℤ, t = (br j !c).2 + m * (2 * Real.pi) := by
    intro v _ s t hst
    rcases (heq (update u j v) (i, s) (i', t)).1 hst with
      ⟨h1, -⟩ | ⟨l, d, hl, ⟨h1, m, hm⟩, h2, m', hm'⟩
    · exact absurd h1 hi
    · have hlj : l = j := by
        by_contra hlj
        rw [update_of_ne hlj] at hl
        exact hu l hlj hl
      subst hlj
      rw [update_self] at hl
      have hd : d = c := by
        by_contra hd
        have hd' : d = !c := by cases d <;> cases c <;> simp_all
        subst hd'
        simp only at h1
        rw [hc'] at h1
        exact hi h1
      subst hd
      exact ⟨hl, ⟨m, by simp only at hm; linarith⟩, m', by simp only at hm'; linarith⟩
  have hjump := Knot.linkingIntegral_sub_eq_of_crossing
    (g₁ := fun v s => G (update u j v) i s) (g₂ := fun v t => G (update u j v) i' t) ha hb
    (contDiff_family_update hG u j i) (contDiff_family_update hG u j i') (hper i) (hper i') h0
    honly
  have hw : Knot.tripleProduct (deriv (G (update u j 0) i) (br j c).2)
      (deriv (G (update u j 0) i') (br j !c).2)
      (deriv (fun v => G (update u j v) i (br j c).2) 0 -
        deriv (fun v => G (update u j v) i' (br j !c).2) 0) =
      wallTriple G br j (update u j 0) := by
    subst hc hc'
    unfold wallTriple
    simp only [update_idem]
    cases c
    · rw [← tripleProduct_swap_neg_right, neg_sub]
      rfl
    · rfl
  rw [hw] at hjump
  exact hjump hD

/-- **The Gauss linking integral along a coordinate line that meets no crossing.**  In a family of
curves whose coincidences are those of an unfolding, if the `j`-th double point does not join the
components `i ≠ i'`, the Gauss linking integral of these components does not change with the
`j`-th coordinate, at a point none of whose other coordinates vanishes. -/
theorem linkingIntegral_update_eq_of_not_mixed
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    {i i' : Fin n} (hi : i ≠ i') (j : Fin k)
    (hj : ∀ c : Bool, ¬ ((br j c).1 = i ∧ (br j !c).1 = i')) (u : Fin k → ℝ)
    (hu : ∀ l, l ≠ j → u l ≠ 0) (a b : ℝ) :
    Knot.linkingIntegral (G (update u j b) i) (G (update u j b) i') =
      Knot.linkingIntegral (G (update u j a) i) (G (update u j a) i') := by
  have hper : ∀ (i : Fin n) (v s : ℝ), G (update u j v) i (s + 2 * Real.pi) =
      G (update u j v) i s := fun i v s =>
    (heq (update u j v) (i, s + 2 * Real.pi) (i, s)).2 (Or.inl ⟨rfl, 1, by simp⟩)
  refine Knot.linkingIntegral_eq_of_disjoint_on_uIcc
    (g₁ := fun v s => G (update u j v) i s) (g₂ := fun v t => G (update u j v) i' t)
    (contDiff_family_update hG u j i) (contDiff_family_update hG u j i') (hper i) (hper i')
    fun v _ s t hst => ?_
  rcases (heq (update u j v) (i, s) (i', t)).1 hst with ⟨h1, -⟩ | ⟨l, d, hl, ⟨h1, -⟩, h2, -⟩
  · exact hi h1
  · have hlj : l = j := by
      by_contra hlj
      rw [update_of_ne hlj] at hl
      exact hu l hlj hl
    subst hlj
    exact hj d ⟨h1.symm, h2.symm⟩

/-! ### The corners -/

/-- In a family of curves whose coincidences are those of an unfolding, the difference of the
Gauss linking integrals of two different components at two corners that differ in the `m`-th
entry only does not depend on the other entries. -/
theorem exists_linkingIntegral_corner_sub_eq
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    (hD : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → wallTriple G br j u ≠ 0)
    {i i' : Fin n} (hi : i ≠ i') (m : Fin k) :
    ∃ c : ℝ, ∀ ε : Fin k → Bool,
      Knot.linkingIntegral (G (fun j => if update ε m true j then 1 else -1) i)
          (G (fun j => if update ε m true j then 1 else -1) i') -
        Knot.linkingIntegral (G (fun j => if update ε m false j then 1 else -1) i)
          (G (fun j => if update ε m false j then 1 else -1) i') = c := by
  have hcorner : ∀ (ε : Fin k → Bool) (l : Fin k), l ≠ m →
      (fun j => if ε j then (1 : ℝ) else -1) l ≠ 0 := fun ε l _ => by
    simp only
    split_ifs <;> norm_num
  by_cases hmix : ∃ c : Bool, (br m c).1 = i ∧ (br m !c).1 = i'
  · obtain ⟨c, hc, hc'⟩ := hmix
    refine ⟨4 * Real.pi * Real.sign (wallTriple G br m (update 0 m 0)), fun ε => ?_⟩
    rw [corner_update, corner_update]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [linkingIntegral_update_sub_of_mixed hG heq hi m c hc hc' _ (hcorner ε)
      (hD _ m (update_self m 0 _)) (by norm_num) one_pos,
      sign_wallTriple_eq hG m (hD · m) (update_self m 0 _) (update_self m 0 _)]
  · refine ⟨0, fun ε => ?_⟩
    rw [corner_update, corner_update]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [linkingIntegral_update_eq_of_not_mixed hG heq hi m
      (fun c hc => hmix ⟨c, hc⟩) _ (hcorner ε) (-1) 1, sub_self]

/-- **The linking number has order at most one.**  Let `G u`, `u ∈ ℝ ^ k`, be a smooth family of
curves in `ℝ³` whose coincidences are those of an unfolding of `k ≥ 2` double points at the pairs
of parameter points `br j true`, `br j false`: two parameter points have the same image under
`G u` exactly when they are the same point of the circles `ℝ / 2πℤ` or the two points of a pair
with `u j = 0`, and on each wall `u j = 0` the velocities of the two branches and the velocity at
which they separate are linearly independent.  Then the alternating sum of the Gauss linking
integral of two different components over the `2 ^ k` corners `(± 1, …, ± 1)` vanishes. -/
theorem sum_linkingIntegral_corner_eq_zero
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    (hwall : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
      ![deriv (G u (br j true).1) (br j true).2, deriv (G u (br j false).1) (br j false).2,
        deriv (fun s => G (update u j s) (br j true).1 (br j true).2) 0 -
          deriv (fun s => G (update u j s) (br j false).1 (br j false).2) 0])
    {i i' : Fin n} (hi : i ≠ i') (hk : 1 < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
      Knot.linkingIntegral (G (fun j => if ε j then 1 else -1) i)
        (G (fun j => if ε j then 1 else -1) i') = 0 := by
  obtain ⟨c, hc⟩ := exists_linkingIntegral_corner_sub_eq hG heq
    (fun u j hu => tripleProduct_ne_zero_of_linearIndependent (hwall u j hu)) hi
    (⟨0, by omega⟩ : Fin k)
  refine Cube.sum_eq_zero_of_diff_const (fun ε : Fin k → Bool =>
    Knot.linkingIntegral (G (fun j => if ε j then 1 else -1) i)
      (G (fun j => if ε j then 1 else -1) i')) (m := ⟨0, by omega⟩) (l := ⟨1, hk⟩) ?_ c hc
  simp [Fin.ext_iff]

/-- **Polynomials in the linking number have finite order.**  Let `G u`, `u ∈ ℝ ^ k`, be a smooth
family of curves in `ℝ³` whose coincidences are those of an unfolding of `k` double points at the
pairs of parameter points `br j true`, `br j false`, as in
`Vassiliev.sum_linkingIntegral_corner_eq_zero`.  Then for every real polynomial `p` of degree less
than `k` the alternating sum of the values of `p` at the Gauss linking integrals of two different
components over the `2 ^ k` corners `(± 1, …, ± 1)` vanishes. -/
theorem sum_eval_linkingIntegral_corner_eq_zero
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    (hwall : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
      ![deriv (G u (br j true).1) (br j true).2, deriv (G u (br j false).1) (br j false).2,
        deriv (fun s => G (update u j s) (br j true).1 (br j true).2) 0 -
          deriv (fun s => G (update u j s) (br j false).1 (br j false).2) 0])
    {i i' : Fin n} (hi : i ≠ i') (p : Polynomial ℝ) (hp : p.natDegree < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card •
      p.eval (Knot.linkingIntegral (G (fun j => if ε j then 1 else -1) i)
        (G (fun j => if ε j then 1 else -1) i')) = 0 := by
  have h2 := Cube.faceSum_eq_zero_of_forall_diff_const
    (f := fun ε : Fin k → Bool => Knot.linkingIntegral (G (fun j => if ε j then 1 else -1) i)
      (G (fun j => if ε j then 1 else -1) i'))
    fun m => exists_linkingIntegral_corner_sub_eq hG heq
      (fun u j hu => tripleProduct_ne_zero_of_linearIndependent (hwall u j hu)) hi m
  have h3 := Cube.faceSum_eval_eq_zero _ h2 p Finset.univ (by simpa using hp) fun _ => true
  rw [Cube.faceSum_univ] at h3
  exact h3

/-- **One double point between two components.**  Let `G u`, `u ∈ ℝ`, be a smooth family of curves
in `ℝ³` whose coincidences are those of an unfolding of one double point at the pair of parameter
points `br 0 true`, `br 0 false`, which lie on the different components `i` and `i'`, in one of
the two orders.  Then the Gauss linking integral of the two components at the corner `1` exceeds
that at the corner `-1` by `4π` times the sign of the triple product of the velocity of the branch
through `br 0 true`, the velocity of the branch through `br 0 false`, and the velocity at which the
first branch moves away from the second one. -/
theorem linkingIntegral_corner_sub_of_mixed {G : (Fin 1 → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {br : Fin 1 → Bool → Fin n × ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin 1 → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    {i i' : Fin n} (hi : i ≠ i') (c : Bool) (hc : (br 0 c).1 = i) (hc' : (br 0 !c).1 = i')
    (hD : Knot.tripleProduct (deriv (G 0 (br 0 true).1) (br 0 true).2)
      (deriv (G 0 (br 0 false).1) (br 0 false).2)
      (deriv (fun s => G (update 0 0 s) (br 0 true).1 (br 0 true).2) 0 -
        deriv (fun s => G (update 0 0 s) (br 0 false).1 (br 0 false).2) 0) ≠ 0) :
    Knot.linkingIntegral (G (fun _ => 1) i) (G (fun _ => 1) i') -
        Knot.linkingIntegral (G (fun _ => -1) i) (G (fun _ => -1) i') =
      4 * Real.pi * Real.sign (Knot.tripleProduct (deriv (G 0 (br 0 true).1) (br 0 true).2)
        (deriv (G 0 (br 0 false).1) (br 0 false).2)
        (deriv (fun s => G (update 0 0 s) (br 0 true).1 (br 0 true).2) 0 -
          deriv (fun s => G (update 0 0 s) (br 0 false).1 (br 0 false).2) 0)) := by
  have e : ∀ v : ℝ, update (0 : Fin 1 → ℝ) 0 v = fun _ => v := fun v => by
    funext l
    rw [Subsingleton.elim l 0, update_self]
  have e0 : update (0 : Fin 1 → ℝ) 0 0 = 0 := e 0
  have h := linkingIntegral_update_sub_of_mixed hG heq hi 0 c hc hc' 0
    (fun l hl => absurd (Subsingleton.elim l 0) hl) (by rw [e0]; exact hD)
    (a := -1) (b := 1) (by norm_num) one_pos
  rw [e, e, e0] at h
  exact h

/-- **One double point not between the two components.**  In a family of curves whose
coincidences are those of an unfolding of one double point that does not join the components
`i ≠ i'`, the Gauss linking integrals of these two components at the corners `1` and `-1` are
equal. -/
theorem linkingIntegral_corner_eq_of_not_mixed
    {G : (Fin 1 → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {br : Fin 1 → Bool → Fin n × ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ fun x : (Fin 1 → ℝ) × ℝ => G x.1 i x.2)
    (heq : ∀ (u : Fin 1 → ℝ) (p q : Fin n × ℝ), G u p.1 p.2 = G u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨ ∃ j b, u j = 0 ∧
        (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * Real.pi)) ∧
        (q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * Real.pi)))
    {i i' : Fin n} (hi : i ≠ i') (hj : ∀ c : Bool, ¬ ((br 0 c).1 = i ∧ (br 0 !c).1 = i')) :
    Knot.linkingIntegral (G (fun _ => 1) i) (G (fun _ => 1) i') =
      Knot.linkingIntegral (G (fun _ => -1) i) (G (fun _ => -1) i') := by
  have e : ∀ v : ℝ, update (0 : Fin 1 → ℝ) 0 v = fun _ => v := fun v => by
    funext l
    rw [Subsingleton.elim l 0, update_self]
  have h := linkingIntegral_update_eq_of_not_mixed hG heq hi 0 hj 0
    (fun l hl => absurd (Subsingleton.elim l 0) hl) (-1) 1
  rw [e, e] at h
  exact h

end Vassiliev
