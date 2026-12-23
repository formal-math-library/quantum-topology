/-
Root pairings of small rank over the integers: the root datum of `GL₃`, of the torus `𝔾_m²` and
of `SL₂ × SL₂`, each with a base and the heights of its roots.
-/
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.Tactic.FinCases

/-!
# Three root pairings over `ℤ` with their bases

* `gl3` with the base `gl3Base`: the six roots `± (e_i - e_j)` of `GL₃` in `ℤ³`, with simple roots
  `e₁ - e₂` and `e₂ - e₃`; the heights of the roots are `1, 1, 2, -1, -1, -2` (`gl3_height`).
* `torus2` with the base `torus2Base`: the root datum of a split torus of rank two, without roots.
* `a1a1` with the base `a1a1Base`: the reducible root datum of `SL₂ × SL₂`, with roots `± (2, 0)`
  and `± (0, 2)` and coroots `± (1, 0)` and `± (0, 1)`; the heights are `1, 1, -1, -1`
  (`a1a1_height`).

They serve as examples where a value of a root-theoretic invariant has to be computed.
-/

open RootPairing

noncomputable section

namespace RootPairingExamples

/-- The standard pairing on `ℤ²`. -/
def dot2 : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The value of the standard pairing on `ℤ²`. -/
@[simp] lemma dot2_apply (x y : ℤ × ℤ) : dot2 x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The standard pairing on `ℤ²` identifies `ℤ²` with its dual. -/
lemma dot2_bijective : Function.Bijective dot2 := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

/-- The standard pairing on `ℤ²` is perfect. -/
instance dot2PerfPair : dot2.IsPerfPair where
  bijective_left := dot2_bijective
  bijective_right := by
    have : dot2.flip = dot2 := LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, dot2_apply]; ring
    rw [this]; exact dot2_bijective

/-- The standard pairing on `ℤ³`. -/
def dot3 : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The value of the standard pairing on `ℤ³`. -/
@[simp] lemma dot3_apply (x y : ℤ × ℤ × ℤ) :
    dot3 x y = x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := rfl

/-- The standard pairing on `ℤ³` identifies `ℤ³` with its dual. -/
lemma dot3_bijective : Function.Bijective dot3 := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1, 0), f (0, 0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0, 0)
    have h2 := LinearMap.congr_fun h (0, 1, 0)
    have h3 := LinearMap.congr_fun h (0, 0, 1)
    simp at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · ext <;> simp

/-- The standard pairing on `ℤ³` is perfect. -/
instance dot3PerfPair : dot3.IsPerfPair where
  bijective_left := dot3_bijective
  bijective_right := by
    have : dot3.flip = dot3 := LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, dot3_apply]; ring
    rw [this]; exact dot3_bijective

/-- Roots (= coroots) of `GL₃` in `X^*(T) = ℤ³`: `e₁ - e₂, e₂ - e₃, e₁ - e₃` and their negatives. -/
def gl3Root : Fin 6 ↪ ℤ × ℤ × ℤ :=
  ⟨![(1, -1, 0), (0, 1, -1), (1, 0, -1), (-1, 1, 0), (0, -1, 1), (-1, 0, 1)], by decide⟩

/-- The reflections of `GL₃` (the transpositions of `S₃`) as permutations of the six roots. -/
def gl3Perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3]

/-- The root datum of `GL₃`: `X = Y = ℤ³` with the standard pairing. -/
def gl3 : RootPairing (Fin 6) ℤ (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) where
  toLinearMap := dot3
  root := gl3Root
  coroot := gl3Root
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := gl3Perm
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

/-- If an additive submonoid of `ℤ³` contains the roots `e₁ - e₂` and `e₂ - e₃` of `GL₃`, then it
contains every root of `GL₃` or its negative. -/
lemma gl3_root_mem_closure {s : Set (ℤ × ℤ × ℤ)} (h0 : gl3.root 0 ∈ AddSubmonoid.closure s)
    (h1 : gl3.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    gl3.root i ∈ AddSubmonoid.closure s ∨ -gl3.root i ∈ AddSubmonoid.closure s := by
  have h2 : gl3.root 2 = gl3.root 0 + gl3.root 1 := by decide
  have h3 : -gl3.root 3 = gl3.root 0 := by decide
  have h4 : -gl3.root 4 = gl3.root 1 := by decide
  have h5 : -gl3.root 5 = gl3.root 0 + gl3.root 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `{e₁ - e₂, e₂ - e₃}` of `GL₃` (upper-triangular Borel). -/
def gl3Base : gl3.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [gl3, gl3Root] at h
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [gl3, gl3Root] at h
    omega
  root_mem_or_neg_mem := gl3_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := gl3_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

/-- The root datum of the split torus `𝔾_m²`: `X = Y = ℤ²`, no roots. -/
def torus2 : RootPairing Empty ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot2
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m²`. -/
def torus2Base : torus2.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- Roots `±(2, 0), ±(0, 2)` of `SL₂ × SL₂` in `ℤ²`. -/
def a1a1Root : Fin 4 ↪ ℤ × ℤ :=
  ⟨![(2, 0), (0, 2), (-2, 0), (0, -2)], by decide⟩

/-- Coroots `±(1, 0), ±(0, 1)` of `SL₂ × SL₂` in `ℤ²`. -/
def a1a1Coroot : Fin 4 ↪ ℤ × ℤ :=
  ⟨![(1, 0), (0, 1), (-1, 0), (0, -1)], by decide⟩

/-- The reducible root datum `A₁ × A₁` of `SL₂ × SL₂`. -/
def a1a1 : RootPairing (Fin 4) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot2
  root := a1a1Root
  coroot := a1a1Coroot
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := ![Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2, Equiv.swap 1 3]
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

/-- The base `{(2, 0), (0, 2)}` of `A₁ × A₁`. -/
def a1a1Base : a1a1.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a1a1, a1a1Root] at h
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a1a1, a1a1Coroot] at h
    omega
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)

/-- For a base with the two simple roots of indices `0` and `1`, the root `c α₀ + d α₁` has
height `c + d`. -/
lemma height_eq_of_pair {n : ℕ} {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] {P : RootPairing (Fin (n + 2)) ℤ M N} (b : P.Base) (hb : b.support = {0, 1})
    {i : Fin (n + 2)} (c d : ℤ) (h : P.root i = c • P.root 0 + d • P.root 1) :
    b.height i = c + d := by
  rw [Base.height_eq_sum (f := fun j => if j = 0 then c else if j = 1 then d else 0)]
  · rw [hb, Finset.sum_pair (by simp)]; simp
  · rw [hb, Finset.sum_pair (by simp)]; simpa using h

/-- The height of the negative of a root is the negative of its height. -/
lemma height_neg {ι M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {i j : ι} (h : P.root j = -P.root i) :
    b.height j = -b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have hj : P.root j = ∑ l ∈ b.support, (-f) l • P.root l := by
    rw [h, hf]; simp [Finset.sum_neg_distrib]
  rw [Base.height_eq_sum hf, Base.height_eq_sum hj]; simp [Finset.sum_neg_distrib]

/-- The heights of the six roots of `GL₃` with respect to `gl3Base`. -/
lemma gl3_height (i : Fin 6) : gl3Base.height i = ![1, 1, 2, -1, -1, -2] i := by
  fin_cases i
  · exact (height_eq_of_pair gl3Base rfl 1 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 0 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 1 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl (-1) 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 0 (-1) (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl (-1) (-1) (by decide)).trans (by decide)

/-- The heights of the four roots of `SL₂ × SL₂` with respect to `a1a1Base`. -/
lemma a1a1_height (i : Fin 4) : a1a1Base.height i = ![1, 1, -1, -1] i := by
  fin_cases i
  · exact (height_eq_of_pair a1a1Base rfl 1 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl 0 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl (-1) 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl 0 (-1) (by decide)).trans (by decide)

end RootPairingExamples
