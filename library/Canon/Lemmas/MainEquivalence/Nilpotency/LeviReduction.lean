/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Nilpotency.RootDecomposition

/-!
# Hensel's lemma for the centraliser of a coweight

Let `v` be a tangent vector of a split reductive group over power series, whose constant term is a
vector `s` of the torus plus a nilpotent one that commutes with it. If `s` does not vanish on the
roots that a coweight `l` moves, then `v` is conjugate to a vector that commutes with `l`: the
commutator with the constant term is invertible on the sums of moved root vectors, so the part of
`v` that `l` moves is removed term by term.

## Main results

* `PowerSeries.exists_algHom_of_dvd`: limits of maps of algebras to power series.
* `HopfAlgebra.exists_tangentAdjoint_commute`: Hensel's lemma.
-/

noncomputable section

open Matrix
open scoped PowerSeries

universe u

/-- **Limits of maps to power series**: maps of algebras that agree to higher and higher order have
a limit. -/
theorem PowerSeries.exists_algHom_of_dvd {k A R : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (f : ℕ → A →ₐ[k] R⟦X⟧)
    (hf : ∀ m a, (PowerSeries.X : R⟦X⟧) ^ m ∣ f (m + 1) a - f m a) :
    ∃ g : A →ₐ[k] R⟦X⟧, ∀ m a, (PowerSeries.X : R⟦X⟧) ^ m ∣ g a - f m a := by
  have h (i m : ℕ) (him : i < m) (a : A) :
      PowerSeries.coeff i (f m a) = PowerSeries.coeff i (f (i + 1) a) := by
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact PowerSeries.X_pow_dvd_iff.1 (hf m a) i hm
  refine ⟨{
    toFun := fun a ↦ PowerSeries.mk fun i ↦ PowerSeries.coeff i (f (i + 1) a)
    map_one' := PowerSeries.ext fun i ↦ by simp
    map_mul' := fun a b ↦ PowerSeries.ext fun i ↦ ?_
    map_zero' := PowerSeries.ext fun i ↦ by simp
    map_add' := fun a b ↦ PowerSeries.ext fun i ↦ by simp
    commutes' := fun c ↦ PowerSeries.ext fun i ↦ by simp }, fun m a ↦ ?_⟩
  · rw [PowerSeries.coeff_mk, map_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, h p.1 _ (by omega), h p.2 _ (by omega)]
  · refine PowerSeries.X_pow_dvd_iff.2 fun i hi ↦ ?_
    rw [map_sub, h i m hi]
    exact sub_eq_zero.2 (PowerSeries.coeff_mk i fun i ↦ PowerSeries.coeff i (f (i + 1) a))

namespace HopfAlgebra

/-- The constant term of power series, over a base ring. -/
def constantAlgHom (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] : R⟦X⟧ →ₐ[k] R :=
  { PowerSeries.constantCoeff (R := R) with
    commutes' := fun c ↦ by simp [PowerSeries.algebraMap_apply] }

namespace WeightRep

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  [Field K] [Algebra k K]

variable (K) in
/-- The span of the root vectors that a coweight moves. -/
def movedSpan (l : Y) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K {A | ∃ p, D.P.root' p l ≠ 0 ∧ A = (V.rootMat p).map (algebraMap k K)}

variable {V} {l : Y}

/-- The commutator of two tangent vectors is a tangent vector. -/
theorem exists_tangentMat_eq_commutator {T : H →ₐc[k] AddMonoidAlgebra k X} (V : WeightRep T n)
    (u v : tangentSpace k H K) :
    ∃ w : tangentSpace k H K,
      V.tangentMat w = V.tangentMat u * V.tangentMat v - V.tangentMat v * V.tangentMat u := by
  have h := V.tangentMat_tangentAdjoint_mul (tangentPoint u) (tangentBaseChange (inlAlgHom k K) v)
  generalize tangentAdjoint (tangentPoint u) (tangentBaseChange (inlAlgHom k K) v) = w at h
  rw [mat_tangentPoint, map_tangentMat, mul_add, add_mul, mul_one, one_mul] at h
  have h1 (i j : Fin n) : (V.tangentMat w i j).fst = V.tangentMat v i j := by
    simpa [mul_apply, TrivSqZeroExt.fst_sum] using congrArg (fun A ↦ (A i j).fst) h
  refine ⟨tangentCompose ((TrivSqZeroExt.sndHom K K).restrictScalars k) w, ?_⟩
  ext i j
  have h2 := congrArg (fun A ↦ (A i j).snd) h
  rw [Matrix.sub_apply, eq_sub_iff_add_eq]
  change (V.tangentMat w i j).snd + _ = _
  simpa [mul_apply, TrivSqZeroExt.snd_sum, h1, mul_comm] using h2

/-- An entry of a sum of moved root vectors raises the weight by a moved root. -/
theorem exists_root_of_mem_movedSpan [NeZero (2 : k)] {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ V.movedSpan K l) {i j : Fin n} (h : A i j ≠ 0) :
    ∃ p, D.P.root' p l ≠ 0 ∧ V.χ i - V.χ j = D.P.root p := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨p, hp, rfl⟩ := hA
    exact ⟨p, hp, V.sub_eq_root_of_rootMat_ne_zero fun h0 ↦ h (by simp [h0])⟩
  | zero => exact absurd rfl h
  | add A B _ _ hA hB =>
    by_cases h0 : A i j = 0
    · exact hB fun h1 ↦ h (by simp [h0, h1])
    · exact hA h0
  | smul c A _ hA => exact hA fun h0 ↦ h (by simp [h0])

/-- A sum of moved root vectors has entries between different degrees only. -/
theorem apply_eq_zero_of_mem_movedSpan [NeZero (2 : k)] {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ V.movedSpan K l) {i j : Fin n} (h : V.exps l i = V.exps l j) : A i j = 0 := by
  by_contra h0
  obtain ⟨p, hp, hχ⟩ := exists_root_of_mem_movedSpan hA h0
  refine hp ?_
  change D.P.toLinearMap (D.P.root p) l = 0
  rw [← hχ, map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.2 h

/-- Sums of moved root vectors are tangent vectors. -/
theorem exists_tangentMat_eq_of_mem {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ V.movedSpan K l) :
    ∃ u : tangentSpace k H K, V.tangentMat u = A := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨p, -, rfl⟩ := hA
    exact ⟨_, V.tangentMat_rootTangent p⟩
  | zero => exact ⟨0, map_zero V.tangentMat⟩
  | add A B _ _ hA hB =>
    obtain ⟨u, rfl⟩ := hA
    obtain ⟨v, rfl⟩ := hB
    exact ⟨u + v, map_add V.tangentMat u v⟩
  | smul c A _ hA =>
    obtain ⟨u, rfl⟩ := hA
    exact ⟨c • u, map_smul V.tangentMat c u⟩

variable (V) in
/-- The difference of the values of a coweight at the weights of a non-zero entry of a root
vector. -/
theorem root'_eq_sub_of_rootMat_ne_zero [NeZero (2 : k)] {p : ι} {i j : Fin n}
    (h : V.rootMat p i j ≠ 0) (l : Y) : D.P.root' p l = V.exps l i - V.exps l j := by
  change D.P.toLinearMap (D.P.root p) l = D.P.toLinearMap (V.χ i) l - D.P.toLinearMap (V.χ j) l
  rw [← V.sub_eq_root_of_rootMat_ne_zero h, map_sub, LinearMap.sub_apply]

variable (V) in
/-- The part of a tangent vector that a coweight moves is a sum of moved root vectors. -/
theorem moved_tangentMat_mem [NeZero (2 : k)] [Finite ι] (u : tangentSpace k H K) (l : Y) :
    (of fun i j ↦ if V.exps l i = V.exps l j then 0 else V.tangentMat u i j) ∈
      V.movedSpan K l := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, a, h⟩ := V.exists_tangentMat_eq u
  have h1 : (of fun i j ↦ if V.exps l i = V.exps l j then 0 else V.tangentMat u i j) =
      ∑ p with D.P.root' p l ≠ 0, a p • (V.rootMat p).map (algebraMap k K) := by
    ext i j
    have h2 (p : ι) (hp : (a p • (V.rootMat p).map (algebraMap k K)) i j ≠ 0) :
        D.P.root' p l = V.exps l i - V.exps l j :=
      V.root'_eq_sub_of_rootMat_ne_zero (fun h0 ↦ hp (by simp [h0])) l
    rw [of_apply, h, Matrix.sum_apply]
    split_ifs with hij
    · refine (Finset.sum_eq_zero fun p hp ↦ by_contra fun h0 ↦ ?_).symm
      exact (Finset.mem_filter_univ p).1 hp (by rw [h2 p h0, hij, sub_self])
    · rw [Finset.sum_filter_of_ne fun p _ hp ↦ by rwa [h2 p hp, sub_ne_zero], Matrix.add_apply,
        diagonal_apply_ne _ fun h0 ↦ hij (by rw [h0]), zero_add, Matrix.sum_apply]
  rw [h1]
  exact sum_mem fun p hp ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨p, (Finset.mem_filter.1 hp).2, rfl⟩)

section

variable [NeZero (2 : k)] {s : X →+ K} {N : Matrix (Fin n) (Fin n) K}
  (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0)
  (hl : ∀ i, D.P.root' i l ≠ 0 → s (D.P.root i) ≠ 0)

include hsN hl in
/-- A sum of a torus vector `s` and a nilpotent one that commute, with `s` regular on the roots that
a coweight moves, is fixed by the coweight. -/
theorem eq_zero_of_tangentMat_eq [Finite ι] {v : tangentSpace k H K}
    (hv : V.tangentMat v = diagonal (fun i ↦ s (V.χ i)) + N) {i j : Fin n}
    (hij : V.exps l i ≠ V.exps l j) : V.tangentMat v i j = 0 := by
  have := Fintype.ofFinite ι
  by_contra h0
  have hne : i ≠ j := fun h ↦ hij (by rw [h])
  have h1 := V.moved_tangentMat_mem v l
  obtain ⟨p, hp, hχ⟩ := exists_root_of_mem_movedSpan h1 (i := i) (j := j)
    (by rwa [of_apply, if_neg hij])
  refine h0 ?_
  rw [hv, Matrix.add_apply, diagonal_apply_ne _ hne, zero_add]
  exact hsN i j fun h ↦ hl p hp (by rw [← hχ, map_sub, h, sub_self])

include hl in
/-- A sum of moved root vectors that commutes with the sum of `s` and a commuting nilpotent matrix
is zero. -/
theorem eq_zero_of_commute (hN : IsNilpotent N) (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ V.movedSpan K l)
    (h : Commute (diagonal (fun i ↦ s (V.χ i)) + N) A) : A = 0 := by
  set S : Matrix (Fin n) (Fin n) K := diagonal fun i ↦ s (V.χ i) with hS
  have hSN : S * N = N * S := by
    ext i j
    rw [hS, diagonal_mul, mul_diagonal]
    by_cases h0 : s (V.χ i) = s (V.χ j)
    · rw [h0, mul_comm]
    · rw [hsN i j h0, mul_zero, zero_mul]
  let a : Module.End K (Matrix (Fin n) (Fin n) K) := LinearMap.mulLeft K S - LinearMap.mulRight K S
  let c : Module.End K (Matrix (Fin n) (Fin n) K) := LinearMap.mulRight K N - LinearMap.mulLeft K N
  have hac : Commute a c := by
    refine LinearMap.ext fun B ↦ ?_
    change S * (B * N - N * B) - (B * N - N * B) * S = (S * B - B * S) * N - N * (S * B - B * S)
    simp only [mul_sub, sub_mul, mul_assoc, ← hSN]
    rw [← mul_assoc S N, hSN, mul_assoc N S]
    abel
  obtain ⟨m, hm⟩ : IsNilpotent c := (LinearMap.commute_mulLeft_right N N).symm.isNilpotent_sub
    ((LinearMap.isNilpotent_mulRight_iff K N).2 hN) ((LinearMap.isNilpotent_mulLeft_iff K N).2 hN)
  have h1 : a A = c A := by
    have h2 : (S + N) * A = A * (S + N) := h
    rw [add_mul, mul_add] at h2
    change S * A - A * S = A * N - N * A
    rw [sub_eq_sub_iff_add_eq_add, h2, add_comm]
  have h2 (m : ℕ) : (a ^ m) A = (c ^ m) A := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, (hac.pow_right m).eq,
        Module.End.mul_apply, h1, ← Module.End.mul_apply, ← pow_succ]
  have h3 (m : ℕ) (i j : Fin n) : (a ^ m) A i j = (s (V.χ i) - s (V.χ j)) ^ m * A i j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      change (S * (a ^ m) A - (a ^ m) A * S) i j = _
      rw [Matrix.sub_apply, hS, diagonal_mul, mul_diagonal, ih]
      ring
  ext i j
  by_contra h0
  obtain ⟨p, hp, hχ⟩ := exists_root_of_mem_movedSpan hA h0
  have h4 := h3 m i j
  rw [h2, hm, LinearMap.zero_apply, Matrix.zero_apply, eq_comm, mul_eq_zero] at h4
  exact hl p hp (by rw [← hχ, map_sub]; exact eq_zero_of_pow_eq_zero (h4.resolve_right h0))

include hsN hl in
/-- The commutator with the sum of `s` and a commuting nilpotent matrix is invertible on the sums of
moved root vectors. -/
theorem exists_commutator_eq [Finite ι] (hN : IsNilpotent N) {v : tangentSpace k H K}
    (hv : V.tangentMat v = diagonal (fun i ↦ s (V.χ i)) + N) {B : Matrix (Fin n) (Fin n) K}
    (hB : B ∈ V.movedSpan K l) :
    ∃ A ∈ V.movedSpan K l, A * V.tangentMat v - V.tangentMat v * A = B := by
  let f : Module.End K (Matrix (Fin n) (Fin n) K) :=
    LinearMap.mulRight K (V.tangentMat v) - LinearMap.mulLeft K (V.tangentMat v)
  have hf : ∀ A ∈ V.movedSpan K l, f A ∈ V.movedSpan K l := by
    intro A hA
    obtain ⟨u, hu⟩ := exists_tangentMat_eq_of_mem hA
    obtain ⟨w, hw⟩ := exists_tangentMat_eq_commutator V u v
    rw [hu] at hw
    have h1 := V.moved_tangentMat_mem w l
    convert h1 using 1
    ext i j
    change (A * V.tangentMat v - V.tangentMat v * A) i j = _
    rw [of_apply, hw]
    split_ifs with hij
    · rw [Matrix.sub_apply, mul_apply, mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro m _
        by_cases h2 : V.exps l i = V.exps l m
        · rw [apply_eq_zero_of_mem_movedSpan hA (h2.symm.trans hij), mul_zero]
        · rw [eq_zero_of_tangentMat_eq hsN hl hv h2, zero_mul]
      · intro m _
        by_cases h2 : V.exps l m = V.exps l j
        · rw [apply_eq_zero_of_mem_movedSpan hA (hij.trans h2.symm), zero_mul]
        · rw [eq_zero_of_tangentMat_eq hsN hl hv h2, mul_zero]
    · rfl
  have hinj : Function.Injective (f.restrict hf) := by
    refine (injective_iff_map_eq_zero _).2 fun A hA ↦ Subtype.ext ?_
    have h1 : A.1 * V.tangentMat v - V.tangentMat v * A.1 = 0 := congrArg Subtype.val hA
    refine eq_zero_of_commute hl hN hsN A.2 ?_
    rw [← hv]
    exact (sub_eq_zero.1 h1).symm
  obtain ⟨A, hA⟩ := LinearMap.surjective_of_injective hinj ⟨B, hB⟩
  exact ⟨A.1, A.2, congrArg Subtype.val hA⟩

end

/-- A sum of moved root vectors is the leading term of a point over power series that is congruent
to the unit. -/
theorem exists_mat_eq_one_add {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ V.movedSpan K l) {m : ℕ}
    (hm : m ≠ 0) : ∃ (g : Points k H K⟦X⟧) (C : Matrix (Fin n) (Fin n) K⟦X⟧),
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})) g = 1 ∧
        V.mat g = 1 + (PowerSeries.X : K⟦X⟧) ^ m • C ∧ C.map PowerSeries.constantCoeff = A := by
  suffices h : ∀ c : K, ∃ (g : Points k H K⟦X⟧) (C : Matrix (Fin n) (Fin n) K⟦X⟧),
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})) g = 1 ∧
        V.mat g = 1 + (PowerSeries.X : K⟦X⟧) ^ m • C ∧ C.map PowerSeries.constantCoeff = c • A by
    simpa using h 1
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨p, -, rfl⟩ := hA
    intro c
    obtain ⟨B, hB⟩ := V.exists_mat_x_eq p ((PowerSeries.X : K⟦X⟧) ^ m * PowerSeries.C c)
    refine ⟨D.x p ((PowerSeries.X : K⟦X⟧) ^ m * PowerSeries.C c),
      PowerSeries.C c • ((V.rootMat p).map (algebraMap k K⟦X⟧) +
        ((PowerSeries.X : K⟦X⟧) ^ m * PowerSeries.C c) • B), ?_, hB.trans (by rw [mul_smul]), ?_⟩
    · rw [D.map_x, ← D.x_zero p]
      congr 1
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · ext i j
      simp [hm, PowerSeries.algebraMap_apply]
  | zero => exact fun c ↦ ⟨1, 0, by simp, by simp [V.mat_one], by ext; simp⟩
  | add A B _ _ hA hB =>
    intro c
    obtain ⟨g, C, h1, h2, h3⟩ := hA c
    obtain ⟨g', C', h1', h2', h3'⟩ := hB c
    refine ⟨g * g', C + C' + (PowerSeries.X : K⟦X⟧) ^ m • (C * C'),
      by rw [map_mul, h1, h1', mul_one], ?_, ?_⟩
    · rw [V.mat_mul, h2, h2']
      simp only [mul_add, add_mul, mul_one, one_mul, smul_add, smul_mul_assoc, mul_smul_comm]
      abel
    · ext i j
      simpa [hm, mul_add] using congrArg₂ (· + ·) (congrFun₂ h3 i j) (congrFun₂ h3' i j)
  | smul d A _ hA => exact fun c ↦ by simpa [mul_smul] using hA (c * d)

/-- **One step of Hensel's lemma**: the lowest term of the part of a tangent vector that a coweight
moves is removed by a point that is congruent to the unit. -/
theorem exists_dvd_tangentAdjoint [NeZero (2 : k)] [Finite ι] {s : X →+ K}
    {N : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N)
    (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0)
    (hl : ∀ i, D.P.root' i l ≠ 0 → s (D.P.root i) ≠ 0) {v₀ : tangentSpace k H K}
    (hv₀ : V.tangentMat v₀ = diagonal (fun i ↦ s (V.χ i)) + N) {v : tangentSpace k H K⟦X⟧}
    (hv : (V.tangentMat v).map PowerSeries.constantCoeff = V.tangentMat v₀) {m : ℕ} (hm : m ≠ 0)
    (h : ∀ i j, V.exps l i ≠ V.exps l j → (PowerSeries.X : K⟦X⟧) ^ m ∣ V.tangentMat v i j) :
    ∃ g : Points k H K⟦X⟧,
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})) g = 1 ∧
        ∀ i j, V.exps l i ≠ V.exps l j →
          (PowerSeries.X : K⟦X⟧) ^ (m + 1) ∣ V.tangentMat (tangentAdjoint g v) i j := by
  let w := tangentCompose ((PowerSeries.coeff (R := K) m).restrictScalars k) v
  obtain ⟨A, hA, hAw⟩ := exists_commutator_eq hsN hl hN hv₀ (V.moved_tangentMat_mem w l)
  obtain ⟨g, C, hg, hgC, hC⟩ := exists_mat_eq_one_add (neg_mem hA) hm
  refine ⟨g, hg, fun i j hij ↦ ?_⟩
  have h1 := V.tangentMat_tangentAdjoint_mul g v
  generalize V.tangentMat (tangentAdjoint g v) = T at h1
  rw [hgC, mul_add, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc] at h1
  let φ := (PowerSeries.constantCoeff (R := K)).mapMatrix (m := Fin n)
  have h2 : φ T = V.tangentMat v₀ := by
    refine Eq.trans ?_ hv
    ext a b
    simpa [φ, hm] using congrArg PowerSeries.constantCoeff (congrFun₂ h1 a b)
  have h3 : φ (C * V.tangentMat v - T * C) =
      -(A * V.tangentMat v₀ - V.tangentMat v₀ * A) := by
    rw [map_sub, map_mul, map_mul, h2, show φ C = -A from hC, show φ (V.tangentMat v) = _ from hv]
    noncomm_ring
  obtain ⟨t, ht⟩ := h i j hij
  have h4 : T i j = (PowerSeries.X : K⟦X⟧) ^ m * (t + (C * V.tangentMat v - T * C) i j) := by
    have h5 := congrFun₂ h1 i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ht] at h5
    rw [smul_eq_mul, smul_eq_mul] at h5
    rw [Matrix.sub_apply, mul_add, mul_sub, ← add_sub_assoc, ← h5, add_sub_cancel_right]
  have h5 : PowerSeries.constantCoeff ((C * V.tangentMat v - T * C) i j) = -V.tangentMat w i j := by
    refine (congrFun₂ h3 i j).trans ?_
    rw [hAw, Matrix.neg_apply, of_apply, if_neg hij]
  have h6 : V.tangentMat w i j = PowerSeries.constantCoeff t := by
    change PowerSeries.coeff m (V.tangentMat v i j) = _
    rw [ht, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [h4, pow_succ]
  refine mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 ?_)
  rw [map_add, h5, h6, add_neg_cancel]

end WeightRep

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  [Field K] [Algebra k K]

/-- **Hensel's lemma for the centraliser of a coweight.** A tangent vector over power series whose
constant term is a torus vector `s` plus a nilpotent one that commutes with it, with `s` regular on
the roots that do not vanish at `l`, is conjugate to one that commutes with `l`. -/
theorem exists_tangentAdjoint_commute [NeZero (2 : k)] [Finite ι] {v : tangentSpace k H K⟦X⟧}
    {s : X →+ K} {N : Matrix (Fin n) (Fin n) K}
    (hv : V.tangentMat (tangentBaseChange (constantAlgHom k K) v) =
      diagonal (fun i ↦ s (V.χ i)) + N) (hN : IsNilpotent N)
    (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0) {l : Y}
    (hl : ∀ i, D.P.root' i l ≠ 0 → s (D.P.root i) ≠ 0) :
    ∃ c : Points k H K⟦X⟧, pointsMap k H (constantAlgHom k K) c = 1 ∧
      ∀ i j, V.exps l i ≠ V.exps l j → V.tangentMat (tangentAdjoint c v) i j = 0 := by
  let q (m : ℕ) := Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})
  have hq (m : ℕ) (a : K⟦X⟧) : q m a = 0 ↔ (PowerSeries.X : K⟦X⟧) ^ m ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hqc (m : ℕ) (g g' : Points k H K⟦X⟧) : pointsMap k H (q m) g = pointsMap k H (q m) g' ↔
      ∀ a, (PowerSeries.X : K⟦X⟧) ^ m ∣ g.toAlgHom a - g'.toAlgHom a := by
    rw [← Points.toAlgHom_injective.eq_iff, AlgHom.ext_iff]
    refine forall_congr' fun a ↦ ?_
    rw [← hq, map_sub, sub_eq_zero]
    rfl
  -- congruent points have the same constant term
  have hq₀ (m : ℕ) (g g' : Points k H K⟦X⟧)
      (h : pointsMap k H (q (m + 1)) g = pointsMap k H (q (m + 1)) g') :
      pointsMap k H (constantAlgHom k K) g = pointsMap k H (constantAlgHom k K) g' := by
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ sub_eq_zero.1 ?_)
    exact (map_sub (PowerSeries.constantCoeff (R := K)) _ _).symm.trans
      (PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ m.succ_ne_zero).trans ((hqc _ g g').1 h a)))
  let P (m : ℕ) (c : Points k H K⟦X⟧) : Prop := pointsMap k H (constantAlgHom k K) c = 1 ∧
    ∀ i j, V.exps l i ≠ V.exps l j →
      (PowerSeries.X : K⟦X⟧) ^ (m + 1) ∣ V.tangentMat (tangentAdjoint c v) i j
  have h0 : P 0 1 := by
    refine ⟨map_one _, fun i j hij ↦ ?_⟩
    rw [tangentAdjoint_one, LinearMap.id_apply, zero_add, pow_one]
    exact PowerSeries.X_dvd_iff.2 (WeightRep.eq_zero_of_tangentMat_eq hsN hl hv hij)
  have hstep (m : ℕ) (c : Points k H K⟦X⟧) (hc : P m c) : ∃ c', P (m + 1) c' ∧
      pointsMap k H (q (m + 1)) c' = pointsMap k H (q (m + 1)) c := by
    have h1 : (V.tangentMat (tangentAdjoint c v)).map PowerSeries.constantCoeff =
        V.tangentMat (tangentBaseChange (constantAlgHom k K) v) := by
      change V.tangentMat (tangentBaseChange (constantAlgHom k K) (tangentAdjoint c v)) = _
      rw [tangentMap_tangentAdjoint, hc.1, tangentAdjoint_one, LinearMap.id_apply]
    obtain ⟨g, hg, hgc⟩ := WeightRep.exists_dvd_tangentAdjoint hN hsN hl hv h1 m.succ_ne_zero hc.2
    have h2 : pointsMap k H (q (m + 1)) (g * c) = pointsMap k H (q (m + 1)) c := by
      rw [map_mul, hg, one_mul]
    refine ⟨g * c, ⟨(hq₀ m _ _ h2).trans hc.1, fun i j hij ↦ ?_⟩, h2⟩
    rw [tangentAdjoint_mul]
    exact hgc i j hij
  choose f hf hf' using hstep
  let c (m : ℕ) : {c // P m c} :=
    Nat.rec (motive := fun m ↦ {c // P m c}) ⟨1, h0⟩ (fun m c ↦ ⟨f m c.1 c.2, hf m c.1 c.2⟩) m
  obtain ⟨g, hg⟩ := PowerSeries.exists_algHom_of_dvd (fun m ↦ (c m).1.toAlgHom) fun m a ↦
    (pow_dvd_pow _ m.le_succ).trans ((hqc (m + 1) _ _).1 (hf' m (c m).1 (c m).2) a)
  have hgc (m : ℕ) : pointsMap k H (q m) (Points.ofAlgHom k H g) = pointsMap k H (q m) (c m).1 :=
    (hqc m _ _).2 fun a ↦ by rw [Points.toAlgHom_ofAlgHom]; exact hg m a
  refine ⟨Points.ofAlgHom k H g, (hq₀ 0 _ _ (hgc 1)).trans (c 1).2.1, fun i j hij ↦ ?_⟩
  have h2 (m : ℕ) :
      (PowerSeries.X : K⟦X⟧) ^ m ∣ V.tangentMat (tangentAdjoint (Points.ofAlgHom k H g) v) i j := by
    rw [← hq]
    have h3 := congrArg (fun w ↦ V.tangentMat w i j)
      (tangentMap_tangentAdjoint (q m) (Points.ofAlgHom k H g) v)
    rw [hgc, ← tangentMap_tangentAdjoint] at h3
    exact h3.trans ((hq _ _).2 ((pow_dvd_pow _ m.le_succ).trans ((c m).2.2 i j hij)))
  exact PowerSeries.ext fun m ↦ PowerSeries.X_pow_dvd_iff.1 (h2 (m + 1)) m m.lt_succ_self

end HopfAlgebra
