/-
The block decomposition of a pair of curves crossing once.
-/
import Canon.Lemmas.WRT.LarsenWang.TorusSeed
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The blocks of a one-holed torus

On a finite-dimensional space, the operators of two curves crossing once have an orthonormal basis
in blocks: in a block of length `L` the first is diagonal with the colours `k < L` and the second a
Jacobi matrix which depends on `L` only and has positive entries beside the diagonal.  A vector of
the colour one which the step upwards kills shows a block of length two.

## Main results

* `WRT.LarsenWang.IsTorusPair.exists_blockBasis`: the decomposition;
* `WRT.LarsenWang.exists_mult_ne_zero`: an occurring colour lies in some block;
* `WRT.LarsenWang.mult_two_ne_zero`: the test for a block of length two.
-/

noncomputable section

open Finset
open scoped InnerProductSpace ComplexConjugate

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y : Module.End ℂ V}

/-- The matrix of a block is symmetric. -/
theorem blockMatrix_comm (L : ℕ) (ν : ℝ) (c : ℕ → ℝ) (l k : Fin L) :
    blockMatrix L ν c l k = blockMatrix L ν c k l := by
  simp only [blockMatrix, and_comm (a := (l : ℕ) = 0)]
  rw [add_comm (if (l : ℕ) = k + 1 then _ else _)]

/-- The matrix of a block is real. -/
theorem conj_blockMatrix (L : ℕ) (ν : ℝ) (c : ℕ → ℝ) (l k : Fin L) :
    conj (blockMatrix L ν c l k) = blockMatrix L ν c l k := by
  simp only [blockMatrix]
  split_ifs <;> simp

/-- The matrix of a block joins neighbours only. -/
theorem blockMatrix_eq_zero (L : ℕ) (ν : ℝ) (c : ℕ → ℝ) {l k : Fin L}
    (h1 : (l : ℕ) ≠ k + 1) (h2 : (k : ℕ) ≠ l + 1) (h0 : ¬ ((l : ℕ) = 0 ∧ (k : ℕ) = 0)) :
    blockMatrix L ν c l k = 0 := by
  simp only [blockMatrix, if_neg h1, if_neg h2, if_neg h0, add_zero]

/-- The matrix of a block joins all neighbours, if the squares beside the diagonal are positive. -/
theorem blockMatrix_ne_zero (L : ℕ) (ν : ℝ) {c : ℕ → ℝ} (hc : ∀ k, k + 1 < L → 0 < c k)
    {l k : Fin L} (h : (l : ℕ) = k + 1 ∨ (k : ℕ) = l + 1) : blockMatrix L ν c l k ≠ 0 := by
  wlog h' : (l : ℕ) = k + 1 generalizing l k
  · rw [blockMatrix_comm]
    exact this h.symm (h.resolve_left h')
  simp only [blockMatrix, if_pos h', if_neg (show (k : ℕ) ≠ l + 1 by omega),
    if_neg (show ¬ ((l : ℕ) = 0 ∧ (k : ℕ) = 0) by omega), add_zero]
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hc k (by omega)))

namespace IsTorusPair

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (h : IsTorusPair A m x y) (hm : 0 < m)
include hA h hm

omit hA h in
/-- The steps from a non-zero vector have a length. -/
theorem exists_blockLength {u : V} (hu0 : u ≠ 0) : ∃ L, 0 < L ∧ L ≤ m ∧
    (∀ k < L, blockVector A m x y u k ≠ 0) ∧ ∀ k, L ≤ k → blockVector A m x y u k = 0 := by
  classical
  have hex : ∃ k, blockVector A m x y u k = 0 :=
    ⟨m, IsSeed.blockVector_eq_zero hm le_rfl⟩
  refine ⟨Nat.find hex, Nat.pos_of_ne_zero fun h0 => hu0 ?_,
    Nat.find_min' hex (IsSeed.blockVector_eq_zero hm le_rfl), fun k hk => Nat.find_min hex hk,
    fun k hk => ?_⟩
  · have := Nat.find_spec hex
    rwa [h0] at this
  · induction k, hk using Nat.le_induction with
    | base => exact Nat.find_spec hex
    | succ k _ ih => rw [blockVector, ih, map_zero, map_zero]

/-- The steps from orthogonal seeds are orthogonal. -/
theorem inner_blockVector_eq_zero {u u' : V} {ν ν' : ℝ} (hu : IsSeed A m x y u ν)
    (hu' : IsSeed A m x y u' ν') (huu : ⟪u, u'⟫_ℂ = 0) (k l : ℕ) :
    ⟪blockVector A m x y u k, blockVector A m x y u' l⟫_ℂ = 0 := by
  rcases le_or_gt m k with hk | hk
  · rw [IsSeed.blockVector_eq_zero hm hk, inner_zero_left]
  rcases le_or_gt m l with hl | hl
  · rw [IsSeed.blockVector_eq_zero hm hl, inner_zero_right]
  rcases ne_or_eq k l with hne | rfl
  · exact h.left.inner_eq_zero hA hk hl hne (IsSeed.apply_blockVector hA hu h k)
      (IsSeed.apply_blockVector hA hu' h l)
  clear hl
  induction k with
  | zero => exact huu
  | succ k ih =>
    rw [show blockVector A m x y u (k + 1) =
      colourProj A m x (k + 1) (y (blockVector A m x y u k)) from rfl,
      h.left.isSymmetric_colourProj hA, h.left.colourProj_of_eigen hA hk.le
        (IsSeed.apply_blockVector hA hu' h (k + 1)), if_pos rfl, h.right.isSymmetric,
      ← (show colourProj A m x k (blockVector A m x y u k) = blockVector A m x y u k by
        rw [h.left.colourProj_of_eigen hA (by omega) (IsSeed.apply_blockVector hA hu h k),
          if_pos rfl]), h.left.isSymmetric_colourProj hA, IsSeed.return_eq hA h hm hu',
      inner_smul_right, ih (by omega), mul_zero]

variable [FiniteDimensional ℂ V]

omit hm in
/-- The middle colour has an orthonormal family of seeds spanning it. -/
theorem exists_seeds : ∃ (n : ℕ) (u : Fin n → V) (ν : Fin n → ℝ), Orthonormal ℂ u ∧
    (∀ a, IsSeed A m x y (u a) (ν a)) ∧
      ∀ v, x v = colourValue A (0 : ℕ) • v → v ∈ Submodule.span ℂ (Set.range u) := by
  have hmid : ∀ v ∈ Module.End.eigenspace x (colourValue A (0 : ℕ)),
      colourProj A m x 0 v = v := fun v hv => by
    rw [h.left.colourProj_of_eigen hA (Nat.zero_le m) (Module.End.mem_eigenspace_iff.1 hv),
      if_pos rfl]
  set E₀ := Module.End.eigenspace x (colourValue A (0 : ℕ))
  set N : E₀ →ₗ[ℂ] E₀ := ((colourProj A m x 0).comp (y.comp E₀.subtype)).codRestrict E₀
    fun v => Module.End.mem_eigenspace_iff.2 (h.left.apply_colourProj hA 0 _)
  have hN : N.IsSymmetric := fun a b => by
    show ⟪colourProj A m x 0 (y a), (b : V)⟫_ℂ = ⟪(a : V), colourProj A m x 0 (y b)⟫_ℂ
    rw [h.left.isSymmetric_colourProj hA, hmid b b.2, h.right.isSymmetric,
      ← h.left.isSymmetric_colourProj hA, hmid a a.2]
  set b := hN.eigenvectorBasis (rfl : Module.finrank ℂ E₀ = _)
  refine ⟨_, fun a => (b a : V), hN.eigenvalues rfl, ?_, fun a => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · exact b.orthonormal.comp_linearIsometry E₀.subtypeₗᵢ
  · exact Module.End.mem_eigenspace_iff.1 (b a).2
  · exact congrArg Subtype.val (hN.apply_eigenvectorBasis rfl a)
  · have h1 := congrArg E₀.subtype (b.sum_repr ⟨v, Module.End.mem_eigenspace_iff.2 hv⟩)
    rw [map_sum] at h1
    rw [show v = E₀.subtype ⟨v, Module.End.mem_eigenspace_iff.2 hv⟩ from rfl, ← h1]
    exact sum_mem fun a _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- A stable subspace without the middle colour is zero. -/
theorem eq_bot_of_colourProj_zero {Z : Submodule ℂ V} (hy : ∀ v ∈ Z, y v ∈ Z)
    (h0 : ∀ v ∈ Z, colourProj A m x 0 v = 0) :
    Z = ⊥ := by
  by_contra hZ
  have : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.2 hZ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (LinearMap.restrict y hy)
  obtain ⟨⟨z, hzZ⟩, hz⟩ := hμ.exists_hasEigenvector
  have hzμ : y z = μ • z := congrArg Subtype.val hz.apply_eq_smul
  have hz0 : z ≠ 0 := fun h0 => hz.2 (Subtype.ext h0)
  set P := colourProj A m x
  set w := ∑ k ∈ range m, (-1 : ℂ) ^ k • P k z
  have hw : ∀ l < m, P l w = (-1 : ℂ) ^ l • P l z := fun l hl => by
    rw [map_sum, sum_eq_single l (fun k _ hkl => by
      rw [map_smul, h.left.colourProj_colourProj hA, if_neg hkl.symm, smul_zero])
      (fun hn => absurd (mem_range.2 hl) hn), map_smul, h.left.colourProj_colourProj hA,
      if_pos rfl]
  have hyw : y w = -μ • w := by
    rw [← sum_colourProj hA x hm (y w), smul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hterm : ∀ k ∈ range m, P l ((-1 : ℂ) ^ k • y (P k z)) =
        -(-1 : ℂ) ^ l • P l (y (P k z)) := fun k hk => by
      rw [map_smul]
      by_cases h1 : l = k + 1
      · subst h1
        rw [pow_succ, mul_neg_one, neg_neg]
      by_cases h2 : k = l + 1
      · subst h2
        rw [pow_succ, mul_neg_one]
      have hzero : P l (y (P k z)) = 0 := by
        by_cases h3 : l = 0 ∧ k = 0
        · rw [show P k z = 0 by rw [h3.2]; exact h0 z hzZ, map_zero, map_zero]
        · exact h.left.colourProj_apply_apply_eq_zero hA h.serre_left (mem_range.1 hk)
            (h.left.apply_colourProj hA k z) h1 (Ne.symm h2) h3
      rw [hzero, smul_zero, smul_zero]
    rw [map_sum, map_sum, sum_congr rfl fun k hk => by rw [map_smul y, hterm k hk], ← smul_sum,
      ← map_sum, ← map_sum, sum_colourProj hA x hm, hzμ, map_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hw0 : w ≠ 0 := fun hw0 => hz0 <| by
    rw [← sum_colourProj hA x hm z]
    refine sum_eq_zero fun l hl => ?_
    have := hw l (mem_range.1 hl)
    rw [hw0, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero l (by norm_num))
  obtain ⟨i, -, hi⟩ := h.right.exists_colour_of_eigen hzμ hz0
  obtain ⟨j, -, hj⟩ := h.right.exists_colour_of_eigen hyw hw0
  exact colourValue_ne_neg hA i j (by rw [← hi, ← hj, neg_neg])

/-- **The blocks of a one-holed torus.** -/
theorem exists_blockBasis : ∃ (mult : Fin (m + 1) → ℕ) (ν : Fin (m + 1) → ℝ)
    (c : Fin (m + 1) → ℕ → ℝ)
    (b : OrthonormalBasis (Σ L : Fin (m + 1), Fin L × Fin (mult L)) ℂ V),
    (∀ L k a, x (b ⟨L, k, a⟩) = colourValue A (k : ℕ) • b ⟨L, k, a⟩) ∧
    (∀ L k a, y (b ⟨L, k, a⟩) = ∑ l, blockMatrix L (ν L) (c L) l k • b ⟨L, l, a⟩) ∧
    ∀ L, mult L ≠ 0 → ∀ k, k + 1 < (L : ℕ) → 0 < c L k := by
  classical
  obtain ⟨n, u, νu, hou, hseed, hspan⟩ := exists_seeds hA h
  choose len hlen0 hlenm hne hzero using fun a => exists_blockLength (x := x) (y := y) (A := A) hm
    (hou.ne_zero a)
  let lenF : Fin n → Fin (m + 1) := fun a => ⟨len a, by have := hlenm a; omega⟩
  let g : ∀ L, Fin (Fintype.card {a // lenF a = L}) ≃ {a // lenF a = L} := fun L =>
    (Fintype.equivFin _).symm
  set e := fun a => unitVector A m x y (u a)
  let f : (Σ L : Fin (m + 1), Fin L × Fin (Fintype.card {a // lenF a = L})) → V :=
    fun p => e (g p.1 p.2.2).1 p.2.1
  have hlt : ∀ L (t : Fin (Fintype.card {a // lenF a = L})), (L : ℕ) = len (g L t).1 :=
    fun L t => congrArg Fin.val (g L t).2.symm
  have hee : ∀ a a' k l, a ≠ a' → ⟪e a k, e a' l⟫_ℂ = 0 := fun a a' k l haa => by
    simp only [e, unitVector, inner_smul_left, inner_smul_right]
    rw [inner_blockVector_eq_zero hA h hm (hseed a) (hseed a') (hou.2 haa), mul_zero, mul_zero]
  have hon : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro ⟨L, k, t⟩ ⟨L', k', t'⟩
    by_cases hgg : (g L t).1 = (g L' t').1
    · obtain rfl : L = L' := by rw [← (g L t).2, ← (g L' t').2, hgg]
      obtain rfl : t = t' := (g L).injective (Subtype.ext hgg)
      show ⟪e _ _, e _ _⟫_ℂ = _
      rw [IsSeed.inner_unitVector hA h hm (hseed _) (hne _ _ ((hlt L t) ▸ k.2))]
      by_cases hk : k = k'
      · subst hk
        simp
      · rw [if_neg fun he => hk (Fin.ext he), if_neg]
        rintro he
        cases he
        exact hk rfl
    · show ⟪e _ _, e _ _⟫_ℂ = _
      rw [hee _ _ _ _ hgg, if_neg]
      rintro he
      cases he
      exact hgg rfl
  set Y := Submodule.span ℂ (Set.range f)
  have hmem : ∀ a k, e a k ∈ Y := fun a k => by
    rcases lt_or_ge k (len a) with hk | hk
    · obtain ⟨t, ht⟩ := (g (lenF a)).surjective ⟨a, rfl⟩
      exact Submodule.subset_span ⟨⟨lenF a, ⟨k, hk⟩, t⟩, by simp only [f, ht]⟩
    · simp only [e, unitVector, hzero a k hk, smul_zero]
      exact Y.zero_mem
  have hxY : ∀ v ∈ Y, ∀ k, colourProj A m x k v ∈ Y := fun v hv k => by
    refine (Submodule.span_le.2 ?_ : Y ≤ Y.comap (colourProj A m x k)) hv
    rintro _ ⟨⟨L, l, t⟩, rfl⟩
    show colourProj A m x k (e _ _) ∈ Y
    rw [h.left.colourProj_of_eigen hA (by have := hlenm (g L t).1; have := hlt L t; omega)
      (IsSeed.apply_left_unitVector hA h (hseed _) l) k]
    split_ifs
    · exact hmem _ _
    · exact Y.zero_mem
  have hyY : ∀ v ∈ Y, y v ∈ Y := fun v hv => by
    refine (Submodule.span_le.2 ?_ : Y ≤ Y.comap y) hv
    rintro _ ⟨⟨L, l, t⟩, rfl⟩
    show y (e _ _) ∈ Y
    rw [IsSeed.apply_unitVector hA h hm (hseed _) (hzero _) ⟨l, (hlt L t) ▸ l.2⟩]
    exact sum_mem fun i _ => Y.smul_mem _ (hmem _ _)
  have hY0 : ∀ v, colourProj A m x 0 v ∈ Y := fun v => by
    refine Submodule.span_le.2 ?_ (hspan _ (h.left.apply_colourProj hA 0 v))
    rintro _ ⟨a, rfl⟩
    have h1 := hmem a 0
    rwa [show e a 0 = u a by simp [e, unitVector, blockVector, hou.1 a]] at h1
  have hsp : ⊤ ≤ Y := by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff]
    refine eq_bot_of_colourProj_zero hA h hm (fun v hv => ?_) fun v hv => ?_
    · intro w hw
      rw [← h.right.isSymmetric]
      exact hv _ (hyY w hw)
    · have h1 := hY0 v
      have h2 : colourProj A m x 0 v ∈ Yᗮ := fun w hw => by
        rw [← h.left.isSymmetric_colourProj hA]
        exact hv _ (hxY w hw 0)
      exact Y.disjoint_def.1 Y.orthogonal_disjoint _ h1 h2
  refine ⟨fun L => Fintype.card {a // lenF a = L},
    fun L => if hL : 0 < Fintype.card {a // lenF a = L} then νu (g L ⟨0, hL⟩).1 else 0,
    fun L => if hL : 0 < Fintype.card {a // lenF a = L} then
      returnCoeff A m x y (u (g L ⟨0, hL⟩).1) else 0,
    OrthonormalBasis.mk hon hsp, fun L k t => ?_, fun L k t => ?_, fun L hL k hk => ?_⟩
  · simp only [OrthonormalBasis.coe_mk]
    exact IsSeed.apply_left_unitVector hA h (hseed _) k
  · have hL : 0 < Fintype.card {a // lenF a = L} := t.pos
    simp only [OrthonormalBasis.coe_mk, dif_pos hL, f]
    have hz : ∀ s : Fin (Fintype.card {a // lenF a = L}), ∀ i, (L : ℕ) ≤ i →
        blockVector A m x y (u (g L s).1) i = 0 := fun s i hi => hzero _ i (hlt L s ▸ hi)
    have hn : ∀ s : Fin (Fintype.card {a // lenF a = L}), ∀ i < (L : ℕ),
        blockVector A m x y (u (g L s).1) i ≠ 0 := fun s i hi => hne _ i (hlt L s ▸ hi)
    rw [← IsSeed.blockMatrix_eq hA h hm (hseed (g L t).1) (hseed (g L ⟨0, hL⟩).1)
      (Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ k)) (hn t) (hz t) (hn _) (hz _)]
    exact IsSeed.apply_unitVector hA h hm (hseed _) (hz t) k
  · simp only [dif_pos (Nat.pos_of_ne_zero hL)]
    set s : Fin (Fintype.card {a // lenF a = L}) := ⟨0, Nat.pos_of_ne_zero hL⟩
    have h1 := hne (g L s).1 k (by rw [← hlt L s]; omega)
    have h2 := hne (g L s).1 (k + 1) (by rw [← hlt L s]; omega)
    exact div_pos (by positivity) (by positivity)

end IsTorusPair

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hx : IsCurveOperator A m x)
  {mult : Fin (m + 1) → ℕ} {b : OrthonormalBasis (Σ L : Fin (m + 1), Fin L × Fin (mult L)) ℂ V}
  (hb : ∀ L k a, x (b ⟨L, k, a⟩) = colourValue A (k : ℕ) • b ⟨L, k, a⟩)
include hA hx hb

/-- A vector of colour `k` has coordinates at the colour `k` only. -/
theorem repr_eq_zero {k : ℕ} (hk : k < m) {v : V} (hv : x v = colourValue A k • v)
    {L : Fin (m + 1)} {l : Fin L} (hlk : (l : ℕ) ≠ k) (a : Fin (mult L)) :
    ⟪b ⟨L, l, a⟩, v⟫_ℂ = 0 :=
  hx.inner_eq_zero hA (by have := l.2; have := L.2; omega) hk hlk (hb L l a) hv

/-- An occurring colour lies in some block. -/
theorem exists_mult_ne_zero {k : ℕ} (hk : k < m) {v : V} (hv : x v = colourValue A k • v)
    (hv0 : v ≠ 0) : ∃ L : Fin (m + 1), k < (L : ℕ) ∧ mult L ≠ 0 := by
  by_contra hn
  push Not at hn
  refine hv0 (b.repr.injective ?_)
  ext ⟨L, l, a⟩
  rw [b.repr_apply_apply, map_zero]
  refine repr_eq_zero hA hx hb hk hv (fun hl => ?_) a
  have := hn L (hl ▸ l.2)
  exact (this ▸ a).elim0

/-- **A vector of colour one killed by the step upwards shows a block of length two.** -/
theorem mult_two_ne_zero (hm : 1 < m) {y : Module.End ℂ V} (hy : LinearMap.IsSymmetric y)
    {ν : Fin (m + 1) → ℝ} {c : Fin (m + 1) → ℕ → ℝ}
    (hby : ∀ L k a, y (b ⟨L, k, a⟩) = ∑ l, blockMatrix L (ν L) (c L) l k • b ⟨L, l, a⟩)
    (hc : ∀ L, mult L ≠ 0 → ∀ k, k + 1 < (L : ℕ) → 0 < c L k)
    {v : V} (hv : x v = colourValue A (1 : ℕ) • v) (hv0 : v ≠ 0)
    (h2 : colourProj A m x 2 (y v) = 0) : mult ⟨2, by omega⟩ ≠ 0 := by
  intro hzero
  refine hv0 (b.repr.injective ?_)
  ext ⟨L, l, a⟩
  rw [b.repr_apply_apply, map_zero]
  rcases ne_or_eq (l : ℕ) 1 with hl | hl
  · exact repr_eq_zero hA hx hb hm hv hl a
  have hL : (2 : ℕ) < L := by
    rcases lt_or_eq_of_le (show 2 ≤ (L : ℕ) by have := l.2; omega) with h | h
    · exact h
    · have h0 : mult L = 0 := by rw [← hzero]; exact congrArg mult (Fin.ext h.symm)
      exact (h0 ▸ a).elim0
  set k : Fin L := ⟨2, hL⟩
  have h3 : ⟪b ⟨L, k, a⟩, colourProj A m x 2 (y v)⟫_ℂ = 0 := by rw [h2, inner_zero_right]
  rw [← hx.isSymmetric_colourProj hA, hx.colourProj_of_eigen hA (by have := L.2; omega)
    (hb L k a), if_pos rfl, ← hy, hby, sum_inner, sum_eq_single l (fun i _ hi => by
      rw [inner_smul_left, repr_eq_zero hA hx hb hm hv
        (fun he => hi (Fin.ext (he.trans hl.symm))) a, mul_zero]) (by simp),
    inner_smul_left, conj_blockMatrix] at h3
  exact (mul_eq_zero.1 h3).resolve_left (blockMatrix_ne_zero _ _
    (hc L fun h0 => Fin.elim0 (h0 ▸ a)) (Or.inr (by simp [k, hl])))

end WRT.LarsenWang

end
