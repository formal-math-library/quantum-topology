import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.RootSpaces
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The roots of Serre's Lie algebra in finite type

For a Cartan datum of finite type over a field of characteristic zero the non-zero pieces of
non-zero degree are lines, their degrees are the positive roots of the datum and their negatives,
and the Lie algebra has finite dimension.
-/

noncomputable section

namespace Canon.SerreAlgebra

open Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]

omit [DecidableEq I] in
/-- In finite type a degree is determined by its values on the coroots. -/
theorem eq_of_coroot_eq (hD : D.IsFiniteType) {γ δ : I →₀ ℤ}
    (h : ∀ i, D.rootLattice.coroot i γ = D.rootLattice.coroot i δ) : γ = δ := by
  by_contra hne
  have h0 : ∀ x : I →₀ ℤ, D.form x (γ - δ) = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | single i m =>
      rw [← smul_single_one, map_smul, LinearMap.smul_apply, D.form_single_one_left, map_sub, h i,
        sub_self, mul_zero, smul_zero]
  exact (hD.2 _ (sub_ne_zero.2 hne)).ne' (h0 _)

/-- The pieces are independent. -/
theorem iSupIndep_piece (hD : D.IsFiniteType) : iSupIndep (piece D k) := by
  let w : (I →₀ ℤ) → I → k := fun γ i => (D.rootLattice.coroot i γ : k)
  have hw : Function.Injective w := fun γ δ e => eq_of_coroot_eq hD fun i => by
    simpa [w] using congrFun e i
  have hle : piece D k ≤ fun γ => ⨅ i,
      Module.End.maxGenEigenspace (LieAlgebra.ad k _ (genH k (Matrix.of D.a) i)) (w γ i) :=
    fun γ x hx => by
      refine Submodule.mem_iInf _ |>.2 fun i => Module.End.eigenspace_le_maxGenEigenspace ?_
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, lie_genH_of_mem hx,
        Int.cast_smul_eq_zsmul]
  refine iSupIndep.mono ?_ hle
  exact (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => LieAlgebra.ad k (D.lieAlgebra k) (genH k (Matrix.of D.a) i))
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (by
      simp only [Commute, SemiconjBy]
      refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, LieAlgebra.ad_apply]
      rw [leibniz_lie, (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_H, zero_lie,
        zero_add]) φ).comp hw

/-- An element of weight `γ` has degree `γ`. -/
theorem mem_piece_iff (hD : D.IsFiniteType) {γ : I →₀ ℤ} {x : D.lieAlgebra k} :
    x ∈ piece D k γ ↔
      ∀ i, ⁅genH k (Matrix.of D.a) i, x⁆ = D.rootLattice.coroot i γ • x := by
  classical
  refine ⟨fun h i => lie_genH_of_mem h i, fun h => ?_⟩
  have hx : x ∈ ⨆ δ, piece D k δ := (iSup_piece (D := D) (k := k)).symm ▸ Submodule.mem_top
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 hx
  have key : ∀ δ, δ ≠ γ → c δ = 0 := fun δ hδ => by
    obtain ⟨i, hi⟩ : ∃ i, D.rootLattice.coroot i δ ≠ D.rootLattice.coroot i γ := by
      by_contra hcon
      exact hδ (eq_of_coroot_eq hD fun i => not_not.1 fun e => hcon ⟨i, e⟩)
    have h1 : c.sum (fun ε y => (D.rootLattice.coroot i ε - D.rootLattice.coroot i γ) • y) = 0 := by
      simp only [Finsupp.sum, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [sub_eq_zero]
      refine Eq.trans ?_ (h i)
      rw [Finsupp.sum, lie_sum]
      exact Finset.sum_congr rfl fun ε _ => (lie_genH_of_mem (hc ε) i).symm
    by_cases hδs : δ ∈ c.support
    · have h2 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
        (iSupIndep_piece (D := D) (k := k) hD)
      have h3 := h2 c.support (fun ε => (D.rootLattice.coroot i ε - D.rootLattice.coroot i γ) • c ε)
        (fun ε _ => zsmul_mem (hc ε) _) h1 δ hδs
      rw [← Int.cast_smul_eq_zsmul k, smul_eq_zero] at h3
      exact h3.resolve_left (by exact_mod_cast sub_ne_zero.2 hi)
    · exact Finsupp.notMem_support_iff.1 hδs
  rw [Finsupp.sum, Finset.sum_eq_single γ (fun δ _ hδ => key δ hδ) (by simp)]
  exact hc γ

/-- The bracket adds degrees. -/
theorem lie_mem_piece (hD : D.IsFiniteType) {γ δ : I →₀ ℤ} {x y : D.lieAlgebra k}
    (hx : x ∈ piece D k γ) (hy : y ∈ piece D k δ) : ⁅x, y⁆ ∈ piece D k (γ + δ) :=
  (mem_piece_iff hD).2 fun i => by
    rw [leibniz_lie, lie_genH_of_mem hx, lie_genH_of_mem hy, zsmul_lie, lie_zsmul, ← add_smul,
      map_add]

omit [CharZero k] in
/-- The adjoint action of `e i` is locally nilpotent. -/
theorem exists_ad_genE_pow_eq_zero (i : I) (x : D.lieAlgebra k) :
    ∃ n, (LieAlgebra.ad k _ (genE k (Matrix.of D.a) i) ^ n) x = 0 := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  set e := LieAlgebra.ad k (D.lieAlgebra k) (genE k (Matrix.of D.a) i) with he
  have key : ∀ s m n (a b : D.lieAlgebra k), (e ^ m) a = 0 → (e ^ n) b = 0 → m + n ≤ s + 1 →
      (e ^ s) ⁅a, b⁆ = 0 := by
    intro s
    induction s with
    | zero =>
      intro m n a b ha hb hmn
      rcases m with _ | m
      · simp [show a = 0 by simpa using ha]
      · obtain rfl : n = 0 := by omega
        simp [show b = 0 by simpa using hb]
    | succ s ih =>
      intro m n a b ha hb hmn
      rcases m with _ | m
      · simp [show a = 0 by simpa using ha]
      rcases n with _ | n
      · simp [show b = 0 by simpa using hb]
      rw [pow_succ, Module.End.mul_apply, show e ⁅a, b⁆ = ⁅e a, b⁆ + ⁅a, e b⁆ from
          leibniz_lie (genE k (Matrix.of D.a) i) a b,
        map_add, ih m (n + 1) _ _ (by rwa [← Module.End.mul_apply, ← pow_succ]) hb (by omega),
        ih (m + 1) n _ _ ha (by rwa [← Module.End.mul_apply, ← pow_succ]) (by omega), add_zero]
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { carrier := {y | ∃ n, (e ^ n) y = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨m, ha⟩ ⟨n, hb⟩ => ⟨n + m, by
        have hb' : (e ^ (n + m)) b = 0 := by
          rw [add_comm, pow_add, Module.End.mul_apply, hb, map_zero]
        rw [map_add, hb', add_zero, pow_add, Module.End.mul_apply, ha, map_zero]⟩
      smul_mem' := fun r a ⟨n, ha⟩ => ⟨n, by rw [map_smul, ha, smul_zero]⟩
      lie_mem' := fun {a b} ⟨m, ha⟩ ⟨n, hb⟩ => ⟨m + n, key _ m n a b ha hb (by omega)⟩ }
  refine eq_top_of_genE_genF_mem _ S (fun j => ?_) (fun j => ?_) x
  · refine ⟨(-D.a i j).toNat + 1, ?_⟩
    rw [Module.End.pow_apply, Function.iterate_succ_apply]
    exact hs.serre_E i j
  · refine ⟨3, ?_⟩
    rw [Module.End.pow_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, he, LieAlgebra.ad_apply]
      rw [hs.lie_E_F_self, ← lie_skew _ (genH k (Matrix.of D.a) i), hs.lie_H_E, lie_neg, lie_zsmul,
        lie_self, smul_zero, neg_zero]
    · simp [Function.iterate_succ_apply', he, hs.lie_E_F_ne i j hij]

/-- The power of `ad (f i)` that reflects a weight kills no non-zero vector of that weight. -/
theorem eq_zero_of_ad_genF_pow_eq_zero (i : I) {γ : I →₀ ℤ} {n : ℕ}
    (hn : D.rootLattice.coroot i γ = n) {x : D.lieAlgebra k} (hx : x ∈ piece D k γ)
    (h0 : (LieAlgebra.ad k _ (genF k (Matrix.of D.a) i) ^ n) x = 0) : x = 0 := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  refine eq_zero_of_f_pow_eq_zero (k := k) (M := D.lieAlgebra k)
    (e := LieAlgebra.ad k _ (genE k (Matrix.of D.a) i))
    (f := LieAlgebra.ad k _ (genF k (Matrix.of D.a) i))
    (h := LieAlgebra.ad k _ (genH k (Matrix.of D.a) i)) ?_ ?_ ?_
    (exists_ad_genE_pow_eq_zero i) n ?_ h0
  · refine Eq.trans ((LieHom.map_lie (LieAlgebra.ad k (D.lieAlgebra k)) _ _).symm) ?_
    rw [hs.lie_H_E, map_zsmul, Matrix.of_apply, D.a_self, ← Int.cast_smul_eq_zsmul k]
    norm_num
  · refine Eq.trans ((LieHom.map_lie (LieAlgebra.ad k (D.lieAlgebra k)) _ _).symm) ?_
    rw [hs.lie_H_F, map_neg, map_zsmul, Matrix.of_apply, D.a_self, ← Int.cast_smul_eq_zsmul k,
      ← neg_smul]
    norm_num
  · refine Eq.trans ((LieHom.map_lie (LieAlgebra.ad k (D.lieAlgebra k)) _ _).symm) ?_
    rw [hs.lie_E_F_self]
  · rw [LieAlgebra.ad_apply, lie_genH_of_mem hx, hn, ← Int.cast_smul_eq_zsmul k]
    simp

/-- A root space maps injectively to the root space of the reflected degree. -/
theorem exists_injective_reflection (i : I) {γ : I →₀ ℤ}
    (hγ : 0 ≤ D.rootLattice.coroot i γ) :
    ∃ φ : Module.End k (D.lieAlgebra k), (∀ x ∈ piece D k γ, φ x ∈
      piece D k (D.simpleReflection i γ)) ∧ ∀ x ∈ piece D k γ, φ x = 0 → x = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D.rootLattice.coroot i γ = n :=
    ⟨(D.rootLattice.coroot i γ).toNat, (Int.toNat_of_nonneg hγ).symm⟩
  refine ⟨LieAlgebra.ad k _ (genF k (Matrix.of D.a) i) ^ n, ?_, ?_⟩
  · intro x hx
    have key : ∀ m : ℕ, (LieAlgebra.ad k _ (genF k (Matrix.of D.a) i) ^ m) x ∈
        piece D k (γ - single i (m : ℤ)) := by
      intro m
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, single_add, ← sub_sub]
        exact lie_genF_mem ih i
    have h := key n
    rwa [D.simpleReflection_eq_sub_single, hn]
  · exact fun x hx h0 => eq_zero_of_ad_genF_pow_eq_zero i hn hx h0

omit [CharZero k] in
/-- A non-zero degree with a non-zero piece is positive or negative. -/
theorem nonneg_or_nonpos_of_piece_ne_bot {γ : I →₀ ℤ} (h : piece D k γ ≠ ⊥) :
    0 ≤ γ ∨ γ ≤ 0 := by
  by_contra hc
  refine h (Submodule.span_eq_bot.2 ?_)
  rintro x (⟨l, rfl, -⟩ | ⟨l, rfl, -⟩ | ⟨rfl, -⟩)
  · exact absurd (Or.inl (content_nonneg l)) hc
  · exact absurd (Or.inr (neg_nonpos.2 (content_nonneg l))) hc
  · exact absurd (Or.inl le_rfl) hc

omit [CharZero k] in
/-- The piece of a multiple of a simple root is at most the line of `e i`. -/
theorem piece_single_le (i : I) {m : ℤ} (hm : 0 < m) :
    piece D k (single i m) ≤ Submodule.span k {genE k (Matrix.of D.a) i} ∧
      (piece D k (single i m) ≠ ⊥ → m = 1) := by
  have key : ∀ l : List I, content l = single i m →
      wordBracket (genE k (Matrix.of D.a)) l = 0 ∨ l = [i] := by
    intro l hl
    have hall : ∀ j ∈ l, j = i := by
      intro j hj
      by_contra hne
      have h1 := DFunLike.congr_fun hl j
      rw [single_eq_of_ne hne] at h1
      have : 0 < content l j := by
        clear hl h1
        induction l with
        | nil => simp at hj
        | cons a l ih =>
          rw [show content (a :: l) = single a 1 + content l from rfl, Finsupp.add_apply]
          rcases List.mem_cons.1 hj with rfl | hj
          · have : 0 ≤ content l j := content_nonneg l j
            rw [single_eq_same]
            omega
          · have h2 := ih hj
            rcases eq_or_ne a j with rfl | ha
            · rw [single_eq_same]; omega
            · rw [single_eq_of_ne (Ne.symm ha)]; omega
      omega
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (by rw [hall a (by simp)])
    · left
      have : ∀ t : List I, (∀ j ∈ t, j = i) → ∀ c,
          c = i → wordBracket (genE k (Matrix.of D.a)) (c :: i :: t) = 0 := by
        intro t ht c hc
        induction t generalizing c with
        | nil => simp [wordBracket, hc]
        | cons d t ih =>
          rw [wordBracket, ht d (by simp), ih (fun j hj => ht j (by simp [hj])) i rfl, lie_zero]
      have hb := hall b (by simp)
      subst hb
      exact this l (fun j hj => hall j (by simp [hj])) a (hall a (by simp))
  have hle : ∀ x ∈ ({x | ∃ l, content l = single i m ∧
      wordBracket (genE k (Matrix.of D.a)) l = x} : Set _), x = 0 ∨
        (x = genE k (Matrix.of D.a) i ∧ m = 1) := by
    rintro x ⟨l, hl, rfl⟩
    rcases key l hl with h | rfl
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      have := DFunLike.congr_fun hl i
      simp [content] at this
      omega
  have hgen : ∀ x ∈ ({x | ∃ l, content l = single i m ∧
      wordBracket (genE k (Matrix.of D.a)) l = x} ∪
      ({x | ∃ l, -content l = single i m ∧ wordBracket (genF k (Matrix.of D.a)) l = x} ∪
        {x | single i m = 0 ∧ ∃ i, genH k (Matrix.of D.a) i = x}) : Set _), x = 0 ∨
        (x = genE k (Matrix.of D.a) i ∧ m = 1) := by
    rintro x (hx | ⟨l, hl, -⟩ | ⟨h0, -⟩)
    · exact hle x hx
    · have h1 := DFunLike.congr_fun hl i
      have h2 : 0 ≤ content l i := content_nonneg l i
      simp at h1
      omega
    · simp [single_eq_zero, hm.ne'] at h0
  constructor
  · refine Submodule.span_le.2 fun x hx => ?_
    rcases hgen x hx with rfl | ⟨rfl, -⟩
    · exact zero_mem _
    · exact Submodule.subset_span rfl
  · intro hne
    by_contra hm1
    exact hne (Submodule.span_eq_bot.2 fun x hx =>
      (hgen x hx).resolve_right fun h => hm1 h.2)

omit [DecidableEq I] in
/-- Some simple coroot is positive on a non-zero non-negative degree, at a non-zero coordinate. -/
theorem exists_coroot_pos (hD : D.IsFiniteType) {γ : I →₀ ℤ} (hpos : 0 ≤ γ) (h0 : γ ≠ 0) :
    ∃ i, 0 < γ i ∧ 0 < D.rootLattice.coroot i γ := by
  by_contra hc
  refine absurd (hD.2 γ h0) (not_lt.2 ?_)
  conv_lhs => arg 1; rw [← Finsupp.sum_single γ]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_nonpos fun i hi => ?_
  have hi' : 0 < γ i := (hpos i).lt_of_ne (Finsupp.mem_support_iff.1 hi).symm
  have hle : D.rootLattice.coroot i γ ≤ 0 := not_lt.1 fun h => hc ⟨i, hi', h⟩
  rw [← smul_single_one, map_smul, LinearMap.smul_apply, D.form_single_one_left]
  exact smul_nonpos_of_nonneg_of_nonpos hi'.le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)

/-- Height induction: a positive degree with a non-zero piece is a positive root and its piece
a line. -/
theorem positive_piece (hD : D.IsFiniteType) {γ : I →₀ ℤ} (hpos : 0 ≤ γ) (h0 : γ ≠ 0)
    (hne : piece D k γ ≠ ⊥) :
    γ ∈ D.positiveRoots ∧ ∃ x, piece D k γ ≤ Submodule.span k {x} := by
  suffices h : ∀ (N : ℕ) (γ : I →₀ ℤ), (γ.sum fun _ n => n) ≤ N → 0 ≤ γ → γ ≠ 0 →
      piece D k γ ≠ ⊥ → (∃ g ∈ D.weylGroup, ∃ i, g (single i 1) = γ) ∧
        ∃ x, piece D k γ ≤ Submodule.span k {x} by
    obtain ⟨h1, h2⟩ := h (γ.sum fun _ n => n).toNat γ (Int.self_le_toNat _) hpos h0 hne
    exact ⟨⟨h1, hpos⟩, h2⟩
  intro N
  induction N with
  | zero =>
    intro γ hN hpos h0
    obtain ⟨i, hi, -⟩ := exists_coroot_pos hD hpos h0
    have : γ i ≤ γ.sum fun _ n => n :=
      Finset.single_le_sum (fun j _ => hpos j) (Finsupp.mem_support_iff.2 hi.ne')
    omega
  | succ N ih =>
    intro γ hN hpos h0 hne
    obtain ⟨i, hi, hn⟩ := exists_coroot_pos hD hpos h0
    obtain ⟨φ, hφ, hinj⟩ := exists_injective_reflection (k := k) i hn.le
    by_cases hmult : γ = single i (γ i)
    · obtain ⟨h1, h2⟩ := piece_single_le (D := D) (k := k) i hi
      rw [← hmult] at h1 h2
      exact ⟨⟨1, one_mem _, i, by rw [hmult, h2 hne]; rfl⟩, _, h1⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hne' : piece D k (D.simpleReflection i γ) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨φ x, hφ x hx, fun h => hx0 (hinj x hx h)⟩
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < γ j := by
      by_contra hc
      refine hmult (Finsupp.ext fun j => ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp
      · rw [single_eq_of_ne hji]
        exact le_antisymm (not_lt.1 fun h => hc ⟨j, hji, h⟩) (hpos j)
    have hsj : D.simpleReflection i γ j = γ j := by
      rw [D.simpleReflection_eq_sub_single, Finsupp.sub_apply, single_eq_of_ne hji, sub_zero]
    have hspos : 0 ≤ D.simpleReflection i γ := by
      rcases nonneg_or_nonpos_of_piece_ne_bot hne' with h | h
      · exact h
      · have h1 : D.simpleReflection i γ j ≤ 0 := h j
        omega
    have hs0 : D.simpleReflection i γ ≠ 0 := fun h => by
      rw [h, Finsupp.zero_apply] at hsj
      omega
    have hsum : ((D.simpleReflection i γ).sum fun _ n => n) ≤ N := by
      rw [D.simpleReflection_eq_sub_single, sub_eq_add_neg, ← single_neg,
        sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl]
      omega
    obtain ⟨⟨g, hg, l, hl⟩, y, hy⟩ := ih _ hsum hspos hs0 hne'
    refine ⟨⟨D.simpleReflection i * g, mul_mem (D.simpleReflection_mem_weylGroup i) hg, l, ?_⟩,
      x, fun z hz => ?_⟩
    · rw [LinearEquiv.mul_apply, hl, ← LinearEquiv.mul_apply, D.simpleReflection_mul_self]
      rfl
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hy (hφ x hx))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hy (hφ z hz))
      have ha0 : a ≠ 0 := fun h => hx0 (hinj x hx (by rw [← ha, h, zero_smul]))
      refine Submodule.mem_span_singleton.2 ⟨b / a, sub_eq_zero.1 (hinj _
        (sub_mem (Submodule.smul_mem _ _ hx) hz) ?_)⟩
      rw [map_sub, map_smul, ← ha, ← hb, smul_smul, div_mul_cancel₀ _ ha0, sub_self]

/-- The degrees with non-zero piece are zero, the positive roots and their negatives, and the
pieces of non-zero degree are at most lines. -/
theorem root_of_piece_ne_bot (hD : D.IsFiniteType) {γ : I →₀ ℤ} (h0 : γ ≠ 0)
    (hne : piece D k γ ≠ ⊥) :
    (γ ∈ D.positiveRoots ∨ -γ ∈ D.positiveRoots) ∧
      ∃ x, piece D k γ ≤ Submodule.span k {x} := by
  rcases nonneg_or_nonpos_of_piece_ne_bot hne with h | h
  · obtain ⟨h1, h2⟩ := positive_piece hD h h0 hne
    exact ⟨Or.inl h1, h2⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hne' : piece D k (-γ) ≠ ⊥ := (Submodule.ne_bot_iff _).2
      ⟨_, chevalley_mem hx, fun e => hx0 (by simpa [e] using (chevalley_chevalley x).symm)⟩
    obtain ⟨h1, y, hy⟩ := positive_piece hD (neg_nonneg.2 h) (neg_ne_zero.2 h0) hne'
    refine ⟨Or.inr h1, chevalley D k y, fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hy (chevalley_mem hz))
    exact Submodule.mem_span_singleton.2 ⟨a, by rw [← map_smul, ha, chevalley_chevalley]⟩

omit [CharZero k] in
/-- The piece of degree zero is spanned by the `h i`. -/
theorem piece_zero_le :
    piece D k 0 ≤ Submodule.span k (Set.range (genH k (Matrix.of D.a))) := by
  refine Submodule.span_le.2 ?_
  rintro x (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨-, i, rfl⟩)
  · rw [eq_nil_of_content_eq_zero hl]; exact zero_mem _
  · rw [eq_nil_of_content_eq_zero (neg_eq_zero.1 hl)]; exact zero_mem _
  · exact Submodule.subset_span ⟨i, rfl⟩

/-- Serre's Lie algebra of a datum of finite type has finite dimension. -/
theorem finiteDimensional (hD : D.IsFiniteType) : FiniteDimensional k (D.lieAlgebra k) := by
  classical
  have := hD.1
  have hfin : {γ | piece D k γ ≠ ⊥}.Finite := by
    refine ((hD.finite_positiveRoots.union (hD.finite_positiveRoots.image Neg.neg)).insert
      0).subset fun γ hγ => ?_
    by_cases h0 : γ = 0
    · exact Or.inl h0
    · rcases (root_of_piece_ne_bot hD h0 hγ).1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨-γ, h, neg_neg γ⟩)
  have htop : (⊤ : Submodule k (D.lieAlgebra k)) = hfin.toFinset.sup (piece D k) := by
    refine le_antisymm (iSup_piece (D := D) (k := k) ▸ iSup_le fun γ => ?_) le_top
    by_cases hγ : piece D k γ = ⊥
    · simp [hγ]
    · exact Finset.le_sup (hfin.mem_toFinset.2 hγ)
  refine Module.finite_def.2 (htop ▸ Submodule.fg_finset_sup _ _ fun γ hγ => ?_)
  rw [hfin.mem_toFinset] at hγ
  by_cases h0 : γ = 0
  · subst h0
    have : FiniteDimensional k (Submodule.span k (Set.range (genH k (Matrix.of D.a)))) :=
      FiniteDimensional.span_of_finite k (Set.finite_range _)
    exact (Module.Finite.iff_fg).1 (Submodule.finiteDimensional_of_le piece_zero_le)
  · obtain ⟨x, hx⟩ := (root_of_piece_ne_bot hD h0 hγ).2
    exact (Module.Finite.iff_fg).1 (Submodule.finiteDimensional_of_le hx)

end Canon.SerreAlgebra
