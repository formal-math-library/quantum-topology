/-
Operators of lower order on paths of spinors, bounded uniformly in the connection.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily

/-!
# Operators of lower order on paths of spinors

An operator on paths of spinors which is made of covariant derivatives and of multiplications by
smooth functions of `Y` is bounded by the covariant derivatives up to its order, with a constant
that does not depend on the connection.  The same holds for its derivatives.  For smooth families of
frames and functions the constant is the same for all parameters in a compact set.

## Main definitions

* `SeibergWitten.LargeField.jetSize he u a k f`: the lengths of the derivatives up to the order `k`.
* `SeibergWitten.LargeField.IsLowerOrder he u k T`: the operator `T` has order at most `k`.
* `SeibergWitten.LargeField.IsLowerOrderOn S he u k T`: the operators `T w` have order at most `k`,
  uniformly for `w` in `S`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- A finite family of continuous functions on a compact space is bounded. -/
theorem exists_norm_le_of_continuous {ι Y V : Type*} [Fintype ι] [TopologicalSpace Y]
    [CompactSpace Y] [NormedAddCommGroup V] {f : ι → Y → V} (hf : ∀ i, Continuous (f i)) :
    ∃ K, 0 ≤ K ∧ ∀ i y, ‖f i y‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi hf).continuousOn
  exact ⟨|K|, abs_nonneg K, fun i y =>
    ((norm_le_pi_norm (fun i => f i y) i).trans (hK y (mem_univ y))).trans (le_abs_self K)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The sum of the lengths of the covariant derivatives of `f` up to the order `k`. -/
def jetSize (a : ℝ → Y → Fin 3 → ℝ) : ℕ → (ℝ → Y → ℍ[ℝ]) → ℝ → Y → ℝ
  | 0, f, t, y => ‖f t y‖
  | k + 1, f, t, y => ‖f t y‖ + ∑ i, jetSize a k (covariantPath he u a i f) t y

/-- The operator `T`, which may depend on the connection, preserves smoothness and is bounded by the
derivatives up to the order `k`, as are its derivatives, uniformly in the connection. -/
structure IsLowerOrder (k : ℕ) (T : (ℝ → Y → Fin 3 → ℝ) → (ℝ → Y → ℍ[ℝ]) → ℝ → Y → ℍ[ℝ]) :
    Prop where
  smooth {a f} (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily (T a f)
  bound (m : ℕ) : ∃ K, 0 ≤ K ∧ ∀ a f, IsSmoothFunctionFamily a → IsSmoothFunctionFamily f →
    ∀ t y, jetSize he u a m (T a f) t y ≤ K * jetSize he u a (m + k) f t y

variable {he u} {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]} {k l : ℕ}

theorem jetSize_nonneg (k : ℕ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : 0 ≤ jetSize he u a k f t y := by
  induction k generalizing f with
  | zero => exact norm_nonneg _
  | succ k ih => exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => ih _)

theorem norm_le_jetSize (k : ℕ) (t : ℝ) (y : Y) : ‖f t y‖ ≤ jetSize he u a k f t y := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => jetSize_nonneg _ _ _ _)

theorem jetSize_mono (h : k ≤ l) (t : ℝ) (y : Y) :
    jetSize he u a k f t y ≤ jetSize he u a l f t y := by
  induction k generalizing f l with
  | zero => exact norm_le_jetSize _ _ _
  | succ k ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (k.succ_pos.trans_le h)
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih (Nat.succ_le_succ_iff.1 h))

/-- A derivative costs one order. -/
theorem sum_jetSize_covariantPath_le (k : ℕ) (t : ℝ) (y : Y) :
    ∑ i, jetSize he u a k (covariantPath he u a i f) t y ≤ jetSize he u a (k + 1) f t y :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem jetSize_covariantPath_le (k : ℕ) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    jetSize he u a k (covariantPath he u a i f) t y ≤ jetSize he u a (k + 1) f t y :=
  (Finset.single_le_sum (f := fun i => jetSize he u a k (covariantPath he u a i f) t y)
    (fun _ _ => jetSize_nonneg k _ t y) (Finset.mem_univ i)).trans
      (sum_jetSize_covariantPath_le k t y)

theorem jetSize_add_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (k : ℕ)
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) (t : ℝ) (y : Y) :
    jetSize he u a k (fun t y => f t y + g t y) t y ≤
      jetSize he u a k f t y + jetSize he u a k g t y := by
  induction k generalizing f g with
  | zero => exact norm_add_le _ _
  | succ k ih =>
    have h : ∑ i, jetSize he u a k (covariantPath he u a i fun t y => f t y + g t y) t y ≤
        ∑ i, jetSize he u a k (covariantPath he u a i f) t y +
          ∑ i, jetSize he u a k (covariantPath he u a i g) t y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [covariantPath_add i hf hg]
      exact ih (isSmoothFunctionFamily_covariantPath hdir ha i hf)
        (isSmoothFunctionFamily_covariantPath hdir ha i hg)
    exact (add_le_add (norm_add_le _ _) h).trans_eq (by simp only [jetSize]; ring)

section Family

variable {W : Type*} {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {M : Set W}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x}
  {S T : W → (ℝ → Y → Fin 3 → ℝ) → (ℝ → Y → ℍ[ℝ]) → ℝ → Y → ℍ[ℝ]} {q : W → Y → ℍ[ℝ]}

/-- The operators `T w` have order at most `k`, with the same bounds for all parameters `w` in the
set `M`. -/
structure IsLowerOrderOn (M : Set W)
    (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ)
    (u : W → (x : Y) → TangentSpace (𝓡 3) x) (k : ℕ)
    (T : W → (ℝ → Y → Fin 3 → ℝ) → (ℝ → Y → ℍ[ℝ]) → ℝ → Y → ℍ[ℝ]) : Prop where
  smooth (w : W) {a f} (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily (T w a f)
  bound (m : ℕ) : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f, IsSmoothFunctionFamily a →
    IsSmoothFunctionFamily f → ∀ t y,
      jetSize (he w) (u w) a m (T w a f) t y ≤ K * jetSize (he w) (u w) a (m + k) f t y

theorem IsLowerOrderOn.isLowerOrder (hT : IsLowerOrderOn M he u k T) {w : W} (hw : w ∈ M) :
    IsLowerOrder (he w) (u w) k (T w) := by
  refine ⟨hT.smooth w, fun m => ?_⟩
  obtain ⟨K, hK, h⟩ := hT.bound m
  exact ⟨K, hK, h w hw⟩

theorem isLowerOrderOn_id : IsLowerOrderOn M he u 0 fun _ _ f => f :=
  ⟨fun _ _ _ _ hf => hf, fun _ => ⟨1, zero_le_one, fun _ _ _ _ _ _ _ _ => (one_mul _).ge⟩⟩

theorem IsLowerOrderOn.mono (hT : IsLowerOrderOn M he u k T) (h : k ≤ l) :
    IsLowerOrderOn M he u l T := by
  refine ⟨hT.smooth, fun m => ?_⟩
  obtain ⟨K, hK, hT⟩ := hT.bound m
  exact ⟨K, hK, fun w hw a f ha hf t y => (hT w hw a f ha hf t y).trans
    (mul_le_mul_of_nonneg_left (jetSize_mono (by lia) t y) hK)⟩

variable (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))

include hdir in
theorem IsLowerOrderOn.add (hS : IsLowerOrderOn M he u k S) (hT : IsLowerOrderOn M he u k T) :
    IsLowerOrderOn M he u k fun w a f t y => S w a f t y + T w a f t y := by
  refine ⟨fun w _ _ ha hf => (hS.smooth w ha hf).add (hT.smooth w ha hf), fun m => ?_⟩
  obtain ⟨K, hK, h₁⟩ := hS.bound m
  obtain ⟨L, hL, h₂⟩ := hT.bound m
  refine ⟨K + L, add_nonneg hK hL, fun w hw a f ha hf t y => ?_⟩
  refine (jetSize_add_le (hdir w) m ha (hS.smooth w ha hf) (hT.smooth w ha hf) t y).trans ?_
  rw [add_mul]
  exact add_le_add (h₁ w hw a f ha hf t y) (h₂ w hw a f ha hf t y)

include hdir in
/-- A covariant derivative raises the order by one. -/
theorem IsLowerOrderOn.covariantPath (hT : IsLowerOrderOn M he u k T) (i : Option (Fin 3)) :
    IsLowerOrderOn M he u (k + 1) fun w a f => covariantPath (he w) (u w) a i (T w a f) := by
  refine ⟨fun w _ _ ha hf => isSmoothFunctionFamily_covariantPath (hdir w) ha i
    (hT.smooth w ha hf), fun m => ?_⟩
  obtain ⟨K, hK, h⟩ := hT.bound (m + 1)
  refine ⟨K, hK, fun w hw a f ha hf t y => (jetSize_covariantPath_le m i t y).trans ?_⟩
  have := h w hw a f ha hf t y
  rwa [add_right_comm, add_assoc] at this

include hdir in
/-- An operator after a covariant derivative. -/
theorem IsLowerOrderOn.comp_covariantPath (hT : IsLowerOrderOn M he u k T) (i : Option (Fin 3)) :
    IsLowerOrderOn M he u (k + 1) fun w a f =>
      T w a (LargeField.covariantPath (he w) (u w) a i f) := by
  refine ⟨fun w _ _ ha hf => hT.smooth w ha (isSmoothFunctionFamily_covariantPath (hdir w) ha i hf),
    fun m => ?_⟩
  obtain ⟨K, hK, h⟩ := hT.bound m
  exact ⟨K, hK, fun w hw a f ha hf t y => (h w hw a _ ha
    (isSmoothFunctionFamily_covariantPath (hdir w) ha i hf) t y).trans
      (mul_le_mul_of_nonneg_left (jetSize_covariantPath_le (m + k) i t y) hK)⟩

include hdir in
/-- Multiplication by the complex structure does not raise the order. -/
theorem IsLowerOrderOn.mul_direction
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
    (hT : IsLowerOrderOn M he u k T) :
    IsLowerOrderOn M he u k fun w a f t y => T w a f t y * imQ (direction (he w) (u w) y) := by
  have h (w : W) (a : ℝ → Y → Fin 3 → ℝ) (ha : IsSmoothFunctionFamily a) (m : ℕ)
      {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
      jetSize (he w) (u w) a m (fun t y => f t y * imQ (direction (he w) (u w) y)) t y =
        jetSize (he w) (u w) a m f t y := by
    induction m generalizing f with
    | zero => simp [jetSize, norm_imQ (hn w y)]
    | succ m ih =>
      simp only [jetSize, covariantPath_mul_direction (hdir w) (hn w) _ hf, norm_mul,
        norm_imQ (hn w y), mul_one, ih (isSmoothFunctionFamily_covariantPath (hdir w) ha _ hf)]
  refine ⟨fun w _ _ ha hf => isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (hT.smooth w ha hf) (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w))),
    fun m => ?_⟩
  obtain ⟨K, hK, h₁⟩ := hT.bound m
  exact ⟨K, hK, fun w hw a f ha hf t y =>
    (h w a ha m (hT.smooth w ha hf) t y).trans_le (h₁ w hw a f ha hf t y)⟩

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompactSpace Y] (hE : IsFrameFamily e)
  (hM : IsCompact M)

include hdir hE hM in
/-- **Multiplication by a smooth family of functions does not raise the order.** -/
theorem exists_jetSize_mul_left_le (hq : IsSmoothFunctionFamily q) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f, IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ t y,
      jetSize (he w) (u w) a k (fun t y => q w y * f t y) t y ≤
        K * jetSize (he w) (u w) a k f t y := by
  have h0 {q : W → Y → ℍ[ℝ]} (hq : IsSmoothFunctionFamily q) : ∃ B, 0 ≤ B ∧
      ∀ w ∈ M, ∀ (f : ℝ → Y → ℍ[ℝ]) t y, ‖q w y * f t y‖ ≤ B * ‖f t y‖ := by
    obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hq
    refine ⟨B, hB0, fun w hw f t y => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB () w hw y) (norm_nonneg _)
  induction k generalizing q with
  | zero =>
    obtain ⟨B, hB, h⟩ := h0 hq
    exact ⟨B, hB, fun w hw a f _ _ t y => h w hw f t y⟩
  | succ k ih =>
    obtain ⟨B, hB, h⟩ := h0 hq
    obtain ⟨K, hK, h1⟩ := ih hq
    choose L hL h2 using fun i => ih (hE.unitDeriv he hq i)
    refine ⟨B + (K + ∑ i, L i), add_nonneg hB (add_nonneg hK (Finset.sum_nonneg fun i _ => hL i)),
      fun w hw a f ha hf t y => ?_⟩
    have hf' (i : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath (hdir w) ha i hf
    have hm {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {f : ℝ → Y → ℍ[ℝ]}
        (hf : IsSmoothFunctionFamily f) : IsSmoothFunctionFamily fun t y => q y * f t y :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_const hq) hf
    have h3 : ∑ i, jetSize (he w) (u w) a k
        (LargeField.covariantPath (he w) (u w) a i fun t y => q w y * f t y) t y ≤
          ∑ i, (L i * jetSize (he w) (u w) a k f t y +
            K * jetSize (he w) (u w) a k (LargeField.covariantPath (he w) (u w) a i f) t y) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [covariantPath_mul_left i (hq.contMDiff w) hf]
      exact (jetSize_add_le (hdir w) k ha (hm (contMDiff_unitDeriv i (hq.contMDiff w)) hf)
        (hm (hq.contMDiff w) (hf' i)) t y).trans
          (add_le_add (h2 i w hw a f ha hf t y) (h1 w hw a _ ha (hf' i) t y))
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h3
    have h4 := norm_le_jetSize (he := he w) (u := u w) (a := a) (f := f) (k + 1) t y
    have h5 := sum_jetSize_covariantPath_le (he := he w) (u := u w) (a := a) (f := f) k t y
    have h6 := jetSize_mono (he := he w) (u := u w) (a := a) (f := f) k.le_succ t y
    refine (add_le_add (h w hw f t y) h3).trans ?_
    rw [add_mul, add_mul, add_comm (K * _)]
    exact add_le_add (mul_le_mul_of_nonneg_left h4 hB) (add_le_add
      (mul_le_mul_of_nonneg_left h6 (Finset.sum_nonneg fun i _ => hL i))
      (mul_le_mul_of_nonneg_left h5 hK))

include hdir hE hM in
/-- Multiplication by a smooth family of functions does not raise the order. -/
theorem IsLowerOrderOn.mul_left (hT : IsLowerOrderOn M he u k T) (hq : IsSmoothFunctionFamily q) :
    IsLowerOrderOn M he u k fun w a f t y => q w y * T w a f t y := by
  refine ⟨fun w _ _ ha hf => isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_const (hq.contMDiff w)) (hT.smooth w ha hf), fun m => ?_⟩
  obtain ⟨K, hK, h₁⟩ := exists_jetSize_mul_left_le hdir hE hM hq m
  obtain ⟨L, hL, h₂⟩ := hT.bound m
  refine ⟨K * L, mul_nonneg hK hL, fun w hw a f ha hf t y =>
    (h₁ w hw a _ ha (hT.smooth w ha hf) t y).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂ w hw a f ha hf t y) hK

include hdir hE hM in
/-- A real multiple. -/
theorem IsLowerOrderOn.const_smul (hT : IsLowerOrderOn M he u k T) (c : ℝ) :
    IsLowerOrderOn M he u k fun w a f t y => c • T w a f t y := by
  have h := hT.mul_left hdir hE hM (q := fun _ _ => (c : ℍ[ℝ])) contMDiff_const
  simpa only [Quaternion.coe_mul_eq_smul] using h

include hdir hE hM in
/-- A finite sum. -/
theorem IsLowerOrderOn.sum {ι : Type*} (s : Finset ι)
    {T : ι → W → (ℝ → Y → Fin 3 → ℝ) → (ℝ → Y → ℍ[ℝ]) → ℝ → Y → ℍ[ℝ]}
    (hT : ∀ i ∈ s, IsLowerOrderOn M he u k (T i)) :
    IsLowerOrderOn M he u k fun w a f t y => ∑ i ∈ s, T i w a f t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := ((isLowerOrderOn_id (he := he) (u := u)).const_smul hdir hE hM 0).mono k.zero_le
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add hdir
      (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

end Family

end SeibergWitten.LargeField
