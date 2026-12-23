/-
Isomorphisms of the homologies in windows of degrees.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Relation
import Canon.Lemmas.MonopoleFloer.Levels.Shift

/-!
# Windows of degrees

Let a complex with integral degrees have no chains of low degree, and let its action be bijective in
high degrees.  If for every bounded set of degrees some map is an isomorphism onto the homology of
another complex in these degrees, then the homologies in all degrees are isomorphic: in high degrees
the isomorphism is the one of two lower degrees, carried up by the actions.

## Main results

* `MonopoleFloer.LevelComplex.nonempty_polynomialHomology_equiv_of_windows`
-/

open HeegaardFloer
open scoped Polynomial

namespace MonopoleFloer.LevelComplex

variable {R : Type*} [CommRing R]

section Powers

variable {N : ℕ} {K : LevelComplex N R} {k : ℤ}

/-- The powers of the action map cycles to cycles. -/
theorem pow_action_mem_cycles (m : ℕ) {x} (hx : x ∈ K.cycles k) :
    (K.action ^ m) x ∈ K.cycles (k - 2 * m) :=
  ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← pow_action_differential, LinearMap.mem_ker.1 hx.1,
    map_zero], pow_action_mem_chains m hx.2⟩

/-- The action maps cycles to cycles. -/
theorem action_mem_cycles {x} (hx : x ∈ K.cycles k) : K.action x ∈ K.cycles (k - 2) := by
  simpa using pow_action_mem_cycles 1 hx

end Powers

variable {C K : LevelComplex 0 R} {M k n : ℤ} {a : ℝ}
  {T : (C.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)}

/-- There is no homology in the degrees less than `-M`, and the action is bijective on the homology
in the degrees from `M` on. -/
private structure IsStable (K : LevelComplex 0 R) (M : ℤ) : Prop where
  mem_range {k : ℤ} (hk : k < -M) {y} (hy : y ∈ K.cycles k) : y ∈ LinearMap.range K.differential
  mem_range_of_action {k : ℤ} (hk : M ≤ k - 2) {y} (hy : y ∈ K.cycles k)
    (h : K.action y ∈ LinearMap.range K.differential) : y ∈ LinearMap.range K.differential
  exists_action_sub {k : ℤ} (hk : M ≤ k - 2) {y} (hy : y ∈ K.cycles (k - 2)) :
    ∃ z ∈ K.cycles k, K.action z - y ∈ LinearMap.range K.differential

/-- The map `T` is an isomorphism of the homologies in the degrees between `-n` and `n`. -/
private structure IsWindow (C K : LevelComplex 0 R) (n : ℤ)
    (T : (C.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)) : Prop where
  mem_cycles {k : ℤ} (hk : -n < k) (hk' : k < n) {x} (hx : x ∈ C.cycles k) : T x ∈ K.cycles k
  range_iff {k : ℤ} (hk : -n < k) (hk' : k < n) {x} (hx : x ∈ C.cycles k) :
    T x ∈ LinearMap.range K.differential ↔ x ∈ LinearMap.range C.differential
  action {k : ℤ} (hk : 1 - n < k) (hk' : k < n) {x} (hx : x ∈ C.cycles k) :
    T (C.action x) - K.action (T x) ∈ LinearMap.range K.differential
  exists_sub {k : ℤ} (hk : -n < k) (hk' : k < n) {y} (hy : y ∈ K.cycles k) :
    ∃ x ∈ C.cycles k, T x - y ∈ LinearMap.range K.differential

/-- An equivalence on bounded levels, if all chains of the degrees in question have such levels. -/
private theorem IsHomologyEquiv.isWindow (h : IsHomologyEquiv C K (Set.Icc (-n) n) a a T)
    (ha : ∀ k ∈ Set.Icc (-n) n, C.chains k ≤ C.chainsBelow k a) : IsWindow C K n T where
  mem_cycles {k} hk hk' x hx := by
    have h1 : k ∈ Set.Icc (-n) n := ⟨by omega, by omega⟩
    have h2 : k - 1 ∈ Set.Icc (-n) n := ⟨by omega, by omega⟩
    refine ⟨?_, h.mem_chains h1 (ha k h1 hx.2)⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← h.map_differential h1 h2 (ha k h1 hx.2),
      LinearMap.mem_ker.1 hx.1, map_zero]
  range_iff {k} hk hk' x hx := by
    have h1 : k ∈ Set.Icc (-n) n := ⟨by omega, by omega⟩
    exact h.range_iff h1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (ha k h1 hx.2) hx.1
  action {k} hk hk' x hx := by
    have h1 : k ∈ Set.Icc (-n) n := ⟨by omega, by omega⟩
    obtain ⟨y, -, hy⟩ := h.map_action h1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (ha k h1 hx.2) hx.1
    exact ⟨y, hy.symm⟩
  exists_sub {k} hk hk' y hy := by
    obtain ⟨x, hx, hx0, hxy⟩ := h.exists_sub_eq (k := k) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ hy
    exact ⟨x, ⟨hx0, C.chainsBelow_le k a hx⟩, hxy⟩

/-- A bijective action on the chains of high degrees is bijective on the homology. -/
private theorem isStable_of_bijOn (hM : ∀ k < -M, C.chains k = ⊥)
    (hU : ∀ k ≥ M, Set.BijOn C.action (C.chains (k + 2)) (C.chains k)) : C.IsStable (|M| + 1) where
  mem_range {k} hk y hy := by
    have h := hy.2
    rw [hM k (by have := le_abs_self M; omega)] at h
    rw [(Submodule.mem_bot R).1 h]
    exact zero_mem _
  mem_range_of_action {k} hk y hy h := by
    have hMa := le_abs_self M
    have h1 := hU (k - 2) (by omega)
    have h2 := hU (k - 1) (by omega)
    rw [sub_add_cancel] at h1
    obtain ⟨z, hz, hzy⟩ := exists_mem_chains_of_mem_range (action_mem_chains hy.2) h
    rw [show k - 2 + 1 = k - 1 by ring] at hz
    obtain ⟨w, hw, rfl⟩ := h2.surjOn hz
    refine ⟨w, h1.injOn ?_ hy.2 (by rw [C.action_differential, hzy])⟩
    have := differential_mem_chains hw
    rwa [show k - 1 + 2 - 1 = k by ring] at this
  exists_action_sub {k} hk y hy := by
    have hMa := le_abs_self M
    have h1 := hU (k - 2) (by omega)
    have h2 := hU (k - 3) (by omega)
    rw [sub_add_cancel] at h1
    obtain ⟨z, hz, rfl⟩ := h1.surjOn hy.2
    refine ⟨z, ⟨h2.injOn ?_ (zero_mem _) ?_, hz⟩, by rw [sub_self]; exact zero_mem _⟩
    · have := differential_mem_chains hz
      rwa [show k - 1 = k - 3 + 2 by ring] at this
    · rw [C.action_differential, LinearMap.mem_ker.1 hy.1, map_zero]

/-- The homology of a complex is stable if it is that of a stable complex in each window. -/
private theorem IsStable.of_windows (hC : C.IsStable M) (h : ∀ n, ∃ T, IsWindow C K n T) :
    K.IsStable M where
  mem_range {k} hk y hy := by
    obtain ⟨T, hT⟩ := h (|k| + 1)
    have h1 := neg_abs_le k
    have h2 := le_abs_self k
    obtain ⟨x, hx, hxy⟩ := hT.exists_sub (by omega) (by omega) hy
    have h3 := (hT.range_iff (by omega) (by omega) hx).2 (hC.mem_range hk hx)
    exact (Submodule.sub_mem_iff_right _ h3).1 hxy
  mem_range_of_action {k} hk y hy h0 := by
    obtain ⟨T, hT⟩ := h (|k| + 3)
    have h1 := neg_abs_le k
    have h2 := le_abs_self k
    obtain ⟨x, hx, hxy⟩ := hT.exists_sub (by omega) (by omega) hy
    have h3 : K.action (T x) ∈ LinearMap.range K.differential := by
      obtain ⟨z, hz⟩ := hxy
      refine (Submodule.sub_mem_iff_left _ h0).1 ⟨K.action z, ?_⟩
      rw [← K.action_differential, hz, map_sub]
    have h4 := (Submodule.sub_mem_iff_left _ h3).1 (hT.action (by omega) (by omega) hx)
    have h5 := (hT.range_iff (by omega) (by omega) (action_mem_cycles hx)).1 h4
    exact (Submodule.sub_mem_iff_right _ ((hT.range_iff (by omega) (by omega) hx).2
      (hC.mem_range_of_action hk hx h5))).1 hxy
  exists_action_sub {k} hk y hy := by
    obtain ⟨T, hT⟩ := h (|k| + 3)
    have h1 := neg_abs_le k
    have h2 := le_abs_self k
    obtain ⟨x, hx, hxy⟩ := hT.exists_sub (by omega) (by omega) hy
    obtain ⟨z, hz, hzx⟩ := hC.exists_action_sub hk hx
    refine ⟨T z, hT.mem_cycles (by omega) (by omega) hz, ?_⟩
    have h3 := (hT.range_iff (by omega) (by omega) (sub_mem (action_mem_cycles hz) hx)).2 hzx
    have h4 := sub_mem h3 (hT.action (by omega) (by omega) hz)
    rw [map_sub, sub_sub_sub_cancel_left] at h4
    simpa using add_mem h4 hxy

/-- The powers of the action are injective on the stable homology. -/
private theorem IsStable.mem_range_of_pow (hK : K.IsStable M) {e : ℕ} (he : e = 0 ∨ M ≤ k - 2 * e)
    {y} (hy : y ∈ K.cycles k) (h : (K.action ^ e) y ∈ LinearMap.range K.differential) :
    y ∈ LinearMap.range K.differential := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ', Module.End.mul_apply] at h
    exact ih (by omega) (hK.mem_range_of_action (by omega) (pow_action_mem_cycles e hy) h)

/-- The powers of the action are onto the stable homology. -/
private theorem IsStable.exists_pow_sub (hK : K.IsStable M) {e : ℕ} (he : e = 0 ∨ M ≤ k - 2 * e)
    {y} (hy : y ∈ K.cycles (k - 2 * e)) :
    ∃ z ∈ K.cycles k, (K.action ^ e) z - y ∈ LinearMap.range K.differential := by
  induction e generalizing y with
  | zero => exact ⟨y, by simpa using hy, by simp⟩
  | succ e ih =>
    obtain ⟨z, hz, w, hw⟩ := hK.exists_action_sub (k := k - 2 * e) (by omega)
      (by convert hy using 2; push_cast; ring)
    obtain ⟨x, hx, v, hv⟩ := ih (by omega) hz
    refine ⟨x, hx, w + K.action v, ?_⟩
    rw [map_add, ← K.action_differential, hv, hw, map_sub, pow_succ', Module.End.mul_apply]
    abel

/-- **Isomorphisms in windows of degrees** give one in all degrees, if the action is bijective in
high degrees. -/
theorem nonempty_polynomialHomology_equiv_of_windows {C K : LevelComplex 0 R} {M : ℤ}
    (hM : ∀ k < -M, C.chains k = ⊥)
    (hU : ∀ k ≥ M, Set.BijOn C.action (C.chains (k + 2)) (C.chains k))
    (h : ∀ n : ℤ, ∃ a T, (∀ k ∈ Set.Icc (-n) n, C.chains k ≤ C.chainsBelow k a) ∧
      IsHomologyEquiv C K (Set.Icc (-n) n) a a T) :
    Nonempty (polynomialHomology C.action C.differential ≃ₗ[R[X]]
      polynomialHomology K.action K.differential) := by
  have hw (n : ℤ) : ∃ T, IsWindow C K n T := by
    obtain ⟨a, T, ha, hT⟩ := h n
    exact ⟨T, hT.isWindow ha⟩
  have hC := isStable_of_bijOn hM hU
  have hK := hC.of_windows hw
  have hMa := le_abs_self M
  have hMa' := abs_nonneg M
  have hM' (k : ℤ) (hk : k < -(|M| + 1)) : C.chains k = ⊥ := hM k (by omega)
  set L := |M| + 1
  obtain ⟨T, hT⟩ := hw (L + 3)
  let e (k : ℤ) : ℕ := ((k - L) / 2).toNat
  have he (k : ℤ) : e k = 0 ∧ k ≤ L + 1 ∨ 0 < e k ∧ L ≤ k - 2 * e k ∧ k - 2 * e k ≤ L + 1 := by
    simp only [e]
    omega
  have he' (k : ℤ) : e k = 0 ∨ L ≤ k - 2 * e k := by
    have := he k
    omega
  let Γ (k : ℤ) : Submodule R ((C.Generator →₀ R) × (K.Generator →₀ R)) :=
    (C.cycles k).prod (K.cycles k) ⊓ (LinearMap.range K.differential).comap
      (T ∘ₗ (C.action ^ e k) ∘ₗ LinearMap.fst R _ _ - (K.action ^ e k) ∘ₗ LinearMap.snd R _ _)
  have hΓ {k : ℤ} {x y} (hx : x ∈ C.cycles k) (hy : y ∈ K.cycles k) (h : T ((C.action ^ e k) x) -
      (K.action ^ e k) y ∈ LinearMap.range K.differential) : (x, y) ∈ Γ k := ⟨⟨hx, hy⟩, h⟩
  refine nonempty_polynomialHomology_equiv_of_relation (N := 0) Γ (fun k p hp => hp.1)
    (fun k p hp => ?_) (fun k p hp => ?_) (fun k x hx => ?_) (fun k y hy => ?_)
  · obtain ⟨⟨hp1, hp2⟩, hp3⟩ : (p.1 ∈ C.cycles k ∧ p.2 ∈ K.cycles k) ∧
      T ((C.action ^ e k) p.1) - (K.action ^ e k) p.2 ∈ LinearMap.range K.differential := hp
    obtain hk | hk := lt_or_ge k (-L)
    · exact iff_of_true (hC.mem_range hk hp1) (hK.mem_range hk hp2)
    have h1 := hT.range_iff (by have := he k; omega) (by have := he k; omega)
      (pow_action_mem_cycles (e k) hp1)
    refine ⟨fun h2 => hK.mem_range_of_pow (he' k) hp2 ?_, fun h2 =>
      hC.mem_range_of_pow (he' k) hp1 (h1.1 ?_)⟩
    · obtain ⟨z, hz⟩ := h2
      have h3 := h1.2 ⟨(C.action ^ e k) z, by rw [← pow_action_differential, hz]⟩
      exact (Submodule.sub_mem_iff_right _ h3).1 hp3
    · obtain ⟨z, hz⟩ := h2
      have h3 : (K.action ^ e k) p.2 ∈ LinearMap.range K.differential :=
        ⟨(K.action ^ e k) z, by rw [← pow_action_differential, hz]⟩
      exact (Submodule.sub_mem_iff_left _ h3).1 hp3
  · obtain ⟨⟨hp1, hp2⟩, hp3⟩ : (p.1 ∈ C.cycles k ∧ p.2 ∈ K.cycles k) ∧
      T ((C.action ^ e k) p.1) - (K.action ^ e k) p.2 ∈ LinearMap.range K.differential := hp
    refine hΓ (k := k - 2) (action_mem_cycles hp1) (action_mem_cycles hp2) ?_
    obtain hk | hk := lt_or_ge k (L + 2)
    · have hek : e k = 0 := by simp only [e]; omega
      have hek' : e (k - 2) = 0 := by simp only [e]; omega
      rw [hek, pow_zero, pow_zero] at hp3
      rw [hek', pow_zero, pow_zero]
      obtain ⟨z, hz⟩ := hp3
      have h1 : K.action (T p.1) - K.action p.2 ∈ LinearMap.range K.differential :=
        ⟨K.action z, by rw [← K.action_differential, hz, ← map_sub]; rfl⟩
      obtain hk' | hk' := lt_or_ge k (-L)
      · have h2 : p.1 = 0 := (Submodule.mem_bot R).1 (hM' k hk' ▸ hp1.2)
        rw [h2, map_zero, map_zero] at h1
        simpa [h2] using h1
      · simpa using add_mem (hT.action (by omega) (by omega) hp1) h1
    · have hek : e k = e (k - 2) + 1 := by simp only [e]; omega
      rwa [hek, pow_succ, pow_succ] at hp3
  · obtain hk | hk := lt_or_ge k (-L)
    · have h2 : x = 0 := (Submodule.mem_bot R).1 (hM' k hk ▸ hx.2)
      exact ⟨0, zero_mem _, by rw [h2, Prod.fst_zero, sub_zero]; exact zero_mem _⟩
    obtain ⟨y, hy, hxy⟩ := hK.exists_pow_sub (he' k) (hT.mem_cycles (by have := he k; omega)
      (by have := he k; omega) (pow_action_mem_cycles (e k) hx))
    exact ⟨(x, y), hΓ (k := k) hx hy (by rw [← neg_sub]; exact neg_mem hxy), by
      rw [sub_self]; exact zero_mem _⟩
  · obtain hk | hk := lt_or_ge k (-L)
    · have h1 := neg_mem (hK.mem_range hk hy)
      exact ⟨0, zero_mem _, by rwa [Prod.snd_zero, zero_sub]⟩
    obtain ⟨x', hx', hxy'⟩ := hT.exists_sub (by have := he k; omega) (by have := he k; omega)
      (pow_action_mem_cycles (e k) hy)
    obtain ⟨x, hx, hxy⟩ := hC.exists_pow_sub (he' k) hx'
    have h1 := (hT.range_iff (by have := he k; omega) (by have := he k; omega)
      (sub_mem (pow_action_mem_cycles (e k) hx) hx')).2 hxy
    exact ⟨(x, y), hΓ (k := k) hx hy (by simpa using add_mem h1 hxy'), by
      rw [sub_self]; exact zero_mem _⟩

end MonopoleFloer.LevelComplex
