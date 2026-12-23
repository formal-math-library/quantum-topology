import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# Peripheral chains in cyclic groups

The cycle of two elements of a cyclic subgroup bounds a chain of that subgroup, as the cycle is
additive in each element up to boundaries and vanishes on equal elements. So a peripheral chain,
carried by a homomorphism that sends the pair into a cyclic subgroup, becomes a cycle after a
chain of the subgroup is subtracted.

## Main results

* `Canon.exists_isPeripheralChain_of_mem_zpowers`
* `Canon.IsPeripheralChain.exists_isCycle_mapDomain`
-/

noncomputable section

namespace Canon

variable {G H : Type*} [Group G] [Group H]

/-- The value of an invariant function on the boundary of a simplex. -/
private def boundaryValue (f : (Fin 3 → G) → ℝ) (s : Fin 4 → G) : ℝ :=
  ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (s ∘ i.succAbove)

/-- The boundary of the simplex `(1, x, x y, x y z)`, on an invariant function. -/
private theorem boundaryValue_bar {f : (Fin 3 → G) → ℝ}
    (hf : ∀ g s, f (fun i => g * s i) = f s) (x y z : G) :
    boundaryValue f ![1, x, x * y, x * y * z] = f ![1, y, y * z] - f ![1, x * y, x * y * z] +
      f ![1, x, x * (y * z)] - f ![1, x, x * y] := by
  have h0 : f ![x, x * y, x * y * z] = f ![1, y, y * z] := by
    rw [← hf x ![1, y, y * z]]
    congr 1
    funext i
    fin_cases i <;> simp [mul_assoc]
  have e0 : ![1, x, x * y, x * y * z] ∘ (0 : Fin 4).succAbove = ![x, x * y, x * y * z] := by
    funext i; fin_cases i <;> rfl
  have e1 : ![1, x, x * y, x * y * z] ∘ (1 : Fin 4).succAbove = ![1, x * y, x * y * z] := by
    funext i; fin_cases i <;> rfl
  have e2 : ![1, x, x * y, x * y * z] ∘ (2 : Fin 4).succAbove = ![1, x, x * (y * z)] := by
    rw [← mul_assoc]; funext i; fin_cases i <;> rfl
  have e3 : ![1, x, x * y, x * y * z] ∘ (3 : Fin 4).succAbove = ![1, x, x * y] := by
    funext i; fin_cases i <;> rfl
  simp only [boundaryValue, Fin.sum_univ_four, e0, e1, e2, e3, h0]
  norm_num
  ring

/-- The cycle of `a` and `b` bounds a chain with vertices in `K`. -/
private def BoundsIn (K : Subgroup G) (a b : G) : Prop :=
  ∃ e : (Fin 4 → G) →₀ ℤ, (∀ s ∈ e.support, ∀ i, s i ∈ K) ∧ IsPeripheralChain a b e 1

private theorem BoundsIn.symm {K : Subgroup G} {a b : G} (h : BoundsIn K a b) :
    BoundsIn K b a := by
  obtain ⟨e, he, hc⟩ := h
  refine ⟨-e, fun s hs => he s (by simpa using hs), fun f hf => ?_⟩
  have h1 := hc f hf
  rw [Finsupp.sum_neg_index (by simp)]
  simp only [Int.cast_neg, neg_mul, Finsupp.sum, Finset.sum_neg_distrib] at h1 ⊢
  linear_combination -h1

private theorem BoundsIn.self (K : Subgroup G) (a : G) : BoundsIn K a a :=
  ⟨0, by simp, fun f _ => by simp⟩

/-- The value of an invariant function on the boundary of a chain. -/
private def chainBoundary (f : (Fin 3 → G) → ℝ) : ((Fin 4 → G) →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ (boundaryValue f)

omit [Group G] in
private theorem chainBoundary_eq (f : (Fin 3 → G) → ℝ) (e : (Fin 4 → G) →₀ ℤ) :
    (e.sum fun s c => (c : ℝ) * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (s ∘ i.succAbove)) =
      chainBoundary f e := by
  simp [chainBoundary, Finsupp.linearCombination_apply, boundaryValue]

/-- The cycle is additive in its second element up to a boundary. -/
private theorem exists_add {K : Subgroup G} {a b b' : G} (ha : a ∈ K) (hb : b ∈ K)
    (hb' : b' ∈ K) (hab : a * b = b * a) (hab' : a * b' = b' * a) :
    ∃ d : (Fin 4 → G) →₀ ℤ, (∀ s ∈ d.support, ∀ i, s i ∈ K) ∧
      ∀ f : (Fin 3 → G) → ℝ, (∀ g s, f (fun i => g * s i) = f s) → chainBoundary f d =
        (f ![1, a, a * (b * b')] - f ![1, b * b', b * b' * a]) -
          (f ![1, a, a * b] - f ![1, b, b * a]) - (f ![1, a, a * b'] - f ![1, b', b' * a]) := by
  let bar : G → G → G → (Fin 4 → G) := fun x y z => ![1, x, x * y, x * y * z]
  have hbar : ∀ {x y z : G}, x ∈ K → y ∈ K → z ∈ K → ∀ i, bar x y z i ∈ K := by
    intro x y z hx hy hz i
    fin_cases i <;> simp [bar, hx, mul_mem, hy, hz]
  refine ⟨Finsupp.single (bar a b b') 1 + Finsupp.single (bar b a b') (-1) +
    Finsupp.single (bar b b' a) 1, fun s hs => ?_, fun f hf => ?_⟩
  · classical
    rcases Finset.mem_union.1 (Finsupp.support_add hs) with h2 | h2
    · rcases Finset.mem_union.1 (Finsupp.support_add h2) with h3 | h3
      · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h3) ▸ hbar ha hb hb'
      · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h3) ▸ hbar hb ha hb'
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h2) ▸ hbar hb hb' ha
  · simp only [map_add, chainBoundary, Finsupp.linearCombination_single, bar,
      boundaryValue_bar hf, one_smul, neg_smul]
    simp only [← mul_assoc, hab, hab']
    simp only [mul_assoc, hab']
    ring

private theorem boundsIn_iff {K : Subgroup G} {a b : G} :
    BoundsIn K a b ↔ ∃ e : (Fin 4 → G) →₀ ℤ, (∀ s ∈ e.support, ∀ i, s i ∈ K) ∧
      ∀ f : (Fin 3 → G) → ℝ, (∀ g s, f (fun i => g * s i) = f s) →
        chainBoundary f e = f ![1, a, a * b] - f ![1, b, b * a] := by
  simp only [BoundsIn, IsPeripheralChain, chainBoundary_eq, Nat.cast_one, one_mul]

/-- The elements with which the cycle of `a` bounds are closed under products and quotients. -/
private theorem boundsIn_closed {K : Subgroup G} {a b b' : G} (ha : a ∈ K) (hb : b ∈ K)
    (hb' : b' ∈ K) (hab : a * b = b * a) (hab' : a * b' = b' * a) (h : BoundsIn K a b) :
    BoundsIn K a b' ↔ BoundsIn K a (b * b') := by
  classical
  obtain ⟨d, hd, hdf⟩ := exists_add ha hb hb' hab hab'
  simp only [boundsIn_iff] at h ⊢
  obtain ⟨e, he, hef⟩ := h
  constructor <;> rintro ⟨e', he', hef'⟩
  · refine ⟨e + e' + d, fun s hs => ?_, fun f hf => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hs) with h1 | h1
      · rcases Finset.mem_union.1 (Finsupp.support_add h1) with h2 | h2
        exacts [he s h2, he' s h2]
      · exact hd s h1
    · rw [map_add, map_add, hef f hf, hef' f hf, hdf f hf]
      ring
  · refine ⟨e' - e - d, fun s hs => ?_, fun f hf => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_sub hs) with h1 | h1
      · rcases Finset.mem_union.1 (Finsupp.support_sub h1) with h2 | h2
        exacts [he' s h2, he s h2]
      · exact hd s h1
    · rw [map_sub, map_sub, hef f hf, hef' f hf, hdf f hf]
      ring

/-- The cycle of two elements of a cyclic subgroup bounds a chain of that subgroup. -/
theorem exists_isPeripheralChain_of_mem_zpowers {k a b : G} (ha : a ∈ Subgroup.zpowers k)
    (hb : b ∈ Subgroup.zpowers k) :
    ∃ e : (Fin 4 → G) →₀ ℤ, (∀ s ∈ e.support, ∀ i, s i ∈ Subgroup.zpowers k) ∧
      IsPeripheralChain a b e 1 := by
  set K := Subgroup.zpowers k
  have hcomm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact zpow_mul_comm k i j
  suffices ∀ x ∈ K, BoundsIn K x k → ∀ y ∈ K, BoundsIn K x y from
    this a ha (this k (Subgroup.mem_zpowers k) (.self K k) a ha).symm b hb
  intro x hx hxk
  have hk := Subgroup.mem_zpowers k
  have hone : BoundsIn K x 1 := by
    obtain ⟨d, hd, hdf⟩ :=
      exists_add hx (one_mem K) (one_mem K) (hcomm x hx 1 (one_mem K)) (hcomm x hx 1 (one_mem K))
    refine boundsIn_iff.2 ⟨-d, fun s hs => hd s (by simpa using hs), fun f hf => ?_⟩
    rw [map_neg, hdf f hf]
    simp only [mul_one, one_mul]
    ring
  rintro _ ⟨j, rfl⟩
  induction j using Int.induction_on with
  | zero => simpa using hone
  | succ n ih =>
    have h := (boundsIn_closed hx hk (zpow_mem hk _) (hcomm x hx k hk)
      (hcomm x hx _ (zpow_mem hk _)) hxk).1 ih
    rwa [← zpow_one_add, add_comm] at h
  | pred n ih =>
    refine (boundsIn_closed hx hk (zpow_mem hk _) (hcomm x hx k hk)
      (hcomm x hx _ (zpow_mem hk _)) hxk).2 ?_
    rwa [← zpow_one_add, add_sub_cancel]

/-- Under a homomorphism that sends the pair of a peripheral chain into a cyclic subgroup, the
chain is a cycle after a chain of that subgroup is subtracted. -/
theorem IsPeripheralChain.exists_isCycle_mapDomain {m l : G} {c : (Fin 4 → G) →₀ ℤ} {N : ℕ}
    (hc : IsPeripheralChain m l c N) (φ : G →* H) {k : H} (hm : φ m ∈ Subgroup.zpowers k)
    (hl : φ l ∈ Subgroup.zpowers k) :
    ∃ e : (Fin 4 → H) →₀ ℤ, (∀ s ∈ e.support, ∀ i, s i ∈ Subgroup.zpowers k) ∧
      ∀ f : (Fin 3 → H) → ℝ, (∀ g s, f (fun i => g * s i) = f s) →
        ((c.mapDomain (φ ∘ ·) - N • e).sum fun s k => (k : ℝ) *
          ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (s ∘ i.succAbove)) = 0 := by
  obtain ⟨e, he, hec⟩ := exists_isPeripheralChain_of_mem_zpowers hm hl
  refine ⟨e, he, fun f hf => ?_⟩
  have h1 := hc (fun s => f (φ ∘ s)) fun g s => by
    show f (φ ∘ fun i => g * s i) = f (φ ∘ s)
    rw [show (φ ∘ fun i => g * s i) = fun i => φ g * φ (s i) from funext fun i => map_mul φ g (s i)]
    exact hf (φ g) _
  have h2 := hec f hf
  rw [Finsupp.sum_sub_index (fun s x y => by push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (fun s x y => by push_cast; ring),
    Finsupp.sum_smul_index' (by simp)]
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finsupp.mul_sum]
  rw [h2]
  have e3 : φ ∘ ![1, m, m * l] = ![1, φ m, φ m * φ l] := by
    funext i; fin_cases i <;> simp
  have e4 : φ ∘ ![1, l, l * m] = ![1, φ l, φ l * φ m] := by
    funext i; fin_cases i <;> simp
  rw [← e3, ← e4]
  simp only [Nat.cast_one, one_mul]
  refine sub_eq_zero.2 (Eq.trans ?_ h1)
  exact Finsupp.sum_congr fun s _ => congrArg _ (Finset.sum_congr rfl fun i _ => rfl)

end Canon

end
