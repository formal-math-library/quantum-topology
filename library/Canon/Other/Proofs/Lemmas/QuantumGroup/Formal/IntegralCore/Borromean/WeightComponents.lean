import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Mathlib.Analysis.Complex.Basic

/-!
# Components of given weights in chosen legs

An adic sum of elements with weights in some legs determines the sum of those of given weights
there, as brackets with the `H i` separate them. Hence, for a decreasing filtration and a further
subgroup, an element with expansions of which, weight by weight, one or the other decays in the
filtration and one lies in the subgroup is the sum of components that do both.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.IsLegWeight`: the weight of an element in a leg.

## Main statements

* `Canon.FormalQuantumGroup.sum_filter_eq_of_hasAdicSum`: the components are unique.
* `Canon.FormalQuantumGroup.exists_hasAdicSum_components`: the decay of the components.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {D : CartanDatum I} {d : I → kˣ}
  {n m : ℕ}

variable (D d) in
/-- The element `x` has weight `γ` in the leg `j`. -/
def IsLegWeight (j : Fin n) (γ : I →₀ ℤ) (x : RootPower D.a d n) : Prop :=
  ∀ i, rootLeg D.a d j (H D.a d i) * x - x * rootLeg D.a d j (H D.a d i) =
    ((D.rootLattice.coroot i γ : ℤ) : k) • x

namespace IsLegWeight

variable {j : Fin n} {γ δ : I →₀ ℤ} {x y : RootPower D.a d n}

/-- The weights in a leg add along products. -/
theorem mul (hx : IsLegWeight D d j γ x) (hy : IsLegWeight D d j δ y) :
    IsLegWeight D d j (γ + δ) (x * y) := fun i ↦ by
  rw [map_add, Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hx i, ← hy i,
    sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- An element commuting with a leg has weight `0` in it. -/
theorem of_commute (h : ∀ i, Commute (rootLeg D.a d j (H D.a d i)) x) :
    IsLegWeight D d j 0 x := fun i ↦ by simp [(h i).eq]

/-- Weight spaces in a leg are stable under scalars. -/
theorem smul (hx : IsLegWeight D d j γ x) (r : PowerSeries k) : IsLegWeight D d j γ (r • x) :=
  fun i ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx i, smul_comm]

/-- A placed element of weight `γ` has that weight in its leg. -/
theorem rootPlace_singleLeg {z : RootPower D.a d 1} (hz : IsRootWeight D d γ z) :
    IsLegWeight D d j γ (rootPlace D.a d (singleLeg j) z) := fun i ↦ by
  have h := congrArg (rootPlace D.a d (singleLeg j)) (hz i)
  rw [map_sub, map_mul, map_mul, rootPlace_rootLeg,
    show singleLeg j (0 : Fin 1) = j from rfl] at h
  exact h.trans (AlgHom.map_smul_of_tower _ _ _)

end IsLegWeight

end Canon.FormalQuantumGroup

namespace Canon.FormalQuantumGroup

variable {I : Type*} {D : CartanDatum I} {d : I → ℂˣ} {n m : ℕ}

/-- If a sum of eigenvectors of a linear map vanishes modulo a power of the parameter, so does its
part of a given eigenvalue. -/
theorem exists_sum_filter_eq_smul {M : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
    (L : M →ₗ[PowerSeries ℂ] M) {ι : Type*} (c : ι → ℂ) (N : ℕ) (c₀ : ℂ) (s : Finset ι)
    (u : ι → M) (hu : ∀ p ∈ s, L (u p) = (C (c p) : PowerSeries ℂ) • u p)
    (hs : ∃ y, ∑ p ∈ s, u p = (X : PowerSeries ℂ) ^ N • y) :
    ∃ y, ∑ p ∈ s with c p = c₀, u p = (X : PowerSeries ℂ) ^ N • y := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s u with
  | _ a ih =>
    by_cases hall : ∀ p ∈ s, c p = c₀
    · rwa [Finset.filter_true_of_mem hall]
    push Not at hall
    obtain ⟨p₁, hp₁, hne⟩ := hall
    obtain ⟨y, hy⟩ := hs
    have hlt : (s.filter fun p ↦ c p ≠ c p₁).card < a :=
      hcard ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p₁, hp₁, by simp⟩)
    obtain ⟨z, hz⟩ := ih _ hlt (s.filter fun p ↦ c p ≠ c p₁)
      (fun p ↦ (C (c p - c p₁) : PowerSeries ℂ) • u p)
      (fun p hp ↦ by
        rw [map_smul, hu p (Finset.filter_subset _ _ hp), smul_comm])
      ⟨L y - (C (c p₁) : PowerSeries ℂ) • y, by
        rw [Finset.sum_filter_of_ne (p := fun p ↦ c p ≠ c p₁)
            (f := fun p ↦ (C (c p - c p₁) : PowerSeries ℂ) • u p)
            fun p _ hp h ↦ hp (by simp [h]),
          smul_sub, ← map_smul, smul_comm ((X : PowerSeries ℂ) ^ N), ← hy, map_sum,
          Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hu p hp, ← sub_smul, ← map_sub]⟩ rfl
    refine ⟨(C (c₀ - c p₁)⁻¹ : PowerSeries ℂ) • z, ?_⟩
    rw [smul_comm, ← hz, Finset.filter_filter, Finset.smul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun p _ ↦
      ⟨fun h ↦ ⟨h ▸ hne.symm, h⟩, And.right⟩) fun p hp ↦ ?_
    rw [(Finset.mem_filter.1 hp).2.2, smul_smul, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.2 hne.symm), map_one, one_smul]

/-- If a sum of elements with weights in chosen legs vanishes modulo a power of the parameter, so
does its part of given weights. -/
theorem exists_sum_filter_weight_eq_smul (hD : D.IsFiniteType) [Fintype I] {ι : Type*}
    (σ : Fin m → Fin n) (ν : ι → Fin m → I →₀ ℤ) (g : Fin m → I →₀ ℤ) (s : Finset ι)
    (u : ι → RootPower D.a d n) (hu : ∀ p ∈ s, ∀ l, IsLegWeight D d (σ l) (ν p l) (u p)) (N : ℕ)
    (hs : ∃ y, ∑ p ∈ s, u p = (X : PowerSeries ℂ) ^ N • y)
    [DecidablePred fun p ↦ ν p = g] :
    ∃ y, ∑ p ∈ s with ν p = g, u p = (X : PowerSeries ℂ) ^ N • y := by
  classical
  suffices h : ∀ A : Finset (Fin m × I), ∃ y,
      ∑ p ∈ s with ∀ q ∈ A, (D.rootLattice.coroot q.2 (ν p q.1) : ℤ) =
          D.rootLattice.coroot q.2 (g q.1), u p = (X : PowerSeries ℂ) ^ N • y by
    obtain ⟨y, hy⟩ := h Finset.univ
    refine ⟨y, ?_⟩
    rw [← hy]
    refine Finset.sum_congr (Finset.filter_congr fun p _ ↦
      ⟨fun e q _ ↦ by rw [e], fun e ↦ funext fun l ↦ ?_⟩) fun _ _ ↦ rfl
    refine hD.rootHom_injective (funext fun i ↦ ?_)
    simpa [RootDatum.rootHom, CartanDatum.rootLattice, CartanDatum.weightLattice,
      Finsupp.linearCombination_apply, Finsupp.sum] using e (l, i) (Finset.mem_univ _)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.filter_true_of_mem (p := fun p ↦ ∀ q ∈ (∅ : Finset (Fin m × I)), _)
      fun p _ q hq ↦ absurd hq (Finset.notMem_empty q)]
    exact hs
  | insert q A hq ih =>
    obtain ⟨y, hy⟩ := exists_sum_filter_eq_smul
      (LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d (σ q.1) (H D.a d q.2)) -
        LinearMap.mulRight (PowerSeries ℂ) (rootLeg D.a d (σ q.1) (H D.a d q.2)))
      (fun p ↦ ((D.rootLattice.coroot q.2 (ν p q.1) : ℤ) : ℂ)) N
      ((D.rootLattice.coroot q.2 (g q.1) : ℤ) : ℂ) _ u
      (fun p hp ↦ by
        rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          hu p (Finset.filter_subset _ _ hp) q.1 q.2, C_eq_algebraMap, algebraMap_smul]) ih
    refine ⟨y, ?_⟩
    rw [← hy, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun p _ ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.forall_mem_insert, Int.cast_inj, and_comm]

variable [Fintype I] {P P' : Type*} {T : P → RootPower D.a d n} {T' : P' → RootPower D.a d n}
  {x : RootPower D.a d n} {σ : Fin m → Fin n} {ν : P → Fin m → I →₀ ℤ}
  {ν' : P' → Fin m → I →₀ ℤ}

/-- Two expansions of an element in terms with weights in chosen legs have the same parts of given
weights. -/
theorem sum_filter_eq_of_hasAdicSum (hD : D.IsFiniteType)
    (hν : ∀ p l, IsLegWeight D d (σ l) (ν p l) (T p))
    (hν' : ∀ p l, IsLegWeight D d (σ l) (ν' p l) (T' p))
    (hT : HasAdicSum (X : PowerSeries ℂ) T x) (hT' : HasAdicSum (X : PowerSeries ℂ) T' x)
    {g : Fin m → I →₀ ℤ} {s : Finset P} (hs : ∀ p, p ∈ s ↔ ν p = g) {s' : Finset P'}
    (hs' : ∀ p, p ∈ s' ↔ ν' p = g) : ∑ p ∈ s, T p = ∑ p ∈ s', T' p := by
  classical
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun N ↦ ?_)
  obtain ⟨S, hS⟩ := hT N
  obtain ⟨S', hS'⟩ := hT' N
  obtain ⟨a, ha⟩ := hS (S ∪ s) Finset.subset_union_left
  obtain ⟨b, hb⟩ := hS' (S' ∪ s') Finset.subset_union_left
  obtain ⟨y, hy⟩ := exists_sum_filter_weight_eq_smul hD σ (Sum.elim ν ν') g
    ((S ∪ s).disjSum (S' ∪ s')) (Sum.elim T fun p ↦ -T' p)
    (fun p _ l ↦ by
      rcases p with p | p
      · exact hν p l
      · exact fun i ↦ by
          simp only [Sum.elim_inr, mul_neg, neg_mul, smul_neg, ← hν' p l i]
          abel) N
    ⟨b - a, by
      rw [Finset.sum_disjSum, smul_sub, ← ha, ← hb]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
      abel⟩
  refine ⟨y, ?_⟩
  rw [← hy]
  have e : ((S ∪ s).disjSum (S' ∪ s')).filter (fun p ↦ Sum.elim ν ν' p = g) = s.disjSum s' := by
    ext (p | p) <;> simp only [Finset.mem_filter, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Sum.elim_inl, Sum.elim_inr, Finset.mem_union]
    · exact ⟨fun h ↦ (hs p).2 h.2, fun h ↦ ⟨Or.inr h, (hs p).1 h⟩⟩
    · exact ⟨fun h ↦ (hs' p).2 h.2, fun h ↦ ⟨Or.inr h, (hs' p).1 h⟩⟩
  rw [e, Finset.sum_disjSum]
  simp [sub_eq_add_neg]

/-- Let an element have expansions in terms with weights in chosen legs: two in a decreasing
filtration, such that for each bound only finitely many weights occur below it in both, and one in
a subgroup. Then its components lie in the filtration with indices tending to infinity, and in
the subgroup. -/
theorem exists_hasAdicSum_components (hD : D.IsFiniteType)
    {F : ℕ → AddSubgroup (RootPower D.a d n)} (hF : Antitone F)
    {U : AddSubgroup (RootPower D.a d n)} {e : P → ℕ} (he : ∀ p, T p ∈ F (e p)) {e' : P' → ℕ}
    (he' : ∀ p, T' p ∈ F (e' p)) {Q : Type*} {T'' : Q → RootPower D.a d n}
    {ν'' : Q → Fin m → I →₀ ℤ} (hU : ∀ p, T'' p ∈ U)
    (hν : ∀ p l, IsLegWeight D d (σ l) (ν p l) (T p))
    (hν' : ∀ p l, IsLegWeight D d (σ l) (ν' p l) (T' p))
    (hν'' : ∀ p l, IsLegWeight D d (σ l) (ν'' p l) (T'' p))
    (hfin : ∀ g, {p | ν p = g}.Finite) (hfin' : ∀ g, {p | ν' p = g}.Finite)
    (hfin'' : ∀ g, {p | ν'' p = g}.Finite)
    (hdecay : ∀ j, {g | (∃ p, ν p = g ∧ e p ≤ j) ∧ ∃ p, ν' p = g ∧ e' p ≤ j}.Finite)
    (hT : HasAdicSum (X : PowerSeries ℂ) T x) (hT' : HasAdicSum (X : PowerSeries ℂ) T' x)
    (hT'' : HasAdicSum (X : PowerSeries ℂ) T'' x) :
    ∃ (G : Set (Fin m → I →₀ ℤ)) (z : G → RootPower D.a d n) (M : G → ℕ),
      (∀ j, {g | M g ≤ j}.Finite) ∧ (∀ g, z g ∈ F (M g) ∧ z g ∈ U) ∧
        HasAdicSum (X : PowerSeries ℂ) z x := by
  classical
  -- the terms of a weight in the expansions
  let S : (Fin m → I →₀ ℤ) → Finset P := fun g ↦ (hfin g).toFinset
  let S' : (Fin m → I →₀ ℤ) → Finset P' := fun g ↦ (hfin' g).toFinset
  have hcomp : ∀ g, ∑ p ∈ S g, T p = ∑ p ∈ S' g, T' p := fun g ↦
    sum_filter_eq_of_hasAdicSum hD hν hν' hT hT' (g := g) (fun q ↦ by simp [S])
      fun q ↦ by simp [S']
  have hbest : ∀ g : {g // (S g).Nonempty ∧ (S' g).Nonempty}, ∃ M : ℕ,
      ∑ p ∈ S g.1, T p ∈ F M ∧ (∃ p ∈ S g.1, e p ≤ M) ∧ ∃ p ∈ S' g.1, e' p ≤ M := by
    rintro ⟨g, h1, h2⟩
    obtain ⟨p, hp, hpm⟩ := Finset.exists_min_image (S g) e h1
    obtain ⟨p', hp', hpm'⟩ := Finset.exists_min_image (S' g) e' h2
    rcases le_total (e p) (e' p') with hle | hle
    · refine ⟨e' p', ?_, ⟨p, hp, hle⟩, p', hp', le_rfl⟩
      rw [hcomp]
      exact sum_mem fun q hq ↦ hF (hpm' q hq) (he' q)
    · exact ⟨e p, sum_mem fun q hq ↦ hF (hpm q hq) (he q), ⟨p, hp, le_rfl⟩, p', hp', hle⟩
  have hzero : ∀ g, ¬ ((S g).Nonempty ∧ (S' g).Nonempty) → ∑ p ∈ S g, T p = 0 := fun g hg ↦ by
    rcases not_and_or.1 hg with h | h
    · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
    · rw [hcomp, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  choose M hM hMe hMe' using hbest
  refine ⟨{g | (S g).Nonempty ∧ (S' g).Nonempty}, fun g ↦ ∑ p ∈ S g.1, T p, M,
    fun j ↦ Set.Finite.subset ((hdecay j).preimage Subtype.val_injective.injOn)
      fun g (hg : M g ≤ j) ↦ ?_, fun g ↦ ⟨hM g, ?_⟩, fun N ↦ ?_⟩
  · obtain ⟨p, hp, hle⟩ := hMe g
    obtain ⟨p', hp', hle'⟩ := hMe' g
    exact ⟨⟨p, by simpa [S] using hp, hle.trans hg⟩, p', by simpa [S'] using hp', hle'.trans hg⟩
  · dsimp only
    rw [sum_filter_eq_of_hasAdicSum hD hν hν'' hT hT'' (g := g.1) (s := S g.1)
      (fun q ↦ by simp [S]) (s' := (hfin'' g.1).toFinset) fun q ↦ by simp]
    exact sum_mem fun q _ ↦ hU q
  · obtain ⟨A, hA⟩ := hT N
    refine ⟨(A.image ν).subtype _, fun s hs ↦ ?_⟩
    set s₁ := s.map (Function.Embedding.subtype _) ∪ A.image ν
    have hdis : Set.PairwiseDisjoint (s₁ : Set (Fin m → I →₀ ℤ)) S := fun g _ g' _ hne ↦
      Finset.disjoint_left.2 fun q hq hq' ↦ hne (by simp [S] at hq hq'; rw [← hq, hq'])
    obtain ⟨y₁, hy₁⟩ := hA (s₁.biUnion S) fun q hq ↦ Finset.mem_biUnion.2
      ⟨ν q, Finset.mem_union_right _ (Finset.mem_image_of_mem ν hq), by simp [S]⟩
    refine ⟨y₁, ?_⟩
    rw [← hy₁, Finset.sum_biUnion hdis]
    congr 1
    refine (Finset.sum_map s (Function.Embedding.subtype _)
      fun g ↦ ∑ p ∈ S g, T p).symm.trans ?_
    refine Finset.sum_subset Finset.subset_union_left fun g hg hg' ↦ hzero g fun h ↦ hg' ?_
    rcases Finset.mem_union.1 hg with hg | hg
    · exact hg
    · exact Finset.mem_map.2 ⟨⟨g, h⟩, hs (Finset.mem_subtype.2 hg), rfl⟩

end Canon.FormalQuantumGroup

end
