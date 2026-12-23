import Canon.GoldmanTuraev.Completion
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The completion of a graded space and the completion for its filtration by the degree

The library completes a graded space by the formal infinite sums of homogeneous elements,
`GradedCompletion.space`, and a filtered space by the inverse limit of its quotients,
`GoldmanTuraev.filtrationCompletion`.  A graded space is filtered by the sums of its pieces of
degree at least `m`, and for this filtration the two completions are isomorphic: a formal sum is the
limit of its partial sums.

## Main results

* `SharedLemmasB.DegreeFiltration.completionEquiv`: the isomorphism.
* `SharedLemmasB.DegreeFiltration.completionEquiv_mem_filtration_iff`: it respects the filtrations.
* `SharedLemmasB.DegreeFiltration.completionEquiv_symm_of`: it respects the embeddings of the space.
* `SharedLemmasB.DegreeFiltration.mk_decompose_mem_degreeGE_iff`: the filtration of the completion of
  a graded algebra, `GradedCompletion.degreeGE`, extends the filtration of the algebra.
-/

namespace SharedLemmasB.DegreeFiltration

open DirectSum GoldmanTuraev

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (ℳ : ℕ → Submodule R V)

/-- The filtration of a graded space by the degree. -/
def atLeast (m : ℕ) : Submodule R V := ⨆ i, ⨆ _ : m ≤ i, ℳ i

/-- A homogeneous element of degree at least `m`. -/
theorem mem_atLeast {m i : ℕ} (h : m ≤ i) {x : V} (hx : x ∈ ℳ i) : x ∈ atLeast ℳ m :=
  (le_iSup₂_of_le i h le_rfl : ℳ i ≤ atLeast ℳ m) hx

variable [Decomposition ℳ]

/-- The elements of the `m`-th piece are those without terms of degree less than `m`. -/
theorem mem_atLeast_iff {m : ℕ} {x : V} :
    x ∈ atLeast ℳ m ↔ ∀ d < m, (decompose ℳ x d : V) = 0 := by
  classical
  refine ⟨fun hx d hd => ?_, fun h => ?_⟩
  · have hle : atLeast ℳ m ≤
        LinearMap.ker (DirectSum.component R ℕ (fun i => ℳ i) d ∘ₗ
          (decomposeLinearEquiv ℳ).toLinearMap) :=
      iSup₂_le fun i hi y hy => Subtype.ext (decompose_of_mem_ne ℳ hy (by omega))
    exact congrArg Subtype.val (hle hx)
  · rw [← sum_support_decompose ℳ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge i m with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact mem_atLeast ℳ hi (decompose ℳ x i).2

variable {ℳ}

/-- The terms of a partial sum of a formal sum of homogeneous elements. -/
theorem decompose_sum (v : GradedCompletion.space ℳ) (m d : ℕ) :
    (decompose ℳ (∑ i ∈ Finset.range m, v.1 i) d : V) = if d < m then v.1 d else 0 := by
  have h : ∀ i, (decompose ℳ (v.1 i) d : V) = if i = d then v.1 d else 0 := fun i => by
    split_ifs with hi
    · subst hi
      exact decompose_of_mem_same ℳ (v.2 i)
    · exact decompose_of_mem_ne ℳ (v.2 i) hi
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq' (Finset.range m) d]
  simp only [Finset.mem_range]

/-- The partial sums of a formal sum of homogeneous elements converge in the completion. -/
def partialSums : GradedCompletion.space ℳ →ₗ[R] filtrationCompletion (atLeast ℳ) :=
  LinearMap.codRestrict _ (LinearMap.pi fun m => (atLeast ℳ m).mkQ ∘ₗ
    (∑ i ∈ Finset.range m, LinearMap.proj i) ∘ₗ Submodule.subtype _) fun v m m' => by
      have h : ∀ n ≤ max m m', (atLeast ℳ n).mkQ (∑ i ∈ Finset.range (max m m'), v.1 i) =
          (atLeast ℳ n).mkQ (∑ i ∈ Finset.range n, v.1 i) := fun n hn => by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          mem_atLeast_iff]
        intro d hd
        rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, decompose_sum,
          decompose_sum, if_pos hd, if_pos (hd.trans_le hn), sub_self]
      refine ⟨∑ i ∈ Finset.range (max m m'), v.1 i, ?_, ?_⟩
      · simpa using h m (le_max_left _ _)
      · simpa using h m' (le_max_right _ _)

/-- The `m`-th residue of the limit is that of the `m`-th partial sum. -/
theorem partialSums_apply (v : GradedCompletion.space ℳ) (m : ℕ) :
    (partialSums v).1 m = (atLeast ℳ m).mkQ (∑ i ∈ Finset.range m, v.1 i) := by
  change (atLeast ℳ m).mkQ ((∑ i ∈ Finset.range m, LinearMap.proj i) v.1) = _
  rw [LinearMap.sum_apply]
  rfl

/-- The limit lies in the `p`-th piece of the filtration when the terms of degree less than `p`
vanish. -/
theorem partialSums_mem_filtration_iff {v : GradedCompletion.space ℳ} {p : ℕ} :
    partialSums v ∈ filtrationCompletion.filtration (atLeast ℳ) p ↔ ∀ d < p, v.1 d = 0 := by
  refine (Eq.congr_left (partialSums_apply v p)).trans ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_atLeast_iff]
  exact forall₂_congr fun d hd => by rw [decompose_sum, if_pos hd]

/-- Every element of the completion is the limit of the partial sums of exactly one formal sum. -/
theorem partialSums_bijective : Function.Bijective (partialSums (ℳ := ℳ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (funext fun d => ?_), fun s => ?_⟩
  · have h : partialSums v ∈ filtrationCompletion.filtration (atLeast ℳ) (d + 1) := by
      rw [hv]
      exact Submodule.zero_mem _
    exact partialSums_mem_filtration_iff.1 h d d.lt_succ_self
  · choose a ha using fun m => (atLeast ℳ m).mkQ_surjective (s.1 m)
    refine ⟨⟨fun d => decompose ℳ (a (d + 1)) d, fun d => SetLike.coe_mem _⟩,
      Subtype.ext (funext fun m => ?_)⟩
    rw [partialSums_apply, ← ha m, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_atLeast_iff]
    intro d hd
    obtain ⟨b, hb, hb'⟩ := s.2 m (d + 1)
    have h : ∀ n, d < n → (atLeast ℳ n).mkQ b = s.1 n →
        (decompose ℳ b d : V) = decompose ℳ (a n) d := fun n hn hbn => by
      have h := (mem_atLeast_iff ℳ).1 ((Submodule.Quotient.eq _).1 (hbn.trans (ha n).symm)) d hn
      rwa [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, sub_eq_zero] at h
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, decompose_sum, if_pos hd,
      sub_eq_zero]
    exact (h (d + 1) d.lt_succ_self hb').symm.trans (h m hd hb)

variable (ℳ) in
/-- **The two completions of a graded space agree**: the formal sums of homogeneous elements and
the completion for the filtration by the degree. -/
noncomputable def completionEquiv :
    GradedCompletion.space ℳ ≃ₗ[R] filtrationCompletion (atLeast ℳ) :=
  LinearEquiv.ofBijective partialSums partialSums_bijective

/-- The isomorphism respects the filtrations: the formal sums without terms of degree less than `p`
correspond to the `p`-th piece. -/
theorem completionEquiv_mem_filtration_iff {v : GradedCompletion.space ℳ} {p : ℕ} :
    completionEquiv ℳ v ∈ filtrationCompletion.filtration (atLeast ℳ) p ↔ ∀ d < p, v.1 d = 0 :=
  partialSums_mem_filtration_iff

/-- The isomorphism respects the embeddings of the graded space: an element corresponds to the
family of its homogeneous terms. -/
theorem completionEquiv_symm_of (x : V) (d : ℕ) :
    ((completionEquiv ℳ).symm (filtrationCompletion.of (atLeast ℳ) x)).1 d = decompose ℳ x d := by
  have h : completionEquiv ℳ ⟨fun d => decompose ℳ x d, fun d => SetLike.coe_mem _⟩ =
      filtrationCompletion.of (atLeast ℳ) x := by
    refine Subtype.ext (funext fun m => ?_)
    refine (partialSums_apply _ m).trans ?_
    refine (Submodule.Quotient.eq _).2 ((mem_atLeast_iff ℳ).2 fun d hd => ?_)
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, decompose_sum, if_pos hd,
      sub_self]
  rw [← h, LinearEquiv.symm_apply_apply]

/-- **The filtration of the completion extends that of the algebra**: an element of a graded
algebra, which in the completion is the sum of its homogeneous terms, lies in the `m`-th piece of
the one exactly when it lies in the `m`-th piece of the other. -/
theorem mk_decompose_mem_degreeGE_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {m : ℕ} {a : A} :
    GradedCompletion.mk 𝒜 (fun d => decompose 𝒜 a d) ∈ GradedCompletion.degreeGE 𝒜 m ↔
      a ∈ ⨆ i, ⨆ _ : m ≤ i, 𝒜 i := by
  rw [GradedCompletion.mem_degreeGE]
  simp only [GradedCompletion.component_mk]
  exact (mem_atLeast_iff 𝒜).symm

end SharedLemmasB.DegreeFiltration
