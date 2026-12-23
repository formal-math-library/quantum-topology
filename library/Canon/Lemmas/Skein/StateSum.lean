/-
The sums of the states of a stated tangle over parts of the end locus.
-/
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Skein.TangleMonoid
import Canon.Skein.VerticalArc
import Canon.Lemmas.Topology.FinitePieces

/-!
# The sums of the states of a stated tangle

For a stated tangle with states `±1` and a set `C` of points of the end locus, the *state sum*
over `C` is the sum of the states of the ends of the tangle that lie over `C`.  When `C` is a
union of connected components of the end locus, it is invariant under isotopy, and the boundary
relations of the stated skein module respect it: a trivial arc whose ends have opposite states
does not change it, and the three tangles of an exchange of states have the same state sums.

## Main definitions and statements

* `Skein.paramStateSum a σ C`: the sum of the labels of the ends over `C` of a system of
  rectangles.
* `Skein.StatedTangle.stateSum T C`, `Skein.StatedTangle.stateSum_eq`: the state sum of a
  stated tangle, and its value for any parametrisation.
* `Skein.StatedTangle.stateSum_congr`: the state sum depends on the ends and their states alone.
* `Skein.StatedTangle.IsotopicB.stateSum_eq`: invariance under isotopy.
* `Skein.StatedTangle.IsTrivialArcUnion.stateSum_eq`,
  `Skein.StatedTangle.IsStateExchange.stateSum_eq`: the boundary relations.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

open Classical in
/-- The sum of the labels `±1` of the ends of a system of rectangles that lie over the set `C`:
the end `t = 0` of the `j`-th rectangle has the label `σ j false`, its end `t = 1` the label
`σ j true`, and an end lies over `C` when its middle point does. -/
def paramStateSum {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) (σ : Fin m → Bool → ℤˣ)
    (C : Set M) : ℤ :=
  ∑ e : Fin m × Bool, if (a e.1 (endParam e.2, 0)).1 ∈ C then ((σ e.1 e.2 : ℤˣ) : ℤ) else 0

/-- Two parametrised boundary tangles with the same ends and the same labels have the same
sums of labels over every set. -/
theorem IsTangleParam.paramStateSum_eq [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : bandEnds a σ = bandEnds a' σ') (C : Set S) :
    paramStateSum a σ C = paramStateSum a' σ' C := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' hE
  unfold paramStateSum
  refine Fintype.sum_equiv g _ _ fun e => ?_
  have h1 : (a e.1 (endParam e.2, 0)).1 = (a' (g e).1 (endParam (g e).2, 0)).1 :=
    h'.fst_eq_of_mem_endSegment (hg e ▸ endMid_mem a e)
  rw [h1, h'.label_eq_of_endSegment_eq hσ (hg e)]

end Param

/-! ### The state sum of a stated tangle -/

section Tangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The *state sum* of a stated tangle with states `±1` over a set `C` of points of the
surface: the sum of the states of the ends of the tangle that lie over `C`.  It does not depend
on the parametrisation chosen here (`Skein.StatedTangle.stateSum_eq`). -/
def StatedTangle.stateSum (T : StatedTangle I X ℤˣ) (C : Set S) : ℤ :=
  paramStateSum T.2.choose_spec.choose_spec.choose_spec.choose
    T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose C

variable [T2Space S]

/-- **The state sum does not depend on the parametrisation**: for every parametrisation of a
boundary tangle whose labelled ends are the states of the stated tangle, it is the sum of the
labels of the ends over the set. -/
theorem StatedTangle.stateSum_eq (T : StatedTangle I X ℤˣ) (h : IsTangleParam I X c a)
    {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ) (C : Set S) :
    T.stateSum C = paramStateSum a σ C := by
  obtain ⟨h₀, -, he₀⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact h₀.paramStateSum_eq h (he₀.symm.trans he) C

/-- Two stated tangles with the same ends and the same states have the same state sums. -/
theorem StatedTangle.stateSum_congr {T T' : StatedTangle I X ℤˣ} (h : T.1.2 = T'.1.2)
    (C : Set S) : T.stateSum C = T'.stateSum C := by
  obtain ⟨n', m', c', a', σ', h', -, he'⟩ := T'.2
  rw [T'.stateSum_eq h' he', T.stateSum_eq h' (h.trans he')]

/-- **The state sum is invariant under isotopy**, over a set that contains, with every point
of the end locus, the connected component of that point in the end locus: during an isotopy
every end stays over one component of the end locus. -/
theorem StatedTangle.IsotopicB.stateSum_eq {T T' : StatedTangle I X ℤˣ} (h : T.IsotopicB T')
    {C : Set S} (hC : ∀ x ∈ X, x ∈ C → connectedComponentIn X x ⊆ C) :
    T.stateSum C = T'.stateSum C := by
  classical
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [T.stateSum_eq (hpar 0 h0) (congrArg Prod.snd hT),
    T'.stateSum_eq (hpar 1 h1) (congrArg Prod.snd hT')]
  unfold paramStateSum
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcont : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) := by
    refine continuous_fst.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hpre : IsPreconnected ((fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ hcont
  have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hpar u hu).end_mem e
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, (a u e.1 (endParam e.2, 0)).1 ∈ C →
      (a v e.1 (endParam e.2, 0)).1 ∈ C := fun u hu v hv huC =>
    hC _ ((hpar u hu).end_mem e) huC
      (hpre.subset_connectedComponentIn (mem_image_of_mem _ hu) hsub (mem_image_of_mem _ hv))
  have hiff : (a 0 e.1 (endParam e.2, 0)).1 ∈ C ↔ (a 1 e.1 (endParam e.2, 0)).1 ∈ C :=
    ⟨key 0 h0 1 h1, key 1 h1 0 h0⟩
  simp only [hiff]

end Tangle

/-! ### The boundary relations -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

open Classical in
omit [IsManifold I ∞ S] in
/-- **The sum of the labels of a tangle with two more ends.**  If the labelled ends of a
boundary tangle are those of another boundary tangle and two more connected closed sets `U`,
with the label `μ`, and `V`, with the label `ν`, disjoint from each other and from the other
tangle, then its sum of labels over a set is that of the other tangle plus the labels of those
of `U` and `V` that lie over the set. -/
theorem IsTangleParam.paramStateSum_addEnds {X : Set S} (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    {U V : Set (S × ℝ)} (hU : IsConnected U) (hUc : IsClosed U) (hV : IsConnected V)
    (hVc : IsClosed V) (hUV : Disjoint U V) (hUa : Disjoint U (bandSystemSet c a))
    (hVa : Disjoint V (bandSystemSet c a)) {μ ν : ℤˣ}
    (hσ : bandEnds a' σ' = addEnds (bandEnds a σ) U V μ ν) {u v : S × ℝ} (hu : u ∈ U)
    (hv : v ∈ V) (C : Set S) :
    paramStateSum a' σ' C =
      (if u.1 ∈ C then ((μ : ℤˣ) : ℤ) else 0) + (if v.1 ∈ C then ((ν : ℤˣ) : ℤ) else 0) +
        paramStateSum a σ C := by
  have hE : ⋃ e, endSegment a' e = U ∪ V ∪ ⋃ e, endSegment a e := by
    rw [h'.iUnion_endSegment, ← h'.setOf_exists_mem_bandEnds σ', hσ, setOf_exists_mem_addEnds,
      h.setOf_exists_mem_bandEnds σ, h.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := h.exists_addEquiv h' hU hUc hV hVc hUV hUa hVa hE
  have hu' : u ∈ endSegment a' (g (0, false)) := hgU ▸ hu
  have hv' : v ∈ endSegment a' (g (0, true)) := hgV ▸ hv
  have hμ : σ' (g (0, false)).1 (g (0, false)).2 = μ :=
    h'.label_eq_of_mem_addEnds hσ hu' (Or.inl (Or.inr ⟨hu, rfl⟩))
  have hν : σ' (g (0, true)).1 (g (0, true)).2 = ν :=
    h'.label_eq_of_mem_addEnds hσ hv' (Or.inr ⟨hv, rfl⟩)
  have hσk : ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b := fun k b =>
    h'.label_eq_of_mem_addEnds hσ (hgk k b ▸ endMid_mem a (k, b))
      (Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)))
  have hpk : ∀ k b, (a' (g (k.succ, b)).1 (endParam (g (k.succ, b)).2, 0)).1 =
      (a k (endParam b, 0)).1 := fun k b =>
    (h'.fst_eq_of_mem_endSegment (hgk k b ▸ endMid_mem a (k, b))).symm
  unfold paramStateSum
  rw [← Fintype.sum_equiv g (fun e => if (a' (g e).1 (endParam (g e).2, 0)).1 ∈ C then
      ((σ' (g e).1 (g e).2 : ℤˣ) : ℤ) else 0) _ fun _ => rfl,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [hσk, hpk, hμ, hν, ← h'.fst_eq_of_mem_endSegment hu',
    ← h'.fst_eq_of_mem_endSegment hv']
  ring

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}

omit [T2Space S] in
/-- The points of the boundary line of an oriented half-disc go into one connected component of
the boundary of the surface: a set that contains, with every boundary point, its boundary
component contains all of them as soon as it contains one. -/
theorem IsOrientedHalfDisc.mem_iff_of_connectedComponentIn_subset (hψ : IsOrientedHalfDisc o ψ)
    {C : Set S} (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)
    (b b' : ℝ) : ψ (halfPlanePt 0 b) ∈ C ↔ ψ (halfPlanePt 0 b') ∈ C := by
  have hcont : Continuous fun t : ℝ => ψ (halfPlanePt 0 t) :=
    hψ.1.continuous.comp (continuous_halfPlanePt.comp (by fun_prop : Continuous fun t : ℝ =>
      ((0 : ℝ), t)))
  have hpre : IsPreconnected (range fun t : ℝ => ψ (halfPlanePt 0 t)) :=
    isPreconnected_range hcont
  have hsub : (range fun t : ℝ => ψ (halfPlanePt 0 t)) ⊆ I.boundary S := by
    rintro _ ⟨t, rfl⟩
    exact (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have key : ∀ t t' : ℝ, ψ (halfPlanePt 0 t) ∈ C → ψ (halfPlanePt 0 t') ∈ C := fun t t' ht =>
    hC _ (hsub (mem_range_self t)) ht
      (hpre.subset_connectedComponentIn (mem_range_self t) hsub (mem_range_self t'))
  exact ⟨key b b', key b' b⟩

open Classical in
/-- **The state sum of a tangle with two more ends at the boundary.**  If the states of `T'`
are those of `T` with the state `μ` on the image of the upper standard end and the state `ν` on
the image of the lower standard end of an oriented half-disc, and these two ends do not meet
`T`, then over a union of boundary components `C` the state sum of `T'` is that of `T`, plus
`μ + ν` when the half-disc lies at the components of `C`. -/
theorem StatedTangle.stateSum_addEnds {T T' : StatedTangle I (I.boundary S) ℤˣ} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : Continuous f)
    (hU : Disjoint (Prod.map ψ f '' upperEnd) T.1.1)
    (hV : Disjoint (Prod.map ψ f '' lowerEnd) T.1.1) {μ ν : ℤˣ}
    (he : T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    {C : Set S}
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    T'.stateSum C = (if ψ 0 ∈ C then ((μ : ℤˣ) : ℤ) + ((ν : ℤˣ) : ℤ) else 0) + T.stateSum C := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he₀⟩ := T.2
  obtain ⟨n', m', c', a', σ', hpar', -, he'⟩ := T'.2
  have hσ : bandEnds a' σ' = addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by
    rw [← he', he, he₀]
  have h0 : ψ 0 = ψ (halfPlanePt 0 0) := by
    congr 1
    exact eq_halfPlanePt_zero rfl rfl
  rw [T'.stateSum_eq hpar' he', T.stateSum_eq hpar he₀,
    hpar.paramStateSum_addEnds hpar' (isConnected_image_upperEnd hf)
      (isClosed_image_upperEnd hf) (isConnected_image_lowerEnd hf) (isClosed_image_lowerEnd hf)
      (disjoint_image_upperEnd_lowerEnd hψ.2.2.1) (hB ▸ hU) (hB ▸ hV) hσ
      (mem_image_upperEnd (ψ := ψ) (f := f)) (mem_image_lowerEnd (ψ := ψ) (f := f)) C]
  simp only [h0, hψ.mem_iff_of_connectedComponentIn_subset hC (-1) 0,
    hψ.mem_iff_of_connectedComponentIn_subset hC 1 0]
  split_ifs <;> ring

/-- **A trivial arc with opposite states does not change the state sums.**  If `T'` is the
union of the stated tangle `T` with a trivial arc at the boundary whose two ends have opposite
states, then `T'` and `T` have the same state sum over every union of boundary components. -/
theorem StatedTangle.IsTrivialArcUnion.stateSum_eq {μ ν : ℤˣ}
    {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsTrivialArcUnion o μ ν T') (hμν : μ = -ν)
    {C : Set S} (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    T'.stateSum C = T.stateSum C := by
  classical
  obtain ⟨ψ, f, hψ, hf, hdisj, -, -, he'⟩ := h
  rw [StatedTangle.stateSum_addEnds hψ hf.1.continuous
    (hdisj.mono_left (image_mono upperEnd_subset_standardHalfBall))
    (hdisj.mono_left (image_mono lowerEnd_subset_standardHalfBall)) he' hC, hμν]
  simp

/-- **The three tangles of an exchange of opposite states have the same state sums**, over
every union of boundary components: the two strands carry opposite states, and the cap has no
end. -/
theorem StatedTangle.IsStateExchange.stateSum_eq {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) (hμν : μ = -ν) {C : Set S}
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    T₁.stateSum C = T₃.stateSum C ∧ T₂.stateSum C = T₃.stateSum C := by
  classical
  obtain ⟨ψ, f, hψ, hf, -, h3B, -, -, -, he1, he2⟩ := h
  have hU : Disjoint (Prod.map ψ f '' upperEnd) T₃.1.1 := by
    rw [image_upperEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) T₃.1.1 := by
    rw [image_lowerEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [StatedTangle.stateSum_addEnds hψ hf.1.continuous hU hV he1 hC,
    StatedTangle.stateSum_addEnds hψ hf.1.continuous hU hV he2 hC, hμν]
  simp

end Relations

/-! ### The empty tangle, stacks and vertical arcs -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S}

/-- The sum of the labels of two systems of rectangles put side by side is the sum of the two
sums. -/
theorem paramStateSum_append {M : Type*} {m m' : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (a' : Fin m' → ℝ × ℝ → M × ℝ) (σ : Fin m → Bool → ℤˣ) (σ' : Fin m' → Bool → ℤˣ)
    (C : Set M) :
    paramStateSum (Fin.append a a') (Fin.append σ σ') C =
      paramStateSum a σ C + paramStateSum a' σ' C := by
  classical
  unfold paramStateSum
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- A change of heights does not change the sums of the labels of a system of rectangles. -/
theorem paramStateSum_comp_prodMap {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) (g : ℝ → ℝ) (C : Set M) :
    paramStateSum (fun j => Prod.map (id : M → M) g ∘ a j) σ C = paramStateSum a σ C :=
  rfl

variable [T2Space S]

/-- The empty tangle has the state sum `0` over every set. -/
theorem StatedTangle.stateSum_empty (C : Set S) : (StatedTangle.empty I X ℤˣ).stateSum C = 0 := by
  have he : (StatedTangle.empty I X ℤˣ).1.2 =
      bandEnds (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → S × ℝ)) (fun j => j.elim0) := by
    funext l
    ext x
    simp only [StatedTangle.empty, bandEnds, mem_empty_iff_false, mem_ofPred_eq, false_iff,
      not_exists]
    exact fun j => j.elim0
  rw [StatedTangle.stateSum_eq _ (TangleStack.isTangleParam_empty (I := I) (X := X)) he]
  exact Finset.sum_of_isEmpty _

/-- **The state sums of a stack are the sums of the state sums of the two tangles.** -/
theorem StatedTangle.stateSum_stack (T₁ T₂ : StatedTangle I X ℤˣ) (C : Set S) :
    (T₁.stack T₂).stateSum C = T₁.stateSum C + T₂.stateSum C := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, -, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, -, he₂⟩ := T₂.2
  have hpar := TangleStack.isTangleParam_layers ht₁ ht₂ Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2
  have he : (T₁.stack T₂).1.2 =
      bandEnds (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
        (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) (Fin.append σ₁ σ₂) := by
    funext l
    rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, TangleStack.bandEnds_comp,
      ← he₁, ← he₂]
    rfl
  rw [StatedTangle.stateSum_eq _ hpar he, paramStateSum_append, paramStateSum_comp_prodMap,
    paramStateSum_comp_prodMap, T₁.stateSum_eq ht₁ he₁, T₂.stateSum_eq ht₂ he₂]

open Classical in
/-- **The state sums of a vertical arc**: each of its two end points contributes its state
when it lies over the set. -/
theorem StatedTangle.IsVerticalArc.stateSum_eq {T : StatedTangle I X ℤˣ} {p₁ p₂ : S × ℝ}
    {ε₁ ε₂ : ℤˣ} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (C : Set S) :
    T.stateSum C = (if p₁.1 ∈ C then ((ε₁ : ℤˣ) : ℤ) else 0) +
      (if p₂.1 ∈ C then ((ε₂ : ℤˣ) : ℤ) else 0) := by
  obtain ⟨a, hpar, hT, -, -, -, rfl, rfl⟩ := h
  have he : T.1.2 = bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁) :=
    congrArg Prod.snd hT
  rw [T.stateSum_eq hpar he]
  unfold paramStateSum
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, add_comm]
  rfl

end Stack

/-! ### Parity, and the state sums of two tangles glued along their ends -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S}

/-- The sum of the labels over the union of two disjoint sets is the sum of the two sums. -/
theorem paramStateSum_union {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) {C C' : Set M} (h : Disjoint C C') :
    paramStateSum a σ (C ∪ C') = paramStateSum a σ C + paramStateSum a σ C' := by
  classical
  unfold paramStateSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : (a e.1 (endParam e.2, 0)).1 ∈ C
  · have h2 := Set.disjoint_left.1 h h1
    rw [if_pos (Set.mem_union_left _ h1), if_pos h1, if_neg h2, add_zero]
  · by_cases h2 : (a e.1 (endParam e.2, 0)).1 ∈ C'
    · rw [if_pos (Set.mem_union_right _ h2), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h3 => ((Set.mem_union _ _ _).1 h3).elim h1 h2), if_neg h1, if_neg h2,
        add_zero]

/-- The state sum over the union of two disjoint sets is the sum of the two state sums. -/
theorem StatedTangle.stateSum_union (T : StatedTangle I X ℤˣ) {C C' : Set S}
    (h : Disjoint C C') : T.stateSum (C ∪ C') = T.stateSum C + T.stateSum C' :=
  paramStateSum_union _ _ h

/-- The sum of the labels of all the ends of a parametrised boundary tangle is even: every
rectangle has two ends, each with a label `±1`. -/
theorem IsTangleParam.even_paramStateSum {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (σ : Fin m → Bool → ℤˣ)
    {C : Set S} (hXC : X ⊆ C) : Even (paramStateSum a σ C) := by
  classical
  unfold paramStateSum
  rw [Fintype.sum_prod_type]
  refine Finset.even_sum _ fun j _ => ?_
  rw [Fintype.sum_bool, if_pos (hXC (h.end_mem (j, true))), if_pos (hXC (h.end_mem (j, false)))]
  rcases Int.units_eq_one_or (σ j true) with h1 | h1 <;>
    rcases Int.units_eq_one_or (σ j false) with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **The state sum over the whole end locus is even**: every component with ends has two
ends, each with a state `±1`. -/
theorem StatedTangle.even_stateSum (T : StatedTangle I X ℤˣ) {C : Set S} (hXC : X ⊆ C) :
    Even (T.stateSum C) :=
  T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.even_paramStateSum _ hXC

open Classical in
/-- The sum of the labels of the ends over a set, as a sum over these ends. -/
theorem paramStateSum_eq_sum_subtype {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) (C : Set M) :
    paramStateSum a σ C = ∑ e : {e : Fin m × Bool // (a e.1 (endParam e.2, 0)).1 ∈ C},
      ((σ e.1.1 e.1.2 : ℤˣ) : ℤ) := by
  unfold paramStateSum
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun e => by simp) _

variable {S' : Type*} [TopologicalSpace S'] [T2Space S']
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The images of the ends over a set of boundary points.**  Let `j` be a map from the
surface to a Hausdorff space which is injective on a set `C` of boundary points.  The images of
the ends over `C` of a boundary tangle, heights being kept, are connected closed sets, pairwise
disjoint, and their union is the image of the set of all points of the tangle over `C`. -/
theorem IsTangleParam.image_endSegment_pieces (h : IsTangleParam I X c a) {C : Set S}
    (hC : C ⊆ I.boundary S) {j : S → S'} (hj : InjOn j C) :
    (∀ e : {e : Fin m × Bool // (a e.1 (endParam e.2, 0)).1 ∈ C},
      IsConnected (Prod.map j (id : ℝ → ℝ) '' endSegment a e.1)) ∧
    (∀ e : {e : Fin m × Bool // (a e.1 (endParam e.2, 0)).1 ∈ C},
      IsClosed (Prod.map j (id : ℝ → ℝ) '' endSegment a e.1)) ∧
    Pairwise (Function.onFun Disjoint
      fun e : {e : Fin m × Bool // (a e.1 (endParam e.2, 0)).1 ∈ C} =>
        Prod.map j (id : ℝ → ℝ) '' endSegment a e.1) ∧
    ⋃ e : {e : Fin m × Bool // (a e.1 (endParam e.2, 0)).1 ∈ C},
      Prod.map j (id : ℝ → ℝ) '' endSegment a e.1 =
        Prod.map j (id : ℝ → ℝ) '' {p | p ∈ bandSystemSet c a ∧ p.1 ∈ C} := by
  have himage : ∀ e : Fin m × Bool, Prod.map j (id : ℝ → ℝ) '' endSegment a e =
      (fun p : S × ℝ => (j (a e.1 (endParam e.2, 0)).1, p.2)) '' endSegment a e := by
    intro e
    refine image_congr fun p hp => ?_
    rw [Prod.map_apply, h.fst_eq_of_mem_endSegment hp]
    rfl
  have hcont : ∀ e : Fin m × Bool,
      Continuous fun p : S × ℝ => (j (a e.1 (endParam e.2, 0)).1, p.2) := fun e => by
    fun_prop
  refine ⟨fun e => ?_, fun e => ?_, ?_, ?_⟩
  · rw [himage]
    exact ⟨Set.Nonempty.image _ ⟨_, endMid_mem a e.1⟩,
      (h.isPreconnected_endSegment e.1).image _ (hcont e.1).continuousOn⟩
  · rw [himage]
    exact ((h.isCompact_endSegment e.1).image (hcont e.1)).isClosed
  · intro e e' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    have h1 : p'.1 = p.1 := by
      refine hj ?_ ?_ (congrArg Prod.fst hpp)
      · rw [h.fst_eq_of_mem_endSegment hp']
        exact e'.2
      · rw [h.fst_eq_of_mem_endSegment hp]
        exact e.2
    have h2 : (Prod.map j (id : ℝ → ℝ) p').2 = (Prod.map j (id : ℝ → ℝ) p).2 :=
      congrArg Prod.snd hpp
    have h3 : p' = p := Prod.ext h1 h2
    exact hne (Subtype.ext (h.eq_of_mem_endSegment hp (h3 ▸ hp')))
  · ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨e, p, hp, rfl⟩
      refine ⟨p, ⟨(h.endSegment_subset e.1 hp).1, ?_⟩, rfl⟩
      rw [h.fst_eq_of_mem_endSegment hp]
      exact e.2
    · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
      obtain ⟨e, he⟩ := h.exists_mem_endSegment hp
        (TangleStack.mem_boundary_prod_real_iff.2 (hC hpC))
      exact ⟨⟨e, by rw [← h.fst_eq_of_mem_endSegment he]; exact hpC⟩, p, he, rfl⟩

variable {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] {X₂ : Set S₂}
  {n₂ m₂ : ℕ} {c₂ : Fin n₂ → ℝ × ℝ → S₂ × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S₂ × ℝ}

/-- **Two parametrised tangles glued along their ends have the same sums of labels there.**
Let `C` and `C₂` be sets of boundary points of two surfaces and let `j`, `j₂` be maps to a
Hausdorff space, injective on `C` and on `C₂`.  If the points over `C` of a boundary tangle of
the first surface and the points over `C₂` of a boundary tangle of the second have the same
image, heights being kept, and two end points with the same image and the same height have the
same label, then the two tangles have the same sum of labels over `C` and over `C₂`. -/
theorem IsTangleParam.paramStateSum_eq_of_image_eq (h : IsTangleParam I X c a)
    (h₂ : IsTangleParam I X₂ c₂ a₂) {σ : Fin m → Bool → ℤˣ} {σ₂ : Fin m₂ → Bool → ℤˣ}
    {C : Set S} {C₂ : Set S₂} (hC : C ⊆ I.boundary S) (hC₂ : C₂ ⊆ I.boundary S₂)
    {j : S → S'} {j₂ : S₂ → S'} (hj : InjOn j C) (hj₂ : InjOn j₂ C₂)
    (himg : Prod.map j (id : ℝ → ℝ) '' {p | p ∈ bandSystemSet c a ∧ p.1 ∈ C} =
      Prod.map j₂ (id : ℝ → ℝ) '' {q | q ∈ bandSystemSet c₂ a₂ ∧ q.1 ∈ C₂})
    (hlab : ∀ (l : ℤˣ) (p : S × ℝ) (q : S₂ × ℝ), p.1 ∈ C → q.1 ∈ C₂ → j p.1 = j₂ q.1 →
      p.2 = q.2 → p ∈ bandEnds a σ l → q ∈ bandEnds a₂ σ₂ l) :
    paramStateSum a σ C = paramStateSum a₂ σ₂ C₂ := by
  classical
  obtain ⟨hcon, hcl, hdis, hun⟩ := h.image_endSegment_pieces hC hj
  obtain ⟨hcon₂, hcl₂, hdis₂, hun₂⟩ := h₂.image_endSegment_pieces hC₂ hj₂
  obtain ⟨g, hg⟩ := FinitePieces.exists_equiv hcon hcl hdis hcon₂ hcl₂ hdis₂
    (hun.trans (himg.trans hun₂.symm))
  rw [paramStateSum_eq_sum_subtype a σ C, paramStateSum_eq_sum_subtype a₂ σ₂ C₂]
  refine Fintype.sum_equiv g _ _ fun e => ?_
  have hmid : Prod.map j (id : ℝ → ℝ) (a e.1.1 (endParam e.1.2, 0)) ∈
      Prod.map j₂ (id : ℝ → ℝ) '' endSegment a₂ (g e).1 :=
    hg e ▸ mem_image_of_mem _ (endMid_mem a e.1)
  obtain ⟨q, hq, hqp⟩ := hmid
  have hqC : q.1 ∈ C₂ := by
    rw [h₂.fst_eq_of_mem_endSegment hq]
    exact (g e).2
  have hql := hlab (σ e.1.1 e.1.2) (a e.1.1 (endParam e.1.2, 0)) q e.2 hqC
    (congrArg Prod.fst hqp).symm (congrArg Prod.snd hqp).symm
    (mem_bandEnds_iff.2 ⟨e.1, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)
  obtain ⟨e', he', s, hs, hsq⟩ := mem_bandEnds_iff.1 hql
  obtain rfl : e' = (g e).1 := h₂.eq_of_mem_endSegment ⟨s, hs, hsq⟩ hq
  rw [he']

/-- **Two stated tangles glued along their ends have the same state sums there.**  Let `C` and
`C₂` be sets of boundary points of two surfaces and let `j`, `j₂` be maps to a Hausdorff space,
injective on `C` and on `C₂`.  If the points over `C` of a stated tangle of the first surface
and the points over `C₂` of a stated tangle of the second have the same image, heights being
kept, and two end points with the same image and the same height have the same state, then the
state sum of the first tangle over `C` is the state sum of the second over `C₂`. -/
theorem StatedTangle.stateSum_eq_of_image_eq (T : StatedTangle I X ℤˣ)
    (T₂ : StatedTangle I X₂ ℤˣ) {C : Set S} {C₂ : Set S₂} (hC : C ⊆ I.boundary S)
    (hC₂ : C₂ ⊆ I.boundary S₂) {j : S → S'} {j₂ : S₂ → S'} (hj : InjOn j C) (hj₂ : InjOn j₂ C₂)
    (himg : Prod.map j (id : ℝ → ℝ) '' {p | p ∈ T.1.1 ∧ p.1 ∈ C} =
      Prod.map j₂ (id : ℝ → ℝ) '' {q | q ∈ T₂.1.1 ∧ q.1 ∈ C₂})
    (hlab : ∀ (l : ℤˣ) (p : S × ℝ) (q : S₂ × ℝ), p.1 ∈ C → q.1 ∈ C₂ → j p.1 = j₂ q.1 →
      p.2 = q.2 → p ∈ T.1.2 l → q ∈ T₂.1.2 l) :
    T.stateSum C = T₂.stateSum C₂ := by
  obtain ⟨h₀, hB₀, he₀⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨h₂, hB₂, he₂⟩ := T₂.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine h₀.paramStateSum_eq_of_image_eq h₂ hC hC₂ hj hj₂ ?_ ?_
  · rw [← hB₀, ← hB₂]
    exact himg
  · rw [← he₀, ← he₂]
    exact hlab

end Transfer

end Skein
