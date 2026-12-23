import Canon.LinearAlgebra.RootSystem.Parabolic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- For `Σ = {α, -α}` (type `A₁`), the Weyl group is `{1, s_α}` and `s_α ≠ 1`.
Catalogue: nt-not-root-system-and-its-weyl-group. -/
theorem mem_weylGroup_of_A1 [CharZero R] (i : ι) (hA1 : ∀ j, j = i ∨ j = P.reflectionPerm i i) :
    (∀ w ∈ P.weylGroup, w = 1 ∨ w = Equiv.reflection P i) ∧ Equiv.reflection P i ≠ 1 := by
  have hneg : Equiv.reflection P (P.reflectionPerm i i) = Equiv.reflection P i := by
    apply Equiv.weightHom_injective P
    ext x
    rw [Equiv.weightHom_apply, Equiv.weightHom_apply, Equiv.reflection_weightEquiv,
      Equiv.reflection_weightEquiv, reflection_reflectionPerm, ← sq, reflection_sq, one_mul]
  have hsq : Equiv.reflection P i * Equiv.reflection P i = 1 := by
    nth_rewrite 2 [← Equiv.reflection_inv P i]
    exact mul_inv_cancel _
  refine ⟨fun w hw => ?_, fun h => ?_⟩
  · refine weylGroup.induction P (pred := fun w _ => w = 1 ∨ w = Equiv.reflection P i)
      (fun j => ?_) (Or.inl rfl) (fun x y _ _ hx hy => ?_) hw
    · rcases hA1 j with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr hneg
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hsq]
  · have h2 := congrArg (fun g : Aut P => g • P.root i) h
    simp only [Equiv.reflection_smul, reflection_apply_self, one_smul] at h2
    have h3 := congrArg (fun m => P.toLinearMap m (P.coroot i)) h2
    simp only [map_neg, LinearMap.neg_apply, root_coroot_two] at h3
    have h4 : (2 : R) + 2 = 0 := neg_eq_iff_add_eq_zero.mp h3
    norm_num at h4

/-- `𝔞_∅ = 𝔞`.
Catalogue: nt-not-root-subspaces-a-and-root-hyperplanes. -/
theorem rootVanishingSubspace_empty : P.rootVanishingSubspace ∅ = ⊤ := by
  simp [rootVanishingSubspace]

/-- If the roots span `𝔞*` then `𝔞_Σ = 0`.
Catalogue: nt-not-root-subspaces-a-and-root-hyperplanes. -/
theorem rootVanishingSubspace_univ (hspan : Submodule.span R (range P.root) = ⊤) :
    P.rootVanishingSubspace univ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [rootVanishingSubspace, Submodule.mem_iInf, mem_univ, LinearMap.mem_ker,
    forall_const] at hx
  have hle : Submodule.span R (range P.root) ≤ LinearMap.ker (P.toLinearMap.flip x) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  have hinj := (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective
  exact (Submodule.mem_bot R).mpr (hinj (by rw [hle, map_zero]))

/-- The coroot `α^∨` does not lie on the root hyperplane `𝔞_α` (as `α(α^∨) = 2`).
Catalogue: nt-not-root-subspaces-a-and-root-hyperplanes. -/
theorem coroot_notMem_rootHyperplane [NeZero (2 : R)] (i : ι) :
    P.coroot i ∉ P.rootHyperplane i := by
  simp [rootHyperplane, rootVanishingSubspace, two_ne_zero]

/-- `𝔞_{-α} = 𝔞_α`.
Catalogue: nt-not-root-subspaces-a-and-root-hyperplanes. -/
theorem rootHyperplane_reflectionPerm_self (i : ι) :
    P.rootHyperplane (P.reflectionPerm i i) = P.rootHyperplane i := by
  ext x
  simp [rootHyperplane, rootVanishingSubspace, root_reflectionPerm, reflection_apply_self]

/-- A convex set of roots is closed.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem IsConvexRootSet.isClosedRootSet {S : Set ι}
    (h : P.IsConvexRootSet S) : P.IsClosedRootSet S := by
  intro i hi j hj k hk
  refine h k ⟨1, one_pos, ?_⟩
  rw [one_smul, hk]
  exact add_mem (AddSubsemigroup.subset_closure ⟨i, hi, rfl⟩)
    (AddSubsemigroup.subset_closure ⟨j, hj, rfl⟩)

/-- A convex set of roots contains `γ` whenever `2γ = α + β` with `α, β` in it (`γ` is the midpoint
of `α` and `β`): convexity is over `ℚ`, not the additive-semigroup reading of a cone over `ℤ`.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem IsConvexRootSet.mem_of_two_smul_eq_add {S : Set ι} (h : P.IsConvexRootSet S)
    {i j k : ι} (hi : i ∈ S) (hj : j ∈ S) (hk : 2 • P.root k = P.root i + P.root j) : k ∈ S := by
  refine h k ⟨2, two_pos, ?_⟩
  rw [hk]
  exact add_mem (AddSubsemigroup.subset_closure ⟨i, hi, rfl⟩)
    (AddSubsemigroup.subset_closure ⟨j, hj, rfl⟩)

/-- `Σ` itself is convex and symmetric.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem isConvexRootSet_univ_and_isSymmetricRootSet_univ :
    P.IsConvexRootSet univ ∧ P.IsSymmetricRootSet univ :=
  ⟨fun k _ => mem_univ k, fun _ _ _ _ _ _ => trivial, by ext; simp [negRootSet]⟩

/-- `{α, β}` is not closed when `α + β` is a third root.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem not_isClosedRootSet_pair {i j k : ι} (hk : P.root k = P.root i + P.root j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ P.IsClosedRootSet {i, j} := by
  intro h
  rcases h i (by simp) j (by simp) k hk with h' | h' <;> contradiction

/-- `W_∅ = 1`.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem reflectionSubgroup_empty : P.reflectionSubgroup ∅ = ⊥ := by
  simp [reflectionSubgroup]

/-- `W_Σ = W`: the reflections in all roots generate the Weyl group.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem reflectionSubgroup_univ : P.reflectionSubgroup univ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w, hw⟩ -
  exact weylGroup.induction P
    (pred := fun w hw => (⟨w, hw⟩ : P.weylGroup) ∈ P.reflectionSubgroup univ)
    (fun j => Subgroup.subset_closure ⟨j, mem_univ j, rfl⟩) (one_mem _)
    (fun _ _ _ _ hx hy => mul_mem hx hy) hw

/-- `Σ_∅ = ∅`.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem rootSubsystem_empty [NeZero (2 : R)] : P.rootSubsystem ∅ = ∅ := by
  ext i
  simp [rootSubsystem, P.ne_zero i]

/-- `M(Σ) = Σ`.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem leviRootSet_univ : P.leviRootSet univ = univ := by
  simp [leviRootSet, negRootSet]

/-- `U(Σ) = ∅`.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem unipotentRadicalRootSet_univ : P.unipotentRadicalRootSet univ = ∅ := by
  rw [unipotentRadicalRootSet, leviRootSet_univ, sdiff_self]

namespace Base
variable {P} [CharZero R] (b : P.Base)

/-- `-α > 0` iff not `α > 0`. -/
theorem isPos_reflectionPerm_self_iff (i : ι) :
    b.IsPos (P.reflectionPerm i i) ↔ ¬ b.IsPos i := by
  exact IsPos.neg_iff_not b i

/-- A nonempty root system has a positive root. -/
theorem exists_isPos [Nonempty ι] : ∃ p, b.IsPos p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rcases IsPos.or_neg b i with h | h
  · exact ⟨i, h⟩
  · exact ⟨_, h⟩

omit [CharZero R] in
/-- `Σ_Δ = Σ`: every root is a combination of simple roots.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem rootSubsystem_support : P.rootSubsystem b.support = univ := by
  ext i
  simp only [rootSubsystem, mem_ofPred_eq, mem_univ, iff_true]
  exact Submodule.span_le_restrictScalars ℤ R _ (b.root_mem_span_int i)

/-- `Σ⁺` is closed.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem isClosedRootSet_pos : P.IsClosedRootSet {i | b.IsPos i} :=
  fun _ hi _ hj _ hk => IsPos.add hi hj hk

/-- `Σ⁺` is not symmetric (for `Σ ≠ ∅`).
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem not_isSymmetricRootSet_pos [Nonempty ι] : ¬ P.IsSymmetricRootSet {i | b.IsPos i} := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp⟩ := exists_isPos b
  have hp' : p ∈ P.negRootSet {i | b.IsPos i} := by rw [h]; exact hp
  exact (isPos_reflectionPerm_self_iff b p).mp hp' hp

/-- `Σ⁺` is unipotent (`w = 1`).
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem isUnipotentRootSet_pos : b.IsUnipotentRootSet {i | b.IsPos i} :=
  ⟨isClosedRootSet_pos b, 1, by simp⟩

/-- `∅` is closed, convex (the empty cone), symmetric and unipotent (`w = 1`).
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem isClosedRootSet_isConvexRootSet_isSymmetricRootSet_isUnipotentRootSet_empty :
    P.IsClosedRootSet ∅ ∧ P.IsConvexRootSet ∅ ∧ P.IsSymmetricRootSet ∅ ∧
      b.IsUnipotentRootSet ∅ := by
  have hc : P.IsClosedRootSet ∅ := fun _ h => h.elim
  refine ⟨hc, fun k ⟨n, hn, hk⟩ => ?_, ⟨hc, by ext; simp [negRootSet]⟩, hc, 1, empty_subset _⟩
  rw [image_empty, AddSubsemigroup.closure_empty] at hk
  exact (AddSubsemigroup.notMem_bot hk).elim

/-- `Σ` is not unipotent (for `Σ ≠ ∅`): no `w(Σ⁺)` contains both `β` and `-β`.
Catalogue: nt-def-closed-convex-symmetric-and-unipotent-subsets-of-a-root-syst. -/
theorem not_isUnipotentRootSet_univ [Nonempty ι] : ¬ b.IsUnipotentRootSet univ := by
  rintro ⟨-, w, hw⟩
  obtain ⟨p, hp⟩ := exists_isPos b
  obtain ⟨q, hq, hqj⟩ := hw (mem_univ (P.reflectionPerm (P.weylGroupToPerm w p)
    (P.weylGroupToPerm w p)))
  have h1 : (w : Aut P) • P.root q = (w : Aut P) • (-P.root p) := by
    rw [smul_neg, ← Subgroup.smul_def, ← Subgroup.smul_def, weylGroup_apply_root,
      weylGroup_apply_root, hqj, root_reflectionPerm, reflection_apply_self]
  have h2 : P.root q = -P.root p := MulAction.injective (w : Aut P) h1
  rw [root_eq_neg_iff] at h2
  subst h2
  exact (isPos_reflectionPerm_self_iff b p).mp hq hp

/-- `Σ⁺` and `Σ` are parabolic.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem isParabolicRootSet_pos : b.IsParabolicRootSet {i | b.IsPos i} :=
  ⟨isClosedRootSet_pos b, subset_rfl⟩

/-- `Σ` is parabolic.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem isParabolicRootSet_univ : b.IsParabolicRootSet univ :=
  ⟨fun _ _ _ _ _ _ => trivial, subset_univ _⟩

/-- `∅` is not parabolic (for `Σ ≠ ∅`).
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem not_isParabolicRootSet_empty [Nonempty ι] : ¬ b.IsParabolicRootSet ∅ := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp⟩ := exists_isPos b
  exact h hp

/-- `M(Σ⁺) = Σ⁺ ∩ Σ⁻ = ∅`.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem leviRootSet_pos : P.leviRootSet {i | b.IsPos i} = ∅ := by
  ext i
  simp only [leviRootSet, negRootSet, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
    iff_false, not_and]
  exact fun hi hi' => (isPos_reflectionPerm_self_iff b i).mp hi' hi

/-- `U(Σ⁺) = Σ⁺`.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem unipotentRadicalRootSet_pos :
    P.unipotentRadicalRootSet {i | b.IsPos i} = {i | b.IsPos i} := by
  rw [unipotentRadicalRootSet, leviRootSet_pos, sdiff_empty]

/-- `∅` and `Σ` are standard subsets.
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem isStandardRootSet_empty_and_univ :
    b.IsStandardRootSet ∅ ∧ b.IsStandardRootSet univ :=
  ⟨⟨_, isParabolicRootSet_pos b, (leviRootSet_pos b).symm⟩,
    ⟨univ, isParabolicRootSet_univ b, (leviRootSet_univ P).symm⟩⟩

/-- `Σ⁺` is not a standard subset (for `Σ ≠ ∅`).
Catalogue: nt-def-standard-parabolic-subset-of-a-root-system. -/
theorem not_isStandardRootSet_pos [Nonempty ι] : ¬ b.IsStandardRootSet {i | b.IsPos i} := by
  rintro ⟨J, -, hL⟩
  obtain ⟨p, hp⟩ := exists_isPos b
  have hp' : p ∈ P.leviRootSet J := by rw [← hL]; exact hp
  have hnn : P.reflectionPerm (P.reflectionPerm p p) (P.reflectionPerm p p) = p := by
    exact (P.indexNeg).neg_neg p
  have hnp : P.reflectionPerm p p ∈ P.leviRootSet J := by
    refine ⟨hp'.2, ?_⟩
    show P.reflectionPerm (P.reflectionPerm p p) (P.reflectionPerm p p) ∈ J
    rw [hnn]
    exact hp'.1
  rw [← hL] at hnp
  exact (isPos_reflectionPerm_self_iff b p).mp hnp hp

/-- `Σ_1 = ∅`.
Catalogue: nt-not-length-function-on-a-coxeter-group. -/
theorem inversionSet_one : b.inversionSet 1 = ∅ := by
  ext i
  simp [inversionSet]

/-- `Σ_{s_α} = {α}` for a simple root `α`.
Catalogue: nt-not-length-function-on-a-coxeter-group. -/
theorem inversionSet_ofIdx [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]
    {j : ι} (hj : j ∈ b.support) : b.inversionSet (weylGroup.ofIdx P j) = {j} := by
  have hinv : (weylGroup.ofIdx P j)⁻¹ = weylGroup.ofIdx P j :=
    Subtype.ext (Equiv.reflection_inv P j)
  have hperm : ∀ i, P.weylGroupToPerm (weylGroup.ofIdx P j) i = P.reflectionPerm j i := by
    intro i
    rfl
  ext i
  simp only [inversionSet, mem_ofPred_eq, mem_singleton_iff, hinv, hperm]
  constructor
  · rintro ⟨hi, hi'⟩
    by_contra hij
    exact hi' (hi.reflectionPerm hj hij)
  · rintro rfl
    exact ⟨isPos_of_mem_support hj,
      fun h => (isPos_reflectionPerm_self_iff b i).mp h (isPos_of_mem_support hj)⟩

/-- The longest element of `W_∅` is `1`, and only `1`.
Catalogue: nt-def-longest-element-of-a-parabolic-weyl-group. -/
theorem isParabolicLongestElement_empty_iff (w : P.weylGroup) :
    b.IsParabolicLongestElement ∅ w ↔ w = 1 := by
  simp [IsParabolicLongestElement, reflectionSubgroup_empty, negRootSet]

/-- The longest element `w₀` of `W = W_Σ` sends every positive root to a negative one.
Catalogue: nt-def-longest-element-of-a-parabolic-weyl-group. -/
theorem IsParabolicLongestElement.not_isPos_of_univ {w : P.weylGroup}
    (h : b.IsParabolicLongestElement univ w)
    {i : ι} (hi : b.IsPos i) : ¬ b.IsPos (P.weylGroupToPerm w i) := by
  have hmem : P.weylGroupToPerm w i ∈ P.weylGroupToPerm w '' {j | j ∈ univ ∧ b.IsPos j} :=
    mem_image_of_mem _ ⟨mem_univ i, hi⟩
  rw [h.2] at hmem
  exact fun hpos => (isPos_reflectionPerm_self_iff b _).mp hmem.2 hpos

end Base
end RootPairing

namespace CoxeterSystem
variable {B W : Type*} [Group W] {Mx : CoxeterMatrix B} (cs : CoxeterSystem Mx W)

/-- `ℓ(1) = 0` and `ℓ(s) = 1` for every simple reflection `s`.
Catalogue: nt-not-length-function-on-a-coxeter-group. -/
theorem length_one_and_length_simple_rootSystem : cs.length 1 = 0 ∧ ∀ i, cs.length (cs.simple i) = 1 :=
  ⟨cs.length_eq_zero_iff.mpr rfl, cs.length_simple⟩

/-- `W_∅ = {1}`.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem parabolicSubgroup_empty : cs.parabolicSubgroup ∅ = ⊥ := by
  simp [parabolicSubgroup]

/-- `W_S = W`.
Catalogue: nt-not-parabolic-subgroup-of-a-weyl-group. -/
theorem parabolicSubgroup_univ : cs.parabolicSubgroup univ = ⊤ := by
  rw [parabolicSubgroup, image_univ, cs.subgroup_closure_range_simple]

/-- The longest element of `W_∅` is `1`, and only `1`.
Catalogue: nt-def-longest-element-of-a-parabolic-weyl-group. -/
theorem isLongestElement_empty_iff (w : W) : cs.IsLongestElement ∅ w ↔ w = 1 := by
  rw [IsLongestElement, parabolicSubgroup_empty]
  simp only [Subgroup.mem_bot]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun v hv => by rw [hv]⟩

/-- A longest element of `W = W_S` has every simple reflection as a left descent.
Catalogue: nt-def-longest-element-of-a-parabolic-weyl-group. -/
theorem IsLongestElement.length_simple_mul_lt {w : W} (h : cs.IsLongestElement univ w) (i : B) :
    cs.length (cs.simple i * w) < cs.length w :=
  lt_of_le_of_ne (h.2 _ (by rw [parabolicSubgroup_univ]; exact Subgroup.mem_top _))
    (cs.length_simple_mul_ne w i)

/-- Agreement with `Canon.GroupTheory.Coxeter.Parabolic`: its chosen longest element `w₀^J` of a
finite `W_J` is a longest element of `W_J`.
Catalogue: nt-def-longest-element-of-a-parabolic-weyl-group. -/
theorem isLongestElement_parabolicLongestElement (J : Set B)
    (hJ : Finite (cs.parabolicSubgroup J)) :
    cs.IsLongestElement J (cs.parabolicLongestElement J hJ) := by
  have h := (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length
    (Set.toFinite (cs.parabolicSubgroup J : Set W))
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec
  exact ⟨h.1, h.2⟩

end CoxeterSystem

namespace HyperplaneArrangement

section General
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (𝓐 : HyperplaneArrangement V)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V] in
/-- Every hyperplane of an arrangement is a proper subspace.
Catalogue: nt-def-chamber-of-a-hyperplane-arrangement. -/
theorem ne_top_of_mem {H : Submodule ℝ V} (hH : H ∈ 𝓐.hyperplanes) : H ≠ ⊤ := by
  obtain ⟨f, hf, rfl⟩ := 𝓐.isHyperplane H hH
  exact fun h => hf (LinearMap.ker_eq_top.mp h)

/-- A chamber is nonempty and meets no hyperplane of the arrangement.
Catalogue: nt-def-chamber-of-a-hyperplane-arrangement. -/
theorem IsChamber.nonempty_and_disjoint {C : Set V} (hC : 𝓐.IsChamber C) :
    C.Nonempty ∧ ∀ H ∈ 𝓐.hyperplanes, Disjoint C (H : Set V) := by
  obtain ⟨x, hx, rfl⟩ := hC
  refine ⟨⟨x, mem_connectedComponentIn hx⟩, fun H hH => disjoint_left.mpr fun y hy hyH => ?_⟩
  exact connectedComponentIn_subset _ _ hy (mem_biUnion hH hyH)

/-- The distance from a chamber to itself is `0` (the gallery of length `0`).
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem chamberDist_self {C : Set V} (hC : 𝓐.IsChamber C) : 𝓐.chamberDist C C = 0 := by
  refine le_antisymm ?_ zero_le
  unfold chamberDist
  exact (iInf₂_le (⟨0, fun _ => C, fun _ => hC, fun k => k.elim0⟩ : 𝓐.Gallery)
    ⟨rfl, rfl⟩).trans_eq Nat.cast_zero

/-- A set that is not a chamber is joined to nothing by a gallery: its distance is `⊤`.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem chamberDist_of_not_isChamber {C D : Set V} (hC : ¬ 𝓐.IsChamber C) :
    𝓐.chamberDist C D = ⊤ := by
  unfold chamberDist
  simp only [iInf_eq_top]
  rintro g ⟨h0, -⟩
  exact (hC (h0 ▸ g.isChamber 0)).elim

/-- A gallery of length `0` is minimal.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem Gallery.isMinimal_of_length_eq_zero {g : 𝓐.Gallery} (h : g.length = 0) :
    g.IsMinimal := by
  intro g' _ _
  rw [h]
  exact Nat.zero_le _

end General

/-- The empty arrangement in `ℝ`. -/
def emptyReal : HyperplaneArrangement ℝ := ⟨∅, finite_empty, fun _ h => h.elim⟩

/-- The arrangement `{0}` in `ℝ`. -/
def pointReal : HyperplaneArrangement ℝ :=
  ⟨{⊥}, finite_singleton _, fun H hH => ⟨LinearMap.id,
    fun h => one_ne_zero (LinearMap.congr_fun h (1 : ℝ)),
    by rw [mem_singleton_iff.mp hH, LinearMap.ker_id]⟩⟩

/-- With no hyperplanes, `V = ℝ` itself is the unique chamber.
Catalogue: nt-def-chamber-of-a-hyperplane-arrangement. -/
theorem isChamber_emptyReal_iff (C : Set ℝ) : emptyReal.IsChamber C ↔ C = univ := by
  have h : (⋃ H ∈ emptyReal.hyperplanes, (H : Set ℝ))ᶜ = univ := by simp [emptyReal]
  simp only [IsChamber, h, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ, mem_univ, true_and, exists_const]

/-- For the arrangement `{0}` of `ℝ`, the half-lines `(0, ∞)` and `(-∞, 0)` are adjacent: they
share the face `{0}`, which spans the hyperplane `0 = ℝ_{0}`.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem adjacent_Ioi_Iio : pointReal.Adjacent (Ioi (0 : ℝ)) (Iio 0) := by
  refine ⟨fun h => ?_, ⊥, mem_singleton _, ?_⟩
  · have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
    rw [h] at h1
    norm_num at h1
  · rw [closure_Ioi, closure_Iio, Ici_inter_Iic, Icc_self]
    simp

/-- The coordinate-axes arrangement `{x = 0, y = 0}` in `ℝ²`. -/
def axesReal : HyperplaneArrangement (ℝ × ℝ) :=
  ⟨{LinearMap.ker (LinearMap.fst ℝ ℝ ℝ), LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)},
    (finite_singleton _).insert _, fun H hH => by
      simp only [mem_insert_iff, mem_singleton_iff] at hH
      rcases hH with rfl | rfl
      · exact ⟨LinearMap.fst ℝ ℝ ℝ,
          fun h => by simpa using LinearMap.congr_fun h ((1 : ℝ), (0 : ℝ)), rfl⟩
      · exact ⟨LinearMap.snd ℝ ℝ ℝ,
          fun h => by simpa using LinearMap.congr_fun h ((0 : ℝ), (1 : ℝ)), rfl⟩⟩

/-- For the coordinate axes of `ℝ²`, opposite open quadrants are not adjacent: their closures
meet only in the origin, which is not a panel.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem not_adjacent_opposite_quadrants :
    ¬ axesReal.Adjacent (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Iio 0 ×ˢ Iio 0) := by
  rintro ⟨-, H, hH, hspan⟩
  rw [closure_prod_eq, closure_prod_eq, closure_Ioi, closure_Iio, prod_inter_prod,
    Ici_inter_Iic, Icc_self, singleton_prod_singleton,
    Prod.mk_zero_zero, Submodule.span_zero_singleton] at hspan
  subst hspan
  simp only [axesReal, mem_insert_iff, mem_singleton_iff] at hH
  rcases hH with h | h
  · have h1 : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ) := by simp
    rw [← h] at h1
    simp at h1
  · have h1 : ((1 : ℝ), (0 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by simp
    rw [← h] at h1
    simp at h1

/-- The complement of the arrangement `{0}` of `ℝ` is `ℝ ∖ {0}`. -/
theorem compl_pointReal : (⋃ H ∈ pointReal.hyperplanes, (H : Set ℝ))ᶜ = {0}ᶜ := by
  simp [pointReal]

/-- For the arrangement `{0}` of `ℝ`, the half-line `(0, ∞)` is a chamber.
Catalogue: nt-def-chamber-of-a-hyperplane-arrangement. -/
theorem isChamber_Ioi : pointReal.IsChamber (Ioi 0) := by
  refine ⟨1, by rw [compl_pointReal]; norm_num, ?_⟩
  rw [compl_pointReal]
  refine Subset.antisymm (isPreconnected_Ioi.subset_connectedComponentIn (by norm_num)
    fun x hx => ne_of_gt (mem_Ioi.mp hx)) fun y hy => ?_
  have hy0 : y ≠ 0 := connectedComponentIn_subset _ _ hy
  by_contra hneg
  have hle : y ≤ 0 := not_lt.mp hneg
  have h0 := isPreconnected_connectedComponentIn.Icc_subset hy
    (mem_connectedComponentIn (by norm_num : (1 : ℝ) ∈ ({0} : Set ℝ)ᶜ))
    (⟨hle, zero_le_one⟩ : (0 : ℝ) ∈ Icc y 1)
  exact connectedComponentIn_subset _ _ h0 rfl

/-- For the arrangement `{0}` of `ℝ`, the half-line `(-∞, 0)` is a chamber.
Catalogue: nt-def-chamber-of-a-hyperplane-arrangement. -/
theorem isChamber_Iio : pointReal.IsChamber (Iio 0) := by
  refine ⟨-1, by rw [compl_pointReal]; norm_num, ?_⟩
  rw [compl_pointReal]
  refine Subset.antisymm (isPreconnected_Iio.subset_connectedComponentIn (by norm_num)
    fun x hx => ne_of_lt (mem_Iio.mp hx)) fun y hy => ?_
  by_contra hpos
  have hle : 0 ≤ y := not_lt.mp hpos
  have h0 := isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn (by norm_num : (-1 : ℝ) ∈ ({0} : Set ℝ)ᶜ)) hy
    (⟨by norm_num, hle⟩ : (0 : ℝ) ∈ Icc (-1) y)
  exact connectedComponentIn_subset _ _ h0 rfl

/-- The gallery `(0, ∞), (-∞, 0)` of length `1` for the root-hyperplane arrangement `{0}` of `ℝ`
(type `A₁`): the two Weyl chambers, crossing the single wall `0`.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
def galleryIoiIio : pointReal.Gallery where
  length := 1
  chamber := ![Ioi 0, Iio 0]
  isChamber k := by
    fin_cases k
    · exact isChamber_Ioi
    · exact isChamber_Iio
  adjacent k := by
    fin_cases k
    exact adjacent_Ioi_Iio

/-- The gallery `(0, ∞), (-∞, 0)` has length `1`.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem galleryIoiIio_length : galleryIoiIio.length = 1 := rfl

/-- The gallery `(0, ∞), (-∞, 0)` is minimal: no gallery of length `0` joins its distinct ends.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem galleryIoiIio_isMinimal : galleryIoiIio.IsMinimal := by
  intro g' h0 hl
  show 1 ≤ g'.length
  rcases Nat.eq_zero_or_pos g'.length with h | h
  · exfalso
    have e : (Fin.last g'.length) = 0 := Fin.ext (by simp [h])
    rw [e, h0] at hl
    have : (1 : ℝ) ∈ galleryIoiIio.chamber (Fin.last _) := by rw [← hl]; simp [galleryIoiIio]
    simp [galleryIoiIio] at this
    exact absurd this (by norm_num)
  · exact h

/-- A gallery of length `2` from `(0, ∞)` back to `(0, ∞)` is not minimal: the length-`0` gallery
has the same ends.
Catalogue: nt-def-gallery-coxeter-complex-hyperplane-arrangement. -/
theorem Gallery.not_isMinimal_of_length_eq_two {g : pointReal.Gallery} (h2 : g.length = 2)
    (h0 : g.chamber 0 = Ioi 0) (hl : g.chamber (Fin.last _) = Ioi 0) : ¬ g.IsMinimal := by
  intro hmin
  have := hmin ⟨0, fun _ => Ioi 0, fun _ => isChamber_Ioi, fun k => k.elim0⟩ h0.symm hl.symm
  simp [h2] at this

end HyperplaneArrangement

