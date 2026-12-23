/-
The Vassiliev filtration of the vector space on the framed links of a 3-manifold is a decreasing
chain.
-/
import Canon.Skein.VassilievFiltration
import Canon.Lemmas.Skein.DecoratedSingularLink
import Canon.Lemmas.Skein.SingularKinks

/-!
# The chain of the Vassiliev filtration

The term `V_n(M)` of the Vassiliev filtration is spanned by the elements of the decorated
singular links with `n` double points.  This file proves that `V_0(M)` is the whole space and
that `V_{n + 1}(M) ⊆ V_n(M)`, that the coefficients of an element of `V_{n + 1}(M)` add up to
zero, so that these terms are proper subspaces, that the span does not depend on the
decorations, that `V_1(M)` is spanned by the differences of two framed links that differ by a
change of crossing, and that in `ℝ³` no term is zero.

## Main results

* `Skein.vassilievFiltration_zero`: `V_0(M)` is the whole space.
* `Skein.vassilievFiltration_succ_le`, `Skein.vassilievFiltration_antitone`: the chain.
* `Skein.vassilievFiltration_succ_le_ker`: the coefficients of an element of `V_{n + 1}(M)` add
  up to zero.
* `Skein.vassilievFiltration_eq_span_dot_true`: the span over one decoration of every singular
  link.
* `Skein.vassilievFiltration_one_eq_span`: `V_1(M)` and the changes of crossing.
* `Skein.vassilievFiltration_one_le_ker_iff`: the functions whose linear extension vanishes on
  `V_1(M)` are those that do not change under a change of crossing.
* `Skein.vassilievFiltration_ne_bot`: no term `V_n(ℝ³)` is zero.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open KauffmanSphere (E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The element of a decorated link with `n` double points lies in `V_n(M)`. -/
theorem DecoratedSingularLink.resolutionSum_mem [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n) :
    K.resolutionSum ∈ vassilievFiltration I M n :=
  Submodule.subset_span ⟨K, rfl⟩

/-- The term `V_n(M)` lies in a subspace exactly when the elements of all decorated links with
`n` double points do. -/
theorem vassilievFiltration_le_iff [IsManifold I ∞ M] [T2Space M]
    {P : Submodule ℂ (LinkClass I M →₀ ℂ)} :
    vassilievFiltration I M n ≤ P ↔ ∀ K : DecoratedSingularLink I M n, K.resolutionSum ∈ P := by
  rw [vassilievFiltration, Submodule.span_le]
  exact range_subset_iff

/-- The class of a framed link lies in `V_0(M)`. -/
theorem single_isotopyClass_mem [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) (c : ℂ) :
    Finsupp.single L.isotopyClass c ∈ vassilievFiltration I M 0 := by
  have h : Finsupp.single L.isotopyClass c = c • Finsupp.single L.isotopyClass (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, ← DecoratedSingularLink.resolutionSum_ofFramedLink]
  exact Submodule.smul_mem _ _ (DecoratedSingularLink.resolutionSum_mem _)

variable (I M) in
/-- The term `V_0(M)` is the whole space: a framed link is a decorated link without double
points. -/
theorem vassilievFiltration_zero [T2Space M] [IsManifold I ∞ M] : vassilievFiltration I M 0 = ⊤ :=
    by
  have key : ∀ x : LinkClass I M →₀ ℂ, x ∈ vassilievFiltration I M 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem hf hg
    | single a c =>
      obtain ⟨L, rfl⟩ : ∃ L : FramedLink I M, L.isotopyClass = a := Quotient.exists_rep a
      exact single_isotopyClass_mem L c
  exact eq_top_iff.2 fun x _ => key x

variable (I M) in
/-- The terms decrease: a decorated link with `n + 1` double points stands for a difference of
two decorated links with `n` double points. -/
theorem vassilievFiltration_succ_le [T2Space M] [IsManifold I ∞ M] (n : ℕ) :
    vassilievFiltration I M (n + 1) ≤ vassilievFiltration I M n := by
  rw [vassilievFiltration_le_iff]
  intro K
  rw [K.resolutionSum_eq_resolveAt 0]
  exact Submodule.smul_mem _ _ (sub_mem (DecoratedSingularLink.resolutionSum_mem _)
    (DecoratedSingularLink.resolutionSum_mem _))

variable (I M) in
/-- The terms of the Vassiliev filtration form a decreasing chain. -/
theorem vassilievFiltration_antitone [T2Space M] [IsManifold I ∞ M] : Antitone
    (vassilievFiltration I M) :=
  antitone_nat_of_succ_le (vassilievFiltration_succ_le I M)

variable (I M) in
/-- The coefficients of an element of `V_{n + 1}(M)` add up to zero. -/
theorem vassilievFiltration_succ_le_ker [T2Space M] [IsManifold I ∞ M] (n : ℕ) :
    vassilievFiltration I M (n + 1) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ fun _ : LinkClass I M => (1 : ℂ)) := by
  rw [vassilievFiltration_le_iff]
  exact fun K => K.linearCombination_one_resolutionSum

/-- The class of a framed link does not lie in `V_{n + 1}(M)`. -/
theorem single_notMem_vassilievFiltration_succ [T2Space M] [IsManifold I ∞ M] (n : ℕ)
    (c : LinkClass I M) :
    Finsupp.single c (1 : ℂ) ∉ vassilievFiltration I M (n + 1) := by
  intro h
  have h0 := vassilievFiltration_succ_le_ker I M n h
  rw [LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul] at h0
  exact one_ne_zero h0

/-- The span defining `V_n(M)` may be taken over the decorated links all of whose dots are
true: another decoration changes the element of a singular link by a sign only. -/
theorem vassilievFiltration_eq_span_dot_true [IsManifold I ∞ M] [T2Space M] :
    vassilievFiltration I M n = Submodule.span ℂ
      {x | ∃ K : DecoratedSingularLink I M n, (∀ j, K.dot j = true) ∧ x = K.resolutionSum} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [vassilievFiltration_le_iff]
    intro K
    have h : K.resolutionSum = (∏ j, if K.dot j = true then (1 : ℂ) else -1) •
        (K.withDot fun _ => true).resolutionSum :=
      (K.withDot fun _ => true).resolutionSum_withDot K.dot
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun _ => rfl, rfl⟩)
  · rintro x ⟨K, -, rfl⟩
    exact K.resolutionSum_mem

/-- The term `V_1(M)` is spanned by the differences of the two resolutions of the singular
links with one double point. -/
theorem vassilievFiltration_one_eq_span [IsManifold I ∞ M] [T2Space M] :
    vassilievFiltration I M 1 = Submodule.span ℂ
      {x | ∃ K : DecoratedSingularLink I M 1,
        x = Finsupp.single (K.resolution fun _ => true).isotopyClass 1 -
          Finsupp.single (K.resolution fun _ => false).isotopyClass 1} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [vassilievFiltration_le_iff]
    intro K
    rw [K.resolutionSum_of_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
  · rintro x ⟨K, rfl⟩
    have h := (K.withDot fun _ => true).resolutionSum_mem
    have e : (if (K.withDot fun _ => true).dot 0 = true then (1 : ℂ) else -1) = 1 := if_pos rfl
    rw [DecoratedSingularLink.resolutionSum_of_one, e, one_smul] at h
    exact h

/-- The linear extension of a function on isotopy classes vanishes on `V_1(M)` exactly when the
function takes the same value on the two resolutions of every singular link with one double
point: when it does not change under a change of crossing. -/
theorem vassilievFiltration_one_le_ker_iff [IsManifold I ∞ M] [T2Space M] {f : LinkClass I M → ℂ} :
    vassilievFiltration I M 1 ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) ↔
      ∀ K : DecoratedSingularLink I M 1, f (K.resolution fun _ => true).isotopyClass =
        f (K.resolution fun _ => false).isotopyClass := by
  have key : ∀ K : DecoratedSingularLink I M 1,
      Finsupp.linearCombination ℂ f K.resolutionSum = (if K.dot 0 then (1 : ℂ) else -1) *
        (f (K.resolution fun _ => true).isotopyClass -
          f (K.resolution fun _ => false).isotopyClass) := by
    intro K
    rw [K.resolutionSum_of_one, map_smul, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, smul_eq_mul]
  rw [vassilievFiltration_le_iff]
  constructor
  · intro h K
    have hK := h (K.withDot fun _ => true)
    have e : (if (K.withDot fun _ => true).dot 0 = true then (1 : ℂ) else -1) = 1 := if_pos rfl
    rw [LinearMap.mem_ker, key, e, one_mul, sub_eq_zero] at hK
    exact hK
  · intro h K
    rw [LinearMap.mem_ker, key, h K, sub_self, mul_zero]

/-- If a function on isotopy classes does not change under a change of crossing, its linear
extension vanishes on every term `V_{n + 1}(M)`. -/
theorem vassilievFiltration_succ_le_ker_of_forall_eq [IsManifold I ∞ M] [T2Space M]
    {f : LinkClass I M → ℂ}
    (hf : ∀ K : DecoratedSingularLink I M 1, f (K.resolution fun _ => true).isotopyClass =
      f (K.resolution fun _ => false).isotopyClass) (n : ℕ) :
    vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) :=
  (vassilievFiltration_antitone I M (Nat.le_add_left 1 n)).trans
    (vassilievFiltration_one_le_ker_iff.2 hf)

/-- The difference of the two crossings of a Kauffman quadruple lies in `V_1(M)`. -/
theorem IsKauffmanQuadruple.single_sub_single_mem [T2Space M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Finsupp.single Lp.isotopyClass (1 : ℂ) - Finsupp.single Lm.isotopyClass 1 ∈
      vassilievFiltration I M 1 := by
  obtain ⟨K, -, -, -, hK⟩ := h.exists_decoratedSingularLink
  rw [← hK]
  exact K.resolutionSum_mem

variable (I M) in
/-- Outside dimension three there are no double points, and the terms `V_{n + 1}(M)` are
zero. -/
theorem vassilievFiltration_succ_eq_bot [IsManifold I ∞ M] [T2Space M] (h : Module.finrank ℝ E ≠ 3)
    (n : ℕ) :
    vassilievFiltration I M (n + 1) = ⊥ := by
  rw [eq_bot_iff, vassilievFiltration_le_iff]
  exact fun K => absurd K.finrank_eq_three h

/-- No term of the Vassiliev filtration of `ℝ³` is zero: `V_n(ℝ³)` contains the element of `n`
singular kinks side by side, on which the linear extension of the Kauffman bracket at `A = 2`
does not vanish. -/
theorem vassilievFiltration_ne_bot (n : ℕ) : vassilievFiltration 𝓘(ℝ, E3) E3 n ≠ ⊥ := by
  obtain ⟨K, hK⟩ := exists_resolutionSum_ne_zero n
  intro h
  have hmem := K.resolutionSum_mem
  rw [h, Submodule.mem_bot] at hmem
  exact hK hmem

end Skein
