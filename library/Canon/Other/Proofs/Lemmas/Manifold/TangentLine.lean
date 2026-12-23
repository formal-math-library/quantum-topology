import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Lines between tangent vectors at one point

Two lifts of one map to the tangent bundle are joined by their affine combinations, which are
again smooth lifts; independence of two lifts is an open condition.

## Main results

* `Canon.contMDiffWithinAt_lineBetween`;
* `Canon.eventually_linearIndependent_lifts`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- The tangent vector at the point of `A` that is the point at parameter `l` of the line from the
vector of `A` to that of `B`, which is meant to lie at the same point. -/
def lineBetween (A B : TangentBundle I M) (l : ℝ) : TangentBundle I M :=
  ⟨A.proj, (show E from A.2) + l • ((show E from B.2) - (show E from A.2))⟩

lemma trivializationAt_lineBetween {m : M} {A B : TangentBundle I M} (h : B.proj = A.proj)
    (hA : A.proj ∈ (trivializationAt E (TangentSpace I) m).baseSet) (l : ℝ) :
    (trivializationAt E (TangentSpace I) m (lineBetween A B l)).2 =
      (trivializationAt E (TangentSpace I) m A).2 + l •
        ((trivializationAt E (TangentSpace I) m B).2 -
          (trivializationAt E (TangentSpace I) m A).2) := by
  obtain ⟨x, a⟩ := A
  obtain ⟨y, b⟩ := B
  obtain rfl : y = x := h
  set e := trivializationAt E (TangentSpace I) m
  have he : ∀ w : TangentSpace I y, (e ⟨y, w⟩).2 = e.linearMapAt ℝ y w := fun w =>
    (congrFun (e.coe_linearMapAt_of_mem hA) w).symm
  show (e ⟨y, a + l • (b - a)⟩).2 = _
  rw [he, map_add, map_smul, map_sub, ← he, ← he]

/-- The point of the line through two smooth lifts of one map, at a smooth parameter, is a smooth
lift. -/
theorem contMDiffWithinAt_lineBetween {A B : P → TangentBundle I M} {l : P → ℝ} {s : Set P}
    {p : P} (hA : ContMDiffWithinAt J I.tangent ∞ A s p)
    (hB : ContMDiffWithinAt J I.tangent ∞ B s p) (hl : ContMDiffWithinAt J 𝓘(ℝ) ∞ l s p)
    (hp : p ∈ s) (h : ∀ x ∈ s, (B x).proj = (A x).proj) :
    ContMDiffWithinAt J I.tangent ∞ (fun x => lineBetween (A x) (B x) (l x)) s p := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hA hB ⊢
  refine ⟨hA.1, ?_⟩
  have hb := hB.2
  rw [h p hp] at hb
  refine (hA.2.add (hl.smul (hb.sub hA.2))).congr_of_eventuallyEq ?_
    (trivializationAt_lineBetween (h p hp) (FiberBundle.mem_baseSet_trivializationAt' _) _)
  filter_upwards [self_mem_nhdsWithin, hA.1.continuousWithinAt.eventually
    ((trivializationAt E (TangentSpace I) (A p).proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))] with x hx hxe
  exact trivializationAt_lineBetween (h x hx) hxe _

omit [IsManifold I ∞ M] in
@[simp]
lemma lineBetween_zero (A B : TangentBundle I M) : lineBetween A B 0 = A := by
  obtain ⟨x, a⟩ := A
  exact congrArg (Bundle.TotalSpace.mk x) (show (show E from a) + (0 : ℝ) • _ = a by
    rw [zero_smul, add_zero])

omit [IsManifold I ∞ M] in
lemma lineBetween_one (A B : TangentBundle I M) (h : B.proj = A.proj) : lineBetween A B 1 = B := by
  obtain ⟨x, a⟩ := A
  obtain ⟨y, b⟩ := B
  obtain rfl : y = x := h
  exact congrArg (Bundle.TotalSpace.mk y)
    (show (show E from a) + (1 : ℝ) • ((show E from b) - (show E from a)) = b by
      rw [one_smul, add_sub_cancel])

omit [IsManifold I ∞ M] in
@[simp]
lemma lineBetween_proj (A B : TangentBundle I M) (l : ℝ) : (lineBetween A B l).proj = A.proj := rfl

omit [IsManifold I ∞ M] in
lemma lineBetween_snd (A B : TangentBundle I M) (l : ℝ) :
    ((lineBetween A B l).2 : E) = (1 - l) • (show E from A.2) + l • (show E from B.2) := by
  show (show E from A.2) + l • ((show E from B.2) - (show E from A.2)) = _
  rw [smul_sub, sub_smul, one_smul]
  abel

/-- Where two continuous lifts of one map to the tangent bundle are independent, they are so at all
nearby points. -/
theorem eventually_linearIndependent_lifts [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    {A B : X → TangentBundle I M} {s : Set X} {x : X} (hA : ContinuousWithinAt A s x)
    (hB : ContinuousWithinAt B s x) (hp : ∀ y ∈ s, (B y).proj = (A y).proj) (hx : x ∈ s)
    (hi : LinearIndependent ℝ ![((A x).2 : E), ((B x).2 : E)]) :
    ∀ᶠ y in 𝓝[s] x, LinearIndependent ℝ ![((A y).2 : E), ((B y).2 : E)] := by
  set e := trivializationAt E (TangentSpace I) (A x).proj
  have hmem : (A x).proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hbase : ∀ᶠ y in 𝓝[s] x, (A y).proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt hA
      |>.eventually (e.open_baseSet.mem_nhds hmem)
  have hcont : ∀ C : X → TangentBundle I M, ContinuousWithinAt C s x →
      (C x).proj = (A x).proj → ContinuousWithinAt (fun y ↦ (e (C y)).2) s x := fun C hC hCx ↦
    (continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 (hCx.symm ▸ hmem))))
      |>.comp_continuousWithinAt hC
  have key : ∀ y ∈ s, (A y).proj ∈ e.baseSet →
      (LinearIndependent ℝ ![((A y).2 : E), ((B y).2 : E)] ↔
        LinearIndependent ℝ ![(e (A y)).2, (e (B y)).2]) := fun y hy hyb ↦ by
    have hpy := hp y hy
    revert hpy hyb
    obtain ⟨P, a⟩ := A y
    obtain ⟨Q, b⟩ := B y
    rintro hyb (rfl : Q = P)
    set L : E ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ Q hyb).toLinearEquiv
    have hL : ∀ w : E, (e ⟨Q, w⟩).2 = L w := fun w ↦ rfl
    rw [show ![(e ⟨Q, a⟩).2, (e ⟨Q, b⟩).2] = L.toLinearMap ∘ ![(a : E), (b : E)] from
      funext fun i ↦ by fin_cases i <;> exact hL _]
    exact (L.toLinearMap.linearIndependent_iff_of_injOn L.injective.injOn).symm
  have hv : ContinuousWithinAt (fun y ↦ ![(e (A y)).2, (e (B y)).2]) s x := by
    refine continuousWithinAt_pi.2 fun i ↦ ?_
    fin_cases i
    exacts [hcont A hA rfl, hcont B hB (hp x hx)]
  filter_upwards [hv.eventually (isOpen_setOfPred_linearIndependent.mem_nhds
    ((key x hx hmem).1 hi)), hbase, self_mem_nhdsWithin] with y hy hyb hys
  exact (key y hys hyb).2 hy

end Canon

end
