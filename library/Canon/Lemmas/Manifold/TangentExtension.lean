/-
Extending tangent vectors along a map from a closed set, and keeping them away from zero.
-/
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UrysohnsLemma

/-!
# Extension of tangent vectors along a map

Let `p : X → M` be a continuous map into a `C¹` manifold.  A lift of `p` to the tangent bundle
is a family `σ x` of tangent vectors at `p x` with `x ↦ (p x, σ x)` continuous.

* `Manifold.exists_continuous_tangent_extension`: a lift given on a closed set of a normal
  paracompact space extends to the whole space (Tietze, glued by a partition of unity).
* `Manifold.isOpen_setOf_tangent_ne_zero`: the set where a lift does not vanish is open.
* `Manifold.exists_cutoff_tangent_ne_zero`: the homotopy extension property for lifts without
  zeros, for a two-parameter family.
-/

open scoped Manifold Topology
open Set Bundle Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {X : Type*} [TopologicalSpace X] {p : X → M}

/-- The lift by zero vectors is continuous. -/
theorem continuous_tangent_zero (hp : Continuous p) :
    Continuous fun x => (⟨p x, 0⟩ : TangentBundle I M) :=
  (Trivialization.continuous_zeroSection (F := E) (E := TangentSpace I) ℝ).comp hp

/-- A finite sum of continuous lifts of `p` is a continuous lift. -/
theorem continuous_tangent_finset_sum {ι : Type*} (s : Finset ι) (hp : Continuous p)
    {σ : ι → ∀ x : X, TangentSpace I (p x)}
    (hσ : ∀ i ∈ s, Continuous fun x => (⟨p x, σ i x⟩ : TangentBundle I M)) :
    Continuous fun x => (⟨p x, ∑ i ∈ s, σ i x⟩ : TangentBundle I M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_tangent_zero hp
  | @insert a s ha ih =>
    have h := continuous_tangent_smul_add_smul (a := fun _ => (1 : ℝ)) (b := fun _ => (1 : ℝ))
      (hσ a (Finset.mem_insert_self a s))
      (ih fun i hi => hσ i (Finset.mem_insert_of_mem hi)) continuous_const continuous_const
    simpa [Finset.sum_insert ha] using h

/-- A lift of `p` to the tangent bundle, given and continuous on a closed set of a normal
paracompact space, extends to a continuous lift on the whole space. -/
theorem exists_continuous_tangent_extension [FiniteDimensional ℝ E] [NormalSpace X]
    [ParacompactSpace X] (hp : Continuous p) {A : Set X} (hA : IsClosed A)
    {σ : ∀ x : X, TangentSpace I (p x)}
    (hσ : ContinuousOn (fun x => (⟨p x, σ x⟩ : TangentBundle I M)) A) :
    ∃ τ : ∀ x : X, TangentSpace I (p x),
      Continuous (fun x => (⟨p x, τ x⟩ : TangentBundle I M)) ∧ ∀ x ∈ A, τ x = σ x := by
  classical
  let e : X → Trivialization E (π E (TangentSpace I : M → Type _)) := fun i =>
    trivializationAt E (TangentSpace I) (p i)
  let U : X → Set X := fun i => p ⁻¹' (e i).baseSet
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set X)) isClosed_univ U
    (fun i => (e i).open_baseSet.preimage hp)
    (fun x _ => mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt E (TangentSpace I) (p x)⟩)
  have hext : ∀ i, ∃ g : C(X, E), ∀ x ∈ A ∩ tsupport (ρ i),
      g x = (e i (⟨p x, σ x⟩ : TangentBundle I M)).2 := by
    intro i
    have hc : ContinuousOn (fun x => (e i (⟨p x, σ x⟩ : TangentBundle I M)).2)
        (A ∩ tsupport (ρ i)) := by
      refine continuous_snd.comp_continuousOn ((e i).continuousOn.comp
        (hσ.mono inter_subset_left) fun x hx => ?_)
      exact (e i).mem_source.2 (hρ i hx.2)
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hA.inter (isClosed_tsupport _))
      ⟨_, hc.domRestrict⟩
    exact ⟨g, fun x hx => by simpa using DFunLike.congr_fun hg ⟨x, hx⟩⟩
  choose g hg using hext
  let term : X → ∀ x : X, TangentSpace I (p x) := fun i x =>
    ρ i x • (e i).symmL ℝ (p x) (g i x)
  have hterm : ∀ i, Continuous fun x => (⟨p x, term i x⟩ : TangentBundle I M) := by
    intro i
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (ρ i)
    · have hU : U i ∈ 𝓝 x := ((e i).open_baseSet.preimage hp).mem_nhds (hρ i hx)
      have h1 : ContinuousOn (fun y => (⟨p y, (e i).symm (p y) (g i y)⟩ : TangentBundle I M))
          (U i) :=
        (e i).continuousOn_symm.comp (f := fun y => (p y, g i y))
          (hp.prodMk (g i).continuous).continuousOn fun y hy => ⟨hy, mem_univ _⟩
      refine ((continuousOn_tangent_smul h1 (ρ i).continuous.continuousOn).continuousAt
        hU).congr_of_eventuallyEq ?_
      filter_upwards [hU] with y hy
      simp only [term, Trivialization.symmL_apply (R := ℝ) (e i) hy]
    · refine (continuous_tangent_zero hp).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [term, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨fun x => ∑ i ∈ ρ.finsupport x, term i x, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    refine (continuous_tangent_finset_sum (ρ.fintsupport x) hp
      (σ := term) fun i _ => hterm i).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    refine congrArg (TotalSpace.mk (p y)) (Finset.sum_subset hy fun i _ hi => ?_)
    rw [PartitionOfUnity.mem_finsupport, Function.mem_support, not_not] at hi
    simp [term, hi]
  · intro x hx
    have h : ∀ i ∈ ρ.finsupport x, term i x = ρ i x • σ x := by
      intro i hi
      have hi' : x ∈ tsupport (ρ i) := by
        refine subset_closure ?_
        rwa [PartitionOfUnity.mem_finsupport] at hi
      show ρ i x • (e i).symmL ℝ (p x) (g i x) = _
      rw [hg i x ⟨hx, hi'⟩,
        ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e i) (hρ i hi'),
        Trivialization.symmL_continuousLinearMapAt (e i) (hρ i hi')]
    show ∑ i ∈ ρ.finsupport x, term i x = σ x
    rw [Finset.sum_congr rfl h, ← Finset.sum_smul, ρ.sum_finsupport (mem_univ x), one_smul]

/-- The set where a continuous lift of `p` to the tangent bundle does not vanish is open. -/
theorem isOpen_setOf_tangent_ne_zero {σ : ∀ x : X, TangentSpace I (p x)}
    (hσ : Continuous fun x => (⟨p x, σ x⟩ : TangentBundle I M)) :
    IsOpen {x | σ x ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  set e := trivializationAt E (TangentSpace I) (p x)
  obtain ⟨hp, h⟩ := (FiberBundle.continuousAt_totalSpace E
    (fun y => (⟨p y, σ y⟩ : TangentBundle I M))).1 (hσ.continuousAt (x := x))
  have hmem := mem_baseSet_trivializationAt E (TangentSpace I) (p x)
  have hne : (e (⟨p x, σ x⟩ : TangentBundle I M)).2 ≠ 0 := by
    intro h0
    apply hx
    rw [← Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hmem (σ x),
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hmem, h0]
    exact map_zero _
  filter_upwards [h.eventually_ne hne, hp.preimage_mem_nhds (e.open_baseSet.mem_nhds hmem)]
    with y hy hy' h0
  apply hy
  show (e (⟨p y, σ y⟩ : TangentBundle I M)).2 = 0
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy' (σ y), h0]
  exact map_zero _

/-- **Homotopy extension for lifts without zeros.**  Let `Q r σ y` be a continuous family of
tangent vectors at `p y`, without zeros for `r = 0`, and, over a closed set `A` of a normal space
`N`, without zeros for all `r` and `σ` in `[0, 1]`.  Then there is a continuous `ρ : N → [0, 1]`
equal to `1` on `A` such that `Q (ρ y) σ y` has no zeros for `σ` in `[0, 1]`. -/
theorem exists_cutoff_tangent_ne_zero {N : Type*} [TopologicalSpace N] [NormalSpace N]
    {p : N → M} {A : Set N} (hA : IsClosed A) {Q : ℝ → ℝ → ∀ y : N, TangentSpace I (p y)}
    (hQ : Continuous fun z : ℝ × ℝ × N => (⟨p z.2.2, Q z.1 z.2.1 z.2.2⟩ : TangentBundle I M))
    (h0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, Q 0 σ y ≠ 0)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ A, Q r σ y ≠ 0) :
    ∃ ρ : N → ℝ, Continuous ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ A, ρ y = 1) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y, Q (ρ y) σ y ≠ 0 := by
  let U : Set N := {y | ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q z.1 z.2 y ≠ 0}
  have hU : IsOpen U := by
    refine isOpen_iff_eventually.2 fun y hy => ?_
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun z hz => ?_
    have h1 : IsOpen {z : ℝ × ℝ × N | Q z.1 z.2.1 z.2.2 ≠ 0} :=
      isOpen_setOf_tangent_ne_zero (p := fun z : ℝ × ℝ × N => p z.2.2) hQ
    have h2 : Continuous fun w : N × (ℝ × ℝ) => (w.2.1, w.2.2, w.1) := by fun_prop
    exact (h2.tendsto (y, z)).eventually (h1.mem_nhds (hy z hz))
  obtain ⟨ρ, h1, h2, h3⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hA
    (Set.disjoint_left.2 fun y hy hyA => hy fun z hz => hne z.1 hz.1 z.2 hz.2 y hyA)
  refine ⟨ρ, ρ.continuous, h3, fun y hy => h2 hy, fun σ hσ y => ?_⟩
  by_cases hy : y ∈ U
  · exact hy (ρ y, σ) ⟨h3 y, hσ⟩
  · rw [show ρ y = 0 from h1 hy]
    exact h0 σ hσ y

end Manifold
