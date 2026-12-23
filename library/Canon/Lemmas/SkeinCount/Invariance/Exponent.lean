/-
Lemmas only: exponents of the framing variable other than the numbers of points on the chain.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.SkeinCount.Invariance.Embedded
import Canon.Lemmas.SkeinCount.Walls.FramingChange.LocalTerm

/-!
# Exponents of the framing variable

The linking number of a curve with a brane whose chain comes back to the Lagrangian has a second
part, which is constant near curves whose boundary is off the returning part of the chain.  So the
local terms of the crossings are multiplied by a power of the framing variable.

## Main results

* `SkeinsOnBranes.WeightedScheme.IsExponent`: the exponents for which this holds.
* `SkeinsOnBranes.WeightedScheme.HasLocalTerm.hasLocalTermWith`: the local terms.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {k : S.Param → S.Point → ℤ}

/-- Near the curves in `C` the exponent `k` of a transverse embedding is its number of points on the
chain, up to one constant. -/
def IsExponentNear (S : WeightedScheme B) (k : S.Param → S.Point → ℤ) (l₀ : S.Param)
    (C : Set S.Point) : Prop :=
  ∃ K, ∀ c ∈ C, ∀ᶠ x in 𝓝 (S.time l₀, c), ∀ l, S.time l = x.1 → x.2 ∈ S.moduli l →
    (S.curve x.2).IsEmbedded → (S.curve x.2).IsTransverse B x.1 →
      k l x.2 = (S.curve x.2).chainNumber B x.1 + K

/-- The numbers `k` can be **exponents of the framing variable**: near a curve which meets the
Lagrangian only where the chain does not come back and the vector field is not zero, and near the
nodal curves over it, they are the numbers of points on the chain up to a constant, and near a
return crossing they are constant. -/
structure IsExponent (S : WeightedScheme B) (k : S.Param → S.Point → ℤ) : Prop where
  near : ∀ l, ∀ c ∈ S.moduli l, (S.curve c).nodes = ∅ →
    (∀ p, (S.curve c).toFun p ∈ range (B.map (S.time l)) →
      ((S.curve c).toFun p, S.time l) ∈ B.offReturn) →
    S.IsExponentNear k l (insert c (S.nodalOver l c))
  crossing : ∀ l, ∀ c ∈ S.moduli l, IsReturnCrossing B S.time S.curve (fun _ => l) 0 c →
    ∃ K, ∀ᶠ x in 𝓝 (S.time l, c), ∀ l', S.time l' = x.1 → x.2 ∈ S.moduli l' →
      (S.curve x.2).IsEmbedded → (S.curve x.2).IsTransverse B x.1 → k l' x.2 = K

/-- The numbers of points on the chain are exponents, if there is no return crossing. -/
theorem isExponent_chainNumber
    (h : ∀ l, ∀ c ∈ S.moduli l, ¬ IsReturnCrossing B S.time S.curve (fun _ => l) 0 c) :
    S.IsExponent fun l c => (S.curve c).chainNumber B (S.time l) :=
  ⟨fun _ _ _ _ _ => ⟨0, fun _ _ => Eventually.of_forall fun x l hl _ _ _ => by
    rw [add_zero]; exact congrArg _ hl⟩, fun l c hc hr => absurd hr (h l c hc)⟩

variable [ConnectedSpace M]

/-- **Local terms for other exponents**: if near the curves the exponents differ from the numbers of
points on the chain by a constant, the local term is multiplied by a power of the framing
variable. -/
theorem HasLocalTerm.hasLocalTermWith {γ : ℝ → S.Param} (hγ : Continuous γ) {T : Set ℝ} {t₀ : ℝ}
    {C : Set S.Point} {P : OrientedLinkClass IM M →₀ Scalars M} (h : S.HasLocalTerm γ T t₀ C P)
    (hC : C.Finite) (hk : S.IsExponentNear k (γ t₀) C) :
    ∃ P', S.HasLocalTermWith k γ T t₀ C P' := by
  obtain ⟨K, hK⟩ := hk
  let a : Scalars M := ((framingUnit M ^ K : (Scalars M)ˣ) : Scalars M)
  refine ⟨a • P, fun V hV hCV => ?_⟩
  choose! I hI W hW hIW using fun c hc => mem_nhds_prod_iff.1 (hK c hc)
  obtain ⟨Ω, hΩ, hCΩ, hΩV, hev⟩ := h (V ∩ ⋃ c ∈ C, interior (W c))
    (hV.inter (isOpen_biUnion fun _ _ => isOpen_interior)) fun c hc =>
      ⟨hCV hc, mem_biUnion hc (mem_interior_iff_mem_nhds.2 (hW c hc))⟩
  refine ⟨Ω, hΩ, hCΩ, hΩV.trans inter_subset_left, ?_⟩
  have hs : ∀ᶠ t in 𝓝[T] t₀, ∀ c ∈ C, S.time (γ t) ∈ I c :=
    mem_nhdsWithin_of_mem_nhds (hC.eventually_all.2 fun c hc =>
      (S.continuous_time.comp hγ).continuousAt.preimage_mem_nhds (hI c hc))
  filter_upwards [hev, hs] with t ht hst link hlink
  obtain ⟨hfin, hsum⟩ := ht link hlink
  refine ⟨hfin, ?_⟩
  have hterm : ∀ x ∈ Ω ∩ S.moduli (γ t),
      S.termWith k (γ t) x (link x) = a • S.term (γ t) x (link x) := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hΩV hx.1).2
    rw [termWith, term, hIW c hc (mk_mem_prod (hst c hc) (interior_subset hxc)) (γ t) rfl hx.2
      (hlink x hx).1 (hlink x hx).2.1, Finsupp.smul_single, smul_eq_mul, mul_comm,
      single_mul_zpow_framingUnit]
  rw [finsum_mem_congr rfl hterm, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.smul_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin]
  convert Submodule.smul_mem _ a hsum using 1
  exact (smul_sub a _ P).symm

end SkeinsOnBranes.WeightedScheme

end
