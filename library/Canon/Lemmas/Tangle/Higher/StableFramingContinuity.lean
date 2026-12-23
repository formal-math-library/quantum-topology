import Canon.Tangle.Higher.Framing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Stable framings from one continuity condition

A stable framing `HigherTangle.StableFraming` asks that the isomorphisms `T_x X × W ≃ V` form a
continuous map of the total space of `TX ⊕ W` and that their inverses form a continuous map to
it.  When the model vector space of `X` and the stabilising space `W` are finite-dimensional the
second condition follows from the first: in a trivialisation of the tangent bundle the
isomorphisms become a continuous family of invertible operators, and the inverse of an invertible
operator depends continuously on the operator.

## Main statements

* `HigherTangle.continuous_symm_of_continuous`: the inverses are continuous.
* `HigherTangle.StableFraming.ofContinuous`: a stable framing from the first condition alone.
-/

open scoped Manifold ContDiff Topology

open Bundle

namespace HigherTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Let `τ_x : T_x X × W ≃ V` be linear isomorphisms, for the points `x` of a manifold `X` with
finite-dimensional model and a finite-dimensional space `W`, such that `τ_x (v, w)` depends
continuously on the tangent vector `v` and on `w`.  Then the preimage of `u` under `τ_x`, as a
point of the total space of `TX ⊕ W`, depends continuously on `x` and `u`. -/
theorem continuous_symm_of_continuous (τ : ∀ x : X, (TangentSpace I x × W) ≃L[ℝ] V)
    (h : Continuous fun p : TangentBundle I X × W => τ p.1.proj (p.1.2, p.2)) :
    Continuous fun p : X × V =>
      ((⟨p.1, ((τ p.1).symm p.2).1⟩ : TangentBundle I X), ((τ p.1).symm p.2).2) := by
  have : CompleteSpace (E × W) := FiniteDimensional.complete ℝ _
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  -- a trivialisation of the tangent bundle near the base point
  let e : Trivialization E (TotalSpace.proj : TangentBundle I X → X) :=
    trivializationAt E (TangentSpace I) p₀.1
  have hx₀ : p₀.1 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p₀.1
  -- the isomorphisms read in the trivialisation
  let A : X → (E × W) →L[ℝ] V := fun x =>
    (τ x : (TangentSpace I x × W) →L[ℝ] V).comp
      ((e.symmL ℝ x).prodMap (ContinuousLinearMap.id ℝ W))
  have hA : ContinuousOn A e.baseSet := by
    rw [continuousOn_clm_apply]
    rintro ⟨a, w⟩
    have h1 : ContinuousOn
        (fun x : X => ((TotalSpace.mk' E x (e.symm x a) : TangentBundle I X), w)) e.baseSet := by
      refine ContinuousOn.prodMk ?_ continuousOn_const
      exact e.continuousOn_symm.comp (Continuous.prodMk_left a).continuousOn
        fun x hx => ⟨hx, Set.mem_univ _⟩
    refine (h.comp_continuousOn h1).congr fun x hx => ?_
    show τ x (e.symmL ℝ x a, w) = τ x (e.symm x a, w)
    rw [e.symmL_apply hx]
  -- the same as continuous linear equivalences, over the base set
  have hAe : ∀ x (hx : x ∈ e.baseSet), A x =
      ((((e.continuousLinearEquivAt ℝ x hx).symm.prodCongr (ContinuousLinearEquiv.refl ℝ W)).trans
        (τ x) : (E × W) ≃L[ℝ] V) : (E × W) →L[ℝ] V) := by
    intro x hx
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨a, w⟩ := y
    simp [A, e.symmL_apply hx]
  let B : X → V →L[ℝ] (E × W) := fun x => ContinuousLinearMap.inverse (A x)
  have hB : ContinuousOn B e.baseSet := by
    intro x hx
    have h2 : ContinuousAt ContinuousLinearMap.inverse (A x) := by
      rw [hAe x hx]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) _).continuousAt
    exact h2.comp_continuousWithinAt (hA x hx)
  have hBe : ∀ x (hx : x ∈ e.baseSet) (u : V),
      B x u = (e.continuousLinearEquivAt ℝ x hx ((τ x).symm u).1, ((τ x).symm u).2) := by
    intro x hx u
    show ContinuousLinearMap.inverse (A x) u = _
    rw [hAe x hx, ContinuousLinearMap.inverse_equiv]
    rfl
  -- the map to the total space over the base set, through the trivialisation
  have hS : IsOpen (e.baseSet ×ˢ (Set.univ : Set V)) := e.open_baseSet.prod isOpen_univ
  have hBu : ContinuousOn (fun p : X × V => B p.1 p.2) (e.baseSet ×ˢ (Set.univ : Set V)) :=
    (hB.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
  have hG : ContinuousOn (fun p : X × V =>
      ((TotalSpace.mk' E p.1 (e.symm p.1 (B p.1 p.2).1) : TangentBundle I X), (B p.1 p.2).2))
      (e.baseSet ×ˢ (Set.univ : Set V)) := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hBu)
    exact e.continuousOn_symm.comp
      (continuousOn_fst.prodMk (continuous_fst.comp_continuousOn hBu))
      fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hp₀ : p₀ ∈ e.baseSet ×ˢ (Set.univ : Set V) := ⟨hx₀, Set.mem_univ _⟩
  refine (hG.continuousAt (hS.mem_nhds hp₀)).congr ?_
  filter_upwards [hS.mem_nhds hp₀] with p hp
  have hx : p.1 ∈ e.baseSet := hp.1
  rw [hBe p.1 hx p.2]
  refine Prod.ext ?_ rfl
  show (TotalSpace.mk' E p.1
      (e.symm p.1 (e.continuousLinearEquivAt ℝ p.1 hx ((τ p.1).symm p.2).1)) : TangentBundle I X) =
    ⟨p.1, ((τ p.1).symm p.2).1⟩
  congr 1
  exact (e.continuousLinearEquivAt ℝ p.1 hx).symm_apply_apply _

/-- A stable framing of a manifold with finite-dimensional model, stabilised by a
finite-dimensional space, from linear isomorphisms `τ_x : T_x X × W ≃ V` that form a continuous
map of the total space of `TX ⊕ W`: the continuity of the inverses is
`HigherTangle.continuous_symm_of_continuous`. -/
def StableFraming.ofContinuous (τ : ∀ x : X, (TangentSpace I x × W) ≃L[ℝ] V)
    (h : Continuous fun p : TangentBundle I X × W => τ p.1.proj (p.1.2, p.2)) :
    StableFraming I X W V :=
  ⟨τ, h, continuous_symm_of_continuous τ h⟩

/-- The isomorphisms of the stable framing built from one continuity condition are the given
ones. -/
@[simp]
theorem StableFraming.ofContinuous_val (τ : ∀ x : X, (TangentSpace I x × W) ≃L[ℝ] V)
    (h : Continuous fun p : TangentBundle I X × W => τ p.1.proj (p.1.2, p.2)) :
    (StableFraming.ofContinuous τ h).1 = τ :=
  rfl

end HigherTangle
