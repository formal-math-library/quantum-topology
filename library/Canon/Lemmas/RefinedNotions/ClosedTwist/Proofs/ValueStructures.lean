/-
The values of the map of a two-handle turned around in one structure.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleValues
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialClasses

/-!
# The structures of the values of a two-handle turned around

The triangles that the map of a two-handle turned around counts have a torsion corner.  So when a
map to the circle passes from one manifold to the other, they keep the value of the first Chern
class on it.  If only one structure with this value has homology, all values of the map of the
two-handle lie in its part.

## Main results

* `RefinedNotions.ClosedTwist.map_projection_eq_zero`: structures that no triangles lead to.
* `RefinedNotions.ClosedTwist.TriangleChoice.exists_eq_inclusion`: values in one structure.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open MonopoleFloer (HasChernValue)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Structures that no triangles lead to.**  The values of the map of a two-handle turned around
have no part in such a structure. -/
theorem map_projection_eq_zero {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} {W : BasedCobordism X X₀}
    {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
    {k : (reversed X₀).SpinClass} {s t : (reversed X).SpinClass}
    {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
    (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path) {μ}
    (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ) (ht : n.diagram.IsAdmissibleFor .hat t)
    (h0 : ∀ x ∈ n₀.diagram.spinGenerators k, ∀ y ∈ n.diagram.spinGenerators t, ∀ q v,
      IsTorsionGenerator (range ∘ n₀.diagram.upper) (range ∘ σ.third) n₀.diagram.basepoint q →
      Carries σ.surfaceEquiv.1 v y.1 → IsEmpty (TriangleClass (torus (range ∘ n₀.diagram.lower))
        (torus (range ∘ n₀.diagram.upper)) (torus (range ∘ σ.third)) x.1 q.1 v))
    (x : n₀.floerGroup) :
    (homologyFunctor (ZMod 2)).map (projection (withClass n ht)) (μ x) = 0 := by
  classical
  have := AnalyticBridge.finite_generator n.diagram
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle σ) n₀.mem_generic
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem (pos_of_turnedTwoHandle' σ) n.mem_generic
  obtain ⟨J₂, θ, L, hL, hind⟩ := exists_turnedTriangles σ hJ₀ hJ hμ
  have hf := hL.isEquivariantChainMap σ hJ₀ hJ
    (HeegaardFloer.isClassClosed_spinGenerators (pos_of_turnedTwoHandle σ) k) (f := .hat)
    (by simp [Flavour.hat])
  obtain ⟨-, _, _, -, hθ, -⟩ := hL.top
  have hzero : ∀ (x : n₀.diagram.spinGenerators k) (y : n.diagram.spinGenerators t) i,
      σ.coefficient L θ _ univ x (member (withClass n ht) y) i = 0 := fun x y i => by
    by_contra hne
    obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    rw [ite_eq_right_iff, not_forall] at hv
    obtain ⟨hcv, hv⟩ := hv
    obtain ⟨q, hq, hqn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
      (right_ne_zero_of_mul hqn)
    exact (h0 x.1 x.2 y.1 y.2 q.1 v (hθ q hq).1 hcv).false ψ
  have e : partOn (ZMod 2) Flavour.hat.levels (injective_member (withClass n ht)) ∘ₗ
      levelMap (fun x y i => σ.coefficient L θ (n₀.diagram.spinGenerators k) univ x y i)
        Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, j⟩ =>
      (FlavourLevels.levelMap_single_apply (isSummable_hat _) x i r _ j).trans (by
        rw [hzero, mul_zero]
        rfl)
  have e1 := homologyFunctor_map_homMk (C := vertexComplex n₀) (C' := totalComplex (withClass n ht))
    hind.2.2 hf
  have e2 : VariableComplex.homMk (C := vertexComplex n₀) (C' := totalComplex (withClass n ht)) _
      hf ≫ projection (withClass n ht) = 0 :=
    (VariableComplex.homMk_comp (C := vertexComplex n₀) (C' := totalComplex (withClass n ht))
      (C'' := vertexComplex (withClass n ht)) _ _).trans ((VariableComplex.homMk_eq_iff _ .zero).2
        ((congrArg (AreEquivariantlyHomotopic _ _ _ _ · 0) e).mpr
          IsEquivariantChainMap.zero.homotopic))
  have e3 := congrArg (fun g : vertexComplex n₀ ⟶ vertexComplex (withClass n ht) =>
    ((homologyFunctor (ZMod 2)).map g).hom x) e2
  rw [Functor.map_comp, e1, Functor.map_zero] at e3
  exact e3

namespace TriangleChoice

variable {Y Z R : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
  {S : Knot.Tube C} {E : DualTube Y Z S} {D : DualTube Z R E.tube} {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle S c}
  {hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)}
  (T : TriangleChoice E D hW hE) {k : (reversed Z).SpinClass} {s : (reversed Y).SpinClass}

/-- **Values in one structure.**  Let a map to the circle pass from one manifold to the other.  If
the groups of all structures but `s` with the same value on it are zero, the values of the map lie
in the part of `s`. -/
theorem exists_eq_inclusion {f' : Z.carrier → ℂ} (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f')
    (h1' : ∀ x, ‖f' x‖ = 1) {κ : ℤ} (hk : HasChernValue (reversed Z).orientation k f' κ)
    {v : T.quadruple.Surface → ℝ} (hv : Continuous v) {μ}
    (hμ : T.triple.IsMap (T.second.diagram.spinGenerators k) univ μ) {f : Y.carrier → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1)
    (h : ∀ p, f (T.third.inclusion p) = f' (T.second.inclusion p) * Complex.exp (v p * Complex.I))
    (hY : ∀ t : (reversed Y).SpinClass, t ≠ s → HasChernValue (reversed Y).orientation t f κ →
      Subsingleton (FloerLimit (reversed Y) .hat t)) (x) :
    ∃ y : (T.target s).floerGroup,
      μ x = (homologyFunctor (ZMod 2)).map (inclusion (T.target s)) y := by
  have := T.subsingleton
  have hadm := isAdmissibleFor_hat (isAdmissible_turned T.triple).2
  obtain ⟨P, hP⟩ := exists_sum_map_projection (n := T.target s) hadm
  have key : ∀ t ≠ s, (homologyFunctor (ZMod 2)).map (inclusion (withClass (T.target s) (hadm t)))
      ((homologyFunctor (ZMod 2)).map (projection (withClass (T.target s) (hadm t))) (μ x)) = 0 :=
    fun t ht => by
      refine (congrArg _ ?_).trans (map_zero _)
      by_cases hκ : HasChernValue (reversed Y).orientation t f κ
      · have := hY t ht hκ
        exact (bijective_floerLimit_of (withClass (T.target s) (hadm t))).1 (Subsingleton.elim _ _)
      · refine map_projection_eq_zero (n₀ := T.source k) (n := T.target s) T.triple hμ (hadm t)
          (fun x hx y hy q w hq hw => ⟨fun ψ => hκ ?_⟩) x
        obtain ⟨p, σ, rfl, e⟩ := hw
        have hw : SymmetricProductSpace.mk p = y.1 :=
          ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).trans e
        rw [hw] at ψ
        exact hasChernValue_of_triangle (hjl := by decide) T.second T.third hf' hf h1' h1 hv h hq ψ
          hx hy hk
  by_cases hs : s ∈ P
  · exact ⟨_, (hP (μ x)).symm.trans (Finset.sum_eq_single_of_mem s hs fun t _ => key t)⟩
  · exact ⟨0, (hP (μ x)).symm.trans ((Finset.sum_eq_zero fun t ht =>
      key t (ne_of_mem_of_not_mem ht hs)).trans (map_zero _).symm)⟩

end TriangleChoice

end RefinedNotions.ClosedTwist

end
