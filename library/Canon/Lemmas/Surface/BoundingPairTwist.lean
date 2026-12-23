/-
A bounding pair map of a closed surface acts as the identity on homology.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.HomologyByCircleMaps
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Surface.AnnulusLog

/-!
# Bounding pair maps act trivially on homology

Let two disjoint closed annuli in a closed surface bound together a part of it, and let their
cores be homologous.  A map which turns the first annulus once to the right, the second once to
the left and fixes the other points multiplies every map `u` to the circle by a map with a real
logarithm: `0` outside, `2 π d` on the part that is bounded, `d` the degree of `u` on the cores.
So it fixes the first homology, which the maps to the circle detect.

## Main results

* `Circle.degree_eq_of_cycleClass_eq`: loops of the circle with the same homology class have the
  same degree.
* `Surface.IsOfType.homologyMap_eq_self_of_boundingPairTwist`.
-/

open Set AlgebraicTopology

noncomputable section

namespace Circle

/-- The homology class of a loop of the circle, read as an integer, is its degree. -/
theorem circleHomologyOneEquiv_comp_loopSimplex (γ : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
          (singularChainComplexB.ofSimplex ℤ 1 (γ.comp loopSimplex))) = degree γ := by
  have hs : (γ.comp loopSimplex) (stdSimplex.vertex 1) =
      (γ.comp loopSimplex) (stdSimplex.vertex 0) := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, loopSimplex_vertex_zero,
      loopSimplex_vertex_one]
  rw [cycleClass_ofSimplex_one ℤ _ hs]
  have cast_eq : ∀ {x y : Circle} (e : y = x) (p : Path x x),
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) y (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (p.cast e e)))) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p))) := by
    intro x y e p
    subst e
    rfl
  have h0 : (γ.comp loopSimplex) (stdSimplex.vertex 0) = γ 1 := by
    rw [ContinuousMap.comp_apply, loopSimplex_vertex_zero]
  have e : simplexLoop (γ.comp loopSimplex) hs = (FundamentalGroup.circleLoop γ).cast h0 h0 := by
    refine Path.ext (funext fun t => ?_)
    change γ (loopSimplex (stdSimplexHomeomorphUnitInterval.symm t)) = _
    rw [loopSimplex_apply, Homeomorph.apply_symm_apply]
    rfl
  rw [e, cast_eq h0, Hurewicz.circleHomologyOneEquiv_loopClass]
  exact congrArg Multiplicative.toAdd (fundamentalGroupEquiv_circleClass γ)

/-- Loops of the circle with the same homology class have the same degree. -/
theorem degree_eq_of_cycleClass_eq {γ δ : C(Circle, Circle)}
    (h : cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 (γ.comp loopSimplex)) =
      cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        (singularChainComplexB.ofSimplex ℤ 1 (δ.comp loopSimplex))) :
    degree γ = degree δ := by
  rw [← circleHomologyOneEquiv_comp_loopSimplex, h, circleHomologyOneEquiv_comp_loopSimplex]

end Circle

namespace Surface

open AnnulusTwist

/-- **Bounding pair maps fix the first homology.**  Let `eA` and `eB` be disjoint embedded closed
annuli of a closed surface with homologous cores, and `h` a function which increases along the
first from `0` to `1`, decreases along the second from `1` to `0`, and takes the values strictly
between only on the annuli.  A map which is the right twist on the first annulus, the left twist
on the second and the identity elsewhere induces the identity on the first homology. -/
theorem IsOfType.homologyMap_eq_self_of_boundingPairTwist {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) {eA eB : C(Circle × Icc (0 : ℝ) 1, X)}
    (hA : Function.Injective eA) (hB : Function.Injective eB)
    (hd : Disjoint (range eA) (range eB)) {h : X → ℝ} (hc : Continuous h)
    (hhA : ∀ p, h (eA p) = p.2) (hhB : ∀ p, h (eB p) = 1 - p.2)
    (hrange : ∀ x, h x ∈ Ioo (0 : ℝ) 1 → x ∈ range eA ∪ range eB)
    (hcore : cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 ((core eA).comp Circle.loopSimplex)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 ((core eB).comp Circle.loopSimplex)))
    (f : C(X, X)) (hfA : ∀ p, f (eA p) = eA (twist 1 p))
    (hfB : ∀ p, f (eB p) = eB (twist (-1) p))
    (hfo : ∀ x, x ∉ range eA → x ∉ range eB → f x = x)
    (c : (singularChainComplexB ℤ X).homology 1) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom c = c := by
  have := hX.t2Space
  refine sub_eq_zero.1 (hX.eq_zero_of_forall_map_eq_zero _ fun u => ?_)
  rw [map_sub, sub_eq_zero]
  have hdeg : Circle.degree (core (u.comp eA)) = Circle.degree (core (u.comp eB)) := by
    refine Circle.degree_eq_of_cycleClass_eq ?_
    have h' := congrArg (HomologicalComplex.homologyMap (singularChainMap ℤ u) 1).hom hcore
    rwa [homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ (core eA)),
      homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ (core eB)),
      singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex] at h'
  obtain ⟨LA, hLA, hLA'⟩ := exists_twist_log (u.comp eA) 1
  obtain ⟨LB, hLB, hLB'⟩ := exists_twist_log (u.comp eB) (-1)
  set d : ℝ := 2 * Real.pi * (Circle.degree (core (u.comp eA)) : ℝ) with hd'
  have hA' := eA.continuous.isClosedEmbedding hA
  have hB' := eB.continuous.isClosedEmbedding hB
  let A : C(↥(range eA), ℝ) := LA.comp (hA'.isEmbedding.toHomeomorph.symm : C(_, _))
  let B : C(↥(range eB), ℝ) := ⟨fun x => d + LB (hB'.isEmbedding.toHomeomorph.symm x),
    continuous_const.add (LB.continuous.comp hB'.isEmbedding.toHomeomorph.symm.continuous)⟩
  classical
  let L : X → ℝ := fun x =>
    if hx : x ∈ range eA then A ⟨x, hx⟩ else if hx' : x ∈ range eB then B ⟨x, hx'⟩
      else d * max 0 (min 1 (h x))
  have hLA1 : ∀ p, L (eA p) = LA p := fun p => by
    simp only [L, dif_pos (mem_range_self p), A, ContinuousMap.comp_apply]
    exact congrArg LA (hA'.isEmbedding.toHomeomorph.symm_apply_apply p)
  have hLB1 : ∀ p, L (eB p) = d + LB p := fun p => by
    simp only [L, dif_neg fun hx => disjoint_left.1 hd hx (mem_range_self p),
      dif_pos (mem_range_self p), B, ContinuousMap.coe_mk]
    exact congrArg (fun q => d + LB q) (hB'.isEmbedding.toHomeomorph.symm_apply_apply p)
  have hout : ∀ x ∈ {x | h x ≤ 0 ∨ 1 ≤ h x}, L x = d * max 0 (min 1 (h x)) := by
    intro x hx
    by_cases h1 : x ∈ range eA
    · obtain ⟨p, rfl⟩ := h1
      rw [hLA1, hhA]
      have := p.2.2.1
      have := p.2.2.2
      rcases hx with hx | hx <;> rw [hhA] at hx
      · rw [(hLA' p).1 (by linarith), min_eq_right (by linarith), max_eq_left hx, mul_zero]
      · rw [(hLA' p).2 (by linarith), min_eq_left hx, max_eq_right zero_le_one, mul_one, hd']
        simp
    by_cases h2 : x ∈ range eB
    · obtain ⟨p, rfl⟩ := h2
      rw [hLB1, hhB]
      have := p.2.2.1
      have := p.2.2.2
      rcases hx with hx | hx <;> rw [hhB] at hx
      · rw [(hLB' p).2 (by linarith), min_eq_right (by linarith), max_eq_left hx, mul_zero, hd',
          hdeg]
        push_cast
        ring
      · rw [(hLB' p).1 (by linarith), min_eq_left hx, max_eq_right zero_le_one, mul_one, add_zero]
    simp only [L, dif_neg h1, dif_neg h2]
  have hcl : IsClosed {x | h x ≤ 0 ∨ 1 ≤ h x} :=
    (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
  have hL : Continuous L := by
    rw [← continuousOn_univ, show (univ : Set X) =
      range eA ∪ range eB ∪ {x | h x ≤ 0 ∨ 1 ≤ h x} from (Set.eq_univ_of_forall fun x => by
        by_cases hx : h x ∈ Ioo (0 : ℝ) 1
        · exact Or.inl (hrange x hx)
        · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
          exact Or.inr hx).symm]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      hA'.isClosed_range hB'.isClosed_range) ?_ (hA'.isClosed_range.union hB'.isClosed_range) hcl
    · rw [continuousOn_iff_continuous_domRestrict]
      exact A.continuous.congr fun x => by simp only [L, Set.domRestrict_apply, dif_pos x.2]
    · rw [continuousOn_iff_continuous_domRestrict]
      exact B.continuous.congr fun x => by
        simp only [L, Set.domRestrict_apply, dif_pos x.2,
          dif_neg fun hx => disjoint_left.1 hd hx x.2]
    · exact ((continuous_const.mul (continuous_const.max
        (continuous_const.min hc))).continuousOn).congr hout
  have hexp : ∀ x, u (f x) = u x * Circle.exp (L x) := by
    intro x
    by_cases h1 : x ∈ range eA
    · obtain ⟨p, rfl⟩ := h1
      rw [hfA, hLA1]
      exact_mod_cast hLA p
    by_cases h2 : x ∈ range eB
    · obtain ⟨p, rfl⟩ := h2
      rw [hfB, hLB1, Circle.exp_add, hd', mul_comm (2 * Real.pi), Circle.exp_intCast_mul,
        Circle.exp_two_pi, one_zpow, one_mul]
      exact_mod_cast hLB p
    have hx : x ∈ {x | h x ≤ 0 ∨ 1 ≤ h x} := by
      by_contra hx
      simp only [mem_ofPred_eq, not_or, not_le] at hx
      exact (hrange x ⟨hx.1, hx.2⟩).elim h1 h2
    rw [hfo x h1 h2, hout x hx]
    have e : Circle.exp (d * max 0 (min 1 (h x))) = 1 := by
      rcases hx with hx | hx
      · rw [min_eq_right (by linarith), max_eq_left hx, mul_zero, Circle.exp_zero]
      · rw [min_eq_left hx, max_eq_right zero_le_one, mul_one, hd', mul_comm (2 * Real.pi),
          Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow]
    rw [e, mul_one]
  have hhom : u.Homotopic (u.comp f) :=
    ⟨⟨⟨fun p => u p.2 * Circle.exp ((p.1 : ℝ) * L p.2), (u.continuous.comp continuous_snd).mul
      (Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
        (hL.comp continuous_snd)))⟩, fun x => by simp, fun x => by simp [hexp x]⟩⟩
  conv_rhs => rw [homologyMap_singularChainMap_eq_of_homotopic ℤ hhom 1, singularChainMap_comp,
    HomologicalComplex.homologyMap_comp]
  rfl

end Surface
