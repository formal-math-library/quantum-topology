/-
Primitives on a 3-manifold without first cohomology of the classes dual to knots in a chart.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.SmallCup
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.HalfSolvable.CurveClass
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelCurves
import Mathlib.Analysis.Convex.Contractible

/-!
# Linking numbers through cup products

Let space be embedded openly in a oriented 3-manifold `M` whose global 1-cocycles are
coboundaries, as for the 3-sphere.  The class with compact support dual to a knot is then the
coboundary of a cochain whose values on closed curves off the knot are the linking numbers.  So for
disjoint knots the product of one primitive with the other class, on a small fundamental cycle, is
a fixed nonzero multiple of their linking number.

## Main definitions

* `FarTopology.Rank.Base.IsKnotPrimitive`: the properties of such a primitive.

## Main results

* `FarTopology.Rank.Base.exists_knotPrimitive`: primitives exist.
* `FarTopology.Rank.Base.IsKnotPrimitive.linearCombination_cup`: the linking formula.
-/

open Set Topology AlgebraicTopology Knot Knot.HalfSolvable
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

variable {M : Type} [TopologicalSpace M]

/-- The cochain `l` is a primitive of a class with compact support in `B` dual to the knot `K` read
by `e`: its values on the curves off the knot are linking numbers, and its coboundary pairs with
the cocycles of `B` as `k` times their values on the knot, for the orientation `O`. -/
structure IsKnotPrimitive (O : singularChain M 3 → M → Prop) (e : C(EuclideanSpace ℝ (Fin 3), M))
    (k : ℚ) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (B : Set M)
    (l : singularCochain M ℚ 1) : Prop where
  /-- The coboundary has compact support in `B`. -/
  support : singularCoboundary ℚ M ℚ 1 l ∈ compactSupportCocycles B 2
  /-- The values on curves off the knot are linking numbers. -/
  value : ∀ a : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => a (Circle.exp t)) →
    (∀ w, a w ∉ range (K 0)) → Finsupp.linearCombination ℤ l (loopChain (e.comp a)) =
      (curveLinkingNumber (K 0) (fun t => a (Circle.exp t)) : ℚ)
  /-- The coboundary is dual to the knot. -/
  pairing : ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), (∀ t, c (Circle.exp t) = K 0 t) →
    ∀ x ∈ cocyclesOn B 1,
    Oriented.cupPairing O B x (singularCoboundary ℚ M ℚ 1 l) =
      k * Finsupp.linearCombination ℤ x (loopChain (e.comp c))

/-- Every closed curve of space bounds. -/
theorem exists_boundary_eq_loopChain_space
    (c : C(Circle, ↥(univ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ A : singularChain ↥(univ : Set (EuclideanSpace ℝ (Fin 3))) 2,
      singularChainBoundary _ 2 A = loopChain c := by
  have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨A, hA⟩ := exists_boundary_eq_sum_loopChain (x := c 1) ({()} : Finset Unit)
    (fun _ => 1) (fun _ => c) (fun _ => FundamentalGroup.circleClass c)
    (fun _ _ => FundamentalGroup.representsLoop_circleClass c) (by
      have h : ∀ g : FundamentalGroup ↥(univ : Set (EuclideanSpace ℝ (Fin 3))) (c 1),
          Additive.ofMul (Abelianization.of g) = 0 := fun g => by
        rw [Subsingleton.elim g 1, MonoidHom.map_one]
        rfl
      simp [h])
  exact ⟨A, by simpa using hA⟩

/-- **Primitives.**  One nonzero factor serves every knot and every open set around it. -/
theorem exists_knotPrimitive [T2Space M]
    [Subsingleton (singularCohomologyB ℚ M ℚ 1)] {O : singularChain M 3 → M → Prop}
    (hO : IsOrientation O) (e : C(EuclideanSpace ℝ (Fin 3), M)) (he : IsOpenEmbedding e) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (B : Set M), IsOpen B →
      (∀ t, e (K 0 t) ∈ B) →
      ∃ l, IsKnotPrimitive O e k K B l := by
  set incl : C(↥(univ : Set (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨k, hk, hkey⟩ := exists_curveClass hO (U := univ) isOpen_univ isPreconnected_univ
    (e.comp incl) (he.comp isOpen_univ.isOpenEmbedding_subtypeVal)
  refine ⟨k, by rcases hk with rfl | rfl <;> norm_num, fun K B hB hKB => ?_⟩
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic
    (X := ↥(univ : Set (EuclideanSpace ℝ (Fin 3)))) (f := fun t => ⟨K 0 t, mem_univ _⟩)
    (((K.contDiff 0).continuous).subtype_mk _) fun t => Subtype.ext (K.periodic 0 t)
  have hcval : ∀ t, (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K 0 t := fun t =>
    congrArg Subtype.val (hc t)
  obtain ⟨μ, hμ, hμv⟩ := exists_linkingCocycle ((K.contDiff 0).of_le ENat.LEInfty.out)
    (K.periodic 0)
  have hcB : ∀ w, (e.comp incl) (c w) ∈ B := fun w => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
    show e (c (Circle.exp t) : (EuclideanSpace ℝ (Fin 3))) ∈ B
    rw [hcval]
    exact hKB t
  obtain ⟨u, hu, hpair, hval⟩ := hkey K c hcval μ hμ hμv B hB hcB
  -- the class is a coboundary
  have hexact : u ∈ compactSupportCoboundaries (univ : Set M) 2 := by
    refine TopologicalFour.SolvableAlgebraic.mem_compactSupportCoboundaries_of_forall_cupPairing
      hO (by norm_num) isOpen_univ (show 1 + 2 = 3 from rfl)
      (compactSupportCocycles_mono (subset_univ B) 2 hu) fun x hx => ?_
    rw [← Oriented.cupPairing_eq_of_subset hO rfl hB isOpen_univ (subset_univ B) hx hu,
      hpair x (cocyclesOn_anti (subset_univ B) 1 hx)]
    obtain ⟨A, hA⟩ := exists_boundary_eq_loopChain_space c
    have h := linearCombination_singularCoboundary_eq (R := ℚ) 1 x
      (singularChainPush 2 (e.comp incl) A)
    rw [singularChainBoundary_singularChainPush, hA, singularChainPush, singularChainPush,
      lmapDomain_loopChain, ← singularChainPush, (mem_cocyclesOn.1 hx).linearCombination_eq_zero
        ((mem_singularChainsIn_iff _).2 fun σ _ t => mem_univ _)] at h
    rw [← h, mul_zero]
  obtain ⟨l, -, hl⟩ := mem_compactSupportCoboundaries_succ.1 hexact
  refine ⟨l, hl ▸ hu, fun a ha hoff => ?_, fun d hd x hx => ?_⟩
  · set a' : C(Circle, ↥(univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨fun w => ⟨a w, mem_univ _⟩, by fun_prop⟩
    obtain ⟨A, hA⟩ := exists_boundary_eq_loopChain_space a'
    have hAc : singularChainBoundary _ 2 A ∈ singularChainsIn _ (range c)ᶜ 1 := by
      rw [hA]
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      rintro ⟨w, hw⟩
      obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = w := ⟨_, Circle.exp_arg w⟩
      exact hoff (Circle.loopSimplex t) ⟨s, by rw [← hcval s, hw]; rfl⟩
    have h := hval A hAc
    rw [← hl, linearCombination_singularCoboundary_eq (R := ℚ) 1 l,
      singularChainBoundary_singularChainPush, hA, singularChainPush, singularChainPush,
      lmapDomain_loopChain, lmapDomain_loopChain,
      show incl.comp a' = a from rfl,
      hμv a ha hoff] at h
    exact h
  · rw [hl, hpair x hx]
    rw [show (e.comp incl).comp c = e.comp d from ContinuousMap.ext fun w => by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
      show e (c (Circle.exp t) : (EuclideanSpace ℝ (Fin 3))) = e (d (Circle.exp t))
      rw [hcval, hd]]

/-- **The linking formula.**  For knots inside disjoint open sets the product of a primitive of
one with the class of the other has on every small fundamental cycle the value `k` times the
linking number. -/
theorem IsKnotPrimitive.linearCombination_cup [T2Space M] {O : singularChain M 3 → M → Prop}
    (hO : IsOrientation O) {e : C(EuclideanSpace ℝ (Fin 3), M)} {k : ℚ}
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {B B' : Set M}
    {l l' : singularCochain M ℚ 1} (h : IsKnotPrimitive O e k K B l)
    (h' : IsKnotPrimitive O e k K' B' l') (hB' : IsOpen B') (hdisj : Disjoint B B')
    (hKK : ∀ s t, K 0 s ≠ K' 0 t) {z : singularChain M 3}
    (hz : IsOrientedFundamentalChain O univ z)
    (hzs : z ∈ singularChainsIn M Bᶜ 3 ⊔ singularChainsIn M B'ᶜ 3) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 l
        (singularCoboundary ℚ M ℚ 1 l')) z = k * (curveLinkingNumber (K 0) (K' 0) : ℚ) := by
  obtain ⟨⟨L, hL, hLB, hlL⟩, -⟩ := mem_compactSupportCocycles.1 h.support
  obtain ⟨⟨L', hL', hLB', hlL'⟩, hcl'⟩ := mem_compactSupportCocycles.1 h'.support
  have hsub : B' ⊆ Lᶜ := fun x hx hxL => hdisj.le_bot ⟨hLB hxL, hx⟩
  have hl : l ∈ cocyclesOn Lᶜ 1 := mem_cocyclesOn.2 hlL
  rw [linearCombination_cup_eq_cupPairing hO (show 1 + 2 = 3 from rfl) hB' hL' hL.isClosed hLB'
    hsub hl hcl' hlL' (hz.mono (subset_univ L'))
    (sup_le_sup (singularChainsIn_mono (compl_subset_compl.2 hLB) 3)
      (singularChainsIn_mono (compl_subset_compl.2 hLB') 3) hzs)]
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic ((K'.contDiff 0).continuous) (K'.periodic 0)
  have hfun : (fun t => c (Circle.exp t)) = K' 0 := funext hc
  rw [h'.pairing c hc l (cocyclesOn_anti hsub 1 hl),
    h.value c (hfun ▸ (K'.contDiff 0).of_le ENat.LEInfty.out) fun w ⟨s, hs⟩ => by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
      exact hKK s t (hs.trans (hc t)),
    hfun]

end FarTopology.Rank.Base

end
