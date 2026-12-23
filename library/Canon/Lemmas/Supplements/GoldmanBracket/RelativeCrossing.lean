/-
The crossing cocycle of a class on a surface with boundary.
-/
import Canon.Lemmas.Goldman.Loops.LieAlgebra
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Goldman.Product.Duality
import Canon.Lemmas.Supplements.GoldmanBracket.InteriorMap
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The crossing cocycle on a surface with boundary

On a closed surface the crossing cocycle of a class is dual, for the cup product, to the value of a
cocycle at the class.  On a compact surface with boundary it is a coboundary on every boundary loop,
as the curves of the class can be kept off the boundary, and the duality holds on the fundamental
class relative to the boundary with a term at every boundary loop.

## Main results

* `Supplements.cupProduct_crossingCocycle_add_sum`: the duality for a chain in a surface without
  boundary.
* `Supplements.exists_relativeCrossingCocycle`: the crossing cocycle of a class on a compact
  surface with boundary.
-/

open AlgebraicTopology Goldman MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Boundary

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [PathConnectedSpace S] {x : S} {k : Type} [CommRing k]
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V}
  {B : LinearMap.BilinForm k V} (q : ∀ y, Path x y) {P : UniversalCover S x → V}
  {u v : (FundamentalGroup S x)ᵐᵒᵖ → V}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [PathConnectedSpace S] in
/-- The cocycle of a function at a closed path along which the function does not change. -/
theorem apply_edgeLoop_eq_sub (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z)) {y : S}
    (l : Path y y) (hl : pathDiff q P l = 0) :
    u (edgeLoop q (Hurewicz.pathSimplex l)) =
      P (chosenLift q y) - ρ (edgeLoop q (Hurewicz.pathSimplex l)) (P (chosenLift q y)) := by
  have h1 := pathDiff_eq q hP l
  rw [hl, show closedElem q l = edgeLoop q (Hurewicz.pathSimplex l) from
      (closedElem_congr q _ l fun t => Hurewicz.simplexPath_pathSimplex_apply l t).symm] at h1
  rw [eq_sub_iff_add_eq, ← sub_eq_zero]
  exact h1.symm

/-- **Duality relative to the boundary.**  The cup product of the crossing cocycle of a curve with a
cocycle `v`, on a chain that is a fundamental cycle along the curve and is bounded by closed paths
away from it, is the value of `v` at the class of the curve, up to a term at every closed path. -/
theorem cupProduct_crossingCocycle_add_sum (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hfin : {y : S | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y}.Finite)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) {E : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) {w : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hP : IsPotentialOn o UniversalCover.proj β (crossingWeight β E) Set.univ P)
    (hw : ∀ a b, w (a * b) = w a + ρ a (w b))
    (hPw : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    {γ : (FundamentalGroup S x)ᵐᵒᵖ} (hγ : freeClassOf (loopClassOf γ) = curveClass β)
    (hv : ∀ a b, v (a * b) = v a + ρ a (v b)) {z : singularChain S 2}
    (hz : ∀ y ∈ Set.range β, Manifold.IsLocalCycleAt o z y) {r : ℕ} {y : Fin r → S}
    (l : ∀ j, Path (y j) (y j)) (hl : ∀ j t, l j t ∉ Set.range β)
    (hb : singularChainBoundary S 2 z = ∑ j, Finsupp.single (Hurewicz.pathSimplex (l j)) 1) :
    Finsupp.linearCombination ℤ
        (fun τ => B (w (edgePair q τ).1) (ρ (edgePair q τ).1 (v (edgePair q τ).2))) z +
      ∑ j, B (P (chosenLift q (y j))) (v (edgeLoop q (Hurewicz.pathSimplex (l j)))) =
        B (E γ) (v γ) := by
  obtain ⟨H, hH, hval⟩ := exists_linearCombination_pairingCochain_eq o hfin hB hE hP hw hPw hγ hv q
    hz (by
      rw [hb]
      refine Submodule.sum_mem _ fun j _ => (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
      exact hl j _)
  rw [← hval, linearCombination_pairingCochain q hB hw hv hPw hH, hb, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj (TopCat.of S)).δ 0 (Hurewicz.pathSimplex (l j))) = y j := by
    rw [Hurewicz.δ_zero_pathSimplex, Equiv.apply_symm_apply]
  have h1 : TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj (TopCat.of S)).δ 1 (Hurewicz.pathSimplex (l j))) = y j := by
    rw [Hurewicz.δ_one_pathSimplex, Equiv.apply_symm_apply]
  rw [Finsupp.linearCombination_single, one_smul,
    pairingPrimitive_eq_of_pathDiff_eq_zero q hB hPw hH _ (h0.trans h1.symm), h1]
  exact pathDiff_eq_zero q (C := Set.range β)
    (fun y hy => hP.eventually_eq y (Set.mem_univ _) hy) _ fun t => by
      rw [Hurewicz.simplexPath_pathSimplex_apply]
      exact hl j t

end Boundary

section Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {x : F} {k : Type} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (FundamentalGroup F x)ᵐᵒᵖ V} {B : LinearMap.BilinForm k V}

/-- **The crossing cocycle of a class on a surface with boundary.**  Let `ρ` be a representation of
the group of a compact oriented surface with an invariant form `B`, and `E` an equivariant function
on the group.  To every element `γ` belongs a cocycle `w` that is a coboundary on every boundary
loop.  Its cup product with a cocycle `v`, on the fundamental class relative to the boundary and
with a term at every boundary loop, is `B (E γ) (v γ)`.  Its value at another element, paired with
an invariant vector, is a sum over the crossings of the two classes. -/
theorem exists_relativeCrossingCocycle (o : Manifold.Orientation (𝓡∂ 2) F) {r : ℕ}
    {ℓ : Fin r → (FundamentalGroup F x)ᵐᵒᵖ}
    {c : (FundamentalGroup F x)ᵐᵒᵖ × (FundamentalGroup F x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsRelativeFundamentalGroupCycle o x ℓ c)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) {E : (FundamentalGroup F x)ᵐᵒᵖ → V}
    (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) (γ : (FundamentalGroup F x)ᵐᵒᵖ) :
    ∃ (w : (FundamentalGroup F x)ᵐᵒᵖ → V) (ξ : Fin r → V),
      (∀ a b, w (a * b) = w a + ρ a (w b)) ∧ (∀ j, w (ℓ j) = ξ j - ρ (ℓ j) (ξ j)) ∧
      (∀ v : (FundamentalGroup F x)ᵐᵒᵖ → V, (∀ a b, v (a * b) = v a + ρ a (v b)) →
        Finsupp.linearCombination ℤ (fun ab => B (w ab.1) (ρ ab.1 (v ab.2))) c +
          ∑ j, B (ξ j) (v (ℓ j)) = B (E γ) (v γ)) ∧
      ∀ (γ' : (FundamentalGroup F x)ᵐᵒᵖ) (e : V), ρ γ' e = e →
        ∀ Φ : (FreeLoopClass F →₀ ℤ) →+ k,
          (∀ δ, freeClassOf (loopClassOf δ) = freeClassOf (loopClassOf γ) →
            Φ (Finsupp.single (freeClassOf (loopClassOf (γ' * δ))) 1) = B (E δ) e) →
            Φ (classPairing o (Finsupp.single (freeClassOf (loopClassOf γ')) 1)
              (Finsupp.single (freeClassOf (loopClassOf γ)) 1)) = B (w γ') e := by
  classical
  have := hc.isCompactConnected.1
  obtain ⟨b, l, W, q, hb, hbd, hU, hl, hW, hdW, hℓ, hcW⟩ := hc
  have : PathConnectedSpace F := ⟨⟨x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  -- the interior of the surface
  obtain ⟨x₀, f, hx₀, hinj, hor, hid⟩ := exists_interiorMap o
  have := pathConnectedSpace_componentSurface hx₀
  set T := ComponentSurface (𝓡∂ 2) x₀
  have : IsManifold (𝓡 2) 1 T := IsManifold.of_le (n := ∞) (by simp)
  let f' : C(F, T) := ⟨f, f.contMDiff.continuous⟩
  let ι : C(T, F) := ⟨componentMap (𝓡∂ 2) x₀, (componentMap (𝓡∂ 2) x₀).contMDiff.continuous⟩
  have hιint : ∀ y, (𝓡∂ 2).IsInteriorPoint (ι y) := fun y =>
    ((mem_interiorComponent (𝓡∂ 2)).1 (Subtype.prop _)).2
  obtain ⟨θ, hθ, hθfree⟩ := exists_leftInverse_fundamentalGroup (f := f') (g := ι) hid x
  let σ : Representation k (FundamentalGroup T (f' x))ᵐᵒᵖ V := ρ.comp θ
  let m : (FundamentalGroup F x)ᵐᵒᵖ →* (FundamentalGroup T (f' x))ᵐᵒᵖ :=
    MonoidHom.op (FundamentalGroup.map f' x)
  have hθm : ∀ δ, θ (m δ) = δ := fun δ => hθ (loopClassOf δ)
  -- the curve, moved into the image of the interior
  obtain ⟨β₀, hβ₀c, hd⟩ : ∃ β : C^∞⟮𝓡 1, Circle; 𝓡 2, T⟯,
      curveClass β = freeClassOf (loopClassOf (m γ)) ∧
        IsDiagram (𝓡 2) (fun _ : Fin 1 => circleCurve β) := by
    obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass (componentOrientation o x₀)
      ![freeClassOf (loopClassOf (m γ))]
    refine ⟨c 0, hcls 0, ?_⟩
    rwa [show (fun _ : Fin 1 => circleCurve (c 0)) = fun i => circleCurve (c i) from
      funext fun i => by rw [Fin.eq_zero i]]
  let g : C^∞⟮𝓡 2, T; 𝓡 2, T⟯ := f.comp (componentMap (𝓡∂ 2) x₀)
  have hginj : Function.Injective g := hinj.comp (componentMap_injective (𝓡∂ 2) x₀)
  have hgor : ∀ y, (componentOrientation o x₀).PreservesAt (componentOrientation o x₀) g y :=
    fun y => (hor _).comp (componentMap_preservesAt o x₀ y)
      (f.contMDiff.mdifferentiableAt (by simp))
      ((componentMap (𝓡∂ 2) x₀).contMDiff.mdifferentiableAt (by simp))
  let β := g.comp β₀
  have hβ : ∀ t, circleVelocity β t ≠ 0 := fun t h => by
    obtain ⟨A, hA, -⟩ := hgor (β₀ t)
    exact hd.circleVelocity_ne_zero (c := fun _ => β₀) 0 t (A.map_eq_zero_iff.1
      ((hA (circleVelocity β₀ t)).trans ((circleVelocity_comp g β₀ t).symm.trans h)))
  have hfin : {y : T | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y}.Finite := by
    refine ((finite_multiplePoints (c := fun _ => β₀) hd 0).image g).subset ?_
    rintro y ⟨t, t', hne, ht, ht'⟩
    exact ⟨β₀ t, ⟨t, t', hne, rfl, hginj (ht'.trans ht.symm)⟩, ht⟩
  have hβc : curveClass β = freeClassOf (loopClassOf (m γ)) := by
    rw [← hβ₀c]
    refine componentMap_injective_classes o x₀ ?_
    exact congrFun (FreeLoopClass.map_eq_id (f := ι.comp f') hid.symm)
      (FreeLoopClass.map ι (curveClass β₀))
  -- the potential of the curve
  let E' : (FundamentalGroup T (f' x))ᵐᵒᵖ → V := fun δ => E (θ δ)
  have hE' : ∀ δ η, E' (δ * η * δ⁻¹) = σ δ (E' η) := fun δ η => by
    show E (θ (δ * η * δ⁻¹)) = ρ (θ δ) (E (θ η))
    rw [map_mul, map_mul, map_inv, hE]
  have hB' : ∀ δ a b, B (σ δ a) (σ δ b) = B a b := fun δ => hB (θ δ)
  obtain ⟨P, w, hP, hw, hPw⟩ := exists_equivariantPotential σ (componentOrientation o x₀) hβ hE'
  -- the fundamental chain in the interior
  obtain ⟨q', hq'⟩ := exists_forall_eq_map f' hinj q
  let l' : ∀ j, Path (f' (b j 0)) (f' (b j 0)) := fun j => (l j).map f'.continuous
  have hloop : ∀ e, edgeLoop q' (singularSimplexMap 1 f' e) = m (edgeLoop q e) := fun e =>
    edgeLoop_singularSimplexMap hq' e
  have hℓ' : ∀ j, edgeLoop q' (Hurewicz.pathSimplex (l' j)) = m (ℓ j) := fun j => by
    rw [← hℓ, ← hloop]
    rfl
  have hz : ∀ y ∈ Set.range β, Manifold.IsLocalCycleAt (componentOrientation o x₀)
      (singularChainPush 2 f' W) y := by
    rintro _ ⟨t, rfl⟩
    exact Manifold.IsLocalCycleAt.push finrank_euclideanSpace_fin f' (hιint (β₀ t))
      BoundarylessManifold.isInteriorPoint (f.contMDiff.mdifferentiableAt (by simp)) (hor _)
      (fun y h => hinj h) (hW.2.2 (ι (β₀ t)) (hιint _))
  have hl' : ∀ j t, l' j t ∉ Set.range β := by
    rintro j t ⟨s, hs⟩
    have h1 : ι (β₀ s) = l j t := hinj hs
    have h2 : l j t ∈ (𝓡∂ 2).boundary F := by
      rw [← hU, hl]
      exact Set.mem_iUnion.2 ⟨j, Set.mem_range_self _⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h1 ▸ hιint (β₀ s)) h2
  have hdW' : singularChainBoundary T 2 (singularChainPush 2 f' W) =
      ∑ j, Finsupp.single (Hurewicz.pathSimplex (l' j)) 1 := by
    rw [singularChainBoundary_singularChainPush, hdW, map_sum]
    exact Finset.sum_congr rfl fun j _ => singularChainPush_single 1 f' _ 1
  refine ⟨fun δ => w (m δ), fun j => P (chosenLift q' (f' (b j 0))),
    fun a d => ?_, fun j => ?_, fun v hv => ?_, fun γ' e he Φ hΦ => ?_⟩
  · show w (m (a * d)) = w (m a) + ρ a (w (m d))
    rw [map_mul, hw]
    exact congrArg (fun δ => w (m a) + ρ δ (w (m d))) (hθm a)
  · have h := apply_edgeLoop_eq_sub q' hPw (l' j) (pathDiff_eq_zero q' (C := Set.range β)
      (fun y hy => hP.eventually_eq y (Set.mem_univ _) hy) _ (hl' j))
    rw [hℓ'] at h
    refine h.trans ?_
    show _ - ρ (θ (m (ℓ j))) _ = _
    rw [hθm]
  · have hv' : ∀ a d, v (θ (a * d)) = v (θ a) + σ a (v (θ d)) := fun a d => by
      rw [map_mul, hv]
      rfl
    have h := cupProduct_crossingCocycle_add_sum q' (componentOrientation o x₀) hfin hB' hE' hP hw
      hPw hβc.symm (v := fun δ => v (θ δ)) hv' hz l' hl' hdW'
    simp only [hℓ', hθm] at h
    have hE'γ : E' (m γ) = E γ := congrArg E (hθm γ)
    rw [hE'γ] at h
    rw [← h]
    congr 1
    rw [linearCombination_singularChainPush]
    have h0 := linearCombination_eq_zero_of_mem_boundaries₂
      (f := fun a d => B (w (m a)) (ρ a (v d))) ?_ hcW
    · rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at h0
      refine h0.trans ?_
      refine congrArg (fun F => Finsupp.linearCombination ℤ F W) (funext fun τ => ?_)
      show _ = B (w (edgeLoop q' _)) (ρ (θ (edgeLoop q' _)) (v (θ (edgeLoop q' _))))
      rw [δ_singularSimplexMap, δ_singularSimplexMap, hloop, hloop, hθm, hθm]
      rfl
    · exact pairing_cup_cocycle (u := fun a => w (m a)) hB (fun a d => by
        rw [map_mul, hw]
        exact congrArg (fun δ => w (m a) + ρ δ (w (m d))) (hθm a)) hv
  · have hfree : ∀ δ, FreeLoopClass.map ι (freeClassOf (loopClassOf (m δ))) =
        freeClassOf (loopClassOf δ) := fun δ => by rw [← hθfree, hθm]
    obtain ⟨α, hαc, -, hα⟩ := exists_transverse_rep (componentOrientation o x₀) ![β]
      (freeClassOf (loopClassOf (m γ')))
    have h := apply_classBracket_eq σ hβ hP hPw hB' (γ := m γ') (e := e)
      ((congrArg (fun δ => ρ δ e) (hθm γ')).trans he)
      (Φ.comp (Finsupp.mapDomain.addMonoidHom (FreeLoopClass.map ι))) fun δ hδ => by
        refine Eq.trans ?_ (hΦ (θ δ) (by rw [hθfree, hδ, hβc, hfree]))
        show Φ (Finsupp.mapDomain _ _) = _
        rw [Finsupp.mapDomain_single, ← hθfree, map_mul, hθm]
    have h1 := classPairing_mapDomain_component o (x₀ := x₀)
      (Finsupp.single (freeClassOf (loopClassOf (m γ'))) 1)
      (Finsupp.single (freeClassOf (loopClassOf (m γ))) 1)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h1
    rw [← h, ← hfree γ', ← hfree γ]
    refine (congrArg Φ h1).trans (congrArg (fun y => Φ (Finsupp.mapDomain _ y)) ?_)
    rw [← hαc, ← hβc]
    exact (loopBracket_eq_classPairing (componentOrientation o x₀) hβ (hα 0)).symm.trans
      (classBracket_mk_eq_loopBracket (componentOrientation o x₀) hβ (hα 0)).symm

end Surface

end Supplements
