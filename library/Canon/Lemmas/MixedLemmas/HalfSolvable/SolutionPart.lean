/-
Cycles with dual cocycles from a solution that is part of a 4-manifold.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverHeight
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.OpenPart
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionClasses
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles

/-!
# A solution as a part of a 4-manifold

Let `W` be a solution of positive level, for a space with infinite cyclic first homology, and let
the interior of `W` be an open part of an oriented 4-manifold `Y` whose second homology has at most
the rank of that of `W`.  Then on every infinite cyclic covering of `Y` given by a map to the circle
there are cycles with dual cocycles as in `MixedLemmas.HalfSolvable.IsCoverLagrangian`.

## Main results

* `MixedLemmas.HalfSolvable.exists_isCoverLagrangian_of_isSolution`
-/

open AlgebraicTopology Bruschlinsky CategoryTheory CyclicCovering Set SingularHomology Topology
open TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- A map of the interior to the circle is the restriction of one of the compact manifold, up to a
factor with a logarithm. -/
theorem exists_circleMap_interior {n : ℕ} [NeZero n] {W : Type} [TopologicalSpace W]
    [CompactSpace W] (hW : IsTopologicalManifold n W) (F : C(↥(manifoldInterior n W), Circle)) :
    ∃ (G : C(W, Circle)) (r : C(↥(manifoldInterior n W), ℝ)),
      ∀ x, F x = G x * Circle.exp (r x) := by
  obtain ⟨P, hP0, hP1, hP⟩ := exists_push_off_boundary hW
  have hmem : ∀ x : ↥(manifoldInterior n W), ∀ s, P (x, s) ∈ manifoldInterior n W := fun x s =>
    fun {_} => hP x x.2 s
  let G : C(W, Circle) := F.comp ⟨fun x => ⟨P (x, 1), fun {_} => hP1 x⟩, by fun_prop⟩
  let H : C(unitInterval × ↥(manifoldInterior n W), Circle) :=
    ⟨fun q => F q.2 / F ⟨P (q.2, q.1), hmem q.2 q.1⟩, by fun_prop⟩
  obtain ⟨r, hr⟩ := isNull_one.of_homotopy H (v := F / G.comp ⟨Subtype.val, by fun_prop⟩)
    (fun x => by
      show F x / F ⟨P (x, 0), hmem x 0⟩ = 1
      rw [show (⟨P (x, 0), hmem x 0⟩ : ↥(manifoldInterior n W)) = x from Subtype.ext (hP0 _),
        div_self'])
    fun x => rfl
  exact ⟨G, r, fun x => (mul_div_cancel _ _).symm.trans (congrArg _ (hr x))⟩

/-- The pull-back of an orientation times a sign. -/
theorem pullbackOrientation_signedOrientation {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (f : C(X, Y)) (u : ℤˣ) (O : singularChain Y n → Y → Prop) :
    pullbackOrientation f (signedOrientation u O) =
      signedOrientation u (pullbackOrientation f O) := by
  have huu : ∀ z : singularChain X n, u • u • z = z := fun z => by
    rw [smul_smul, Int.units_mul_self, one_smul]
  have key : ∀ {z z' : singularChain X n} {S : Set X}, HomologousRel S z z' →
      HomologousRel S (u • z) (u • z') := fun h => by
    simpa only [Units.smul_def] using h.zsmul (u : ℤ)
  have hpush : ∀ z, singularChainPush n f (u • z) = u • singularChainPush n f z := fun z => by
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
  funext z y
  refine propext ⟨fun ⟨V, hV, hy, hf, z', hz', h, hO⟩ => ⟨V, hV, hy, hf, u • z', ?_, key h, ?_⟩,
    fun ⟨V, hV, hy, hf, z', hz', h, hO⟩ => ⟨V, hV, hy, hf, u • z', ?_, huu z ▸ key h, ?_⟩⟩
  · exact Submodule.smul_of_tower_mem _ u hz'
  · rw [hpush]
    exact hO
  · exact Submodule.smul_of_tower_mem _ u hz'
  · show O (u • singularChainPush n f (u • z')) (f y)
    rwa [← hpush, huu]

/-- **Cycles with dual cocycles from a solution.** -/
theorem exists_isCoverLagrangian_of_isSolution {M W Y : Type} [TopologicalSpace M]
    [TopologicalSpace W] [TopologicalSpace Y] [T2Space Y] {m : ℕ} (hm : 0 < m) {i : C(M, W)}
    (h : IsSolution m i)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) ≃+ ℤ) {j : C(↥(manifoldInterior 4 W), Y)} (hj : IsOpenEmbedding j)
    {O : singularChain Y 4 → Y → Prop} (hO : IsOrientation O)
    (hrank : Module.rank ℤ ((singularChainComplexB ℤ Y).homology 2) ≤
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))) (f : C(Y, Circle)) :
    ∃ (k : ℕ) (α : Fin k → singularCochain (LineCover f) ℚ 2)
      (l : Fin k → singularChain (LineCover f) 2),
      IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O univ α l := by
  obtain ⟨⟨hW, hWc, ⟨o⟩, -⟩, hconn, -, -, hb⟩ := h.isH1Bordism
  obtain ⟨D, _, p₀, t, o', k, l, d, hcov, hll, hld, hrk⟩ :=
    exists_coverClasses_of_isSolution hm h e o
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  -- the logarithm of the map to the circle on the covering of the solution
  obtain ⟨G, r, hG⟩ := exists_circleMap_interior hW (f.comp j)
  obtain ⟨u, h, n, hu, hh, hhn⟩ := exists_coverHeight ((AddEquiv.ofBijective
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom i)).hom.toAddMonoidHom hb).symm.trans e) hcov G
  obtain ⟨hc, hs, hpc, hfib, hfree⟩ := hcov
  obtain ⟨x₀⟩ := (inferInstance : Nonempty D)
  have hD : IsTopologicalManifold 4 D := isTopologicalManifold_of_isCoveringMap hW hc
  let _ := t.zpowAddAction
  obtain ⟨_, hq, hact⟩ := exists_isAddQuotientCoveringMap_restrict
    (hc.isAddQuotientCoveringMap_zpow hs hfib fun k hk =>
      hfree k x₀ (by rw [hk, Homeomorph.one_apply]))
    (manifoldInterior_eq_preimage (n := 4) hc.isLocalHomeomorph)
  have := hD.t2Space
  have := pathConnectedSpace_manifoldInterior hD
  have := pathConnectedSpace_manifoldInterior hW
  obtain ⟨O₀, hO₀, hOo⟩ := exists_isOrientation_manifoldInterior hW two_pos o
  let θ : C(↥(manifoldInterior 4 D), ℝ) := ⟨fun x => 2 * Real.pi * u x, by fun_prop⟩
  have hθ : IsTurnHeight θ := fun k x => by
    show 2 * Real.pi * u ((k +ᵥ x : ↥(manifoldInterior 4 D)) : D) = 2 * Real.pi * u x + _
    rw [hact, show k +ᵥ (x : D) = (t ^ k) x from rfl, hu]
    ring
  obtain ⟨φ, c, K, b, hφ, hc, hK, hφK, hdual, hiso, hb, hφb⟩ :=
    exists_cycles_dual_cocycles hW hD hll hld hq (fun _ => rfl) hact hθ hO₀ hOo
  -- the cycles and cocycles on the covering of the part
  let Φ : C(↥(manifoldInterior 4 D), LineCover (f.comp j)) :=
    ⟨fun x => ⟨(proj hq x, h x + r (proj hq x)), by
      rw [Circle.exp_add, ← hh]
      exact hG _⟩, by fun_prop⟩
  have hΦ : ∀ (k : ℤ) x, Φ (k +ᵥ x) = (n * k) +ᵥ Φ x := fun k x => by
    refine Subtype.ext (Prod.ext (hq.map_vadd k) ?_)
    show h ((k +ᵥ x : ↥(manifoldInterior 4 D)) : D) + r (proj hq (k +ᵥ x)) =
      h x + r (proj hq x) + ((n * k : ℤ) : ℝ) * (2 * Real.pi)
    rw [hact, show k +ᵥ (x : D) = (t ^ k) x from rfl, hhn,
      show proj hq (k +ᵥ x) = proj hq x from hq.map_vadd k]
    push_cast
    ring
  have H := isCoverLagrangian_pushCochain (LineCover.isAddQuotientCoveringMap (f.comp j)) hq
    (fun _ => rfl) hΦ hθ (LineCover.isTurnHeight_height _) hO₀ hφ hc hK (subset_univ _) hφK hdual
    hiso hb hφb ((LinearEquiv.ofBijective _
      (bijective_homologyMap_manifoldInterior hW 2)).rank_eq.trans_le hrk.le)
  obtain ⟨s, hs⟩ := exists_eq_signedOrientation (hO.pullback hj.isLocalHomeomorph) hO₀ (by norm_num)
    isPreconnected_univ fun x => ⟨.id _, mem_univ _, LowDimensionalTopology.mapsOrientation_id _,
      LowDimensionalTopology.mapsOrientation_id _⟩
  have hss : ((s : ℤ) : ℚ) * ((s : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hO₁ := hO₀.pullback (p := proj (LineCover.isAddQuotientCoveringMap (f.comp j)))
    (LineCover.isAddQuotientCoveringMap (f.comp j)).isCoveringMap.isLocalHomeomorph
  obtain ⟨K₀, hK₀, -, hαK₀⟩ := H.support
  have hα₀ : ∀ i, pushCochain Φ (φ i) ∈ compactSupportCocycles univ 2 := fun i =>
    ⟨⟨K₀, hK₀, subset_univ _, hαK₀ i⟩, H.cocycle i⟩
  -- they extend to the covering of the whole
  obtain ⟨α, hα, hαK, hαd, hη, hαv⟩ := exists_dual_cocycles_of_isOpenEmbedding hj (f := f) hO
    (α₀ := fun i => ((s : ℤ) : ℚ) • pushCochain Φ (φ i))
    (l₀ := fun i => singularChainPush 2 Φ (c i))
    (fun i => by rw [map_smul, H.cocycle, smul_zero]) hK₀ (fun i => (hαK₀ i).smul _)
    fun i ω hω => by
      have hω' : ω ∈ cocyclesOn univ 2 := by
        rw [cocyclesOn_univ]
        exact hω
      rw [hs, pullbackOrientation_signedOrientation,
        cupPairing_signedOrientation hO₁ (by norm_num) s rfl hω' (Submodule.smul_mem _ _ (hα₀ i)),
        Oriented.cupPairing_smul_right hO₁ isOpen_univ rfl _ hω' (hα₀ i), ← mul_assoc, hss, one_mul,
        H.dual i ω hω]
  refine ⟨k, _, _, isCoverLagrangian_pushCochain (Φ := .id _) (d := 1)
    (LineCover.isAddQuotientCoveringMap f) (LineCover.isAddQuotientCoveringMap f) (fun _ => rfl)
    (fun k x => by rw [one_mul]; rfl) (LineCover.isTurnHeight_height f)
    (LineCover.isTurnHeight_height f) hO hα (fun i => ?_)
    (hK₀.image (LineCover.partMap j f).continuous) (subset_univ _) hαK hαd (fun i i' k => ?_)
    (b := fun i => (s : ℤ) • singularChainPush 2 j (b i)) (fun i => ?_) (fun i i' => ?_) ?_⟩
  · rw [singularChainBoundary_singularChainPush, H.cycle, map_zero]
  · rw [← singularChainPush_comp, LineCover.deck_comp_partMap, singularChainPush_comp, hαv,
      linearCombination_smul_cochain, H.isotropic, smul_zero]
    rw [singularChainBoundary_singularChainPush, H.cycle, map_zero]
  · rw [map_zsmul, singularChainBoundary_singularChainPush, hb, map_zero, smul_zero]
  · obtain ⟨η, hηK, hη⟩ := hη i
    have hb₀ : Bornology.IsBounded (LineCover.height (f.comp j) '' K₀) :=
      (hK₀.image (LineCover.height (f.comp j)).continuous).isBounded
    have h1 := transfer_singularCochainMap (LineCover.isAddQuotientCoveringMap f)
      (LineCover.isAddQuotientCoveringMap (f.comp j)) (g := j) (g' := LineCover.partMap j f)
      (fun _ => rfl) (fun _ _ => rfl) (α i)
    obtain ⟨Z, hZ⟩ := (LineCover.isTurnHeight_height (f.comp j)).exists_chain_transfer
      (LineCover.isAddQuotientCoveringMap (f.comp j)) hb₀ (b i')
    rw [map_zsmul, ← linearCombination_singularCochainMap_eq (R := ℚ), ← h1, hη,
      hZ _ (((hαK₀ i).smul _).add (hηK.singularCoboundary ℚ)), linearCombination_add_cochain,
      linearCombination_smul_cochain, ← hZ _ (hαK₀ i), ← hZ _ (hηK.singularCoboundary ℚ),
      ← (LineCover.isTurnHeight_height (f.comp j)).singularCoboundary_transfer _ hb₀ hηK,
      linearCombination_singularCoboundary_eq, hb, map_zero, add_zero,
      hθ.transfer_pushCochain hq (LineCover.isAddQuotientCoveringMap (f.comp j)) (fun _ => rfl) hΦ
        (hK.image θ.continuous).isBounded (hφK i), hφb, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, hss,
      one_mul]
  · exact hrank.trans hrk.le

end MixedLemmas.HalfSolvable
