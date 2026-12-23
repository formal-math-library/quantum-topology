/-
The thickened circle is a spin 4-manifold with the first homology of its boundary.
-/
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.SingularCohomology.TwoCocycleExact
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Canon.Lemmas.TopManifold.EuclideanEmbedding
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.TopManifold.Spin
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The thickened circle

The product `S¹ × D³` is a compact connected spin 4-manifold with boundary `S¹ × S²`: its interior
embeds in `ℝ⁴` and its cup squares are zero.  Its first homology is that of the boundary, and its
second homology vanishes.

## Main results

* `TopManifold.isSpinFourManifold_circle_prod_closedBall`: `S¹ × D³` is a spin 4-manifold.
* `TopManifold.range_circle_prod_sphere`: its boundary is `S¹ × S²`.
* `TopManifold.bijective_integralH1_circle_prod_sphere`: the first homology is that of the boundary.
-/

open CategoryTheory AlgebraicTopology Metric Topology Set SingularHomology

noncomputable section

namespace TopManifold

/-- The thickened circle `S¹ × D³` is orientable: its interior embeds in `ℝ⁴`. -/
theorem nonempty_orientation_circle_prod_closedBall :
    Nonempty (Orientation 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨p⟩ : Nonempty (Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ)) :=
    ⟨((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd ℂ).symm⟩
  obtain ⟨e₃⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  obtain ⟨e₄⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  have hp : IsOpenEmbedding fun u : Circle × ℝ => (p u : ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp p.isOpenEmbedding
  refine nonempty_orientation_of_isOpenEmbedding_euclidean
    (fun x => e₄ ((p (x.1.1, (e₃ (x.1.2 : EuclideanSpace ℝ (Fin 3))).1) : ℂ),
      (e₃ (x.1.2 : EuclideanSpace ℝ (Fin 3))).2)) ?_
  have hval : IsOpenEmbedding fun x : ↥(manifoldInterior 4
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) =>
      (x.1.1, (x.1.2 : EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨(IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_univ.prod (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 1))
    ext ⟨u, v⟩
    refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hx
      have hne : x.1 ∉ boundary 4 _ := x.2
      rw [boundary_circle_prod_closedBall] at hne
      exact ⟨trivial, mem_ball_zero_iff.2
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2.2) hne)⟩
    · refine ⟨⟨(u, ⟨v, ball_subset_closedBall h.2⟩), fun hb => ?_⟩, rfl⟩
      rw [boundary_circle_prod_closedBall] at hb
      exact (mem_ball_zero_iff.1 h.2).ne hb
  have hsplit : IsOpenEmbedding fun y : Circle × EuclideanSpace ℝ (Fin 3) =>
      ((y.1, (e₃ y.2).1), (e₃ y.2).2) :=
    ((Homeomorph.refl Circle).prodCongr e₃.toHomeomorph |>.trans
      (Homeomorph.prodAssoc Circle ℝ ℂ).symm).isOpenEmbedding
  exact e₄.toHomeomorph.isOpenEmbedding.comp
    ((hp.prodMap IsOpenEmbedding.id).comp (hsplit.comp hval))

/-- The projection of `S¹ × D³` to the circle is a homotopy equivalence. -/
theorem exists_homotopyEquiv_circle_prod_closedBall :
    ∃ h : ContinuousMap.HomotopyEquiv
        (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) Circle,
      h.toFun = ContinuousMap.fst := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact ⟨((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    (ContractibleSpace.hequiv_unit (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).some).trans
    (Homeomorph.prodPUnit Circle).toHomotopyEquiv, rfl⟩

/-- The thickened circle `S¹ × D³` is a spin 4-manifold. -/
theorem isSpinFourManifold_circle_prod_closedBall :
    IsSpinFourManifold (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨(isTopologicalManifold_closedBall.prod (k := 3) (m := 1)
    exists_chart_circle).of_homeomorph (Homeomorph.prodComm _ _), inferInstance,
    nonempty_orientation_circle_prod_closedBall, fun φ hφ => ?_⟩
  obtain ⟨hC, -⟩ := exists_homotopyEquiv_circle_prod_closedBall
  have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
  have h2 : Subsingleton ((singularChainsOver (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 2) :=
    have := subsingleton_singularHomology_sphere (M := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (k := 2) (d := 1) two_ne_zero (by omega)
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) 2
      (hC.trans (Circle.homeomorphEuclideanSphere).toHomotopyEquiv)).toEquiv.subsingleton
  have : Module.Projective (ZMod 2) ((singularChainsOver (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 1) :=
    Module.Projective.of_free
  obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_homology_two (ZMod 2)
    (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (ZMod 2) h2 hφ.2
  have hφ' : φ ∈ relativeCoboundaries (ZMod 2)
      (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (ZMod 2) (∅ : Set _) 2 := by
    refine mem_relativeCoboundaries_succ_iff.2 ⟨ψ, ?_, hψ⟩
    rw [mem_relativeCochains_iff_forall]
    exact fun σ hσ => (hσ (Classical.arbitrary _)).elim
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left
    (LinearMap.mul (ZMod 2) (ZMod 2)) hφ' hφ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩

/-- The boundary of `S¹ × D³` is `S¹ × S²`. -/
theorem range_circle_prod_sphere :
    Set.range ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall)) =
      boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [boundary_circle_prod_closedBall]
  ext ⟨u, v⟩
  exact ⟨fun ⟨q, hq⟩ => hq ▸ mem_sphere_zero_iff_norm.1 q.2.2,
    fun h => ⟨(u, ⟨v, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩⟩

/-- The first homology of `S¹ × D³` is that of its boundary. -/
theorem bijective_integralH1_circle_prod_sphere :
    Function.Bijective (integralH1.map ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall))) := by
  obtain ⟨hC, hCfun⟩ := exists_homotopyEquiv_circle_prod_closedBall
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let s : C(Circle, Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun u => (u, p), by fun_prop⟩
  let q : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle) := ContinuousMap.fst
  have hqs : q.comp s = ContinuousMap.id Circle := rfl
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hs : Function.Surjective (integralH1.map s) := by
    intro x
    obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective
      (X := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ψ := ULift.moduleEquiv) ((1 : Circle), p) x
    obtain ⟨l, hl⟩ := Quotient.exists_rep (FundamentalGroup.toPath (Additive.toMul γ))
    let l₁ : Path (1 : Circle) 1 := l.map continuous_fst
    have h1 : l.Homotopic (l₁.prod (Path.refl p)) := by
      have h2 : (l₁.prod (l.map continuous_snd)).Homotopic (l₁.prod (Path.refl p)) :=
        ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl l₁)
          (SimplyConnectedSpace.paths_homotopic (l.map continuous_snd) (Path.refl p)).some⟩
      exact h2
    have hγ : γ = Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (l₁.prod (Path.refl p)))) := by
      rw [show Path.Homotopic.Quotient.mk (l₁.prod (Path.refl p)) =
        Path.Homotopic.Quotient.mk l from Quotient.sound h1.symm]
      show γ = Additive.ofMul (FundamentalGroup.fromPath ⟦l⟧)
      rw [hl]
      rfl
    rw [hγ]
    exact integralH1.loopClass_mem_range_map
      (isEmbedding_prodMkLeft p) _ fun t => ⟨l₁ t, rfl⟩
  have hq : Function.Bijective (integralH1.map q) := by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, hqs, integralH1.map_id] at h
      exact congrArg _ h
    · exact integralH1.surjective_map_of_comp_homotopic_id (g := s) (hqs ▸ .refl _)
  have hb : Function.Bijective (integralH1.map hC.toFun) :=
    (singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 hC).bijective
  refine (Function.Bijective.of_comp_iff' hb _).1 ?_
  have hc : hC.toFun.comp ((ContinuousMap.id Circle).prodMap
      (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (t := closedBall 0 1) sphere_subset_closedBall)) = q := by
    rw [hCfun]
    rfl
  rw [← hc, integralH1.map_comp] at hq
  exact hq

/-- The second homology of `S¹ × D³` vanishes. -/
theorem subsingleton_integralH2_circle_prod_closedBall :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  have := subsingleton_singularHomology_circle (n := 2) le_rfl
  have ⟨hC, _⟩ := exists_homotopyEquiv_circle_prod_closedBall
  (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    hC).toEquiv.subsingleton

end TopManifold
