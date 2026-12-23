/-
The cap of the zero surgery along a lifted knot, with every input of the cap step.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.TopologicalTheories.CG.Assembly.SurgeryDegree
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.Degree
import Canon.Lemmas.TopologicalTheories.CG.CapModel.CapCover
import Canon.Lemmas.TopologicalTheories.CG.CapModel.DegreeDetects
import Canon.Lemmas.TopologicalTheories.CG.CapModel.FiniteCover
import Canon.Lemmas.TopologicalTheories.CG.CapModel.InteriorHomology
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Proofs.Filling
import Canon.Lemmas.TopologicalTheories.CG.CapPiece.Span
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.RationalSpan
import Canon.Lemmas.TopologicalTheories.CG.PieceP.BoundaryLift
import Canon.Lemmas.Knot.HalfSolvable.Exterior

/-!
# The cap side

The zero surgery `N` along the lift of a knot to its cyclic cover of prime power degree bounds a
cap: the cyclic cover of a filling of the zero surgery on the knot by the winding of the phase.
The degree of the cover reads the given degree on the loops of `N` and detects the first homology
up to torsion, so the cap has everything the cap step and the anchor ask for.

## Main results

* `FarTopology.CG.exists_phaseWinding`: the winding on a filling of the zero surgery.
* `FarTopology.CG.exists_capBounding`: the cap with its degree.
* `FarTopology.CG.exists_capSide`: the cap side.
-/

open Set Function Metric Topology CategoryTheory AlgebraicTopology SingularHomology TopManifold
open TopManifold.IsRhoInvariant SingularSimplex CassonGordon CyclicCovering Polynomial
open Knot.CassonGordon (exists_cocycle_chainClass IsCocycleCover chainClass_ofPath
  singularChainBoundary_ofPath)
open Knot.IsZeroSurgeryOfLift (chainClass chainImage)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} {W : Type} [TopologicalSpace W]

/-- **The winding on a filling.**  A filling of the zero surgery which is bijective on first
homology and has that of the circle carries an integral cocycle which is, on the loops of the
surgery, the winding of the phase and detects the first homology. -/
theorem exists_phaseWinding (T : Tube K) {i : C(T.ZeroSurgerySpace, W)}
    (hi : Bijective (integralH1.map i)) (hH : Nonempty (integralH1 W ≃ₗ[ℤ] ℤ))
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2) :
    ∃ (aW : singularCochain W ℤ 1) (ψ : integralH1 W →+ ℤ) (z : integralH1 T.ZeroSurgerySpace),
      aW ∈ singularCocyclesB ℤ W ℤ 1 ∧ Bijective ψ ∧
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U z) = 1 ∧
      (∀ c, singularChainBoundary W 1 c = 0 →
        Finsupp.linearCombination ℤ aW c = ψ (chainClass c)) ∧
      ∀ (y : T.ZeroSurgerySpace) (γ : Path y y), aW (ofPath (γ.map i.continuous)) =
        Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
          (integralH1.map U (chainClass (Finsupp.single (ofPath γ) 1))) := by
  obtain ⟨e⟩ := hH
  let Γ : C(Circle, T.ZeroSurgerySpace) :=
    ⟨fun v => T.newTorus (⟨0, mem_closedBall_self zero_le_one⟩, v),
      T.newTorus.continuous.comp (by fun_prop)⟩
  have hz : Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
      (integralH1.map U (integralH1.map Γ integralH1.circleGenerator)) = 1 := by
    rw [← LinearMap.comp_apply, ← integralH1.map_comp,
      circleHomologyOneEquiv_map_circleGenerator,
      show U.comp Γ = ContinuousMap.id Circle from ContinuousMap.ext fun v => hU _,
      Circle.degree_id]
  let em := (LinearEquiv.ofBijective _ hi).trans e
  let ψ₀ : integralH1 T.ZeroSurgerySpace →+ ℤ :=
    ((Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.comp
      (integralH1.map U)).toAddMonoidHom
  have hψ₀ : Bijective ψ₀ := by
    refine ⟨(injective_iff_map_eq_zero ψ₀).2 fun x hx => ?_, fun k =>
      ⟨k • integralH1.map Γ integralH1.circleGenerator, by
        rw [map_zsmul, show ψ₀ (integralH1.map Γ integralH1.circleGenerator) = 1 from hz,
          smul_eq_mul, mul_one]⟩⟩
    set g := em.symm 1
    have hx' : ∀ y, y = em y • g := fun y => em.injective (by simp [g])
    have hg : ψ₀ g ≠ 0 := fun h0 => one_ne_zero (α := ℤ) (by
      refine hz.symm.trans ?_
      show ψ₀ (integralH1.map Γ integralH1.circleGenerator) = 0
      rw [hx' (integralH1.map Γ integralH1.circleGenerator), map_zsmul, h0, smul_zero])
    rw [hx' x, map_zsmul, smul_eq_mul] at hx
    rw [hx' x, (mul_eq_zero.1 hx).resolve_right hg, zero_smul]
  let ψ : integralH1 W →+ ℤ :=
    ψ₀.comp (LinearEquiv.ofBijective _ hi).symm.toLinearMap.toAddMonoidHom
  obtain ⟨aW, haW, hread⟩ := exists_cocycle_chainClass ψ
  refine ⟨aW, ψ, _, haW, hψ₀.comp (LinearEquiv.ofBijective _ hi).symm.bijective, hz, hread,
    fun y γ => ?_⟩
  have h := hread _ (singularChainBoundary_ofPath (γ.map i.continuous))
  rw [Finsupp.linearCombination_single, one_smul] at h
  refine h.trans (congrArg ψ₀ ((LinearEquiv.ofBijective _ hi).symm_apply_eq.2 ?_))
  rw [chainClass_ofPath, chainClass_ofPath]
  exact Knot.CassonGordon.loopClass_path_map i γ

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃} {oN : Manifold.Orientation (𝓡 3) N}
  {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N} {d : integralH1 N →+ ℤ}

/-- The zero surgery along a lift is compact. -/
theorem compactSpace_of_isLiftMeridian
    (hN : IsLiftMeridian K o p oN f μ) : CompactSpace N := by
  obtain ⟨-, ν, ψ, γ, -, hψ, -⟩ := hN
  exact hψ.2.1

/-- **The cap.**  The zero surgery along the lift bounds a compact connected oriented 4-manifold
with a cocycle which reads the degree on its loops and detects the first homology of the manifold
up to torsion. -/
theorem exists_capBounding (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hn : IsPrimePow n)
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ) (hd : d μ = 1) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (iC : C(N, C)) (aC : singularCochain C ℤ 1),
      IsTopologicalManifold 4 C ∧ Nonempty (TopManifold.Orientation 4 C) ∧ IsEmbedding iC ∧
      range iC = boundary 4 C ∧ aC ∈ singularCocyclesB ℤ C ℤ 1 ∧
      (∀ (x : N) (γ : Path x x),
        d (chainClass (Finsupp.single (ofPath γ) 1)) = aC (singularSimplexMap 1 iC (ofPath γ))) ∧
      ∀ c : (chainD C 0).ker, Finsupp.linearCombination ℤ aC (finiteChain C 1 c.1) = 0 →
        ∃ m : ℤ, m ≠ 0 ∧ m • classHom C 0 c = 0 := by
  obtain ⟨q, k, hq, -, rfl⟩ := id hn
  have : Fact q.Prime := ⟨hq.nat_prime⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.nat_prime.ne_zero⟩
  obtain ⟨W, _, i, hWc, hW, hWconn, ⟨μW⟩, hie, hib, hi, hH, -⟩ := exists_capFilling hT
  obtain ⟨U, Θ, π, φ, hU, -, -, hπ, hroot, hinj, hsurj, -, hunit⟩ :=
    exists_boundaryCover T hT ho (NeZero.ne _) hc hN
  obtain ⟨-, -, -, -, -, hfin⟩ := hc.isRationalHomologySphere hn
  have : Finite (integralH1 M) := hfin
  obtain ⟨ε, hε, hεd⟩ := exists_sign_degree_eq hc hN (U := U) (π := π) hroot hunit hd
  obtain ⟨aW, ψ, z, haW, hψ, hz, hread, hloop⟩ := exists_phaseWinding T hi hH hU
  have hW2 := hW.t2Space
  have := hW.locallyPathConnectedSpace
  have hWp : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hWconn
  have hXm : ∀ x : W, ∃ (S : Set (EuclideanSpace ℝ (Fin 4))), Convex ℝ S ∧
      ∃ Φ : OpenPartialHomeomorph W S, x ∈ Φ.source := fun x => by
    obtain ⟨Φ, hΦ⟩ := hW.exists_halfSpace_chart x
    exact ⟨{y | 0 ≤ y 0}, convex_halfSpace_ge
      ((EuclideanSpace.proj (0 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).isLinear) 0, Φ, hΦ⟩
  obtain ⟨D⟩ := nonempty_degreeCover (n := q ^ k) hXm haW
  have hfinD : ∀ x, Finite (D.proj ⁻¹' {x}) := fun x =>
    Nat.finite_of_card_ne_zero (by rw [D.card_fiber]; exact NeZero.ne _)
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  have := (IsLiftMeridian.exists_surjective_fundamentalGroup hc hN).1
  have : CompactSpace N := compactSpace_of_isLiftMeridian hN
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ι, hι, hιr, -, hιd⟩ := D.exists_boundaryLift haW hie.injective hloop hz hπ hroot hinj
    hsurj (d := d) (ε := ε) fun x => (hεd x).2
  have hDc : PathConnectedSpace D.E := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Path (Classical.arbitrary T.ZeroSurgerySpace) _,
        aW (ofPath (γ.map i.continuous)) = 1 := by
      obtain ⟨c, hc'⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ)
        (Classical.arbitrary T.ZeroSurgerySpace) z
      induction c using Additive.rec with | ofMul c =>
      induction c using Quotient.inductionOn with | h γ =>
      refine ⟨γ, ?_⟩
      rw [hloop, chainClass_ofPath]
      erw [hc']
      exact hz
    exact D.pathConnectedSpace haW (γ.map i.continuous) hγ
  have hC := isTopologicalManifold_of_isCoveringMap hW D.isCoveringMap hfinD
  obtain ⟨μC⟩ := nonempty_orientation_of_isCoveringMap hW D.isCoveringMap hfinD μW
  refine ⟨D.E, D.topE, hC.t2Space, compactSpace_of_finite_fibres D.isCoveringMap hfinD,
    inferInstance, ι, ε • D.degree, hC, ⟨μC⟩, hι, ?_,
    (singularCocyclesB ℤ D.E ℤ 1).smul_mem ε D.degree_mem, fun x γ => ?_, fun c h0 => ?_⟩
  · rw [hιr, hib, boundary_eq_preimage_of_isCoveringMap D.isCoveringMap]
  · have h := hιd x γ
    show _ = ε * D.degree _
    rw [show singularSimplexMap 1 ι (ofPath γ) = ofPath (γ.map ι.continuous) from
        ext_toMap fun s => by
          rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
          rfl, h, ← mul_assoc, Int.isUnit_mul_self hε, one_mul]
  · refine D.exists_zsmul_classHom_eq_zero hW haW rfl ψ hψ hread c ?_
    rw [linearCombination_smul_cochain] at h0
    exact (smul_eq_zero.1 h0).resolve_left hε.ne_zero

/-- **The cap side.**  The cap of the zero surgery along the lift, its orientation, its infinite
cyclic covering with cocycles with compact support of nonsingular Gram matrix of translates at
one, and the span of the second homology of the covering. -/
theorem exists_capSide (T : Tube K) (hT : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hn : IsPrimePow n)
    (hc : IsSmoothCyclicBranchedCover n K o p) (hN : IsLiftMeridian K o p oN f μ) (hd : d μ = 1)
    {zN : singularChain N 3} (hzN : Manifold.IsFundamentalCycle oN zN) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : T2Space C) (_ : CompactSpace C) (iC : C(N, C))
      (zC bC : singularChain C 4) (aC : singularCochain C ℤ 1),
      IsTopologicalManifold 4 C ∧ IsEmbedding iC ∧ range iC = boundary 4 C ∧
      IsRelativeFundamentalCycle zC ∧ bC ∈ singularChainsIn C (boundary 4 C) 4 ∧
      singularChainBoundary C 4 zC = singularChainPush 3 iC zN + singularChainBoundary C 4 bC ∧
      aC ∈ singularCocyclesB ℤ C ℤ 1 ∧
      (∀ (x : N) (γ : Path x x),
        d (chainClass (Finsupp.single (ofPath γ) 1)) = aC (singularSimplexMap 1 iC (ofPath γ))) ∧
      (∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
        Finsupp.linearCombination ℤ aC (singularChainPush 1 iC c) = 0 →
          ∃ k : ℤ, k ≠ 0 ∧ ∃ w, k • c = singularChainBoundary N 2 w) ∧
      ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (pC : C(E, ↥(range iC)ᶜ))
        (hE : IsAddQuotientCoveringMap pC ℤ) (bE : E → ℤ),
        IsCocycleCover
          (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e)) pC bE ∧
        (∀ (j : ℤ) e, bE (j +ᵥ e) = j + bE e) ∧
        ∃ (OC : singularChain ↥(range iC)ᶜ 4 → ↥(range iC)ᶜ → Prop) (nC : ℕ)
          (φC : Fin nC → singularCochain E ℚ 2),
          IsOrientation OC ∧
          (∀ c w, OC c w → HomologousRel {(w : C)}ᶜ
            (singularChainPush 4 (subsetInclusion (range iC)ᶜ) c) (-zC)) ∧
          (∀ l, φC l ∈ compactSupportCocycles (univ : Set E) 2) ∧
          ((Anchor.deckGram hE (pullbackOrientation pC OC) φC).map
            (Knot.CassonGordon.evalUnit 1)).det ≠ 0 ∧
          (∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hE 1) k)) ∧
          (∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m •
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
                (TopCat.ofHom (proj hE))).hom x = 0) ∧
          (∀ y : Fin (nC + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range iC)ᶜ),
            ∃ c : Fin (nC + 1) → ℤ, c ≠ 0 ∧ ∑ l, c l • y l = 0) ∧
          ∃ dC ≤ nC, ∃ (FC : ℤ[X]) (cC : Fin dC → ((singularHomologyFunctor (ModuleCat.{0} ℤ)
              2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
            FC.eval 1 ≠ 0 ∧
              ∀ x, aeval (shiftHom (deck hE 1) 2) FC x ∈ translateSpan hE cC := by
  obtain ⟨C, _, _, _, _, iC, aC, hC, ⟨μC⟩, hiC, hib, haC, hdC, hC₁⟩ :=
    exists_capBounding T hT ho hn hc hN hd
  have := (IsLiftMeridian.exists_surjective_fundamentalGroup hc hN).1
  obtain ⟨zC, bC, hzC, hbC, heC, OC, hOC, hOCz, E, tE, aE, pC, bE, hE, hb, hbt⟩ :=
    exists_capCover hC μC hiC hib hzN haC
  have hN₁ := exists_zsmul_eq_boundary_of_degree_eq_zero hn hc hN hd haC hdC
  obtain ⟨nC, φC, hφ, hdet, hfg, h₁, h₂⟩ :=
    exists_capHomology hC hiC hib haC hC₁ hN₁ hOC hE hb
  obtain ⟨dC, hdle, g, hg⟩ := exists_rationalSpan h₂
  obtain ⟨FC, cC, hFC, hcC⟩ := exists_translateSpan_of_rational hE hfg h₁ g hg
  exact ⟨C, inferInstance, inferInstance, inferInstance, iC, zC, bC, aC, hC, hiC, hib, hzC, hbC,
    heC, haC, hdC, hN₁, E, tE, aE, pC, hE, bE, hb, hbt, OC, nC, φC, hOC, hOCz, hφ, hdet, hfg, h₁,
    h₂, dC, hdle, FC, cC, hFC, hcC⟩

end FarTopology.CG

end
