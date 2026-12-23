/-
The homology of the interior of a capping manifold and of its infinite cyclic covering.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Finite
import Canon.Lemmas.TopologicalTheories.CG.CapModel.CompactClasses
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CompactComplement
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# The homology of a capped interior

Let `C` be a compact manifold, `a` an integral cocycle of degree one on it that is zero on a cycle
only if a multiple of the cycle bounds, and `p : E → P` the infinite cyclic covering given by `a`
of the interior `P`.  The homology of `E` is finitely generated over the shifts, that of `P` has
finite rank, and the first homology of `E` projects to torsion.  If the boundary has the same
property, its classes that vanish in `C` have finite order, so in dimension four the covering has
cocycles with compact support with a nonsingular Gram matrix of translates.

## Main results

* `FarTopology.CG.isShiftFG_top_interior`: finite generation over the shifts.
* `FarTopology.CG.exists_dependent_interior`: the rank is finite.
* `FarTopology.CG.exists_zsmul_proj_eq_zero`: degree one projects to torsion.
* `FarTopology.CG.exists_capHomology`: all the homological clauses of the cap.
-/

open Set Function Topology CategoryTheory AlgebraicTopology SingularSimplex TopManifold Module
open CassonGordon CyclicCovering SingularHomology
open scoped Simplicial
open Knot.CassonGordon (IsCocycleCover)

noncomputable section

namespace FarTopology.CG

variable {n : ℕ} [NeZero n] {N C E : Type} [TopologicalSpace N] [TopologicalSpace C]
  [CompactSpace C] [TopologicalSpace E] {i : C(N, C)}

/-- A covering of the interior of a compact manifold has homology finitely generated over the
shifts. -/
theorem isShiftFG_top_interior [AddAction ℤ E] (hC : IsTopologicalManifold n C)
    (hib : range i = boundary n C) {p : E → ↥(range i)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ)
    (k : ℕ) :
    (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k) := by
  have hbd : IsClosed (boundary n C) :=
    isClosed_boundary_of_forall_exists_chart fun x => hC.exists_halfSpace_chart x
  have he : (range i)ᶜ = (∅ ∪ boundary n C : Set C)ᶜ := by rw [empty_union, hib]
  refine isShiftFG_top_of_isProperSubmanifold_boundary (m := 0) hC
    (isProperSubmanifold_empty (Nat.zero_le n)) hbd (r := Homeomorph.setCongr he)
    (Homeomorph.setCongr he).isCoveringMap (fun y => ?_) hp k
  exact ((Set.finite_singleton _).preimage (Homeomorph.setCongr he).injective.injOn)

/-- **The rank of the interior is finite.** -/
theorem exists_dependent_interior (hC : IsTopologicalManifold n C)
    (hib : range i = boundary n C) (k : ℕ) :
    ∃ b : ℕ, ∀ y : Fin (b + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range i)ᶜ),
      ∃ c : Fin (b + 1) → ℤ, c ≠ 0 ∧ ∑ l, c l • y l = 0 := by
  classical
  rw [hib]
  have := finite_homology_interior hC k
  let H := ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(boundary n C)ᶜ)
  refine ⟨finrank ℤ H, fun y => ?_⟩
  let e := singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
    (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm k ↥(boundary n C)ᶜ
  have hdep : ¬ LinearIndependent ℤ (e ∘ y) := fun hli => by
    have h := hli.fintype_card_le_finrank
    simp [H] at h
  obtain ⟨c, hc, l, hl⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨c, fun h0 => hl (congrFun h0 l), e.injective ?_⟩
  rw [map_sum, map_zero, ← hc]
  exact Finset.sum_congr rfl fun l _ => (map_zsmul e _ _).trans (int_smul_eq_zsmul _ _ _).symm

/-- A cycle of a covering has value zero under the cocycle of the covering. -/
theorem linearCombination_chainPush_eq_zero {X : Type} [TopologicalSpace X]
    {a : singularCochain X ℤ 1} {q : C(E, X)} {b : E → ℤ}
    (hq : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      b (toMap e (stdSimplex.vertex 0)) + a (singularSimplexMap 1 q e) =
        b (toMap e (stdSimplex.vertex 1))) (c : (chainD E 0).ker) :
    Finsupp.linearCombination ℤ a (finiteChain X 1 (chainPush q 1 c.1)) = 0 := by
  let η : singularCochain E ℤ 0 := fun σ => b (toMap σ (stdSimplex.vertex 0))
  have hη : singularCochainMap ℤ ℤ 1 q a = singularCoboundary ℤ E ℤ 0 η := by
    funext e
    rw [singularCoboundary_zero_apply]
    show a (singularSimplexMap 1 q e) = _
    simp only [η, toMap_δ_apply, stdSimplex.map_vertex]
    exact eq_sub_of_add_eq' (hq e)
  rw [← singularChainPush_finiteChain, ← linearCombination_singularCochainMap_eq (R := ℤ), hη,
    linearCombination_singularCoboundary_eq, singularChainBoundary_finiteChain,
    AddMonoidHom.mem_ker.1 c.2, map_zero, map_zero]

variable [AddAction ℤ E] {a : singularCochain C ℤ 1}

/-- **Degree one of the covering projects to torsion**, if the degree detects the first homology
of the manifold up to torsion. -/
theorem exists_zsmul_proj_eq_zero (hC : IsTopologicalManifold n C)
    (hib : range i = boundary n C)
    (hC₁ : ∀ c : (chainD C 0).ker, Finsupp.linearCombination ℤ a (finiteChain C 1 c.1) = 0 →
      ∃ m : ℤ, m ≠ 0 ∧ m • classHom C 0 c = 0)
    {p : C(E, ↥(range i)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ℤ}
    (hb : IsCocycleCover
      (fun e => a (singularSimplexMap 1 (subsetInclusion (range i)ᶜ) e))
      p b)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) :
    ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0 := by
  let v : C(↥(range i)ᶜ, C) := subsetInclusion _
  obtain ⟨c, rfl⟩ := classHom_surjective 0 x
  have hcy : chainPush (v.comp p) 1 c.1 ∈ (chainD C 0).ker := by
    rw [AddMonoidHom.mem_ker, ← chainPush_chainD, AddMonoidHom.mem_ker.1 c.2, map_zero]
  obtain ⟨m, hm, hm0⟩ := hC₁ ⟨_, hcy⟩ (linearCombination_chainPush_eq_zero
    (q := v.comp p) (fun e => by
      rw [Knot.CassonGordon.singularSimplexMap_comp]
      exact hb.edge e) c)
  refine ⟨m, hm, ?_⟩
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_boundary_compl hC
  let T := Homeomorph.setCongr (congrArg compl hib)
  let u : C(↥(range i)ᶜ, ↥(boundary n C)ᶜ) := ⟨T, T.continuous⟩
  let u' : C(↥(boundary n C)ᶜ, ↥(range i)ᶜ) := ⟨T.symm, T.symm.continuous⟩
  let w : C(↥(range i)ᶜ, C) := h.toFun.comp u
  have hwv : w = v := by
    ext z
    simp only [w, hh]
    rfl
  let g : C(C, ↥(range i)ᶜ) := u'.comp h.invFun
  have hg : (g.comp v).Homotopic (ContinuousMap.id _) := by
    rw [← hwv, show ContinuousMap.id ↥(range i)ᶜ = u'.comp ((ContinuousMap.id _).comp u) from
      ContinuousMap.ext fun z => (T.symm_apply_apply z).symm]
    exact (ContinuousMap.Homotopic.refl u').comp (h.left_inv.comp (ContinuousMap.Homotopic.refl u))
  have key := classHom_chainPush (v.comp p) 0 c hcy
  rw [← key, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hm0
  have hid := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ) 1
    (f := TopCat.ofHom (g.comp v)) (g := TopCat.ofHom (ContinuousMap.id _)) hg
  have h0 := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom hm0
  rw [map_zero, map_zsmul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
    ← TopCat.ofHom_comp, hid, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply] at h0
  exact h0

omit [CompactSpace C] [TopologicalSpace E] [AddAction ℤ E] in
/-- If the degree read through the map detects the first homology of the source up to torsion,
the kernel of the map on first homology is torsion. -/
theorem isOfFinAddOrder_of_degree_detects (ha : a ∈ singularCocyclesB ℤ C ℤ 1)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      Finsupp.linearCombination ℤ a (singularChainPush 1 i c) = 0 →
        ∃ k : ℤ, k ≠ 0 ∧ ∃ w, k • c = singularChainBoundary N 2 w)
    {x : integralH1 N}
    (hx : integralH1.map i x = 0) : IsOfFinAddOrder x := by
  obtain ⟨β, hβ⟩ := Knot.CassonGordon.exists_hom_chainClass ha
  obtain ⟨c₀, hc₀, rfl⟩ := exists_cycleClass ℤ 1 x
  obtain ⟨c, rfl⟩ := (singularChainLinearEquivFinsupp ℤ N 1).symm.surjective c₀
  have hcy : singularChainBoundary N 1 c = 0 := by
    obtain ⟨d, rfl⟩ := (singularChainLinearEquivFinsupp ℤ N 1).surjective c
    rw [LinearEquiv.symm_apply_apply] at hc₀
    exact (singularChainBoundary_finiteChain 0 d).trans
      (by rw [show chainD N 0 d = 0 from (isCycle_succ_iff ℤ 0 d).1 hc₀, map_zero])
  obtain ⟨k, hk, w, hw⟩ := hN c hcy (by
    refine (hβ _ (by rw [singularChainBoundary_singularChainPush, hcy, map_zero])).symm.trans ?_
    exact (congrArg β ((Knot.CassonGordon.map_chainClass_eq i hcy).symm.trans hx)).trans
      (map_zero β))
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, hk, ?_⟩
  have h1 := (cycleClass_zsmul (singularChainComplexB ℤ N) 1 k _
    (isCycle_singularChainLinearEquivFinsupp_symm c hcy)).2
  refine h1.symm.trans ?_
  have h2 := (cycleClass_symm_eq_iff (k • c) (0 : singularChain N 1)
    (by rw [map_zsmul, hcy, smul_zero]) (map_zero _)).2 ⟨w, by rw [sub_zero, hw]⟩
  rw [map_zsmul, map_zero, cycleClass_zero ℤ (K := singularChainComplexB ℤ N) 1] at h2
  exact h2

/-- **The homological clauses of the cap.** -/
theorem exists_capHomology {C : Type} [TopologicalSpace C] [CompactSpace C] {i : C(N, C)}
    (hC : IsTopologicalManifold 4 C) (he : IsEmbedding i) (hib : range i = boundary 4 C)
    {a : singularCochain C ℤ 1} (ha : a ∈ singularCocyclesB ℤ C ℤ 1)
    (hC₁ : ∀ c : (chainD C 0).ker, Finsupp.linearCombination ℤ a (finiteChain C 1 c.1) = 0 →
      ∃ m : ℤ, m ≠ 0 ∧ m • classHom C 0 c = 0)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      Finsupp.linearCombination ℤ a (singularChainPush 1 i c) = 0 →
        ∃ k : ℤ, k ≠ 0 ∧ ∃ w, k • c = singularChainBoundary N 2 w)
    {OP : singularChain ↥(range i)ᶜ 4 → ↥(range i)ᶜ → Prop} (hOP : IsOrientation OP)
    {p : C(E, ↥(range i)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ℤ}
    (hb : IsCocycleCover (fun e => a (singularSimplexMap 1 (subsetInclusion (range i)ᶜ) e)) p b) :
    ∃ (d : ℕ) (φ : Fin d → singularCochain E ℚ 2),
      (∀ l, φ l ∈ compactSupportCocycles (univ : Set E) 2) ∧
      ((Anchor.deckGram hp (pullbackOrientation p OP) φ).map
        (Knot.CassonGordon.evalUnit 1)).det ≠ 0 ∧
      (∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k)) ∧
      (∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0) ∧
      ∀ y : Fin (d + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range i)ᶜ),
        ∃ c : Fin (d + 1) → ℤ, c ≠ 0 ∧ ∑ l, c l • y l = 0 := by
  have hfg := isShiftFG_top_interior hC hib hp
  have h₁ := exists_zsmul_proj_eq_zero hC hib hC₁ hp hb
  obtain ⟨r, h₂⟩ := exists_dependent_interior hC hib 2
  obtain ⟨d, -, hd, φ, hφ, hdet⟩ := exists_capGram_of_boundary hC he hib
    (fun _ hx => isOfFinAddOrder_of_degree_detects ha hN hx) hOP hp hfg h₁ h₂
  exact ⟨d, φ, hφ, hdet, hfg, h₁, hd⟩

end FarTopology.CG

end
