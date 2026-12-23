import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalGenerator
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCycleList
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral cycles that span the homology of a manifold up to torsion

A space with finitely generated first homology has cycles with dual integral cocycles that
generate it up to torsion; in a locally path connected space every chain of points is homologous
to a combination of points chosen in the components; on a closed oriented manifold the parts of a
fundamental cycle over the components are free and generate the cycles of top degree.

## Main results

* `Canon.exists_dualCocycles`
* `Canon.exists_sum_pointChain_add_boundary`, `Canon.eq_zero_of_sum_pointChain_eq_boundary`
* `Canon.IsFundamentalCycle.exists_sum_chainPart_add_boundary`,
  `Canon.IsFundamentalCycle.eq_zero_of_sum_chainPart_eq_boundary`
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

section Space

/-- A finitely generated abelian group has elements with dual functionals that generate it up to
torsion. -/
private lemma exists_dual_generators (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (b : ℕ) (u : Fin b → G) (φ : Fin b → G →+ ℤ),
      (∀ i j, φ j (u i) = if i = j then 1 else 0) ∧
      ∀ x, ∃ (N : ℤ) (k : Fin b → ℤ), N ≠ 0 ∧ N • x = ∑ i, k i • u i := by
  classical
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  let T := Submodule.torsion ℤ G
  let e := Module.finBasis ℤ (G ⧸ T)
  choose u hu using fun i => T.mkQ_surjective (e i)
  refine ⟨_, u, fun j => (e.coord j ∘ₗ T.mkQ).toAddMonoidHom, fun i j => ?_, fun x => ?_⟩
  · show e.coord j (T.mkQ (u i)) = _
    rw [hu, Basis.coord_apply, e.repr_self, Finsupp.single_apply]
  · have h0 : T.mkQ (x - ∑ i, e.repr (T.mkQ x) i • u i) = 0 := by
      simp only [map_sub, map_sum, map_zsmul, hu, e.sum_repr, sub_self]
    obtain ⟨⟨N, hN⟩, e0⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
    refine ⟨N, fun i => N * e.repr (T.mkQ x) i, nonZeroDivisors.ne_zero hN, ?_⟩
    rw [Submonoid.mk_smul, smul_sub, sub_eq_zero] at e0
    rw [e0, Finset.smul_sum]
    simp only [smul_smul]

variable {X : Type} [TopologicalSpace X]

/-- A space with finitely generated first homology has cycles generating it up to torsion, with
dual integral cocycles. -/
theorem exists_dualCocycles [AddGroup.FG (singularHomology 1 X)] :
    ∃ (b : ℕ) (h : Fin b → singularChains X 1) (f : Fin b → SingularSimplex X 1 → ℤ),
      IsDualCocycles h f ∧ (∀ i, singularBoundary X 0 (h i) = 0) ∧
      ∀ z : singularChains X 1, singularBoundary X 0 z = 0 → ∃ (N : ℤ) (k : Fin b → ℤ)
        (w : singularChains X 2), N ≠ 0 ∧ N • z = ∑ i, k i • h i + singularBoundary X 1 w := by
  classical
  obtain ⟨b, u, φ, hφ, hgen⟩ := exists_dual_generators (singularHomology 1 X)
  choose h hh using fun i => cycleClass_surjective (u i)
  let base : X → X := fun x => (Quotient.mk (pathSetoid X) x).out
  let γ := fun x => (Quotient.mk_out (s := pathSetoid X) x).somePath (x := base x) (y := x)
  -- closing a chain up along paths from the base points retracts the chains to the cycles
  let P : singularChains X 0 →+ singularChains X 1 := evalChain fun σ =>
    Hurewicz.chain (Hurewicz.pathSimplex (γ (σ (stdSimplex.vertex 0))))
  have hP : ∀ x, singularBoundary X 0 (P (Hurewicz.pointChain x)) =
      Hurewicz.pointChain x - Hurewicz.pointChain (base x) := fun x => by
    rw [show P (Hurewicz.pointChain x) = Hurewicz.chain (Hurewicz.pathSimplex (γ x)) from
      evalChain_toChain _ _]
    exact EulerChain.singularBoundary_pathSimplex _
  let r : singularChains X 1 →+ singularChains X 1 :=
    AddMonoidHom.id _ - P.comp (singularBoundary X 0)
  have hr : ∀ z, r z ∈ singularCycles X 0 := fun z => by
    show singularBoundary X 0 (r z) = 0
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := (singularBoundary X 0).comp r) (g := 0) fun σ => ?_) z
    have hv : ∀ k, (σ.vertex k).toChain = Hurewicz.pointChain (σ (stdSimplex.vertex k)) :=
      fun k => congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => congrArg σ
        (by rw [Subsingleton.elim t (stdSimplex.vertex 0)]; exact stdSimplex.map_vertex _ _))
    have hb : base (σ (stdSimplex.vertex 0)) = base (σ (stdSimplex.vertex 1)) :=
      congrArg Quotient.out (Quotient.sound (s := pathSetoid X)
        (JoinedIn.joined_subtype
          (((convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩).joinedIn _
            (stdSimplex.vertex 0).2 _ (stdSimplex.vertex 1).2) |>.map σ.continuous))
    simp only [r, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub,
      σ.singularBoundary_eq_vertex, hv, hP, hb, AddMonoidHom.zero_apply]
    abel
  have hrz : ∀ z (hz : singularBoundary X 0 z = 0), r z = z := fun z hz => by
    simp [r, hz]
  let f : Fin b → SingularSimplex X 1 → ℤ := fun j σ =>
    φ j (cycleClass X 0 (r.codRestrict _ hr σ.toChain))
  have hf : ∀ j (z : singularChains X 1) (hz : singularBoundary X 0 z = 0),
      evalChain (f j) z = φ j (cycleClass X 0 ⟨z, hz⟩) := fun j z hz => by
    refine (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain (f j))
      (g := (φ j).comp ((cycleClass X 0).comp (r.codRestrict _ hr))) fun σ => by simp [f])
        z).trans ?_
    exact congrArg (fun y => φ j (cycleClass X 0 y)) (Subtype.ext (hrz z hz))
  refine ⟨b, fun i => (h i).1, f, ⟨fun j w => ?_, fun i j => ?_⟩, fun i => (h i).2, fun z hz => ?_⟩
  · have hw : singularBoundary X 0 (singularBoundary X 1 w) = 0 :=
      singularBoundary_boundary w
    rw [hf j _ hw, (cycleClass_eq_zero_iff _).2 ⟨w, rfl⟩, map_zero]
  · exact (hf j _ (h i).2).trans ((congrArg (φ j) (hh i)).trans (hφ i j))
  · obtain ⟨N, k, hN, e⟩ := hgen (cycleClass X 0 ⟨z, hz⟩)
    have h0 : cycleClass X 0 (N • (⟨z, hz⟩ : singularCycles X 0) - ∑ i, k i • h i) = 0 := by
      simp only [map_sub, map_sum, map_zsmul, hh, e, sub_self]
    obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff _).1 h0
    refine ⟨N, k, w, hN, ?_⟩
    rw [hw]
    push_cast
    abel

variable [LocallyPathConnectedSpace X] {m : ℕ} {p : Fin m → X}
  (hp : Function.Bijective fun k => ConnectedComponents.mk (p k))

include hp in
/-- A chain of points is homologous to a combination of the chosen points of the components. -/
theorem exists_sum_pointChain_add_boundary (z : singularChains X 0) :
    ∃ (k : Fin m → ℤ) (w : singularChains X 1),
      z = ∑ i, k i • Hurewicz.pointChain (p i) + singularBoundary X 0 w := by
  classical
  let c : X → Fin m := fun x => (Equiv.ofBijective _ hp).symm (ConnectedComponents.mk x)
  have hj : ∀ x, Joined (p (c x)) x := fun x => by
    have e : x ∈ connectedComponent (p (c x)) := ConnectedComponents.coe_eq_coe'.1
      ((Equiv.ofBijective _ hp).apply_symm_apply (ConnectedComponents.mk x)).symm
    rwa [← pathComponent_eq_connectedComponent] at e
  let W := evalChain fun σ : SingularSimplex X 0 => Hurewicz.chain
    (Hurewicz.pathSimplex (hj (σ (stdSimplex.vertex 0))).somePath)
  let K : Fin m → singularChains X 0 →+ ℤ := fun i =>
    evalChain fun σ => if c (σ (stdSimplex.vertex 0)) = i then 1 else 0
  refine ⟨fun i => K i z, W z, ?_⟩
  refine (DFunLike.congr_fun (singularChains_addHom_ext (f := AddMonoidHom.id (singularChains X 0))
    (g := (∑ i, (zmultiplesHom _ (Hurewicz.pointChain (p i))).comp (K i)) +
      (singularBoundary X 0).comp W) fun σ => ?_) z).trans ?_
  · simp only [AddMonoidHom.id_apply, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.comp_apply, K, W, evalChain_toChain, zmultiplesHom_apply, ite_smul, one_zsmul,
      zero_zsmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    erw [EulerChain.singularBoundary_pathSimplex]
    rw [add_sub_cancel]
    exact congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _))
  · simp

omit [LocallyPathConnectedSpace X] in
include hp in
/-- The chosen points of the components have no relation up to boundaries. -/
theorem eq_zero_of_sum_pointChain_eq_boundary {k : Fin m → ℤ} {w : singularChains X 1}
    (h : ∑ i, k i • Hurewicz.pointChain (p i) = singularBoundary X 0 w) : k = 0 := by
  classical
  funext j
  let g : singularChains X 0 →+ ℤ := evalChain fun σ =>
    if ConnectedComponents.mk (σ (stdSimplex.vertex 0)) = ConnectedComponents.mk (p j) then 1 else 0
  have hg : ∀ w, g (singularBoundary X 0 w) = 0 := fun w => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := g.comp (singularBoundary X 0)) (g := 0) fun σ => ?_) w
    have hσ : ConnectedComponents.mk (σ (stdSimplex.vertex 1)) =
        ConnectedComponents.mk (σ (stdSimplex.vertex 0)) := ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range σ.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩)
    simp only [g, AddMonoidHom.comp_apply, σ.singularBoundary_eq_vertex, map_sub,
      evalChain_toChain, AddMonoidHom.zero_apply]
    rw [show σ.vertex 1 (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) from
        congrArg σ (stdSimplex.map_vertex _ _),
      show σ.vertex 0 (stdSimplex.vertex 0) = σ (stdSimplex.vertex 0) from
        congrArg σ (stdSimplex.map_vertex _ _), hσ, sub_self]
  have hpt : ∀ i, g (Hurewicz.pointChain (p i)) = if i = j then 1 else 0 := fun i => by
    refine (evalChain_toChain _ _).trans (if_congr ?_ rfl rfl)
    exact ⟨fun e => hp.1 e, fun e => by rw [e]; rfl⟩
  simpa [map_sum, map_zsmul, hpt, hg] using congrArg g h

end Space

section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 2))) M] [IsManifold (𝓡 (n + 2)) 1 M]
  {o : ManifoldOrientation (𝓡 (n + 2)) M} {c : singularChains M (n + 2)} {m : ℕ} {p : Fin m → M}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 (n + 2)) 1 M] in
/-- Off the component of a point only that part of a chain matters at the point. -/
private lemma isNullAway_sum_chainPart_sub
    (hp : Function.Injective fun k => ConnectedComponents.mk (p k)) (k : Fin m → ℤ)
    (c : singularChains M (n + 2)) (j : Fin m) :
    IsNullAway {p j} (∑ i, k i • chainPart (connectedComponent (p i)) (n + 2) c - k j • c) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (n + 2))) M
  refine isNullAway_of_mem ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_right_comm, ← zsmul_sub, ← neg_sub c,
    zsmul_neg]
  refine add_mem (neg_mem (zsmul_mem (chainsWithin_mono ?_
    (sub_chainPart_mem_chainsWithin isClopen_connectedComponent c)) _))
    (sum_mem fun i hi => zsmul_mem (chainsWithin_mono ?_
      (chainPart_mem_chainsWithin isClopen_connectedComponent c)) _)
  · exact compl_subset_compl.2 (singleton_subset_iff.2 mem_connectedComponent)
  · intro x hx e
    exact Finset.ne_of_mem_erase hi (hp (ConnectedComponents.coe_eq_coe.2
      (connectedComponent_eq (mem_singleton_iff.1 e ▸ hx))))

/-- The parts of a fundamental cycle have no relation up to boundaries. -/
theorem IsFundamentalCycle.eq_zero_of_sum_chainPart_eq_boundary (hc : IsFundamentalCycle o c)
    (hp : Function.Injective fun k => ConnectedComponents.mk (p k)) {k : Fin m → ℤ}
    {w : singularChains M (n + 3)}
    (h : ∑ i, k i • chainPart (connectedComponent (p i)) (n + 2) c = singularBoundary M (n + 2) w) :
    k = 0 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (n + 2))) M
  funext j
  have hnull := (isNullAway_boundary (A := {p j}) w).sub
    (h ▸ isNullAway_sum_chainPart_sub hp k c j)
  rw [sub_sub_cancel] at hnull
  have hB : manifoldBoundary (n + 2) M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  refine (hc.isLocalGenerator_scalarChain ℤ (p j)).eq_zero _ ?_
  rw [hB, ← map_zsmul, isRelNull_scalarChain]
  exact hnull

/-- Every cycle of top degree is homologous to a combination of the parts of a fundamental
cycle. -/
theorem IsFundamentalCycle.exists_sum_chainPart_add_boundary (hc : IsFundamentalCycle o c)
    (hp : Function.Bijective fun k => ConnectedComponents.mk (p k))
    {z : singularChains M (n + 2)} (hz : singularBoundary M (n + 1) z = 0) :
    ∃ (k : Fin m → ℤ) (w : singularChains M (n + 3)),
      z = ∑ i, k i • chainPart (connectedComponent (p i)) (n + 2) c +
        singularBoundary M (n + 2) w := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin (n + 2))) M
  have hc0 : singularBoundary M (n + 1) c = 0 := hc.isSingularCycle
  have hcyc : ∀ (y : M) {w}, singularBoundary M (n + 1) w = 0 → IsCycleAway {y} w :=
    fun y w hw => by rw [isCycleAway_succ, hw]; exact zero_mem _
  choose k hk using fun j => (hc.hasLocalOrientationClass (p j)).exists_zsmul_isNullAway_sub
    (hcyc (p j) hc0) (hcyc (p j) hz)
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_isNullAway (m := n + 1)
    (z := z - ∑ i, k i • chainPart (connectedComponent (p i)) (n + 2) c) (by
      simp only [map_sub, map_sum, map_zsmul,
        singularBoundary_chainPart isClopen_connectedComponent, hz, hc0, map_zero, zsmul_zero,
          Finset.sum_const_zero, sub_zero])
    fun q => by
      obtain ⟨j, hj⟩ := hp.2 q
      refine ⟨p j, hj, ?_⟩
      have := (hk j).sub (isNullAway_sum_chainPart_sub hp.1 k c j)
      rwa [sub_sub_sub_cancel_right] at this
  exact ⟨k, w, by rw [hw, add_sub_cancel]⟩

end Manifold

end Canon

end
