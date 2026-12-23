import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreLoopValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KernelCocycleSpan
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RepresentsChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteFirstHomology

/-!
# The cycles of a complex cut along the cores

In a complex of a surgery cut along the carried cores an integral basis of the kernel of the
linking matrix with dual vectors gives loops on the cores and dual cocycles. The loops generate
first homology up to torsion, and they, the combinations of the surfaces and the top chain
represent the classes of the loops, of their dual surfaces and of the fundamental cycle.

## Main results

* `Canon.EulerSpider.CircleCut.exists_cutCycles`
-/

noncomputable section

open Set Topology Function Matrix
open scoped Manifold ContDiff Real Matrix

namespace Canon

open SolidTorus (coverManifoldOrientation)
open CellularChainComplex (realAugmentation)
open BasedChainComplex (joinChain subIncl)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {V : Type} [Fintype V] [LinearOrder V]
  {q : M → V → ℝ} {face : ∀ n, Cell M n → Finset V} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {h : M ≃ₜ M} {Q : Fin L.numComponents → Finset V}
  {ε : Fin L.numComponents → ℤˣ} {δ : Fin L.numComponents → C(Circle, M)}
  [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]

namespace EulerSpider.CircleCut

/-- The loops on the cores of a basis of the kernel, their dual cocycles, and the cellular chains
that represent them, their dual surfaces, the points and the fundamental cycle. -/
theorem exists_cutCycles (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) (hs : IsSimplicialCells q face)
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {x₀ : M} {s : EulerSpider M x₀} (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {f : Fin L.numComponents → SingularSimplex M 1 → ℤ}
    (hf : ∀ b s, f b ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s)
    {b : ℕ} {x y : Fin b → Fin L.numComponents → ℤ} (hx : ∀ i, L.linkingMatrix *ᵥ x i = 0)
    (hxy : ∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0)
    (hker : ∀ v : Fin L.numComponents → ℝ, L.linkingMatrix.map Int.cast *ᵥ v = 0 →
      v ∈ Submodule.span ℝ (range fun i k => (x i k : ℝ))) :
    ∃ (loops : Fin b → singularChains M 1) (fh : Fin b → SingularSimplex M 1 → ℤ),
      IsDualCocycles loops fh ∧ (∀ i, singularBoundary M 0 (loops i) = 0) ∧
      (∀ z : singularChains M 1, singularBoundary M 0 z = 0 → ∃ (N : ℤ) (k : Fin b → ℤ)
        (w : singularChains M 2), N ≠ 0 ∧ N • z = ∑ i, k i • loops i + singularBoundary M 1 w) ∧
      (∀ v : Fin (C.circlePart.rank 0), C.complex.RepresentsChain 0
        (subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 0 (Pi.single v 1))
        (Hurewicz.pointChain
          (cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl v)))))) ∧
      (∀ i, C.complex.RepresentsChain 1
        (subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 1
          (∑ c, (y i c : ℝ) • fun e => (C.core c e : ℝ))) (loops i)) ∧
      (∀ i, C.complex.RepresentsChain 2
        (joinChain (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 2
          (0, fun l => ((∑ c, x i c * faceCoefficient n hs.facet (fun t k => f c
              (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k))
            (C.complex.order 2 ((C.split 2).symm (.inr l))) *
              m 2 (C.complex.order 2 ((C.split 2).symm (.inr l))) : ℤ) : ℝ)))
        (capOne (fh i) 2 (∑ t, n t • (hs.simplexOf t).toChain))) ∧
      C.complex.RepresentsChain 3
        (joinChain (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 3
          (0, fun l => ((n (C.complex.order 3 ((C.split 3).symm (.inr l))) *
            m 3 (C.complex.order 3 ((C.split 3).symm (.inr l))) : ℤ) : ℝ)))
        (∑ t, n t • (hs.simplexOf t).toChain) := by
  classical
  have := finite_cell (X := M) 2
  have := Fintype.ofFinite (Cell M 2)
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨τ', σ', hτ', g', hp, hσ', hr, hext⟩ := g.exists_positiveGluing_extends hτ hε
  have hQ' : ∀ i, h '' range (fun t => σ' i (t, 0)) = q ⁻¹' closedSimplex (Q i) := fun i => by
    rw [hr, hQ]
  have hQ₂ : ∀ i (F : Cell M 2), ¬ face 2 F ⊆ Q i := fun i F hF => by
    obtain ⟨j, rfl⟩ := (C.complex.order 2).surjective F
    obtain ⟨l, -⟩ := Sum.isLeft_iff.1 ((C.isLeft_split_iff 2 j).2
      ⟨i, (hs.openCell_subset_range_iff hQ hδ _ i).2 hF⟩)
    exact (Fin.cast (C.circlePart_rank 2 le_rfl) l).elim0
  -- the loops and their dual cocycles
  choose fK P hfK hK using fun i => Link.IsSurgeryGluing.exists_kernelCocycle hτ' g' (hx i)
  let fh : Fin b → SingularSimplex M 1 → ℤ := fun i s => fK i ((h.symm : C(M, M)).comp s)
  have hfh : ∀ i w, evalChain (fh i) (singularBoundary M 1 w) = 0 := fun i w => by
    have key : evalChain (fh i) = (evalChain (fK i)).comp (pushChain (h.symm : C(M, M)) 1) :=
      singularChains_addHom_ext fun s => by simp [fh, evalChain_toChain, pushChain_toChain]
    rw [key, AddMonoidHom.comp_apply, pushChain_singularBoundary, hfK]
  choose F hF using fun i => exists_opcyclesHom_of_cocycle (hfh i)
  choose FK hFK using fun i => exists_opcyclesHom_of_cocycle (hfK i)
  have hval : ∀ i c, F i (EulerChain.homologyClassHom (loopHomologyClass (δ c))) = x i c := by
    intro i c
    let γ : C(Circle, M) := (h.symm : C(M, M)).comp (δ c)
    have hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = σ' c (t, 0) := fun t => by
      show h.symm (δ c _) = _
      rw [hδ, h.symm_apply_apply, hσ']
    have h1 := g'.opcyclesHom_core c (hp c 0) (hK i) (hFK i) hγ
    obtain ⟨z₁, hz₁, hz₁c⟩ := exists_cycleClass_eq_loopHomologyClass (δ c)
    obtain ⟨z₂, hz₂, hz₂c⟩ := exists_cycleClass_eq_loopHomologyClass γ
    rw [← hz₂c, EulerChain.homologyClassHom_cycleClass, hFK, hz₂, evalChain_toChain] at h1
    rw [← hz₁c, EulerChain.homologyClassHom_cycleClass, hF, hz₁, evalChain_toChain]
    exact h1
  let E : Fin (C.circlePart.rank 1) → Cell M 1 := fun e =>
    C.complex.order 1 ((C.split 1).symm (.inl e))
  let loops : Fin b → singularChains M 1 := fun i => ∑ e, (∑ c, y i c * C.core c e) •
    SingularSimplex.toChain ((cellMap 1 (E e)).comp (simplexToCube 1))
  have hclass : ∀ i, EulerChain.chainClass (loops i) =
      ∑ c, y i c • EulerChain.homologyClassHom (loopHomologyClass (δ c)) := fun i => by
    simp only [loops, map_sum, map_zsmul, C.homologyClassHom_eq]
    let v : Fin (C.circlePart.rank 1) → (singularChainComplex M).opcycles 1 := fun e =>
      EulerChain.chainClass (SingularSimplex.toChain ((cellMap 1 (E e)).comp (simplexToCube 1)))
    calc ∑ e, (∑ c, y i c * C.core c e) • v e
        = ∑ e, ∑ c, (y i c * C.core c e) • v e :=
          Finset.sum_congr rfl fun e _ => map_sum (zmultiplesHom _ (v e)) _ _
      _ = ∑ c, ∑ e, (y i c * C.core c e) • v e := Finset.sum_comm
      _ = ∑ c, y i c • ∑ e, C.core c e • v e := Finset.sum_congr rfl fun c _ =>
          (Finset.sum_congr rfl fun e _ => mul_zsmul _ _ _).trans
            (map_sum (zsmulAddGroupHom (y i c) : (singularChainComplex M).opcycles 1 →+
              (singularChainComplex M).opcycles 1) (fun e => C.core c e • v e) Finset.univ).symm
  have hdual : IsDualCocycles loops fh := ⟨hfh, fun i j => by
    rw [← hF, hclass, map_sum]
    simp only [map_zsmul, hval, smul_eq_mul]
    exact hxy i j⟩
  have hloop : ∀ i, IsSingularCycle (loops i) := fun i => by
    show (singularChainComplex M).d 1 0 (loops i) = 0
    have h1 : (singularChainComplex M).d 1 0 (loops i) =
        ((singularChainComplex M).fromOpcycles 1 0).hom (EulerChain.chainClass (loops i)) :=
      (congrArg (fun φ => φ.hom (loops i)) ((singularChainComplex M).p_fromOpcycles 1 0)).symm
    rw [h1, hclass, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_zsmul]
    refine (congrArg _ ?_).trans (zsmul_zero (y i c))
    exact congrArg (fun φ => φ.hom (loopHomologyClass (δ c)))
      ((singularChainComplex M).homologyι_comp_fromOpcycles 1 0)
  have hskel : ∀ {k} (a : Cell M k), range (cellMap k a ∘ simplexToCube k) ⊆
      (RelCWComplex.skeletonLT (univ : Set M) (k + 1 : ℕ) : Set M) := fun a => by
    rintro _ ⟨t, rfl⟩
    exact range_cellMap_subset a (mem_range_self _)
  have hone : ∀ {k} (a : Cell M k), CellCongr
      (SingularSimplex.toChain ((cellMap k a).comp (simplexToCube k)))
      ((1 : ℤ) • SingularSimplex.toChain ((cellMap k a).comp (simplexToCube k))) := fun a =>
    CellCongr.of_eq (one_zsmul _).symm
  have hspan : ∀ z : singularChains M 1, singularBoundary M 0 z = 0 → ∃ (N : ℤ) (k : Fin b → ℤ)
      (w : singularChains M 2), N ≠ 0 ∧ N • z = ∑ i, k i • loops i + singularBoundary M 1 w := by
    intro z hz
    have := addGroup_fg_singularHomology_one (hasConvexNhds_of_modelWithCorners (𝓡 3) (M := M))
    obtain ⟨b', h', f', hf', hh', hspan'⟩ := exists_dualCocycles (X := M)
    let z' := z - ∑ i, evalChain (fh i) z • loops i
    have hz' : singularBoundary M 0 z' = 0 := by
      rw [map_sub, map_sum, hz, Finset.sum_eq_zero fun i _ => by
        rw [map_zsmul, isSingularCycle_succ.1 (hloop i), zsmul_zero], sub_zero]
    obtain ⟨N, k, w, hN, e⟩ := hspan' z' hz'
    have hpush : ∀ (f₀ : SingularSimplex M 1 → ℤ) u,
        evalChain (fun s => f₀ ((h : C(M, M)).comp s)) u =
          evalChain f₀ (pushChain (h : C(M, M)) 1 u) := fun f₀ u =>
      DFunLike.congr_fun (singularChains_addHom_ext
        (f := evalChain fun s => f₀ ((h : C(M, M)).comp s))
        (g := (evalChain f₀).comp (pushChain (h : C(M, M)) 1))
        fun s => by simp [evalChain_toChain, pushChain_toChain]) u
    have hk : ∀ j, k j = 0 := fun j => by
      obtain ⟨d, hd⟩ := g'.exists_evalChain_eq_sum_kernelCocycle hτ' hxy hker hfK hK
        (f := fun s => f' j ((h : C(M, M)).comp s)) fun u => by
          rw [hpush, pushChain_singularBoundary, hf'.1]
      have hj : ∀ u, singularBoundary M 0 u = 0 →
          evalChain (f' j) u = ∑ i, d i * evalChain (fh i) u := fun u hu => by
        have h1 := hd (pushChain (h.symm : C(M, M)) 1 u)
          (by rw [← pushChain_singularBoundary, hu, map_zero])
        have h2 : evalChain (fun s => f' j ((h : C(M, M)).comp s))
            (pushChain (h.symm : C(M, M)) 1 u) = evalChain (f' j) u := by
          refine (DFunLike.congr_fun (singularChains_addHom_ext
            (f := (evalChain fun s => f' j ((h : C(M, M)).comp s)).comp
              (pushChain (h.symm : C(M, M)) 1)) (g := evalChain (f' j)) fun s => ?_) u)
          simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
          exact congrArg (f' j) (ContinuousMap.ext fun t => h.apply_symm_apply _)
        rw [← h2, h1]
        refine Finset.sum_congr rfl fun i _ => congrArg (d i * ·) ?_
        exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain (fh i))
          (g := (evalChain (fK i)).comp (pushChain (h.symm : C(M, M)) 1))
          fun s => by simp [fh, evalChain_toChain, pushChain_toChain]) u).symm
      have h0 : evalChain (f' j) z' = 0 := by
        rw [hj z' hz']
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sub, map_sum]
        simp [hdual.2, mul_comm]
      have h3 := congrArg (evalChain (f' j)) e
      rw [map_zsmul, h0, smul_zero, map_add, map_sum, hf'.1, add_zero] at h3
      simpa [hf'.2] using h3.symm
    refine ⟨N, fun i => N * evalChain (fh i) z, w, hN, ?_⟩
    have e2 : N • z' = singularBoundary M 1 w := by
      rw [e, Finset.sum_eq_zero fun j _ => by rw [hk j, zero_zsmul], zero_add]
    have e3 : N • z = N • z' + ∑ i, N • (evalChain (fh i) z • loops i) := by
      calc N • z = N • (z' + ∑ i, evalChain (fh i) z • loops i) := by rw [sub_add_cancel]
        _ = _ := (zsmul_add _ _ N).trans (congrArg (N • z' + ·)
          (map_sum (zsmulAddGroupHom N : singularChains M 1 →+ singularChains M 1) _ _))
    rw [e3, e2, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => (mul_zsmul _ _ _).symm)
  refine ⟨loops, fh, hdual, fun i => isSingularCycle_succ.1 (hloop i), hspan, ?_, ?_, ?_, ?_⟩
  · -- the points
    intro v
    set v₀ := C.complex.order 0 ((C.split 0).symm (.inl v))
    have hpt : Hurewicz.pointChain (cellCenter 0 v₀) = ∑ k, (if C.complex.order 0 k = v₀ then
        (1 : ℤ) else 0) • SingularSimplex.toChain
          ((cellMap 0 (C.complex.order 0 k)).comp (simplexToCube 0)) := by
      rw [Finset.sum_eq_single ((C.complex.order 0).symm v₀)]
      · rw [Equiv.apply_symm_apply, if_pos rfl, one_zsmul]
        refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
        exact congrArg (cellMap 0 v₀) (Subsingleton.elim _ _)
      · intro k _ hk
        rw [if_neg fun e => hk (by rw [← e, Equiv.symm_apply_apply]), zero_zsmul]
      · simp
    obtain ⟨hrep, -⟩ := C.complex.representsChain_of_cellCongr
      (fun a => (cellMap 0 a).comp (simplexToCube 0)) hskel (fun _ => 1) hone
      (fun a => if a = v₀ then 1 else 0) hpt (show (singularChainComplex M).d 0 0 _ = 0 by
        rw [(singularChainComplex M).shape 0 0 (by simp)]; rfl)
    convert hrep using 1
    refine funext fun (k : Fin (C.complex.complex.rank 0)) => ?_
    show Sum.elim (Pi.single v (1 : ℝ)) (fun _ => (0 : ℝ)) (C.split 0 k) =
      (((if C.complex.order 0 k = v₀ then (1 : ℤ) else 0) * 1 *
        (C.complex.orientation 0 k : ℤ) : ℤ) : ℝ)
    rw [C.orientation_eq]
    obtain ⟨l | l, rfl⟩ := (C.split 0).symm.surjective k <;>
      simp [v₀, Pi.single_apply]
  · -- the loops
    intro i
    let yv : Cell M 1 → ℤ := fun a => Sum.elim (fun e => ∑ c, y i c * C.core c e)
      (fun _ => 0) (C.split 1 ((C.complex.order 1).symm a))
    have hsum' : loops i = ∑ k, yv (C.complex.order 1 k) • SingularSimplex.toChain
        ((cellMap 1 (C.complex.order 1 k)).comp (simplexToCube 1)) := by
      rw [← (C.split 1).symm.sum_comp, Fintype.sum_sum_type]
      simp [yv, loops, E]
    obtain ⟨hrep, -⟩ := C.complex.representsChain_of_cellCongr
      (fun a => (cellMap 1 a).comp (simplexToCube 1)) hskel (fun _ => 1) hone yv hsum' (hloop i)
    convert hrep using 1
    refine funext fun (k : Fin (C.complex.complex.rank 1)) => ?_
    show Sum.elim (∑ c, (y i c : ℝ) • fun e => (C.core c e : ℝ))
      (fun _ => (0 : ℝ)) (C.split 1 k) =
      ((yv (C.complex.order 1 k) * 1 * (C.complex.orientation 1 k : ℤ) : ℤ) : ℝ)
    rw [C.orientation_eq]
    simp only [yv, Equiv.symm_apply_apply]
    rcases C.split 1 k with l | l <;> simp [Finset.sum_apply]
  · -- the surfaces
    intro i
    obtain ⟨w, hw⟩ := hs.exists_sum_linking_eq_capOne g' h hQ' hcyc hQ₂
      (f := f) (fun b => hext b (f b) (hf b)) (hfK i) (hK i)
    let S : Cell M 2 → ℤ := fun G => ∑ b, x i b * faceCoefficient n hs.facet
      (fun t k => f b (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)) G
    have hsum' : ∑ G, S G • (hs.simplexOf G).toChain =
        ∑ k, S (C.complex.order 2 k) • (hs.simplexOf (C.complex.order 2 k)).toChain :=
      ((C.complex.order 2).sum_comp fun G => S G • (hs.simplexOf G).toChain).symm
    have hcy : IsSingularCycle (∑ G, S G • (hs.simplexOf G).toChain) := by
      refine isSingularCycle_succ.2 ?_
      have h0 : singularBoundary M 2 (∑ t, n t • (hs.simplexOf t).toChain) = 0 :=
        isSingularCycle_succ.1 hfund.isSingularCycle
      rw [hw, map_add, singularBoundary_capOne (hfh i), h0, map_zero, neg_zero, zero_add,
        singularBoundary_boundary]
    obtain ⟨⟨cls, hcls, hreal⟩, -⟩ := C.complex.representsChain_of_cellCongr
      (fun a => hs.simplexOf a)
      (fun a => (hs.range_simplexOf_subset a).trans (RelCWComplex.closedCell_subset_skeletonLT 2 a))
      (fun a => (m 2 a : ℤ)) (hm 2) S hsum' hcy
    refine ⟨cls, ?_, hreal.congr_boundary (w := -w) ?_⟩
    · refine (congrArg (fun v => C.complex.Represents 2 v cls) ?_).mpr hcls
      refine funext fun (k : Fin (C.complex.complex.rank 2)) => ?_
      show Sum.elim (0 : (C.circlePart.baseChange realAugmentation).Chains 2) _ (C.split 2 k) =
          ((S (C.complex.order 2 k) * m 2 (C.complex.order 2 k) *
            (C.complex.orientation 2 k : ℤ) : ℤ) : ℝ)
      obtain ⟨l | l, rfl⟩ := (C.split 2).symm.surjective k
      · exact (Fin.cast (C.circlePart_rank 2 le_rfl) l).elim0
      · rw [C.orientation_eq, Equiv.apply_symm_apply]
        refine Eq.trans rfl (congrArg (fun z : ℤ => (z : ℝ)) ?_ : _)
        simp [S, Finset.sum_mul]
    · rw [map_neg, hw]
      abel
  · -- the fundamental cycle
    have hsum' : ∑ t, n t • (hs.simplexOf t).toChain =
        ∑ k, n (C.complex.order 3 k) • (hs.simplexOf (C.complex.order 3 k)).toChain :=
      ((C.complex.order 3).sum_comp fun t => n t • (hs.simplexOf t).toChain).symm
    obtain ⟨hrep, -⟩ := C.complex.representsChain_of_cellCongr (fun a => hs.simplexOf a)
      (fun a => (hs.range_simplexOf_subset a).trans (RelCWComplex.closedCell_subset_skeletonLT 3 a))
      (fun a => (m 3 a : ℤ)) (hm 3) n hsum' hfund.isSingularCycle
    convert hrep using 1
    refine funext fun (k : Fin (C.complex.complex.rank 3)) => ?_
    show Sum.elim (0 : (C.circlePart.baseChange realAugmentation).Chains 3) _
      (C.split 3 k) = ((n (C.complex.order 3 k) * m 3 (C.complex.order 3 k) *
        (C.complex.orientation 3 k : ℤ) : ℤ) : ℝ)
    obtain ⟨l | l, rfl⟩ := (C.split 3).symm.surjective k
    · exact (Fin.cast (C.circlePart_rank 3 (by norm_num)) l).elim0
    · rw [C.orientation_eq, Equiv.apply_symm_apply]
      refine Eq.trans rfl (congrArg (fun z : ℤ => (z : ℝ)) ?_ : _)
      simp

end EulerSpider.CircleCut

end Canon

end
