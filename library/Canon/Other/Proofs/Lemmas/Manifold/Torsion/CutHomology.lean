import Canon.Other.Proofs.Lemmas.LinearAlgebra.IntegralKernel
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalOrientationExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RestHomology

/-!
# The homology of the cells off the cores

The cellular classes of cycles that represent a basis of the real singular homology in one degree
form a basis of the real cellular homology. So a complex of a surgery cut along the carried cores
has the homology of a point, of the loops, of their dual surfaces and of the fundamental cycle,
and its cells off the cores have arcs between the cores, the surfaces of the components and the
fundamental cycle as bases of their homology.

## Main results

* `Canon.CellularChainComplex.exists_basis_homology_of_representsChain`,
  `Canon.CellularChainComplex.RepresentsChain.sub_mem_boundaries`
* `Canon.EulerSpider.CircleCut.exists_restBasis`
-/

noncomputable section

open Set Topology Function Matrix Module
open scoped Manifold ContDiff Real Matrix

namespace Canon

namespace CellularChainComplex

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {x : M} {P : MaximalAbelianCover M x} {K : CellularChainComplex P}

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A chain that corresponds to the class of an integral cycle is a cycle. -/
theorem RepresentsChain.mem_cycles {d : ℕ} {v : K.realComplex.Chains d} {z : singularChains M d}
    (h : K.RepresentsChain d v z) : v ∈ K.realComplex.cycles d := by
  obtain ⟨_, ⟨z', -, -, w, -, hw⟩, -⟩ := h
  exact Represents.mem_cycles (ChainHomology.d_iCycles _ _ _ _) hw

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Cellular chains that correspond to homologous integral cycles differ by a boundary. -/
theorem RepresentsChain.sub_mem_boundaries {d : ℕ} {v v' : K.realComplex.Chains d}
    {z z' : singularChains M d} (h : K.RepresentsChain d v z) (h' : K.RepresentsChain d v' z')
    {w : singularChains M (d + 1)} (e : z' = z + singularBoundary M d w) :
    v - v' ∈ K.realComplex.boundaries d := by
  obtain ⟨cls, hcls, hreal⟩ := id h
  obtain ⟨cls', hcls', hreal'⟩ := id h'
  obtain ⟨f, hf⟩ := K.exists_homologyEquiv d
  have he : cls = cls' := by
    have h1 := congrArg (realComponent d) ((hreal.congr_boundary e).unique hreal')
    rwa [← DirectSum.lof_eq_of ℝ, ← DirectSum.lof_eq_of ℝ,
      DirectSum.component.lof_self ℝ (M := realHomologyIn M) d,
      DirectSum.component.lof_self ℝ (M := realHomologyIn M) d] at h1
  refine (Submodule.Quotient.eq ((K.realComplex.boundaries d).comap
    (K.realComplex.cycles d).subtype)).1 (?_ : K.realComplex.homologyMk d ⟨v, h.mem_cycles⟩ =
      K.realComplex.homologyMk d ⟨v', h'.mem_cycles⟩)
  refine f.injective ?_
  rw [Represents.eq_of_homologyMk_eq (z' := ⟨v, h.mem_cycles⟩) rfl (hf _) hcls,
    Represents.eq_of_homologyMk_eq (z' := ⟨v', h'.mem_cycles⟩) rfl (hf _) hcls', he]

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Cellular cycles that represent the classes of one degree in a basis of the total real homology
give a basis of the cellular homology of that degree. -/
theorem exists_basis_homology_of_representsChain {κ : Type*} {ι : Type*}
    (B : Basis κ ℝ (TotalRealHomology M)) {c : κ → Σ n, singularChains M n}
    (hB : ∀ k, IsRealClassOf (c k) (B k)) {d : ℕ} (g : ι → κ) (hg : Injective g)
    (hcover : ∀ k, (c k).1 = d → k ∈ range g) {v : ι → K.realComplex.Chains d}
    {z : ι → singularChains M d} (hz : ∀ j, c (g j) = ⟨d, z j⟩)
    (hv : ∀ j, K.RepresentsChain d (v j) (z j)) :
    ∃ e : Basis ι ℝ (K.realComplex.Homology d),
      ∀ j, e j = K.realComplex.homologyMk d ⟨v j, (hv j).mem_cycles⟩ := by
  obtain ⟨f, hf⟩ := K.exists_homologyEquiv d
  let φ : K.realComplex.Homology d →ₗ[ℝ] TotalRealHomology M := totalRealOf d ∘ₗ f.toLinearMap
  have hφ : Injective φ := fun a a' e => f.injective (by
    have h1 := congrArg (realComponent d) e
    rwa [LinearMap.comp_apply, LinearMap.comp_apply,
      DirectSum.component.lof_self ℝ (M := realHomologyIn M) d,
      DirectSum.component.lof_self ℝ (M := realHomologyIn M) d] at h1)
  let u : ι → K.realComplex.Homology d := fun j =>
    K.realComplex.homologyMk d ⟨v j, (hv j).mem_cycles⟩
  have hu : φ ∘ u = B ∘ g := funext fun j => by
    obtain ⟨cls, hcls, hreal⟩ := hv j
    have h1 : f (u j) = cls :=
      Represents.eq_of_homologyMk_eq (z' := ⟨v j, (hv j).mem_cycles⟩) rfl (hf _) hcls
    have h2 := hB (g j)
    rw [hz j] at h2
    refine (congrArg (totalRealOf d) h1).trans (hreal.unique h2)
  have hind : LinearIndependent ℝ u := by
    refine LinearIndependent.of_comp φ ?_
    rw [hu]
    exact B.linearIndependent.comp g hg
  have hspan : ⊤ ≤ Submodule.span ℝ (range u) := by
    intro y _
    suffices h : φ y ∈ (Submodule.span ℝ (range u)).map φ by
      obtain ⟨y', hy', e⟩ := h
      exact hφ e ▸ hy'
    rw [Submodule.map_span, ← range_comp, hu]
    have hy : realDegreePart d (φ y) = φ y := congrArg (totalRealOf d)
      (DirectSum.component.lof_self ℝ (M := realHomologyIn M) d (f y))
    have hle : (⊤ : Submodule ℝ (TotalRealHomology M)).map (realDegreePart d) ≤
        Submodule.span ℝ (range (B ∘ g)) := by
      rw [← B.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      by_cases hk : (c k).1 = d
      · obtain ⟨j, rfl⟩ := hcover k hk
        subst hk
        rw [(hB (g j)).realDegreePart_eq]
        exact Submodule.subset_span ⟨j, rfl⟩
      · rw [(hB k).realDegreePart_ne (Ne.symm hk)]
        exact zero_mem _
    rw [← hy]
    exact hle (Submodule.mem_map_of_mem Submodule.mem_top)
  exact ⟨Basis.mk hind hspan, fun j => Basis.mk_apply hind hspan j⟩

end CellularChainComplex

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

/-- The cells off the cores have the arcs between the cores, the surfaces of the components and
the fundamental cycle as bases of their homology. -/
theorem exists_restBasis (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) (hs : IsSimplicialCells q face)
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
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
    {N : ℕ} (hN : L.numComponents = N + 1) :
    ∃ (bQ₁ : (C.restPart.baseChange realAugmentation).betti 1 = N)
      (bQ₂ : (C.restPart.baseChange realAugmentation).betti 2 = N + 1)
      (arc : Fin N → (C.restPart.baseChange realAugmentation).cycles 1)
      (surface : Fin (N + 1) → (C.restPart.baseChange realAugmentation).cycles 2)
      (μ : (C.restPart.baseChange realAugmentation).cycles 3)
      (hbQ : (C.restPart.baseChange realAugmentation).HomologyBasis),
      (C.restPart.baseChange realAugmentation).betti 0 = 0 ∧
      (C.restPart.baseChange realAugmentation).betti 3 = 1 ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j) ∧
      (∀ a, ∃ w, C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
          (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 1
          (w, ((arc a : (C.restPart.baseChange realAugmentation).Chains 1)))) =
        subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 0
          (Pi.single (C.point (a.castSucc.cast hN.symm)) 1 -
            Pi.single (C.point ((Fin.last N).cast hN.symm)) 1)) ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 2 (surface (j.cast bQ₂)) =
        hbQ 2 j) ∧
      (∀ b j, (surface b : (C.restPart.baseChange realAugmentation).Chains 2) j =
        ((faceCoefficient n hs.facet (fun t k => f (b.cast hN.symm)
            (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k))
          (C.complex.order 2 ((C.split 2).symm (.inr j))) *
            m 2 (C.complex.order 2 ((C.split 2).symm (.inr j))) : ℤ) : ℝ)) ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 3 μ = hbQ 3 j) ∧
      ∀ j, (μ : (C.restPart.baseChange realAugmentation).Chains 3) j =
        ((n (C.complex.order 3 ((C.split 3).symm (.inr j))) *
          m 3 (C.complex.order 3 ((C.split 3).symm (.inr j))) : ℤ) : ℝ) := by
  classical
  obtain ⟨b, x, y, hx, hxy, hker⟩ := exists_integral_kernel_basis L.linkingMatrix
  obtain ⟨loops, fh, hdual, hloop, hspan, hpt, hrep₁, hrep₂, hrep₃⟩ :=
    C.exists_cutCycles hτ g hs hQ hε hδ hm hcyc hfund hf hx hxy hker
  set c' : Fin (N + 1) → Fin L.numComponents := Fin.cast hN.symm
  let e' : Fin (N + 1) ≃ Fin L.numComponents := finCongr hN.symm
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (L.linkingMatrix.map Int.cast).submatrix c' c'
  have hsum : ∀ {E : Type} [AddCommMonoid E] (v : Fin L.numComponents → E),
      ∑ a, v (c' a) = ∑ c, v c := fun v => e'.sum_comp v
  have hBker : ∀ v, B *ᵥ v = 0 →
      v ∈ Submodule.span ℝ (range fun i a => (x i (c' a) : ℝ)) := fun v hv => by
    have h1 : L.linkingMatrix.map Int.cast *ᵥ (v ∘ e'.symm) = 0 := funext fun r => by
      have h2 := congrFun hv (e'.symm r)
      simp only [mulVec, dotProduct, B, submatrix_apply, Matrix.map_apply, Pi.zero_apply] at h2 ⊢
      rw [← hsum]
      exact h2
    obtain ⟨coef, hco⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hker _ h1)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨coef, funext fun a => ?_⟩
    have h3 := congrFun hco (c' a)
    simp only [Finset.sum_apply, Pi.smul_apply] at h3 ⊢
    exact h3
  -- the basis of the homology of the whole complex
  let v₀ : Fin (C.circlePart.rank 0) := C.point (c' (Fin.last N))
  let pt : M := cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl v₀)))
  have hbij : Bijective fun _ : Fin 1 => ConnectedComponents.mk pt :=
    ⟨fun i j _ => Subsingleton.elim i j, fun q => ⟨0, Subsingleton.elim _ q⟩⟩
  obtain ⟨hfin, BT, hBT⟩ :=
    exists_basis_dualCycleList (p := fun _ => pt) hbij hfund hdual hloop hspan
  set fund := ∑ t, n t • (hs.simplexOf t).toChain
  let BB := BT.reindex ((cycleBlockEquiv 1 b).trans (finCongr hfin)).symm
  have hBB : ∀ k, IsRealClassOf (blockCycle (fun _ => pt) fund loops fh k) (BB k) := fun k => by
    simpa [BB, dualCycleList_cycleBlockEquiv] using hBT (cycleBlockEquiv 1 b k)
  have hpart : chainPart (connectedComponent pt) 3 fund = fund := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := chainPart (univ : Set M) 3) (g := AddMonoidHom.id _) fun σ => ?_) fund
    simp [chainPart]
  obtain ⟨e₀, he₀⟩ := CellularChainComplex.exists_basis_homology_of_representsChain BB hBB
    (fun i : Fin 1 => .inl (.inl (.inl i))) (fun i j e => Subsingleton.elim i j)
    (by rintro (((k | k) | k) | k) hk <;> simp [blockCycle] at hk ⊢) (fun _ => rfl)
    fun _ => hpt v₀
  obtain ⟨e₁, he₁⟩ := CellularChainComplex.exists_basis_homology_of_representsChain BB hBB
    (fun i : Fin b => .inl (.inl (.inr i))) (fun i j e => by simpa using e)
    (by rintro (((k | k) | k) | k) hk <;> simp [blockCycle] at hk ⊢) (fun _ => rfl) hrep₁
  obtain ⟨e₂, he₂⟩ := CellularChainComplex.exists_basis_homology_of_representsChain BB hBB
    (fun i : Fin b => .inl (.inr i)) (fun i j e => by simpa using e)
    (by rintro (((k | k) | k) | k) hk <;> simp [blockCycle] at hk ⊢) (fun _ => rfl) hrep₂
  obtain ⟨e₃, he₃⟩ := CellularChainComplex.exists_basis_homology_of_representsChain BB hBB
    (fun i : Fin 1 => .inr i) (fun i j e => Subsingleton.elim i j)
    (by rintro (((k | k) | k) | k) hk <;> simp [blockCycle] at hk ⊢)
    (z := fun _ => fund) (fun _ => Sigma.ext rfl (heq_of_eq hpart)) fun _ => hrep₃
  have hB : B.IsHermitian := by
    ext a a'
    simp [B, L.isSymm_linkingMatrix.apply]
  have hp₁ : ∀ a : Fin N, subIncl (C := C.complex.realComplex)
      (A := C.circlePart.baseChange realAugmentation) (B := C.restPart.baseChange realAugmentation)
      C.split 0 (Pi.single (C.point (c' a.castSucc)) 1 - Pi.single v₀ 1) ∈
        C.complex.realComplex.boundaries 0 := fun a => by
    have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine (congrArg (· ∈ C.complex.realComplex.boundaries 0) (LinearMap.map_sub _ _ _)).mpr ?_
    refine (hpt _).sub_mem_boundaries (hpt v₀) (w := Hurewicz.chain (Hurewicz.pathSimplex
      (PathConnectedSpace.joined
        (cellCenter 0 (C.complex.order 0 ((C.split 0).symm (.inl (C.point (c' a.castSucc))))))
        pt).somePath)) ?_
    erw [EulerChain.singularBoundary_pathSimplex]
    rw [add_sub_cancel]
  let surface : Fin (N + 1) → (C.restPart.baseChange realAugmentation).cycles 2 := fun a =>
    ⟨_, C.coreSurface_mem_cycles hτ g hs hh hQ hε hδ hm hcyc hfund (hf (c' a))⟩
  let μ : (C.restPart.baseChange realAugmentation).cycles 3 :=
    ⟨_, C.weightedTop_mem_cycles hs hm hcyc⟩
  obtain ⟨bQ₁, bQ₂, arc, hbQ, bQ₀, bQ₃, darc, harc, hsurf, hμ⟩ :=
    BasedChainComplex.exists_restBasis_of_linkingCut (C := C.complex.realComplex)
        (A := C.circlePart.baseChange realAugmentation)
      (Q := C.restPart.baseChange realAugmentation) C.split
      (BasedChainComplex.blockForm_baseChange C.split C.submatrix_differential realAugmentation)
      C.length_eq.le C.restPart_length.le (C.circlePart_rank 2 le_rfl) (B := B) hB _ hBker C.basis
      (fun a => Pi.single (C.point (c' a)) 1) (fun a => ⟨_, C.core_mem_cycles (c' a)⟩)
      (C.betti_zero.trans hN) (C.betti_one.trans hN)
      (fun j => (C.basis_zero j (c' (j.cast (C.betti_zero.trans hN))) rfl).symm)
      (fun j => (C.basis_one j (c' (j.cast (C.betti_one.trans hN))) rfl).symm)
      ((finrank_eq_card_basis e₀).trans (Fintype.card_fin 1))
      ((finrank_eq_card_basis e₁).trans (Fintype.card_fin b))
      ((finrank_eq_card_basis e₂).trans (Fintype.card_fin b))
      ((finrank_eq_card_basis e₃).trans (Fintype.card_fin 1))
      (fun hmem => e₀.ne_zero 0 (by
        rw [he₀]
        exact (Submodule.Quotient.mk_eq_zero _).2 hmem))
      hp₁
      (fun z hz => by
        refine ⟨fun a => ∑ i, e₁.repr (C.complex.realComplex.homologyMk 1 ⟨z, hz⟩) i *
          (y i (c' a) : ℝ), ?_⟩
        let w : C.complex.realComplex.cycles 1 :=
          ∑ i, e₁.repr (C.complex.realComplex.homologyMk 1 ⟨z, hz⟩) i • ⟨_, (hrep₁ i).mem_cycles⟩
        have hw : C.complex.realComplex.homologyMk 1 w = C.complex.realComplex.homologyMk 1
          ⟨z, hz⟩ := by
          simp only [w, map_sum, map_smul, ← he₁]
          exact e₁.sum_repr _
        have hmem : z - (w : C.complex.realComplex.Chains 1) ∈
            C.complex.realComplex.boundaries 1 := (Submodule.Quotient.eq
            ((C.complex.realComplex.boundaries 1).comap
              (C.complex.realComplex.cycles 1).subtype)).1 hw.symm
        have key : ∀ {U W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
            (Φ : U →ₗ[ℝ] W) (u : Fin L.numComponents → U) (r : Fin b → ℝ),
            Φ (∑ a, (∑ i, r i * (y i (c' a) : ℝ)) • u (c' a)) =
              ∑ i, r i • Φ (∑ c, (y i c : ℝ) • u c) := by
          intro U W _ _ _ _ Φ u r
          simp only [map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => hsum fun c => (r i * (y i c : ℝ)) • Φ (u c)
        convert hmem using 2
        simp only [w, Submodule.coe_sum, Submodule.coe_smul]
        exact key _ (fun c e => (C.core c e : ℝ)) _)
      surface μ
      (fun a => by
        have h1 := C.d_coreSurface hτ g hs hh hQ hε hδ hm hcyc hfund (hf (c' a))
        refine h1.trans ?_
        exact congrArg (fun v => subIncl (C := C.complex.realComplex)
          (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 1 (-v))
          (hsum fun c => (L.linkingMatrix (c' a) c : ℝ) • fun e => (C.core c e : ℝ)).symm)
      (fun a ha => funext (Fintype.linearIndependent_iff.1 e₂.linearIndependent a (by
        simp only [he₂, ← map_smul, ← map_sum]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        refine (congrArg (· ∈ C.complex.realComplex.boundaries 2) ?_).mpr ha
        show ((∑ i, a i • _ : C.complex.realComplex.cycles 2) :
          C.complex.realComplex.Chains 2) = _
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul, ← map_smul, ← map_sum]
        refine congrArg _ (Prod.ext (Prod.fst_sum.trans
          (Finset.sum_eq_zero fun i _ => smul_zero (a i)))
          (Prod.snd_sum.trans ?_))
        refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (funext fun l => ?_)
        refine Eq.trans ?_ (Finset.sum_apply l Finset.univ fun c => (x i (c' c) : ℝ) •
          (surface c : (C.restPart.baseChange realAugmentation).Chains 2)).symm
        push_cast
        refine (hsum _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
        show _ = (x i (c' c) : ℝ) * _
        simp [surface]
        ring)))
      (fun h0 => e₃.ne_zero 0 (by
        rw [he₃]
        refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
        exact (congrArg (fun v => joinChain (C := C.complex.realComplex)
          (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 3 (0, v)) h0).trans
            (map_zero _)))
  exact ⟨bQ₁, bQ₂, arc, surface, μ, hbQ, bQ₀, bQ₃, harc, darc, hsurf, fun _ _ => rfl, hμ,
    fun _ => rfl⟩

end EulerSpider.CircleCut

end Canon

end
