import Canon.Other.Proofs.Lemmas.LinearAlgebra.IntegralKernel
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutCycles
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingCut
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The canonical homology orientation at a complex cut along the cores

A complex of a closed oriented surgery cut along the carried cores, with the other cells having as
homology arcs between the cores, the surfaces of the components and the fundamental cycle, has a
basis of its homology, positive for the canonical homology orientation, at which its sign-refined
torsion is that of the two parts times the sign of the extension and `(-1) ^ σ₊`.

## Main results

* `Canon.EulerSpider.CircleCut.exists_isPositiveBasis`
-/

noncomputable section

open Set Topology Function Matrix QuadraticMap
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

/-- The positive index does not depend on how the vectors are named. -/
theorem sigPos_submatrix_cast {k l : ℕ} (e : k = l) (B : Matrix (Fin l) (Fin l) ℝ) :
    sigPos (B.submatrix (Fin.cast e) (Fin.cast e)).toQuadraticForm' =
      sigPos B.toQuadraticForm' := by
  subst e
  rfl

namespace EulerSpider.CircleCut

/-- With arcs between the cores, the surfaces of the components and the fundamental cycle as the
bases of the other cells there is a basis of the homology that is positive for the canonical
homology orientation, and the sign of the cut there is `(-1) ^ σ₊`. -/
theorem exists_isPositiveBasis (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) {η : HomologyOrientation M}
    (hη : IsCanonicalHomologyOrientation o η) (hs : IsSimplicialCells q face)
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
    {N : ℕ} (hN : L.numComponents = N + 1)
    {hbQ : (C.restPart.baseChange realAugmentation).HomologyBasis}
    (bQ₀ : (C.restPart.baseChange realAugmentation).betti 0 = 0)
    (bQ₁ : (C.restPart.baseChange realAugmentation).betti 1 = N)
    (bQ₂ : (C.restPart.baseChange realAugmentation).betti 2 = N + 1)
    (bQ₃ : (C.restPart.baseChange realAugmentation).betti 3 = 1)
    (arc : Fin N → (C.restPart.baseChange realAugmentation).cycles 1)
    (harc : ∀ j, (C.restPart.baseChange realAugmentation).homologyMk 1 (arc (j.cast bQ₁)) =
      hbQ 1 j)
    (darc : ∀ a, ∃ w, C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
        (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 1
        (w, ((arc a : (C.restPart.baseChange realAugmentation).Chains 1)))) =
      subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 0
        (Pi.single (C.point (a.castSucc.cast hN.symm)) 1 -
          Pi.single (C.point ((Fin.last N).cast hN.symm)) 1))
    (surface : Fin (N + 1) → (C.restPart.baseChange realAugmentation).cycles 2)
    (hsurface : ∀ j, (C.restPart.baseChange realAugmentation).homologyMk 2
      (surface (j.cast bQ₂)) = hbQ 2 j)
    (surface_eq : ∀ b j, (surface b : (C.restPart.baseChange realAugmentation).Chains 2) j =
      ((faceCoefficient n hs.facet (fun t k => f (b.cast hN.symm)
          (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k))
        (C.complex.order 2 ((C.split 2).symm (.inr j))) *
          m 2 (C.complex.order 2 ((C.split 2).symm (.inr j))) : ℤ) : ℝ))
    (μ : (C.restPart.baseChange realAugmentation).cycles 3)
    (hμ : ∀ j, (C.restPart.baseChange realAugmentation).homologyMk 3 μ = hbQ 3 j)
    (μ_eq : ∀ j, (μ : (C.restPart.baseChange realAugmentation).Chains 3) j =
      ((n (C.complex.order 3 ((C.split 3).symm (.inr j))) *
        m 3 (C.complex.order 3 ((C.split 3).symm (.inr j))) : ℤ) : ℝ)) :
    ∃ hbC : C.complex.realComplex.HomologyBasis, C.complex.IsPositiveBasis η hbC ∧
      0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign C.split 3 : ℤ) : ℝ) *
        C.complex.realComplex.signRefinedTorsion hbC *
          ((C.circlePart.baseChange realAugmentation).signRefinedTorsion C.basis *
            (C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) := by
  classical
  -- the kernel and the linking cut
  obtain ⟨b, x, y, hx, hxy, hker⟩ := exists_integral_kernel_basis L.linkingMatrix
  set R := C.complex.realComplex
  set A := C.circlePart.baseChange (realAugmentation (G := Abelianization (FundamentalGroup M x₀)))
    with hA
  set c' : Fin (N + 1) → Fin L.numComponents := Fin.cast hN.symm
  let e' : Fin (N + 1) ≃ Fin L.numComponents := finCongr hN.symm
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (L.linkingMatrix.map Int.cast).submatrix c' c'
  have hsum : ∀ v : Fin L.numComponents → ℝ, ∑ a, v (c' a) = ∑ c, v c := fun v => e'.sum_comp v
  have hsum' : ∀ v : Fin L.numComponents → A.Chains 1, ∑ a, v (c' a) = ∑ c, v c := fun v =>
    e'.sum_comp v
  have hB : B.IsHermitian := by
    ext a a'
    simp [B, L.isSymm_linkingMatrix.apply]
  have hBx : ∀ i, B *ᵥ (fun a => (x i (c' a) : ℝ)) = 0 := fun i => funext fun a => by
    have h1 : ((L.linkingMatrix *ᵥ x i) (c' a) : ℝ) = 0 := by rw [hx i]; simp
    refine Eq.trans ?_ h1
    simp only [mulVec, dotProduct, B, submatrix_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
    exact hsum fun c => (L.linkingMatrix (c' a) c : ℝ) * (x i c : ℝ)
  have hBxy : ∀ i j, (fun a => (y i (c' a) : ℝ)) ⬝ᵥ (fun a => (x j (c' a) : ℝ)) =
      if i = j then 1 else 0 := fun i j => by
    have h1 : ((y i ⬝ᵥ x j : ℤ) : ℝ) = if i = j then 1 else 0 := by
      rw [hxy]; split_ifs <;> simp
    rw [← h1]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    exact hsum fun c => (y i c : ℝ) * (x j c : ℝ)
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
  obtain ⟨hbC, z, b₀, b₃, hz, hz₀, ⟨e₁, hz₁⟩, ⟨e₂, hz₂⟩, hz₃, hpos⟩ :=
    BasedChainComplex.exists_homologyBasis_of_linkingCut (C := R) (A := A)
      (Q := C.restPart.baseChange realAugmentation) C.split
      (BasedChainComplex.blockForm_baseChange C.split C.submatrix_differential realAugmentation)
      C.length_eq.le C.circlePart_length.le C.restPart_length.le (C.circlePart_rank 2 le_rfl)
      (C.circlePart_rank 3 (by norm_num)) hB _ _ hBx hBxy hBker C.basis hbQ
      (fun a => Pi.single (C.point (c' a)) 1) (fun a => ⟨_, C.core_mem_cycles (c' a)⟩)
      arc surface μ (C.betti_zero.trans hN) (C.betti_one.trans hN) bQ₀ bQ₁ bQ₂ bQ₃
      (fun j => (C.basis_zero j (c' (j.cast (C.betti_zero.trans hN))) rfl).symm)
      (fun j => (C.basis_one j (c' (j.cast (C.betti_one.trans hN))) rfl).symm)
      harc hsurface hμ darc (fun a => by
        have h1 := C.d_coreSurface hτ g hs hh hQ hε hδ hm hcyc hfund (hf (c' a))
        refine Eq.trans ?_ (h1.trans ?_)
        · exact congrArg (fun v => R.d 1 (joinChain (C := R) (A := A)
            (B := C.restPart.baseChange realAugmentation) C.split 2 (0, v))) (funext (surface_eq a))
        · exact congrArg (fun v => subIncl (C := R) (A := A)
            (B := C.restPart.baseChange realAugmentation) C.split 1 (-v))
            (e'.sum_comp fun c => (L.linkingMatrix (c' a) c : ℝ) • fun e => (C.core c e : ℝ)).symm)
  refine ⟨hbC, ?_, ?_⟩
  swap
  · have hσp : sigPos B.toQuadraticForm' = L.sigmaPos :=
      sigPos_submatrix_cast hN.symm (L.linkingMatrix.map Int.cast)
    rw [← hσp]
    exact hpos
  obtain ⟨loops, fh, hdual, -, -, hpt, hrep₁, hrep₂, hrep₃⟩ :=
    C.exists_cutCycles hτ g hs hQ hε hδ hm hcyc hfund hf hx hxy hker
  refine CellularChainComplex.isPositiveBasis_of_dualCycles hη hbC b₀ e₁ e₂ b₃
    C.length_eq (cellCenter 0 (C.complex.order 0
      ((C.split 0).symm (.inl (C.point (c' (Fin.last N))))))) hfund hdual z hz
    (fun j => hz₀ j ▸ hpt _) ?_ ?_ ?_
  · -- the loops
    intro j
    rw [hz₁ j]
    refine (congrArg (fun v => C.complex.RepresentsChain 1 v (loops (j.cast e₁))) ?_).mpr
      (hrep₁ _)
    exact congrArg _ (hsum' fun c => (y (j.cast e₁) c : ℝ) • fun e => (C.core c e : ℝ))
  · -- the surfaces
    intro j
    rw [hz₂ j]
    refine (congrArg (fun v => C.complex.RepresentsChain 2 v _) ?_).mpr (hrep₂ (j.cast e₂))
    refine congrArg (fun v => joinChain (C := R) (A := A)
      (B := C.restPart.baseChange realAugmentation) C.split 2 (0, v)) (funext fun l => ?_)
    refine (Finset.sum_apply l _ _).trans ?_
    push_cast
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (hsum fun c => (x (j.cast e₂) c : ℝ) *
      (faceCoefficient n hs.facet (fun t k => f c
        (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k))
        (C.complex.order 2 ((C.split 2).symm (.inr l))) : ℝ) *
          ((m 2 (C.complex.order 2 ((C.split 2).symm (.inr l))) : ℤ) : ℝ))
    refine (congrArg ((x (j.cast e₂) (c' a) : ℝ) * ·) (surface_eq a l)).trans ?_
    simp only [c']
    push_cast
    ring
  · -- the fundamental cycle
    intro j
    rw [hz₃ j]
    refine (congrArg (fun v => C.complex.RepresentsChain 3 v _) ?_).mpr hrep₃
    exact congrArg (fun v => joinChain (C := R) (A := A)
      (B := C.restPart.baseChange realAugmentation) C.split 3 (0, v)) (funext μ_eq)

end EulerSpider.CircleCut

end Canon

end
