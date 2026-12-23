import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualEdgeValues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffClasses

/-!
# The classes of a cut on the simplices off the cores

At a cut along the carried cores of a surgery the other cells have as classes arcs, the surfaces of
the linking cocycles on the halves of the dual edges and the fundamental cycle. Carried to the
simplices off the cores these are arcs, the boundaries of the fundamental cycle weighted by minus
the linking values between the barycentres, and the fundamental cycle.

## Main results

* `Canon.EulerSpider.CircleCut.exists_offClasses`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Canon.BasedChainComplex (IsSquareZero offComplex offChain monomialEquiv mapHomologyBasis
  faceEquiv weightedChain)
open Canon.CellularChainComplex (realAugmentation)

namespace Canon.EulerSpider.CircleCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {V : Type} [Fintype V] [LinearOrder V] {q : M → V → ℝ}
  {face : ∀ n, Cell M n → Finset V} {C : Finset V}
  [DecidablePred fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C]
  {hR : IsSquareZero (fun a : {a : Σ n, Cell M n // ¬face a.1 a.2 ⊆ C} => a.1.1)
    fun r t => ((simplexIncidence (face r.1.1 r.1.2) (face t.1.1 t.1.2) : ℤ) : ℝ)}

/-- A basis of the homology of the other cells by arcs, surfaces and the fundamental cycle is
carried to the simplices off the cores to a basis by the restrictions of the arcs, of the weighted
boundaries of the fundamental cycle and of the fundamental cycle. -/
theorem exists_offClasses (g : L.IsSurgeryGluing o τ ψ σ) (h : M ≃ₜ M)
    (hs : IsSimplicialCells q face) (hC : ∀ F : Cell M 2, ¬face 2 F ⊆ C)
    {S : Set M} (hS : S = q ⁻¹' closedSimplex C)
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥Sᶜ) (he' : ∀ p, (e p : M) = h (ψ p.1))
    {f : Fin L.numComponents → SingularSimplex M 1 → ℤ}
    (hf : ∀ i s, f i ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle i s)
    {pt : (Σ n, Cell M n) → ↥Sᶜ}
    (hpt : ∀ a, ¬face a.1 a.2 ⊆ C → q (pt a) = simplexBarycentre (face a.1 a.2))
    {W : ↥Sᶜ → ↥Sᶜ → Fin L.numComponents → ℤ}
    {θ : ↥Sᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ (t : Cell M 3) (z w : ↥Sᶜ) (γ : Path z w),
      (∀ l, q (γ l) ∈ closedSimplex (face 3 t)) → ∀ i, W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ w i - θ z i)
    {x : M} {s : EulerSpider M x} {k : ℕ} {δ : Fin k → C(Circle, M)} (K : s.CircleCut δ)
    (m : ∀ n, Cell M n → ℤˣ)
    {π : ∀ i, Fin ((K.restPart.baseChange realAugmentation).rank i) ≃
      Fin (((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
          (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
            (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).rank i)}
    (he : ∀ i y, ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
        (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
          (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).d i
        (monomialEquiv (C := K.restPart.baseChange realAugmentation) π
          (fun i j => m i (K.complex.order i ((K.split i).symm (.inr j)))) (i + 1) y) =
      monomialEquiv (C := K.restPart.baseChange realAugmentation) π
        (fun i j => m i (K.complex.order i ((K.split i).symm (.inr j)))) i
        ((K.restPart.baseChange realAugmentation).d i y))
    (hπ : ∀ i j, (faceEquiv (fun a : {a : Σ n, Cell M n // ¬face a.1 a.2 ⊆ C} => a.1.1) i
      (π i j)).1.1 = ⟨i, K.complex.order i ((K.split i).symm (.inr j))⟩)
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ l : Fin 4, (if hs.facet t l = F then (-1) ^ (l : ℕ) * n t else 0) = 0)
    {N : ℕ} (hN : L.numComponents = N + 1)
    {hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis}
    (bQ₀ : (K.restPart.baseChange realAugmentation).betti 0 = 0)
    (bQ₁ : (K.restPart.baseChange realAugmentation).betti 1 = N)
    (bQ₂ : (K.restPart.baseChange realAugmentation).betti 2 = N + 1)
    (bQ₃ : (K.restPart.baseChange realAugmentation).betti 3 = 1)
    (arc : Fin N → (K.restPart.baseChange realAugmentation).cycles 1)
    (harc : ∀ j, (K.restPart.baseChange realAugmentation).homologyMk 1 (arc (j.cast bQ₁)) =
      hbQ 1 j)
    (arc' : Fin N → (Σ n, Cell M n) → ℝ)
    (arc_eq : ∀ a j, (arc a : (K.restPart.baseChange realAugmentation).Chains 1) j =
      ((m 1 (K.complex.order 1 ((K.split 1).symm (.inr j))) : ℤ) : ℝ) *
        arc' a ⟨1, K.complex.order 1 ((K.split 1).symm (.inr j))⟩)
    (surface : Fin (N + 1) → (K.restPart.baseChange realAugmentation).cycles 2)
    (hsurface : ∀ j, (K.restPart.baseChange realAugmentation).homologyMk 2
      (surface (j.cast bQ₂)) = hbQ 2 j)
    (surface_eq : ∀ b j, (surface b : (K.restPart.baseChange realAugmentation).Chains 2) j =
      ((faceCoefficient n hs.facet (fun t l => f (b.cast hN.symm)
          (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) l))
        (K.complex.order 2 ((K.split 2).symm (.inr j))) *
          m 2 (K.complex.order 2 ((K.split 2).symm (.inr j))) : ℤ) : ℝ))
    (top : (K.restPart.baseChange realAugmentation).cycles 3)
    (htop : ∀ j, (K.restPart.baseChange realAugmentation).homologyMk 3 top = hbQ 3 j)
    (top_eq : ∀ j, (top : (K.restPart.baseChange realAugmentation).Chains 3) j =
      ((n (K.complex.order 3 ((K.split 3).symm (.inr j))) *
        m 3 (K.complex.order 3 ((K.split 3).symm (.inr j))) : ℤ) : ℝ))
    {μ : (Σ n, Cell M n) → ℝ} (hμn : ∀ t, μ ⟨3, t⟩ = n t) (hsupp : ∀ a, μ a ≠ 0 → a.1 = 3)
    {G : Fin (N + 1) → (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ}
    (hG : ∀ b r t, ¬face r.1 r.2 ⊆ C → simplexIncidence (face r.1 r.2) (face t.1 t.2) ≠ 0 →
      G b r t = ((-W (pt t) (pt r)) (b.cast hN.symm) : ℤ)) :
    (∀ a r, ¬face r.1 r.2 ⊆ C → r.1 = 0 → weightedChain
        ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))) 1
          (arc' a) r = 0) ∧
      ∃ (_ : ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
          (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
            (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).betti 0 = 0)
              (b₁ : ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n,
                Cell M n => a.1) (d := ((fun r t : Σ n,
                  Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2)))) (off := fun a : Σ n,
                    Cell M n => ¬face a.1 a.2 ⊆ C) hR)).betti 1 = N)
        (b₂ : ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).betti 2 = N + 1)
        (_ : ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).betti 3 = 1)
        (z : ∀ i, Fin (((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).betti i) →
                ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n,
                  Cell M n => a.1) (d := ((fun r t : Σ n,
                    Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
                      (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).cycles i),
        (∀ i j, ((offComplex (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR)).homologyMk i (z i j) =
          mapHomologyBasis (C := K.restPart.baseChange realAugmentation) _ he hbQ i j) ∧
        (∀ j, (z 1 j).1 = (offChain (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR) 1 (arc' (j.cast b₁))) ∧
        (∀ j, (z 2 j).1 = (offChain (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR) 2
                (weightedChain ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2)
                  (face t.1 t.2))) (G (j.cast b₂)) μ)) ∧
        ∀ j, (z 3 j).1 = (offChain (σ := Σ n, Cell M n) (deg := fun a : Σ n, Cell M n => a.1)
            (d := ((fun r t : Σ n, Cell M n => simplexIncidence (face r.1 r.2) (face t.1 t.2))))
              (off := fun a : Σ n, Cell M n => ¬face a.1 a.2 ⊆ C) hR) 3 μ := by
  subst hS
  let d : (Σ n, Cell M n) → (Σ n, Cell M n) → ℤ := ((fun r t : Σ n, Cell M n => simplexIncidence
      (face r.1 r.2) (face t.1 t.2)))
  have hfac : ∀ r t : Σ n, Cell M n, d r t ≠ 0 → ∃ v ∈ face t.1 t.2, (face t.1 t.2).erase v =
      face r.1 r.2 := fun r t hd => exists_erase_of_simplexIncidence_ne_zero hd
  have hdeg : ∀ r t : Σ n, Cell M n, d r t ≠ 0 → t.1 = r.1 + 1 := fun r t hd => by
    obtain ⟨v, hv, hvr⟩ := hfac r t hd
    have h₁ := congrArg Finset.card hvr
    rw [Finset.card_erase_of_mem hv, hs.card_face, hs.card_face] at h₁
    omega
  have hup : ∀ r t : Σ n, Cell M n, ¬face r.1 r.2 ⊆ C → d r t ≠ 0 → ¬face t.1 t.2 ⊆ C :=
    fun r t hr hd ht => by
      obtain ⟨v, -, hvr⟩ := hfac r t hd
      exact hr (hvr ▸ (Finset.erase_subset v _).trans ht)
  let a : Fin (N + 1) → Cell M 3 → Fin 4 → ℤ := fun b t l =>
    f (b.cast hN.symm) (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) l)
  let surf : Fin (N + 1) → (Σ n, Cell M n) → ℝ := fun b =>
    Function.extend (Sigma.mk 2) (fun F => (faceCoefficient n hs.facet (a b) F : ℝ)) 0
  have hsurf : ∀ b F, surf b ⟨2, F⟩ = faceCoefficient n hs.facet (a b) F := fun b F =>
    sigma_mk_injective.extend_apply _ _ F
  refine BasedChainComplex.exists_offClasses (d := d) hR he hdeg hup hbQ bQ₀ bQ₁ bQ₂ bQ₃ arc harc
    arc' (fun a j => ?_) surface hsurface surf (fun b j => ?_) top htop μ (fun j => ?_)
    (fun b => weightedChain d (G b) μ)
    (fun b r => -((θ (pt r) (b.cast hN.symm) : ℤ) : ℝ) * μ r) fun b r hr h₂ => ?_
  · rw [arc_eq, hπ]
  · rw [surface_eq, hπ, hsurf, Int.cast_mul, mul_comm]
  · rw [top_eq, hπ, hμn, Int.cast_mul, mul_comm]
  · obtain ⟨l, F⟩ := r
    obtain rfl : l = 2 := h₂
    rw [hsurf]
    refine hs.weightedChain_eq_faceCoefficient_sub hμn hsupp hcyc (a b) F fun t l htl => ?_
    have hd : d ⟨2, F⟩ ⟨3, t⟩ ≠ 0 := by
      rw [show d ⟨2, F⟩ ⟨3, t⟩ = _ from hs.simplexIncidence_face_two F t, Finset.sum_eq_single l]
      · simp [htl]
      · intro p _ hp
        rw [if_neg fun hpF => hp ?_]
        have := congrArg (face 2) (hpF.trans htl.symm)
        rw [hs.face_facet, hs.face_facet] at this
        exact ((face 3 t).orderEmbOfFin (hs.card_face 3 t)).injective
          (Finset.erase_injOn _ (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
            this)
      · simp
    subst htl
    have key := hs.neg_linkingValue_facet_eq g h e he' (hf (b.cast hN.symm)) t l (hC _)
      (hpt ⟨2, _⟩ (hC _)) (hpt ⟨3, t⟩ (hup ⟨2, _⟩ _ (hC _) hd))
      (fun z w γ hγ => hW t z w γ hγ _)
    rw [hG b _ _ (hC _) hd]
    simp only [Pi.neg_apply, a]
    exact_mod_cast key

end Canon.EulerSpider.CircleCut

end
