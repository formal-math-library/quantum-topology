import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutClasses
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SetupBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.SurgerySign

/-!
# The positive basis of a cut along the cores and the sign of the torsion off them

At a setup of a surgery with a knot that links every component once, the positive basis of a cut
along the carried cores restricts to a basis off the cores at which the signed torsion is `(-1)`
to the number of components times one monomial times the Alexander–Conway function.

## Main results

* `Canon.SpatialFramedLink.exists_cutBasis_sign`
-/

noncomputable section

open Set Function Topology Complex
open scoped Manifold ContDiff Real
open Canon.BasedChainComplex (IsSquareZero twist ofFaces monomialEquiv mapHomologyBasis faceEquiv
  offComplex)
open Canon.CellularChainComplex (realAugmentation)
open Canon.SolidTorusCore

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T T' : SmoothTriangulation 3 M} {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {U : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {fA : (Fin L.numComponents → ℂ) → ℂ}

open Classical in
/-- The positive basis of a cut along the cores and the sign of the torsion off them. -/
theorem exists_cutBasis_sign (hT : T.IsBarycentricCellStructure)
    (hFl : T.IsFlagSubdivision T' F) (hne : L.numComponents ≠ 0)
    (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (hlk : ∀ j i, ∃ hd : AreDisjointLoops (U.curve j) (L.curve i), Canon.linkingNumber hd = 1)
    (hτ₀ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g₀ : L.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ : L.toLink.HasTubeFramings (fun i q => τ i (q.1, squeeze (δ i) q.2)) L.framingNumber)
    (gl : L.toLink.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    {η : HomologyOrientation M} (hη : IsCanonicalHomologyOrientation o η)
    (hfA : L.toLink.IsAlexanderConwayFunction fA)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1)
    [Fintype (Σ n, Cell M n)]
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hφ : IsIsotopicToIdIn (𝓡 3)
      (T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ φ)
    (e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ
      ↥(T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ)
    (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {θ : ↥(T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ → Fin L.numComponents → ℤ}
    {W : ↥(T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ →
      ↥(T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex _)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ w i - θ z i)
    {pt : {s // s ∈ T.complex.faces} →
      ↥(T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)))ᶜ}
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ Finset.univ.biUnion (fun i => Q (Sum.inl i)) →
      (pt (cell b) : M) = cellCenter b.1 b.2)
    {μ : ∀ n, Cell M n → ℤˣ}
    (hμc : ∀ n b, CellCongr ((T.toTriangulation.isSimplicialCells cell hcell).simplexOf b).toChain
      ((μ n b : ℤ) • SingularSimplex.toChain ((cellMap n b).comp (simplexToCube n))))
    {sgn : Fin L.numComponents → ℤˣ}
    (hsgn : ∀ i, ((sgn i : ℤ) : ℝ) = tubeSign (fun q => τ i (q.1, squeeze (δ i) q.2)))
    {δc : Fin L.numComponents → C(Circle, M)}
    (hδc : ∀ i (t : ℝ), δc i (Circle.exp (2 * π * t)) =
      φ (g (σ i (((sgn i : ℤ) : ℝ) * t, squeeze (δ i) 0))))
    {x : M} {s : EulerSpider M x} (K : s.CircleCut δc)
    (hR : IsSquareZero
      (fun b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ Finset.univ.biUnion (fun i => Q (Sum.inl i))} =>
        b.1.1)
      fun r t => (simplexIncidence (cell r.1).1 (cell t.1).1 : ℝ))
    (π' : ∀ i, Fin ((K.restPart.baseChange realAugmentation).rank i) ≃
      Fin ((ofFaces _ _ hR).rank i))
    (hmap : ∀ i y, (ofFaces _ _ hR).d i
        (monomialEquiv π' (fun i l => μ i (K.complex.order i ((K.split i).symm (.inr l)))) (i + 1)
          y) =
      monomialEquiv π' (fun i l => μ i (K.complex.order i ((K.split i).symm (.inr l)))) i
        ((K.restPart.baseChange realAugmentation).d i y))
    (hπ : ∀ i l, (faceEquiv (fun b : {b : Σ n, Cell M n //
        ¬(cell b).1 ⊆ Finset.univ.biUnion (fun i => Q (Sum.inl i))} => b.1.1) i (π' i l)).1.1 =
      ⟨i, K.complex.order i ((K.split i).symm (.inr l))⟩) :
    ∃ (hbC : K.complex.realComplex.HomologyBasis)
      (hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis),
      K.complex.IsPositiveBasis η hbC ∧
      0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign K.split 3 : ℤ) : ℝ) *
        K.complex.realComplex.signRefinedTorsion hbC *
          ((K.circlePart.baseChange realAugmentation).signRefinedTorsion K.basis *
            (K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) ∧
      ∃ D : Set (Fin L.numComponents → ℂ), Dense D ∧ ∃ k' : Fin L.numComponents → ℤ,
        ∀ v ∈ D, (∀ i, exp (2 * v i) ≠ 1) →
        ∀ (hq : IsSquareZero
          (fun b : {b : Σ n, Cell M n //
            ¬(cell b).1 ⊆ Finset.univ.biUnion (fun i => Q (Sum.inl i))} => b.1.1)
          (twist (fun r t => simplexIncidence (cell r.1).1 (cell t.1).1)
            fun r t => exponentChar v (-W (pt (cell t.1)) (pt (cell r.1))) : _ → _ → ℂ))
          (hF : (ofFaces _ _ hq).IsAcyclic),
          ((SignType.sign ((ofFaces _ _ hR).signRefinedTorsion
              (mapHomologyBasis _ hmap hbQ)) : ℤ) : ℂ) * hF.torsion =
            (-1) ^ L.numComponents * exp (∑ i, (k' i : ℂ) * v i) * fA v := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := finite_cell (X := M) 3
  have : Fintype (Cell M 3) := Fintype.ofFinite _
  have hsucc := Nat.exists_eq_succ_of_ne_zero hne
  obtain ⟨N, hN⟩ := hsucc
  let C := Finset.univ.biUnion fun i => Q (Sum.inl i)
  have hφC : ∀ q ∈ T.simplex C, φ q = q := fun q hq => by
    obtain ⟨Φ, -, -, -, h₁, A, -, hA, hfix⟩ := id hφ
    rw [← congrFun h₁ q]
    exact hfix 1 q fun hqA => hA hqA hq
  -- the classes of the cut
  have hbasis := exists_setup_positiveBasis S hτ gl hη cell hcell (hφ.mono (subset_univ _)) hφC
    hμc hsgn hδc K hN
  obtain ⟨nz, fc, bQ₁, bQ₂, arc, arc', surface, top, hbC, hbQ, hcyc, hfund, hfc, hpos, hsign, bQ₀,
    bQ₃, harc, arc_eq, hone, hsurface, surface_eq, htop, top_eq⟩ := hbasis
  refine ⟨hbC, hbQ, hpos, hsign, ?_⟩
  -- the barycentres and the weights
  have hcentres := SmoothTriangulation.exists_centres_off hT cell hcell
    (e ⟨SphereThree.northPole, L.toLink.northPole_notMem_sphereImage⟩) (C := C)
  obtain ⟨ptb, hptb, -⟩ := hcentres
  have hbary : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C →
      (T.homeo.symm (pt (cell b) : M) : Fin T.numVertices → ℝ) = simplexBarycentre (cell b).1 :=
    fun b hb => by
      rw [hpt b hb, ← (hptb b hb).1]
      exact (hptb b hb).2
  let μ₃ : (Σ n, Cell M n) → ℝ := fun a => if h3 : a.1 = 3 then (nz (h3 ▸ a.2) : ℝ) else 0
  have hμn : ∀ t, μ₃ ⟨3, t⟩ = nz t := fun t => by simp [μ₃]
  have hμ₃ : ∀ a, μ₃ a ≠ 0 → a.1 = 3 := fun a ha => by
    by_contra h3
    exact ha (by simp [μ₃, h3])
  let G : Fin (N + 1) → (Σ n, Cell M n) → (Σ n, Cell M n) → ℝ := fun b r t =>
    ((-W (pt (cell t)) (pt (cell r))) (b.cast hN.symm) : ℤ)
  have hC2 : ∀ F : Cell M 2, ¬(cell ⟨2, F⟩).1 ⊆ C := fun F hF => by
    have h2 := S.card_le_two gl hcell (cell ⟨2, F⟩).2 (hF.trans (Finset.biUnion_subset.2
      fun i _ => Finset.subset_biUnion_of_mem Q (Finset.mem_univ (Sum.inl i))))
    rw [(hcell ⟨2, F⟩).1] at h2
    simp at h2
  have hclasses := EulerSpider.CircleCut.exists_offClasses (L := L.toLink) gl
    (g.trans φ.toHomeomorph) (T.toTriangulation.isSimplicialCells cell hcell) (C := C) hC2
    (T.simplex_eq_preimage_closedSimplex C) e he hfc (pt := fun a => pt (cell a)) hbary
    (fun t z w γ hγ => hW _ (cell ⟨3, t⟩).2 z w γ fun l =>
      (T.simplex_eq_preimage_closedSimplex _).ge (hγ l))
    K μ hmap hπ hcyc hN bQ₀ bQ₁ bQ₂ bQ₃ arc harc arc' arc_eq surface hsurface surface_eq top htop
    top_eq hμn hμ₃ (G := G) (fun b r t _ _ => rfl)
  obtain ⟨harc₀, b₀, b₁, b₂, b₃, z, hz, z₁, z₂, z₃⟩ := hclasses
  exact exists_exponent_sign_mul_torsion_off_cores hT hFl hN S hU hlk hτ₀ g₀ gl hfA cell hcell
    (C := C) rfl hφ e he hW hpt hcyc hfund hμn hμ₃ hR (mapHomologyBasis _ hmap hbQ) b₀ b₁ b₂ b₃ arc'
    harc₀ hone z hz z₁ G (fun b r t _ _ => rfl) z₂ z₃

end Canon.SpatialFramedLink

end
