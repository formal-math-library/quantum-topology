import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PolygonSection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision

/-!
# Subdivisions adapted to the cores of a surgery

The cores of disjoint solid tori in a triangulated three-manifold, in particular the new cores of
a surgery gluing, are moved, inside their tori, onto full subcomplexes of a smooth subdivision of
the triangulation.

## Main results

* `Canon.exists_subdivision_sections`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon.Link Canon.SolidTorusCore

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (T : SmoothTriangulation 3 M) [CWComplex (univ : Set M)]

/-- Disjoint closed solid tori, given by smooth periodic maps, have their cores carried by a
homeomorphism homotopic to the identity, which keeps the meridian discs and fixes the points off
the tori, onto full subcomplexes of a smooth subdivision of the triangulation, no face of their
union meeting two of them. -/
theorem exists_subdivision_sections (hT : T.IsCellStructure) {ι : Type*} [Fintype ι]
    {σ : ι → ℝ × ℂ → M}
    (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, ‖p.2‖ ≤ 1 → ‖q.2‖ ≤ 1 → σ i p = σ j q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) :
    ∃ (T' : SmoothTriangulation 3 M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (h : M ≃ₜ M)
      (Q : ι → Finset (Fin T'.numVertices)) (f : ι → C(ℝ, ℂ)),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ i t z, ‖z‖ ≤ 1 → h (σ i (t, z)) = σ i (t, discPush (f i t) z)) ∧
      (∀ i t, f i (t + 1) = f i t) ∧ (∀ i t, ‖f i t‖ < 1) ∧ (∀ i, LipschitzWith 1 (f i)) ∧
      (∀ x, (∀ i t z, ‖z‖ < 1 → σ i (t, z) ≠ x) → h x = x) ∧
      (∀ i, h '' range (fun t => σ i (t, 0)) = T'.simplex (Q i)) ∧
      T'.simplex (Finset.univ.biUnion Q) = (⋃ i, T'.simplex (Q i)) ∧
      ∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q → ∃ i, t ⊆ Q i := by
  classical
  choose z hz m u hu hu₁ hs using fun i => exists_parallel_in_simplices T
    (hσd i) (show (0 : ℝ) < 1 / 2 by norm_num)
  choose f S hfper hflt hflip hS hfS using fun i => exists_polygon_section T
    (hσd i) (hσp i) (hz i) (hu i) (hu₁ i) (hs i)
  obtain ⟨T', X', p, hbar, hp, hQ⟩ := T.exists_smooth_subdivision hT (Finset.univ.biUnion S)
  choose Q hQi using fun i => hQ (S i) (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
  let N : ι → SolidTorus → M := fun i a => onSolidTorus (σ i) (a.1, a.2)
  have hσc : ∀ i, Continuous (σ i) := fun i => continuous_iff_continuousAt.2 fun q =>
    (hσd i q).contMDiffAt.continuousAt
  have hN : ∀ i j a b, N i a = N j b → i = j ∧ a = b := fun i j a b e => by
    obtain ⟨hij, hw, k, hk⟩ := hσ i j _ _ (mem_closedBall_zero_iff.1 a.2.2)
      (mem_closedBall_zero_iff.1 b.2.2) e
    exact ⟨hij, Prod.ext (circle_eq_of_arg hk) (Subtype.ext hw.symm)⟩
  have hNe : ∀ i, IsClosedEmbedding (N i) := fun i => Continuous.isClosedEmbedding
    ((continuous_onSolidTorus (hσp i) (hσc i)).comp (by fun_prop)) fun a b e => (hN i i a b e).2
  have hNo : ∀ i, IsOpen (N i '' SolidTorus.openPart) := fun i =>
    isOpen_onSolidTorus_openPart (hσp i) (hσd i)
  let fc : ι → Circle → ℂ := fun i a => onSolidTorus (fun q : ℝ × ℂ => f i q.1) (a, 0)
  have hfc : ∀ i, Continuous (fc i) := fun i => (continuous_onSolidTorus
    (f := fun q : ℝ × ℂ => f i q.1) (fun t _ => hfper i t) (by fun_prop)).comp (by fun_prop)
  obtain ⟨h, hhom, hh, hfix⟩ := exists_homeomorph_sections hNe
    (fun i j a b e => (hN i j a b e).1) hNo hfc fun i a => hflt i _
  have hshift : ∀ i t w, ‖w‖ ≤ 1 → h (σ i (t, w)) = σ i (t, discPush (f i t) w) := by
    intro i t w hw
    have hcover : ∀ v, onSolidTorus (σ i) (tubeCover (t, v)) = σ i (t, v) := fun v =>
      onSolidTorus_tubeCover (hσp i) (t, v)
    have hf : fc i (tubeCover (t, 0)).1 = f i t :=
      onSolidTorus_tubeCover (f := fun q : ℝ × ℂ => f i q.1) (fun t _ => hfper i t) (t, 0)
    have key := hh i ((tubeCover (t, w)).1, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
    rw [show N i ((tubeCover (t, w)).1, ⟨w, mem_closedBall_zero_iff.2 hw⟩) =
      σ i (t, w) from hcover w] at key
    rw [key]
    show onSolidTorus (σ i) ((tubeCover (t, w)).1, discPush (fc i (tubeCover (t, 0)).1) w) = _
    rw [hf]
    exact hcover (discPush (f i t) w)
  have himage : ∀ i, h '' range (fun t => σ i (t, 0)) = T'.simplex (Q i) := fun i => by
    rw [hQi, ← hfS, ← range_comp]
    exact congrArg range (funext fun t => by
      simp only [Function.comp_apply, hshift i t 0 (by simp), discPush, norm_zero, sub_zero,
        one_smul, zero_add])
  obtain ⟨Qall, hall⟩ := hQ _ subset_rfl
  have hunion : T'.simplex Qall = ⋃ i, T'.simplex (Q i) := by
    simp only [hall, hQi, Finset.set_biUnion_biUnion, preimage_iUnion, image_iUnion,
      Finset.mem_univ, iUnion_true]
  have hsimplex : T'.simplex (Finset.univ.biUnion Q) = ⋃ i, T'.simplex (Q i) := by
    refine subset_antisymm ((image_mono (preimage_mono (closedSimplex_mono ?_))).trans
      hunion.subset) (iUnion_subset fun i => image_mono (preimage_mono (closedSimplex_mono
        (Finset.subset_biUnion_of_mem Q (Finset.mem_univ i)))))
    refine Finset.biUnion_subset.2 fun i _ v hv => ?_
    -- a vertex is a point of the subcomplex which it spans
    have hv' : (Pi.single v 1 : Fin T'.numVertices → ℝ) ∈ closedSimplex ({v} : Finset _) :=
      ⟨single_mem_stdSimplex ℝ v, fun w hw => by simp [Finset.mem_singleton.not.1 hw]⟩
    let x : geometricRealization T'.complex :=
      ⟨_, mem_iUnion₂.2 ⟨_, T'.complex.singleton_mem v, hv'⟩⟩
    obtain ⟨y, hy, hxy⟩ := hunion.superset (mem_iUnion.2 ⟨i, x,
      closedSimplex_mono (Finset.singleton_subset_iff.2 hv) hv', rfl⟩)
    by_contra hnot
    have h1 := hy.2 v hnot
    rw [T'.homeo.injective hxy] at h1
    simp [x] at h1
  refine ⟨T', X', p, h, Q, f, hbar, hp, hhom, hshift, hfper, hflt, hflip, fun x hx => hfix x fun i
      => ?_,
    himage, hsimplex, fun t ht hsub => ?_⟩
  · rintro ⟨q, hq, e⟩
    exact hx i _ _ hq e
  -- the barycentre of a face in the union lies in one of the subcomplexes
  have hb := simplexBarycentre_mem_openSimplex (T'.complex.isRelLowerSet_faces ht).1
  let x : geometricRealization T'.complex := ⟨_, mem_iUnion₂.2 ⟨t, ht, hb.1⟩⟩
  obtain ⟨i, y, hy, hxy⟩ :=
    mem_iUnion.1 (hsimplex.subset ⟨x, closedSimplex_mono hsub hb.1, rfl⟩)
  refine ⟨i, fun v hv => by_contra fun hn => (hb.2 v hv).ne' ?_⟩
  rw [T'.homeo.injective hxy] at hy
  exact hy.2 v hn

variable {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

end Canon

end
