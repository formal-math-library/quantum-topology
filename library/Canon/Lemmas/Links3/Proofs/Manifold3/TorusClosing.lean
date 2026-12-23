import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Closing
import Canon.Lemmas.Topology.TorusCone
import Canon.Other.Proofs.Lemmas.Manifold.SideCollarBoundary
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Closings are Dehn fillings

In the proofs about torsion a closing of a manifold `E` with torus ends is a closed manifold that
contains `E` as the complement of the cores of solid tori, one for each end.  Without the open
halves of its ends, `E` is a compact manifold bounded by tori.  The closings of `E` are the official
Dehn fillings of this manifold along all its boundary tori.

## Main results

* `isDehnFilling`: every closing is a Dehn filling.
* `isDehnFilling_iff`: the Dehn fillings with given slopes are the closings with these meridians.
-/

open Set Metric Topology Manifold3 SeibergWitten.TorsionSide

noncomputable section

namespace Published3.Links.TorusClosing

variable (E : TorusManifold)

/-- The compact part of a manifold with torus ends: what is left without the open halves of the
ends. -/
def compactPart : Set E.carrier := (⋃ i, E.torusEnd i '' {p | 0 < p.2})ᶜ

variable {E} in
/-- The points of an end that lie in the compact part. -/
theorem torusEnd_mem_compactPart {i : Fin E.numEnds} {p : (Circle × Circle) × ℝ} :
    E.torusEnd i p ∈ compactPart E ↔ p.2 ≤ 0 := by
  rw [← not_lt]
  refine not_congr ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
  obtain ⟨j, q, hq, h⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by_contra fun hj =>
    disjoint_left.1 (E.disjoint_torusEnd hj) ⟨q, rfl⟩ ⟨p, h.symm⟩
  exact (E.isOpenEmbedding_torusEnd j).injective h ▸ hq

/-- The boundary torus of the compact part at an end. -/
def endTorus (i : Fin E.numEnds) (t : Circle × Circle) : compactPart E :=
  ⟨E.torusEnd i (t, 0), torusEnd_mem_compactPart.2 le_rfl⟩

/-- The compact part is a manifold with boundary, and the tori of the ends lie in the boundary. -/
theorem isTopologicalManifold_compactPart :
    TopManifold.IsTopologicalManifold 3 (compactPart E) ∧
      ∀ i, range (endTorus E i) ⊆ TopManifold.boundary 3 (compactPart E) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    ConeQuotient.chartedSpaceTorus
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Fin E.numEnds × (Circle × Circle)) :=
    Manifold.copiesChartedSpace _ _ _
  let C : (Fin E.numEnds × (Circle × Circle)) × ℝ → E.carrier := fun p =>
    E.torusEnd p.1.1 (p.1.2, p.2)
  have hC : IsOpenEmbedding C := IsOpenEmbedding.comp
    (g := fun p : Fin E.numEnds × ((Circle × Circle) × ℝ) => E.torusEnd p.1 p.2)
    (.of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (E.torusEnd i).continuous)
      (fun p q h => by
        obtain ⟨i, p⟩ := p
        obtain ⟨j, q⟩ := q
        obtain rfl : i = j := by_contra fun hij =>
          disjoint_left.1 (E.disjoint_torusEnd hij) ⟨p, rfl⟩ ⟨q, h.symm⟩
        exact Prod.ext rfl ((E.isOpenEmbedding_torusEnd i).injective h))
      (isOpenMap_prod_of_discrete_left.2 fun i => (E.isOpenEmbedding_torusEnd i).isOpenMap))
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have hopen : IsOpen (compactPart E \ range fun s => C (s, 0)) := by
    have h : compactPart E \ range (fun s => C (s, 0)) =
        (⋃ i, E.torusEnd i '' {p | 0 ≤ p.2})ᶜ := by
      ext x
      simp only [mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro ⟨h1, h2⟩ i ⟨p, hp, rfl⟩
        refine h2 ⟨(i, p.1), congrArg (E.torusEnd i) (Prod.ext rfl ?_)⟩
        exact le_antisymm hp (torusEnd_mem_compactPart.1 h1)
      · refine fun h => ⟨fun h' => ?_, fun ⟨p, hp⟩ => h p.1 ⟨(p.2, 0), le_refl (0 : ℝ), hp⟩⟩
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
        exact h i ⟨p, le_of_lt (show 0 < p.2 from hp), rfl⟩
    rw [h]
    exact (isClosed_iUnion_of_finite E.isClosed_image_torusEnd).isOpen_compl
  obtain ⟨h1, h2⟩ := Canon.isTopologicalManifoldWithBoundary_of_sideCollar (X := E.carrier)
    (Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 3)) hC (U := compactPart E)
    (fun p => torusEnd_mem_compactPart) hopen
  refine ⟨.ofOther h1, fun i => ?_⟩
  rw [TopManifold.boundary_eq_other_of_other h1]
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, hx, h⟩ := h2.ge ⟨(i, t), rfl⟩
  obtain rfl : x = endTorus E i t := Subtype.ext h
  exact hx

variable {E} (κ : E.Closing)

/-- The ends in the coordinates of the solid tori. -/
theorem incl_torusEnd_symm (i : Fin E.numEnds) (p : (Circle × Circle) × ℝ) :
    κ.incl (E.torusEnd i ((κ.coord i).symm p.1, p.2)) = κ.tubes.tube i (coreCoordinates p) := by
  rw [κ.incl_torusEnd, Diffeomorph.apply_symm_apply]

/-- A closed solid torus meets the compact part in the boundary torus. -/
theorem norm_eq_one_of_tube_eq {i : Fin E.numEnds} {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1)
    {y : compactPart E} (h : κ.tubes.tube i p = κ.incl y) :
    ‖p.2‖ = 1 ∧ y ∈ range (endTorus E i) := by
  have hp0 : p.2 ≠ 0 := fun h0 => κ.range_incl.le (mem_range_self (y : E.carrier))
    (h ▸ (κ.tubes.tube_mem_coreSet_iff i p).2 h0)
  obtain ⟨q, rfl⟩ := range_coreCoordinates.ge hp0
  rw [← incl_torusEnd_symm] at h
  have hy := κ.isOpenEmbedding_incl.injective h
  rw [norm_snd_coreCoordinates] at hp ⊢
  have h1 : q.2 ≤ 0 := torusEnd_mem_compactPart (p := ((κ.coord i).symm q.1, q.2)).1 (hy ▸ y.2)
  have h0 : q.2 = 0 := le_antisymm h1 (by simpa using hp)
  exact ⟨by simp [h0], _, Subtype.ext (by rw [← hy, h0]; rfl)⟩

/-- The boundary torus of a closed solid torus is the torus of the end. -/
theorem incl_endTorus (i : Fin E.numEnds) (t : Circle × Circle) :
    κ.incl (endTorus E i ((κ.coord i).symm t)) = κ.tubes.tube i (t.1, t.2) := by
  refine (incl_torusEnd_symm κ i (t, 0)).trans (congrArg _ ?_)
  simp [coreCoordinates]

/-- **Closings are Dehn fillings.**  A closing is the Dehn filling of the compact part along all
boundary tori, with the meridians of its solid tori as slopes. -/
theorem isDehnFilling : IsDehnFilling (compactPart E) (fun i => range (endTorus E i))
    (fun i u => endTorus E i ((κ.coord i).symm (1, u))) κ.space.carrier := by
  have : CompactSpace (compactPart E) := isCompact_iff_compactSpace.1 E.isCompact_compl
  obtain ⟨h1, h2⟩ := isTopologicalManifold_compactPart E
  refine IsDehnFillingGluing.isDehnFilling_of_subset_boundary (j := fun x => κ.incl x)
    (g := fun i x => κ.tubes.tube i (x.2, x.1))
    ⟨?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩ h1 h2
  · exact Continuous.isClosedEmbedding (by fun_prop) fun x y h =>
      Subtype.ext (κ.isOpenEmbedding_incl.injective h)
  · refine Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_
    have h := (κ.tubes.isOpenEmbedding_tube i).injective h
    exact Prod.ext (Subtype.ext (congrArg (fun r => r.2) h)) (congrArg (fun r => r.1) h)
  · refine (κ.tubes.disjoint_tube hik).mono ?_ ?_ <;>
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ i p, ‖p.2‖ ≤ 1 ∧ κ.tubes.tube i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx
      exact .inr (mem_iUnion.2 ⟨i, (⟨p.2, mem_closedBall_zero_iff.2 hp⟩, p.1), rfl⟩)
    · have hx' : x ∈ range κ.incl := κ.range_incl.ge fun h => by
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        exact hx ⟨i, p, by simp [show p.2 = 0 from hp], rfl⟩
      obtain ⟨y, rfl⟩ := hx'
      refine .inl ⟨⟨y, fun hy => ?_⟩, rfl⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      refine hx ⟨i, _, ?_, (κ.incl_torusEnd i p).symm⟩
      simpa [norm_snd_coreCoordinates] using le_of_lt hp
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, rfl⟩, x, hx⟩
      exact ⟨y, (norm_eq_one_of_tube_eq κ (mem_closedBall_zero_iff.1 x.1.2) hx).2, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨⟨_, rfl⟩, (SolidTorusExtension.circleToDisc (κ.coord i t).2, (κ.coord i t).1), ?_⟩
      have h := incl_endTorus κ i (κ.coord i t)
      rw [Diffeomorph.symm_apply_apply] at h
      exact h.symm
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, incl_endTorus κ i (x.2, ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩)⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨(SolidTorusExtension.circleToDisc (κ.coord i t).2, (κ.coord i t).1),
        Circle.norm_coe _, ?_⟩
      have h := incl_endTorus κ i (κ.coord i t)
      rw [Diffeomorph.symm_apply_apply] at h
      exact h.symm
  · exact (incl_endTorus κ i (1, u)).symm

/-- Closings exist for all automorphisms of the tori. -/
theorem exists_coord_eq (φ : Fin E.numEnds → TorusDiffeomorph)
    (hφ : ∀ i a b, φ i (a * b) = φ i a * φ i b) : ∃ κ : E.Closing, κ.coord = φ := by
  obtain ⟨Y, T, ⟨d⟩, hY, -⟩ := (E.reparam fun i => (φ i).symm).exists_drilling_closed
  have : IsEmpty (Fin Y.numEnds) := by rw [hY]; infer_instance
  let σ : Fin E.numEnds ≃ Fin E.numEnds := d.endEquiv.symm.trans (Equiv.sumEmpty _ _)
  have hσ : ∀ i, d.endEquiv (Sum.inl (σ i)) = i := fun i => by
    obtain ⟨x | x, rfl⟩ := d.endEquiv.surjective i
    · exact congrArg d.endEquiv (congrArg (fun y => Sum.inl (Equiv.sumEmpty _ _ y))
        (d.endEquiv.symm_apply_apply (Sum.inl x)))
    · exact isEmptyElim x
  refine ⟨⟨Y, hY,
    { tube := fun i => T.tube (σ i)
      isOpenEmbedding_tube := fun i => T.isOpenEmbedding_tube _
      isLocalDiffeomorph_tube := fun i => T.isLocalDiffeomorph_tube _
      disjoint_tube := fun i j h => T.disjoint_tube fun e => h (σ.injective e)
      disjoint_tube_torusEnd := fun _ j => isEmptyElim j },
    d.incl, d.isOpenEmbedding_incl, d.isLocalDiffeomorph_incl, d.preserves_incl,
    d.range_incl.trans (congrArg _
      (σ.surjective.iUnion_comp fun i => T.tube i '' {q | q.2 = 0}).symm),
    φ, hφ, fun i p => ?_⟩, rfl⟩
  have h := d.incl_torusEnd (Sum.inl (σ i)) (φ i p.1, p.2)
  rw [hσ] at h
  refine Eq.trans ?_ h
  exact congrArg (fun t => d.incl (E.torusEnd i (t, p.2))) ((φ i).symm_apply_apply p.1).symm

/-- **The Dehn fillings with given slopes.**  The spaces that arise from the compact part by Dehn
filling along all boundary tori with the slopes `p i / q i` are the closings in which the curves of
these slopes are the meridians of the solid tori. -/
theorem isDehnFilling_iff {p q : Fin E.numEnds → ℤ} (hpq : ∀ i, IsCoprime (p i) (q i)) (M : Type*)
    [TopologicalSpace M] :
    IsDehnFilling (compactPart E) (fun i => range (endTorus E i))
      (fun i u => endTorus E i (u ^ p i, u ^ q i)) M ↔
        ∃ κ : E.Closing, (∀ i u, κ.coord i (u ^ p i, u ^ q i) = (1, u)) ∧
          Nonempty (M ≃ₜ κ.space.carrier) := by
  have key : ∀ κ : E.Closing, (∀ i u, κ.coord i (u ^ p i, u ^ q i) = (1, u)) →
      IsDehnFilling (compactPart E) (fun i => range (endTorus E i))
        (fun i u => endTorus E i (u ^ p i, u ^ q i)) κ.space.carrier := fun κ hκ => by
    convert isDehnFilling κ using 4 with i u
    rw [← hκ, Diffeomorph.symm_apply_apply]
  constructor
  · intro h
    choose a b hab using hpq
    obtain ⟨κ, hκ⟩ := exists_coord_eq (E := E)
      (fun i => (slopeDiffeomorph (q i) (p i) (-a i) (b i) (by linarith [hab i])).symm)
      fun i => TorusDiffeomorph.symm_map_mul (slopeDiffeomorph_mul _ _ _ _ _)
    have hκ' : ∀ i u, κ.coord i (u ^ p i, u ^ q i) = (1, u) := fun i u => by
      have h : slopeDiffeomorph (q i) (p i) (-a i) (b i) (by linarith [hab i]) (1, u) =
          (u ^ p i, u ^ q i) :=
        show ((1 : Circle) ^ b i * u ^ p i, (1 : Circle) ^ (-a i) * u ^ q i) = _ by simp
      rw [hκ, ← h]
      exact Diffeomorph.symm_apply_apply _ _
    exact ⟨κ, hκ', h.nonempty_homeomorph (key κ hκ')⟩
  · rintro ⟨κ, hκ, ⟨e⟩⟩
    exact (key κ hκ).of_homeomorph_right e.symm

end Published3.Links.TorusClosing
