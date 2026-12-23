/-
Surfaces with equal coordinates correspond under maps of the tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.Isotopy

/-!
# Maps of the tetrahedra that agree on glued faces

Two subsets of the space of a gluing that are made of equally many pieces of each type correspond
under face-preserving homeomorphisms of the tetrahedra which commute with the identifications of
glued faces.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_compatible_maps`
-/

open Set NormalSurface TetrahedralGluing

namespace ComparisonTheorems.NormalEfficiency

variable {τ : Type} {g : TetrahedralGluing τ} {S S' : Set g.space} {x : τ × Fin 10 → ℕ}

/-- **Surfaces with equal coordinates correspond under compatible maps of the tetrahedra.** -/
theorem exists_compatible_maps (h : g.HasPieceCoordinates S x) (h' : g.HasPieceCoordinates S' x) :
    ∃ φ : τ → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), (∀ t, IsFacePreserving (φ t)) ∧
      (∀ t a, ∀ y ∈ faceSet a, φ (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) y) =
        permPoint (g.vertexMap (t, a)) (φ t y)) ∧
      ∀ t, φ t '' g.tetrahedronPart t S = g.tetrahedronPart t S' := by
  classical
  let e (t : τ) : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
    skeletonMap (g.tetrahedronPart t S) (g.tetrahedronPart t S') 1
  -- maps of the faces
  obtain ⟨ψ, hψ⟩ := exists_paired g.partner g.partner_partner g.partner_ne
    (P := fun f ψ => IsFaceFamily f.2 (fun _ : Unit => e f.1) (fun _ => ψ) ∧
      ψ '' (g.tetrahedronPart f.1 S ∩ faceSet f.2) = g.tetrahedronPart f.1 S' ∩ faceSet f.2)
    (C := fun f ψ ψ' => ∀ y ∈ faceSet f.2,
      ψ' (permPoint (g.vertexMap f) y) = permPoint (g.vertexMap f) (ψ y))
    (fun f => by
      obtain ⟨L, hL, hu⟩ := h.exists_isArcLayout f
      obtain ⟨L', hL', hu'⟩ := h'.exists_isArcLayout f
      obtain ⟨Φ, hΦ, -, h1⟩ := exists_faceIsotopy hL hL' hu hu' (h.cornerPoint_notMem f.1)
        (h'.cornerPoint_notMem f.1)
      exact ⟨Φ 1, ⟨fun _ => hΦ.isFaceMap 1,
        (hΦ.isFaceMap 1).continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2,
        fun _ => hΦ.eqOn 1⟩, h1⟩)
    (fun f ψ => by
      obtain ⟨t, a⟩ := f
      rintro ⟨hfam, h1⟩
      refine ⟨transportFamily (g.vertexMap (t, a)) (fun _ : Unit => ψ) (), ⟨?_, ?_⟩,
        fun y _ => ?_⟩
      · rw [← g.vertexMap_self (t, a)]
        refine hfam.transport _ fun _ y hy => ?_
        obtain ⟨b, c, hba, hca, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
        exact skeletonMap_permPoint _ _ (g.vertexMap (t, a)) hbc ⟨zero_le_one, le_rfl⟩
          (fun z hz => g.permPoint_mem_tetrahedronPart_iff S (edgeOf_subset_faceSet hba hca hz))
          (fun z hz => g.permPoint_mem_tetrahedronPart_iff S' (edgeOf_subset_faceSet hba hca hz))
          hye
      · simp only [g.tetrahedronPart_inter_faceSet_partner, ← h1, image_image, transportFamily,
          Homeomorph.symm_apply_apply]
      · simp only [transportFamily, Homeomorph.symm_apply_apply])
    (fun f ψ ψ' hC y hy => by
      obtain ⟨z, rfl⟩ := (permPoint (g.vertexMap f)).surjective y
      rw [← g.vertexMap_self f, permPoint_mem_faceSet_iff] at hy
      rw [g.vertexMap_partner, permPoint_inv, permPoint_inv, hC z hy,
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply])
  choose b hbψ hbbij hbz using fun t => exists_boundaryFamily (K := Unit)
    (e := fun _ => e t) (Φ := fun a _ => ψ (t, a)) fun a => (hψ (t, a)).1.1
  -- each extends over its tetrahedron
  have key : ∀ t, ∃ φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
      EqOn φ (fun y => b t ((), y)) simplexBoundary ∧
        φ '' g.tetrahedronPart t S = g.tetrahedronPart t S' := fun t => by
    obtain ⟨D, hD, hd, hpart⟩ := h t
    obtain ⟨D', hD', hd', hpart'⟩ := h' t
    have hSB : ∀ W : Set (stdSimplex ℝ (Fin 4)), W ∩ simplexBoundary = ⋃ a, W ∩ faceSet a :=
      fun W => by ext y; simp [simplexBoundary, faceSet]
    have hb1 : (fun y => b t ((), y)) '' (⋃ p, D p ∩ simplexBoundary) =
        ⋃ p, D' p ∩ simplexBoundary := by
      rw [← iUnion_inter, ← iUnion_inter, ← hpart, ← hpart', hSB, hSB, image_iUnion]
      refine iUnion_congr fun a => ?_
      rw [← (hψ (t, a)).1.2]
      exact image_congr fun y hy => hbψ t a () y hy.2
    have hcl : IsClosed simplexBoundary := by
      rw [show simplexBoundary = ⋃ a, faceSet a by ext y; simp [simplexBoundary, faceSet]]
      exact isClosed_iUnion_of_finite fun a =>
        isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
    have hcomp : ∀ {k} {Q : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k Q →
        IsCompact (Q ∩ simplexBoundary) := fun hQ =>
      ((isPieceOfType_topology hQ).2.1.inter hcl).isCompact
    have hconn : ∀ {k} {Q : Set (stdSimplex ℝ (Fin 4))}, IsPieceOfType k Q →
        IsConnected (Q ∩ simplexBoundary) := fun hQ =>
      isConnected_inter_simplexBoundary (isNormalDisc_or_isOctagon hQ)
    have hbc : Continuous fun y => b t ((), y) :=
      (b t).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨σ, hσ⟩ := exists_equiv_image_eq (fun p => hcomp (hD p)) (fun p => hconn (hD p))
      (fun p => hcomp (hD' p)) (fun p => hconn (hD' p))
      (fun p q hpq => (hd hpq).mono inter_subset_left inter_subset_left)
      (fun p q hpq => (hd' hpq).mono inter_subset_left inter_subset_left) hbc.continuousOn
      ((hbbij t ()).injOn.mono (iUnion_subset fun p => inter_subset_right)) hb1
    obtain ⟨φ, hφ, hφD⟩ := exists_homeomorph_extend (D := D) (D' := fun p => D' (σ p)) hd
      (fun p q hpq => hd' (σ.injective.ne hpq)) (fun p => isNormalDisc_or_isOctagon (hD p))
      (fun p => isNormalDisc_or_isOctagon (hD' (σ p))) hbc.continuousOn (hbbij t ()) hσ
    refine ⟨φ, hφ, ?_⟩
    rw [hpart, hpart', image_iUnion]
    simp only [hφD]
    exact σ.surjective.iUnion_comp fun p => D' p
  choose φ hφ hφS using key
  refine ⟨φ, fun t y a => ?_, fun t a y hy => ?_, hφS⟩
  · have hzero : y ∈ simplexBoundary → ((φ t y : Fin 4 → ℝ) a = 0 ↔ (y : Fin 4 → ℝ) a = 0) :=
      fun hy => by
        rw [hφ t hy]
        exact hbz t () y hy a
    refine ⟨fun h0 => ?_, fun h0 => (hzero ⟨a, h0⟩).2 h0⟩
    obtain ⟨z, hz, hzy⟩ := (hbbij t ()).surjOn (show φ t y ∈ simplexBoundary from ⟨a, h0⟩)
    exact (hzero ((φ t).injective ((hφ t hz).trans hzy) ▸ hz)).1 h0
  · have hy' : permPoint (g.vertexMap (t, a)) y ∈ faceSet (g.partner (t, a)).2 := by
      rw [← g.vertexMap_self (t, a)]
      exact (permPoint_mem_faceSet_iff _ y a).2 hy
    rw [hφ (g.partner (t, a)).1 ⟨_, hy'⟩, hφ t ⟨a, hy⟩]
    dsimp only
    rw [hbψ _ _ () _ hy', hbψ t a () y hy]
    exact (hψ (t, a)).2 y hy

end ComparisonTheorems.NormalEfficiency
