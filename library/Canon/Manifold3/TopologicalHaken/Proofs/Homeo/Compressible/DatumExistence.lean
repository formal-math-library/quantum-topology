/-
Every listed Haken manifold has a passing decomposition along discs.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandChoice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedSystem
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CoreList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPlacement
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.Match
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.StarTriangles
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComponents
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable

/-!
# Existence of a decomposition along discs

A Haken manifold with boundary has discs that leave an injective boundary.  The core is listed,
separate triangles are starred into the faces at the ends, the ends are moved onto them, and the
bands on these triangles, ordered by the reflections met, give back the manifold.

## Main results

* `LowDimensionalTopology.DiscDatum.exists_isDecomposition`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary)
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- The points of a list lie in the simplex. -/
theorem mem_stdSimplex_of_mem_list {P : ℕ × List (List ℕ)} {x : Fin (P.1 + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace P) : x ∈ stdSimplex ℝ (Fin (P.1 + 1)) :=
  (mem_tetrahedraSpace_iff_labelFace.1 hx).elim fun _ h => (mem_labelFace.1 h.2).1

/-- Swapping two corners of a triangle reflects its disc. -/
theorem corner_comp_swap {N : ℕ} (v : Fin 3 → Fin N) (y : ℂ) :
    Prism.corner (v ∘ Equiv.swap 1 2) y = Prism.corner v (conj y) := by
  funext a
  simp only [Prism.corner, Prism.weighted_apply, comp_apply, TriangleDisc.weight_conj]
  rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2)
    (fun j => if v j = a then TriangleDisc.weight 1 y (Equiv.swap 1 2 j) else 0)]
  simp

/-- **Discs that leave a core are read on a list, with bands on separate triangles.** -/
theorem DiscSystem.exists_banded_homeomorph {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : Canon.IsOrientableManifold 3 X) (D : DiscSystem X) :
    ∃ (P : ℕ × List (List ℕ)) (bands : List (List ℕ)), IsTetrahedronList P ∧
      DiscDatum.isBands P bands = true ∧ Nonempty (D.core ≃ₜ tetrahedraSpace P) ∧
      Nonempty (X ≃ₜ tetrahedraSpace (DiscDatum.banded P bands)) := by
  classical
  have := hX.1.t2Space
  have hcor := D.isOrientableManifold_core hX
  have : CompactSpace D.core := isCompact_iff_compactSpace.1 D.isClosed_core.isCompact
  obtain ⟨P₀, hP₀, ⟨φ₀⟩⟩ := exists_isTetrahedronList_homeomorph (M := D.core) (.ofOther hcor.1)
  have hM₀ : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace P₀) :=
    .ofOther (hcor.1.of_homeomorph φ₀.symm)
  -- a lone face at each end
  let x : D.Side → manifoldBoundary 3 (tetrahedraSpace P₀) := fun k => D.corePlane hX.1 φ₀ k 0
  choose f₀ w₀ hf₀ hxf₀ using fun k => exists_isLoneFace_of_mem_boundary hP₀ hM₀ (x k).2
  -- separate triangles in these faces
  let num := Fintype.equivFin D.Side
  obtain ⟨P, T₁, u₁, h, hP, hT₁, hdisj₁, hsep₁, himg₁⟩ := exists_separateTriangles hP₀
    (fun l => f₀ (num.symm l)) (fun l => w₀ (num.symm l)) fun l => hf₀ _
  let T : D.Side → Finset ℕ := fun k => T₁ (num k)
  have hT : ∀ k, IsLoneFace P (T k) (u₁ (num k)) := fun k => hT₁ _
  have hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k) := fun j k hjk =>
    hdisj₁ _ _ fun e => hjk (num.injective e)
  have hsep : ∀ M ∈ P.2, ∀ j k, ∀ a ∈ M, a ∈ T j → ∀ b ∈ M, b ∈ T k → j = k :=
    fun M hM j k a ha haT b hb hbT => num.injective (hsep₁ M hM _ _ a ha haT b hb hbT)
  let φ : tetrahedraSpace P ≃ₜ D.core := h.trans φ₀
  have hKor : Canon.IsOrientableManifold 3 (tetrahedraSpace P) := hcor.of_homeomorph φ.symm
  have hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace P) := .ofOther hKor.1
  have hF : ∀ k, (Finset.univ.filter fun a : Fin (P.1 + 1) => (a : ℕ) ∈ T k).card = 3 := fun k => by
    rw [← (hT k).card_eq]
    refine Finset.card_bij (fun a _ => (a : ℕ)) (fun a ha => (Finset.mem_filter.1 ha).2)
      (fun a _ b _ e => Fin.ext e) fun a ha => ?_
    exact ⟨⟨a, Nat.lt_succ_of_le ((hT k).le_of_mem hP ha)⟩, by simpa using ha, rfl⟩
  let v : D.Side → Fin 3 → Fin (P.1 + 1) := fun k =>
    (Finset.univ.filter fun a : Fin (P.1 + 1) => (a : ℕ) ∈ T k).orderEmbOfFin (hF k)
  have hv : ∀ k, Injective (v k) := fun k => RelEmbedding.injective _
  have hvT : ∀ k (a : Fin (P.1 + 1)), (a : ℕ) ∈ T k ↔ ∃ j, v k j = a := fun k a => by
    have h := Set.ext_iff.1 (Finset.range_orderEmbOfFin _ (hF k)) a
    simp only [Set.mem_range, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at h
    exact h.symm
  choose q hq hqc hqs using fun k => exists_facePlane hP hM (hT k) (hv k) (hvT k)
  let p : D.Side → ℂ → manifoldBoundary 3 (tetrahedraSpace P) := fun k => D.corePlane hX.1 φ k
  have hpdisj : ∀ k l, (range (p k) ∩ range (p l)).Nonempty → k = l := by
    rintro k l ⟨y, ⟨w, hw⟩, ⟨w', hw'⟩⟩
    exact D.eq_of_corePlane_eq hX.1 φ (hw.trans hw'.symm)
  have hqdisj : ∀ k l, (range (q k) ∩ range (q l)).Nonempty → k = l := by
    rintro k l ⟨y, ⟨z, hz⟩, ⟨z', hz'⟩⟩
    by_contra hkl
    have h0 : (v k 0 : ℕ) ∈ T k := (hvT k _).2 ⟨0, rfl⟩
    exact Finset.disjoint_left.1 (hdisj k l hkl) h0
      ((hqs l z' (v k 0)).1 (by rw [hz', ← hz]; exact (hqs k z (v k 0)).2 h0))
  have hsame : ∀ k, q k 0 ∈ connectedComponent (p k 0) := fun k => by
    let S : Set (manifoldBoundary 3 (tetrahedraSpace P₀)) :=
      {y | ((y : tetrahedraSpace P₀) : Fin (P₀.1 + 1) → ℝ) ∈ labelFace P₀.1 (f₀ k)}
    have hS : IsPreconnected S := by
      refine IsInducing.subtypeVal.isPreconnected_image.1
        (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
      have himage : Subtype.val '' (Subtype.val '' S) = labelFace P₀.1 (f₀ k) := by
        refine subset_antisymm (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy) fun y hy => ?_
        obtain ⟨M, hMm, he⟩ := (hf₀ k).exists_member
        have hyP : y ∈ tetrahedraSpace P₀ := mem_tetrahedraSpace_iff_labelFace.2
          ⟨M, hMm, labelFace_mono (he ▸ Finset.subset_insert _ _) hy⟩
        exact ⟨⟨y, hyP⟩,
          ⟨⟨⟨y, hyP⟩, (hf₀ k).mem_manifoldBoundary hP₀ hM₀ hy⟩, hy, rfl⟩, rfl⟩
      rw [himage]
      exact (AbstractSimplicialComplex.convex_closedFace _).isPreconnected
    have hp0 : boundaryMap h (p k 0) = x k := by
      refine (boundaryMap φ₀).injective (Subtype.ext ?_)
      exact (D.apply_corePlane hX.1 φ k 0).trans (D.apply_corePlane hX.1 φ₀ k 0).symm
    have hq0 : boundaryMap h (q k 0) ∈ S := by
      have hz : ((q k 0 : tetrahedraSpace P) : Fin (P.1 + 1) → ℝ) ∈ labelFace P.1 (T₁ (num k)) :=
        mem_labelFace.2 ⟨mem_stdSimplex_of_mem_list (q k 0).1.2, fun a ha =>
          by_contra fun hne => ha ((hqs k 0 a).1 hne)⟩
      have := himg₁ (num k) (q k 0).1 hz
      rwa [num.symm_apply_apply] at this
    refine ((hS.image (boundaryMap h).symm
      (boundaryMap h).symm.continuous.continuousOn).subset_connectedComponent ?_) ?_
    · exact ⟨x k, hxf₀ k, by rw [← hp0, Homeomorph.symm_apply_apply]⟩
    · exact ⟨_, hq0, Homeomorph.symm_apply_apply _ _⟩
  -- the ends are moved, and the bands are ordered by the reflections
  obtain ⟨o⟩ := Export.nonempty_orientation_of_isOrientableManifold hKor
  have hint : TopManifold.manifoldInterior 3 (tetrahedraSpace P) =
      Canon.manifoldInterior 3 (tetrahedraSpace P) := by
    rw [← hM.compl_boundary_eq_other]
    ext y
    exact ⟨fun h => @h inferInstance, fun h _ => h⟩
  obtain ⟨O, hO⟩ : ∃ O : AlgebraicTopology.singularChain
      (Canon.manifoldInterior 3 (tetrahedraSpace P)) 3 →
      Canon.manifoldInterior 3 (tetrahedraSpace P) → Prop, AlgebraicTopology.IsOrientation O := by
    rw [← hint]
    exact (o.exists_isOrientation (d := 2) hM).imp fun _ h => h.1
  have : CompactSpace (tetrahedraSpace P) := NormalSurfaces.compactSpace_tetrahedraSpace
  obtain ⟨h', hh'⟩ := exists_homeomorph_planes hKor.1 hO (p := p) (q := q)
    (fun k => D.isOpenEmbedding_corePlane hX.1 φ k) hq hpdisj hqdisj hsame
  choose r hr hre using hh'
  let v' : D.Side → Fin 3 → Fin (P.1 + 1) := fun k =>
    if k.2 = true ∧ r (k.1, true) ≠ r (k.1, false) then v k ∘ Equiv.swap 1 2 else v k
  have hv' : ∀ k, Injective (v' k) := fun k => by
    simp only [v']
    split_ifs
    exacts [(hv k).comp (Equiv.injective _), hv k]
  have hv'T : ∀ k (a : Fin (P.1 + 1)), (a : ℕ) ∈ T k ↔ ∃ j, v' k j = a := fun k a => by
    simp only [v']
    split_ifs
    · rw [hvT]
      exact (Equiv.swap (1 : Fin 3) 2).exists_congr_left.trans (by simp)
    · exact hvT k a
  obtain ⟨bands, hlen, hB, hend⟩ := DiscDatum.exists_bands hP hT hdisj hsep hv' hv'T
  refine ⟨P, bands, hP, hB, ⟨φ.symm⟩, ?_⟩
  obtain ⟨Θ, hΘ, -⟩ := DiscDatum.exists_bandedCore hP hB
  let E := DiscDatum.bandedDiscs hP hB
  let π : Fin D.num ≃ Fin bands.length := (finCongr hlen).symm
  let ρ : Fin D.num → Disc ≃ₜ Disc := fun i =>
    if r (i, false) = id then Homeomorph.refl Disc else conjDisc
  have hρ : ∀ i (z : Disc), (ρ i z : ℂ) = r (i, false) z := fun i z => by
    simp only [ρ]
    split_ifs with h
    · simp [h]
    · rw [(hr (i, false)).resolve_left h]
      rfl
  have hcornerρ : ∀ (k : D.Side) (z : Disc),
      Prism.corner (v' k) ((1 / 2 : ℝ) • (ρ k.1 z : ℂ)) =
        Prism.corner (v k) ((1 / 2 : ℝ) • r k z) := by
    rintro ⟨i, b⟩ z
    rw [hρ]
    simp only [v']
    split_ifs with hs
    · obtain ⟨rfl, hne⟩ := hs
      rw [corner_comp_swap]
      rcases hr (i, true) with h1 | h1 <;> rcases hr (i, false) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]
        simp [Complex.real_smul, map_ofNat]
      · rw [h1, h2]
        simp [Complex.real_smul, map_ofNat]
      · exact absurd (h1.trans h2.symm) hne
    · simp only [not_and, not_not] at hs
      cases b
      · rfl
      · rw [hs rfl]
  refine D.nonempty_homeomorph_of_ends E (φ.symm.trans (h'.trans Θ.symm)) π ρ ?_
  rintro ⟨i, z, t⟩ ht hp
  obtain ⟨b, rfl⟩ : ∃ b, t = DiscSystem.height b := by
    rcases (abs_eq zero_le_one).1 ht with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have hz := mem_closedBall_zero_iff.1 z.2
  have h1 : φ.symm ⟨D.band (i, z, DiscSystem.height b), hp⟩ =
      (p (i, b) z : tetrahedraSpace P) :=
    φ.symm_apply_eq.2 (Subtype.ext (D.coe_apply_corePlane hX.1 φ (i, b) hz).symm)
  have hrz : ‖r (i, b) z‖ ≤ 1 := by
    rcases hr (i, b) with h | h <;> simpa [h] using hz
  let y : E.core := ⟨E.band (π i, ρ i z, DiscSystem.height b),
    E.band_mem_core_iff.2 (le_of_eq ht.symm)⟩
  suffices hy : h' (p (i, b) z : tetrahedraSpace P) = Θ y by
    exact congrArg Subtype.val ((congrArg (fun a => Θ.symm (h' a)) h1).trans
      ((congrArg Θ.symm hy).trans (Θ.symm_apply_apply y)))
  refine Subtype.ext ?_
  rw [hre (i, b) z hz, hqc (i, b) _ hrz, ← hcornerρ (i, b) z,
    hΘ (π i) b (ρ i z) y (by cases b <;> rfl), hend]
  simp [π]

/-- The boundary is injective in a space without boundary. -/
theorem hasInjectiveBoundary_of_not_nonempty {X : Type} [TopologicalSpace X]
    (h : ¬ (manifoldBoundary 3 X).Nonempty) : HasInjectiveBoundary X :=
  fun γ => absurd ⟨_, (γ 1).2⟩ h

namespace DiscDatum

/-- **Every listed Haken manifold has a passing decomposition along discs.** -/
theorem exists_isDecomposition {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c)
    (hH : IsTopologicalHaken (tetrahedraSpace c)) : ∃ D, isDecomposition c D = true := by
  obtain ⟨hcomp, hconn, hMc, ⟨o⟩, hirr, -⟩ := id hH
  have hor := NormalSurfaces.Haken.isOrientableManifold_of_orientation hMc o
  suffices h : ∃ (P : ℕ × List (List ℕ)) (bands : List (List ℕ)), IsTetrahedronList P ∧
      IsTetrahedronList (banded P bands) ∧ isBands P bands = true ∧
      Canon.IsOrientableManifold 3 (tetrahedraSpace P) ∧
      HasInjectiveBoundary (tetrahedraSpace P) ∧
      Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace (banded P bands)) by
    obtain ⟨P, bands, hP, hR, hB, hPor, hinj, ⟨e⟩⟩ := h
    obtain ⟨s, hs, hunit⟩ := exists_signs hR (hor.of_homeomorph e)
    obtain ⟨cert, hcert⟩ := NormalSurfaces.Haken.exists_homeoTest_eq_true hR hc
      (.ofOther (hor.of_homeomorph e).1) e.symm
    refine ⟨(P, bands, s, cert), isDecomposition_iff.2
      ⟨NormalSurfaces.Haken.isTetraListTest_of_isTetrahedronList hc,
        NormalSurfaces.Haken.isTetraListTest_of_isTetrahedronList hP, hB, ?_, hcert,
        NormalSurfaces.Haken.forall_isPassingRim_of_isPi1Injective hP hPor ?_⟩⟩
    · simp only [isSigned, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hs, hunit⟩
    · have hrim : NormalSurfaces.Haken.openRim P [] = manifoldBoundary 3 (tetrahedraSpace P) := by
        simp [NormalSurfaces.Haken.openRim, NormalSurfaces.Haken.avoidedLines]
      rw [hrim]
      exact hinj.isPi1Injective
  by_cases hb : (manifoldBoundary 3 (tetrahedraSpace c)).Nonempty
  · have := hcomp
    have := hconn
    obtain ⟨D, hD⟩ := exists_discSystem_injective hor (hirr.toOther hMc) hb
    obtain ⟨P, bands, hP, hB, ⟨φ⟩, he⟩ := D.exists_banded_homeomorph hor
    exact ⟨P, bands, hP, isTetrahedronList_banded hP hB, hB,
      (D.isOrientableManifold_core hor).of_homeomorph φ, hD.of_homeomorph φ, he⟩
  · have hbnd : banded c [] = c := Prod.ext rfl (by simp [banded])
    exact ⟨c, [], hc, hbnd.symm ▸ hc, by simp [isBands, endTriangles], hor,
      hasInjectiveBoundary_of_not_nonempty hb, ⟨hbnd.symm ▸ Homeomorph.refl _⟩⟩

end DiscDatum

end LowDimensionalTopology
