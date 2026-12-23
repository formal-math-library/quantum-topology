/-
Tubes about the two closed orbits of an ellipsoid with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameRealisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallTubes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StandardTubes

/-!
# Tubes about the two closed orbits

A frame with the lengths of the ellipsoid outside the plug is turned near the two closed orbits, so
that it is the one of linear tubes.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_turnedTubes`: the path of rotations.
-/

open Complex Filter Manifold Metric Module Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A path of rotations that makes a frame linear in tubes** about the two closed orbits. -/
theorem IsPlugPair.exists_turnedTubes [T2Space M] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : IsPlugPair E P u α η) (hu : 0 < u) (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β)
    (hf : IsPositiveFrame o f)
    (hl : ∀ x ∈ P.outer.source, x ∉ β '' cylinder 1 0 3 →
      HasSameLengths (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) f (P.outer x)) :
    ∃ K : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => K p i j) ∧ (∀ p, IsRotation (K p)) ∧
      (∀ x, K (0, x) = 1) ∧ (∀ s, ∀ x ∈ core β P.outer, K (s, x) = 1) ∧
      ∃ short long : LinearTube fun k x => ∑ j, K (1, x) k j • f j x,
        IsTurnedTube P.outer E.short short ∧ IsTurnedTube P.outer E.long long ∧
        ∀ y ∈ short.image short.radius ∪ long.image long.radius, y ∉ core β P.outer ∧
          (fun k => η y fun _ => ∑ j, K (1, y) k j • f j y) = ![1, 0, 0] := by
  obtain ⟨r, hr, hrS, hrL, hd, hβr⟩ := hβ.exists_radius hs hs1
  have hout {x : X} (hx : x ∉ β '' cylinder 1 0 3) : x ∈ P.outer.source := by
    rw [P.outer_source]
    exact fun h => hx (image_mono (Set.prod_mono (closedBall_subset_closedBall (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))) h)
  have hco {y : M} (hy : y ∉ core β P.outer) :
      ∃ x ∈ P.outer.source, x ∉ β '' cylinder 1 0 3 ∧ P.outer x = y := by
    obtain ⟨x, hx, rfl⟩ := notMem_compl_iff.1 hy
    exact ⟨x, hout hx, hx, rfl⟩
  let L (i : Bool) : LinearTube E.frame := cond i E.short E.long
  have hLr (i) : r ≤ (L i).radius := by cases i <;> assumption
  have hLβ (i) (x) (hx : x ∈ (L i).image r) : x ∉ β '' cylinder 1 0 3 := fun h => by
    cases i
    exacts [(hβr x h).2 hx, (hβr x h).1 hx]
  have hLf (i) (p : ℝ × ℂ) (hp : ‖p.2‖ < (L i).radius) : E.field (L i p) = ![1, 0, 0] := by
    cases i
    exacts [E.field_long p hp, E.field_short p hp]
  obtain ⟨ν, hν⟩ : ∃ ν : Bool → ℝ, ∀ i t, (L i).rotation t = ν i ∧ (L i).shear t = 0 := by
    obtain ⟨k, hk⟩ := E.short_rotation
    obtain ⟨l, hl⟩ := E.long_rotation
    refine ⟨fun i => cond i (2 * π * (1 / T + k)) (2 * π * (1 + l / T)), fun i t => ?_⟩
    cases i
    exacts [⟨hl t, E.long_shear t⟩, ⟨hk t, E.short_shear t⟩]
  choose R hRp hRr hRn hRs hRa using fun i => exists_pushedTube (L i) P.isSmoothChart_outer hr
    (hLr i) fun x hx => hout (hLβ i x hx)
  have hRi (i) (y) (hy : y ∈ (R i).image (R i).radius) :
      ∃ x ∈ (L i).image r, P.outer x = y := by
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨L i p, ⟨p, hRr i ▸ hp, rfl⟩, (hRa i p).symm⟩
  have hRd : Pairwise fun i j =>
      Disjoint ((R i).image (R i).radius) ((R j).image (R j).radius) := by
    have h1 (i j) (h : Disjoint ((L i).image r) ((L j).image r)) :
        Disjoint ((R i).image (R i).radius) ((R j).image (R j).radius) := by
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨x, hx, rfl⟩ := hRi i y hy
      obtain ⟨x', hx', h2⟩ := hRi j _ hy'
      exact h.le_bot ⟨hx, P.outer.injOn (hout (hLβ j x' hx')) (hout (hLβ i x hx)) h2 ▸ hx'⟩
    rintro (_ | _) (_ | _) hij
    exacts [absurd rfl hij, h1 _ _ hd.symm, h1 _ _ hd, absurd rfl hij]
  have hRν (i t) : (R i).rotation t = ν i ∧ (R i).shear t = 0 := by
    rw [hRn, hRs]
    exact hν i t
  have hRf (i) (y) (hy : y ∈ (R i).image (R i).radius) :
      HasSameLengths f (pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame) y ∧
        ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
          (∀ k, v k = pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k y) ∧
            (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y := by
    obtain ⟨x, hx, rfl⟩ := hRi i y hy
    have hxs := hout (hLβ i x hx)
    refine ⟨(hl x hxs (hLβ i x hx)).symm, ?_⟩
    obtain ⟨A, hA, hAo⟩ := h.preservesAt_outer hu hβ.isSmoothChart (hβ.cylinder_subset hs hs1) hxs
    have hb (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x))
        (hb : b.orientation = o'.toFun x) :
        ∃ w : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡 3) (P.outer x)), w.orientation = o.toFun (P.outer x) ∧
            ∀ k, mfderiv (𝓡 3) (𝓡 3) P.outer x (b k) = w k := by
      refine ⟨(b.map A).reindex (finCongr rfl), ?_, fun k => ?_⟩
      · rw [Basis.orientation_reindex, Basis.orientation_map, hb]
        exact hAo
      · rw [Basis.reindex_apply, Basis.map_apply]
        exact (hA (b k)).symm
    obtain ⟨w, hw, hwe⟩ := hb _ (E.isPositiveFrame.orientation x)
    refine ⟨w.reindex (finCongr finrank_euclideanSpace_fin), fun k => ?_, ?_⟩
    · refine (w.reindex_apply _ k).trans
        ((hwe ((finCongr finrank_euclideanSpace_fin).symm k)).symm.trans ?_)
      rw [Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe, pushedFrame_apply hxs]
      rfl
    · rw [← hw]
      congr 1
      ext k
      simp
  obtain ⟨K, hK, hK1, hK0, hKc, R', k, hR⟩ := hf.exists_tubeRotation R hRd hRν hRf
  obtain ⟨hF, hFf⟩ := hf.rotate (R := fun x => K (1, x))
    (fun i j => (hK i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => hK1 _
  have hRi' (i) (y) (hy : y ∈ (R' i).image (R' i).radius) :
      ∃ p : ℝ × ℂ, ‖p.2‖ < r ∧ P.outer (L i p) = y ∧ ∑ j, K (1, y) 0 j • f j y =
        pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame 0 y := by
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨z, hz, hzp⟩ := (hR i).2.2.1 p
    refine ⟨(p.1, z), ?_, ((hRa i _).symm.trans hzp.symm), (hR i).2.2.2.1 p hp⟩
    exact (hz.trans_lt hp).trans_le ((hR i).2.1.trans (hRr i).le)
  have hη (i) (y) (hy : y ∈ (R' i).image (R' i).radius) : y ∉ core β P.outer ∧
      (fun k => η y fun _ => ∑ j, K (1, y) k j • f j y) = ![1, 0, 0] := by
    obtain ⟨p, hp, rfl, hp0⟩ := hRi' i y hy
    have hx : L i p ∈ (L i).image r := ⟨p, hp, rfl⟩
    have hxs := hout (hLβ i _ hx)
    refine ⟨notMem_compl_iff.2 ⟨_, hLβ i _ hx, rfl⟩, ?_⟩
    obtain ⟨h1, -⟩ := E.isUnitAt_pushedFrame hxs (h.coform_outer _ hxs) (h.extDeriv_outer hxs)
    have h2 := ((hFf _).trans hf.isFrame (mem_univ _) (hl _ hxs (hLβ i _ hx)).symm).symm
    have h3 := h2.sum_form_smul (η := η) (P.isSmoothChart_outer.isLocalFrameOn_pushedFrame
      (E.isFrame.mono (subset_univ P.outer.source)) subset_rfl) (mem_image_of_mem P.outer hxs)
      hF.isFrame (mem_univ _)
    have h4 (a : Fin 3 → ℝ) := (hF.isFrame.toBasisAt (mem_univ (P.outer (L i p)))).repr_sum_self a
    simp only [IsLocalFrameOn.toBasisAt_coe] at h4
    rw [← h4 ![1, 0, 0], ← h4 fun k => η _ fun _ => _]
    refine congrArg (fun v => ⇑((hF.isFrame.toBasisAt (mem_univ _)).repr v)) (h3.symm.trans ?_)
    have h5 (v : Fin 3 → TangentSpace (𝓡 3) (P.outer (L i p))) :
        ∑ k, (![1, 0, 0] : Fin 3 → ℝ) k • v k = v 0 := by
      simp [Fin.sum_univ_three]
    simp only [h1, hLf i p (hp.trans_le (hLr i))]
    exact ((h5 _).trans hp0.symm).trans (h5 _).symm
  have hT (i) : IsTurnedTube P.outer (L i) (R' i) :=
    { period_eq := (hR i).1.trans (hRp i)
      apply_zero := fun t => ((hR i).2.2.2.2 t).1.trans (hRa i _)
      shear_eq_zero := fun t => ((hR i).2.2.2.2 t).2.1
      exists_rotation_eq := ⟨k i, fun t => by rw [((hR i).2.2.2.2 t).2.2, hRp, (hν i t).1]⟩ }
  refine ⟨K, hK, hK1, hK0, fun s x hx => hKc s x fun i hi => ?_, R' true, R' false, hT true,
    hT false, ?_⟩
  · obtain ⟨x', hx', rfl⟩ := hRi i x hi
    exact hx ⟨x', hLβ i x' hx', rfl⟩
  · rintro y (hy | hy)
    exacts [hη true y hy, hη false y hy]

end SeibergWitten.HeegaardPlug
