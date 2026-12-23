import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLens
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FiniteCrossings
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensArc

/-!
# Moving disjoint paths without hits onto edges

Disjoint marked paths that each run in one face from one corner to another, along different edges,
are carried onto these edges by one isotopy: inside each face they are moved to lens arcs along
their sides, and the lens arcs go to the edges in the stars of the edges.

## Main results

* `Canon.IdealTriangulation.exists_isIsotopicToId_forall_pieces_to_edges`
-/

noncomputable section

open Set Function

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- An arc of the open triangle between two different corners is a cross-cut. -/
private lemma isConvexCrossCut_of_corners {z : ℝ → E} {a b : Fin 3} (hab : a ≠ b)
    (hc : ContinuousOn z (Icc 0 1)) (hi : MapsTo z (Ioo 0 1) stdTriangleInterior)
    (hinj : InjOn z (Ioo 0 1)) (h0 : z 0 = stdTriangleVertex a) (h1 : z 1 = stdTriangleVertex b) :
    IsConvexCrossCut complexTriangle fun s => planeToComplex (z s) := by
  have hfr : ∀ n, planeToComplex (stdTriangleVertex n) ∈ frontier complexTriangle := fun n => by
    have hK : IsCompact complexTriangle := isCompact_stdTriangle.image planeToComplex.continuous
    rw [hK.isClosed.frontier_eq, interior_complexTriangle, complexTriangle, complexTriangleInterior]
    exact ⟨mem_image_of_mem _ (stdTriangleVertex_mem n), fun h =>
      (stdTriangleVertex_mem_boundary n).2 (planeToComplex.injective.mem_set_image.1 h)⟩
  have hne : stdTriangleVertex a ≠ stdTriangleVertex b := fun e => hab <| by
    have h := congrArg (stdTriangleCoord a) e
    simp only [stdTriangleCoord_vertex, if_true] at h
    exact by_contra fun hn => by simp [hn] at h
  have hbd : ∀ s, s = 0 ∨ s = 1 → z s ∉ stdTriangleInterior := by
    rintro s (rfl | rfl)
    · exact h0 ▸ (stdTriangleVertex_mem_boundary a).2
    · exact h1 ▸ (stdTriangleVertex_mem_boundary b).2
  refine ⟨planeToComplex.continuous.comp_continuousOn hc,
    planeToComplex.injective.comp_injOn fun s hs t ht e => ?_, h0 ▸ hfr a, h1 ▸ hfr b, fun s hs =>
    interior_complexTriangle ▸ mem_image_of_mem _ (hi hs)⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · rfl
  · exact absurd (h0.symm.trans (e.trans h1)) hne
  · exact absurd (e ▸ hi ht) (hbd 0 (.inl rfl))
  · exact absurd (h0.symm.trans (e.symm.trans h1)) hne
  · rfl
  · exact absurd (e ▸ hi ht) (hbd 1 (.inr rfl))
  · exact absurd (e.symm ▸ hi hs) (hbd 0 (.inl rfl))
  · exact absurd (e.symm ▸ hi hs) (hbd 1 (.inr rfl))
  · exact hinj hs ht e

/-- The sides of a triangle are told apart by their pairs of corners. -/
private lemma eq_of_corners {k l : Fin 3} {z w : ℝ → E}
    (hz : z 0 = stdTriangleVertex k ∧ z 1 = stdTriangleVertex (k + 1) ∨
      z 0 = stdTriangleVertex (k + 1) ∧ z 1 = stdTriangleVertex k)
    (hw : w 0 = stdTriangleVertex l ∧ w 1 = stdTriangleVertex (l + 1) ∨
      w 0 = stdTriangleVertex (l + 1) ∧ w 1 = stdTriangleVertex l)
    (h : z 0 = w 0 ∧ z 1 = w 1 ∨ z 0 = w 1 ∧ z 1 = w 0) : k = l := by
  have hv : ∀ m n, stdTriangleVertex m = stdTriangleVertex n → m = n := fun m n e => by
    have h := congrArg (stdTriangleCoord m) e
    simp only [stdTriangleCoord_vertex, if_true] at h
    exact by_contra fun hn => by simp [hn] at h
  have key : ∀ k l : Fin 3, k = l ∧ k + 1 = l + 1 ∨ k = l + 1 ∧ k + 1 = l → k = l := by decide
  refine key k l ?_
  rcases hz with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hw with ⟨c, d⟩ | ⟨c, d⟩ <;>
    rcases h with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [a, b] at * <;> rw [c, d] at * <;>
    first
    | exact .inl ⟨hv _ _ e₀, hv _ _ e₁⟩
    | exact .inl ⟨hv _ _ e₁, hv _ _ e₀⟩
    | exact .inr ⟨hv _ _ e₀, hv _ _ e₁⟩
    | exact .inr ⟨hv _ _ e₁, hv _ _ e₀⟩

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- **Paths without hits go to edges**: disjoint marked paths, each running in one face between
the ends of a side, with different edges along these sides, are carried onto these edges by one
isotopy. -/
theorem exists_isIsotopicToId_forall_pieces_to_edges {ι : Type*} [Finite ι]
    (γ : ι → ℝ → S.carrier) (d : ι → Fin T.numFaces × Fin 3) (z : ι → ℝ → E)
    (hint : ∀ i, (T.edge (T.side (d i).1 (d i).2)).IsInterior)
    (hinj : Injective fun i => T.side (d i).1 (d i).2) (hγ : ∀ i, IsMarkedPath (γ i))
    (hz : ∀ i, T.IsFacePiece (γ i) (d i).1 0 1 (z i))
    (hends : ∀ i, z i 0 = stdTriangleVertex (d i).2 ∧ z i 1 = stdTriangleVertex ((d i).2 + 1) ∨
      z i 0 = stdTriangleVertex ((d i).2 + 1) ∧ z i 1 = stdTriangleVertex (d i).2)
    (hdis : Pairwise fun i j => Disjoint (γ i '' Ioo 0 1) (γ j '' Ioo 0 1)) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      ∀ i, φ '' (γ i '' Ioo 0 1) = (T.edge (T.side (d i).1 (d i).2)).inner := by
  classical
  have := Fintype.ofFinite ι
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  -- the lens path with the ends of each path
  have hlens : ∀ i, ∃ δ : ℝ → E, δ '' Ioo 0 1 = lensPath (d i).2 (1 / 2) '' Ioo 0 1 ∧
      δ 0 = z i 0 ∧ δ 1 = z i 1 ∧ IsConvexCrossCut complexTriangle fun s =>
        planeToComplex (δ s) := by
    intro i
    set k := (d i).2
    have hc : Continuous (lensPath k (1 / 2)) := by unfold lensPath sidePath; fun_prop
    have hin : MapsTo (lensPath k (1 / 2)) (Ioo 0 1) stdTriangleInterior := fun s hs =>
      (lensPath_mem_sector k hhalf hs).1.1
    obtain ⟨e₀, e₁⟩ := lensPath_zero_one k (1 / 2)
    have hk : k ≠ k + 1 := (show ∀ k : Fin 3, k ≠ k + 1 by decide) k
    rcases hends i with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨_, rfl, e₀.trans a.symm, e₁.trans b.symm, isConvexCrossCut_of_corners hk
        hc.continuousOn hin (lensPath_injective k _).injOn e₀ e₁⟩
    · have hflip : MapsTo (fun s : ℝ => 1 - s) (Ioo 0 1) (Ioo 0 1) := fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine ⟨fun s => lensPath k (1 / 2) (1 - s), ?_, by simpa using e₁.trans a.symm,
        by simpa using e₀.trans b.symm,
        isConvexCrossCut_of_corners hk.symm (hc.comp (by fun_prop)).continuousOn
          (hin.comp hflip) ((lensPath_injective k _).comp sub_right_injective).injOn
          (by simpa using e₁) (by simpa using e₀)⟩
      rw [← image_image (lensPath k (1 / 2)) (fun s : ℝ => 1 - s), image_const_sub_Ioo, sub_self,
        sub_zero]
  choose δ hδimg hδ₀ hδ₁ hδ using hlens
  have hcut : ∀ i, IsConvexCrossCut complexTriangle fun s => planeToComplex (z i s) := fun i => by
    have hk : (d i).2 ≠ (d i).2 + 1 := (show ∀ k : Fin 3, k ≠ k + 1 by decide) _
    rcases hends i with ⟨a, b⟩ | ⟨a, b⟩
    · exact isConvexCrossCut_of_corners hk (hz i).continuousOn (hz i).mapsTo
        ((hz i).injOn (hγ i)) a b
    · exact isConvexCrossCut_of_corners hk.symm (hz i).continuousOn (hz i).mapsTo
        ((hz i).injOn (hγ i)) a b
  have himg : ∀ i, γ i '' Ioo 0 1 = T.face (d i).1 '' (z i '' Ioo 0 1) := fun i => by
    rw [image_image]
    exact image_congr fun s hs => ((hz i).face_eq s (Ioo_subset_Icc_self hs)).symm
  have hK : Convex ℝ complexTriangle :=
    convex_stdTriangle.linear_image planeToComplex.toLinearEquiv.toLinearMap
  have hKc : IsCompact complexTriangle := isCompact_stdTriangle.image planeToComplex.continuous
  have hKi : (interior complexTriangle).Nonempty := by
    rw [interior_complexTriangle]
    exact Nonempty.image _ ⟨(1 / 4 : ℝ) • EuclideanSpace.single 0 1 +
      (1 / 4 : ℝ) • EuclideanSpace.single 1 1, by norm_num [stdTriangleInterior]⟩
  have hL : ∀ η : ℝ → E, (fun s => planeToComplex (η s)) '' Ioo 0 1 =
      planeToComplex '' (η '' Ioo 0 1) := fun η => (image_image _ _ _).symm
  -- one face
  have hface : ∀ f, ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      (∀ x ∉ T.openFace f, ψ x = x) ∧ ∀ i, (d i).1 = f →
        ψ '' (γ i '' Ioo 0 1) = (T.lensArc (d i).1 (d i).2 hhalf).inner := by
    intro f
    have hne : ∀ {i j}, (d i).1 = f → (d j).1 = f → i ≠ j → (d i).2 ≠ (d j).2 :=
      fun hi hj hij e => hij (hinj (by simp only [hi, hj, e]))
    obtain ⟨χ, hχ, hχe⟩ := exists_homeomorph_crossCuts
      (Finset.univ.filter fun i => (d i).1 = f) hK hKc hKi
      (γ := fun i s => planeToComplex (z i s)) (δ := fun i s => planeToComplex (δ i s))
      (fun i _ => hcut i) (fun i _ => hδ i) (fun i _ => by simp [hδ₀]) (fun i _ => by simp [hδ₁])
      (fun i hi j hj hij => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        rw [hL, hL]
        refine disjoint_image_of_injective planeToComplex.injective (disjoint_left.2 ?_)
        intro w hw hw'
        exact disjoint_left.1 (hdis hij)
          (himg i ▸ mem_image_of_mem (T.face (d i).1) hw)
          (himg j ▸ hi.symm ▸ hj ▸ mem_image_of_mem (T.face (d j).1) hw'))
      (fun i hi j hj hij => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        rw [hL, hL, hδimg, hδimg]
        refine disjoint_image_of_injective planeToComplex.injective (disjoint_left.2 ?_)
        rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
        have h₁ := (lensPath_mem_sector (d i).2 hhalf hs).1
        have h₂ := (lensPath_mem_sector (d j).2 hhalf ht).1
        rw [e] at h₂
        exact hne hi hj hij
          (stdTriangleSector_inj h₁ (stdTriangleSector_subset_closedSector _ h₂)))
      (fun i hi j hj hij => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        simp only [planeToComplex.injective.eq_iff]
        exact ⟨fun h => hne hi hj hij (eq_of_corners (hends i) (hends j) (.inl h)),
          fun h => hne hi hj hij (eq_of_corners (hends i) (hends j) (.inr h))⟩)
    obtain ⟨ψ, hψ, hψo, hψe⟩ := T.exists_isIsotopicToId_face_of_plane f χ hχ
    refine ⟨ψ, hψ, hψo, fun i hi => ?_⟩
    subst hi
    have hplane := hχe i (by simp)
    rw [hL, hL, hδimg] at hplane
    show _ = (fun s => T.face (d i).1 (lensPath (d i).2 (1 / 2) s)) '' Ioo 0 1
    rw [himg, image_image, image_congr fun w hw => hψe w ?_,
      ← image_image (fun c => T.face (d i).1 (planeToComplex.symm (χ c))) planeToComplex,
      ← image_image (fun c => T.face (d i).1 (planeToComplex.symm c)) χ, hplane, image_image,
      image_image]
    · simp
    · obtain ⟨s, hs, rfl⟩ := hw
      exact stdTriangleInterior_subset ((hz i).mapsTo hs)
  choose ψf hψf hψfo hψfe using hface
  obtain ⟨ψ, hψ, -, hψi⟩ := MarkedSurface.exists_isIsotopicToId_combine Finset.univ T.openFace
    ψf (fun f _ => hψf f) (fun f _ => hψfo f) fun f _ g _ h => T.face_disjoint h
  -- from the lens arcs to the edges
  choose dd hdd using T.exists_side_eq
  let d' : Fin T.numEdges → Fin T.numFaces × Fin 3 :=
    Function.extend (fun i => T.side (d i).1 (d i).2) d dd
  have hd' : ∀ e, T.side (d' e).1 (d' e).2 = e := fun e => by
    by_cases he : ∃ i, T.side (d i).1 (d i).2 = e
    · obtain ⟨i, rfl⟩ := he
      simp only [d', hinj.extend_apply]
    · simp only [d', extend_apply' _ _ _ he, hdd]
  obtain ⟨χ, hχ, hχe⟩ := T.exists_lensArcs_to_edges d' hd' (fun _ => 1 / 2) fun _ => hhalf
  refine ⟨ψ.trans χ, hψ.trans hχ, fun i => ?_⟩
  have hlensEdge := hχe _ (hint i)
  simp only [show d' (T.side (d i).1 (d i).2) = d i from hinj.extend_apply d dd i] at hlensEdge
  show (χ ∘ ψ) '' _ = _
  rw [image_comp, ← hlensEdge, ← hψfe _ i rfl]
  refine congrArg (χ '' ·) (image_congr fun x hx => hψi _ (Finset.mem_univ _) x ?_)
  rw [himg] at hx
  obtain ⟨w, ⟨s, hs, rfl⟩, rfl⟩ := hx
  exact mem_image_of_mem _ ((hz i).mapsTo hs)

end Canon.IdealTriangulation

end
