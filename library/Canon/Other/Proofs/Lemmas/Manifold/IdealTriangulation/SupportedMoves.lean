import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ArcLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitNeighbours

/-!
# Transverse paths under isotopies

An isotopy relative to the marked points keeps the cusps at the ends of a lift. A homeomorphism
given in one face by a map of the triangle that fixes the boundary keeps hits, crossings and pieces.
-/

noncomputable section

open scoped Topology unitInterval
open Set Filter

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {T : IdealTriangulation S} {γ : ℝ → S.carrier}

/-- The image of a marked path under an isotopy has a lift with the same cusps at its ends. -/
lemma LiftJoins.exists_comp_isotopicToId {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} {G : ℝ → T.CrossingSpace w} {c c' : T.Cusp w}
    (h : T.LiftJoins w γ G c c') (hγ : IsMarkedPath γ) {ψ : S.carrier ≃ₜ S.carrier}
    (hψ : MarkedSurface.IsIsotopicToId ψ) : ∃ G', T.LiftJoins w (ψ ∘ γ) G' c c' := by
  obtain ⟨F, hF, hF₀, hF₁, hFm⟩ := hψ
  have hm : ∀ (t : I), MapsTo (fun s => (F (t, γ s)).2) (Ioo 0 1) (S.marked : Set S.carrier)ᶜ :=
    fun t s hs hmem => hγ.notMem_marked s hs (by
      have e : (t, γ s) = (t, (F (t, γ s)).2) := F.injective
        ((Prod.ext (hF _) rfl : F (t, γ s) = (t, (F (t, γ s)).2)).trans (hFm t _ hmem).symm)
      have e' : γ s = (F (t, γ s)).2 := congrArg Prod.snd e
      rw [e']; exact hmem)
  obtain ⟨d, d', G', hd, hd'⟩ := exists_lift_family (T := T) (w := w)
    (H := fun p : I × ℝ => (F (p.1, γ p.2)).2)
    (continuous_snd.comp_continuousOn (F.continuous.comp_continuousOn
      (continuousOn_fst.prodMk (hγ.continuousOn.comp continuousOn_snd fun p hp => hp.2))))
    hγ.zero_mem hγ.one_mem
    (fun t => congrArg Prod.snd (hFm t _ hγ.zero_mem))
    (fun t => congrArg Prod.snd (hFm t _ hγ.one_mem)) hm h.1
    fun s hs => (h.2.1 s hs).trans (congrArg Prod.snd (hF₀ (γ s))).symm
  obtain ⟨rfl, rfl⟩ := (hd.congr fun s _ => congrArg Prod.snd (hF₀ (γ s))).unique h
  exact ⟨G', hd'.congr fun s _ => congrArg Prod.snd (hF₁ (γ s))⟩

variable {f : Fin T.numFaces} {χ : E ≃ₜ E} {ψ : S.carrier ≃ₜ S.carrier}

/-- A homeomorphism fixed outside the open triangle keeps the triangle and its interior. -/
lemma mapsTo_stdTriangleInterior (hχ : ∀ w ∉ stdTriangleInterior, χ w = w) :
    MapsTo χ stdTriangleInterior stdTriangleInterior ∧ MapsTo χ stdTriangle stdTriangle := by
  have h : MapsTo χ stdTriangleInterior stdTriangleInterior := fun w hw => by
    by_contra hn
    exact hn ((χ.injective (hχ _ hn)).symm ▸ hw)
  refine ⟨h, fun w hw => ?_⟩
  by_cases hi : w ∈ stdTriangleInterior
  · exact stdTriangleInterior_subset (h hi)
  · rwa [hχ w hi]

/-- A homeomorphism supported in an open face keeps the times at which a path meets the edges. -/
lemma edgeHits_comp_of_supported (hψ : ∀ x ∉ T.openFace f, ψ x = x) :
    T.edgeHits (ψ ∘ γ) = T.edgeHits γ := by
  refine Set.ext fun t => and_congr_right fun _ => exists_congr fun i => ?_
  show ψ (γ t) ∈ _ ↔ _
  by_cases ht : γ t ∈ T.openFace f
  · have ht' : ψ (γ t) ∈ T.openFace f := by_contra fun hn => hn (by
      rwa [← ψ.injective (hψ _ hn)] at ht)
    exact iff_of_false (fun h => disjoint_left.1 (T.edge_face_disjoint i f) h ht')
      fun h => disjoint_left.1 (T.edge_face_disjoint i f) h ht
  · rw [hψ _ ht]

/-- A piece in the face of the move is carried by the map of the triangle. -/
lemma IsFacePiece.comp_supported {u v : ℝ} {z : ℝ → E} (h : T.IsFacePiece γ f u v z)
    (hχ : ∀ w ∉ stdTriangleInterior, χ w = w)
    (hψχ : ∀ w ∈ stdTriangle, ψ (T.face f w) = T.face f (χ w)) :
    T.IsFacePiece (ψ ∘ γ) f u v (χ ∘ z) where
  nonneg := h.nonneg
  lt := h.lt
  le_one := h.le_one
  continuousOn := χ.continuous.comp_continuousOn h.continuousOn
  mapsTo := (mapsTo_stdTriangleInterior hχ).1.comp h.mapsTo
  face_eq s hs := by
    show T.face f (χ (z s)) = ψ (γ s)
    rw [← h.face_eq s hs, hψχ _ (h.mem_stdTriangle hs)]

/-- A germ in a sector keeps in it under a supported move, when it tends to its side. -/
private lemma eventually_supported (hχ : ∀ w ∉ stdTriangleInterior, χ w = w)
    (hψ : ∀ x ∉ T.openFace f, ψ x = x)
    (hψχ : ∀ w ∈ stdTriangle, ψ (T.face f w) = T.face f (χ w))
    {p : Fin T.numFaces × Fin 3} {l : Filter ℝ}
    (hgerm : ∀ᶠ s in l, γ s ∈ T.face p.1 '' stdTriangleSector p.2)
    (hlim : p.1 = f → ∃ z : ℝ → E, ∃ w ∈ stdTriangleSide p.2, Tendsto z l (𝓝 w) ∧
      ∀ᶠ s in l, z s ∈ stdTriangleInterior ∧ T.face f (z s) = γ s) :
    ∀ᶠ s in l, (ψ ∘ γ) s ∈ T.face p.1 '' stdTriangleSector p.2 := by
  rcases eq_or_ne p.1 f with hp | hp
  · obtain ⟨z, w, hw, hz, hzi⟩ := hlim hp
    have hz' : Tendsto (fun s => χ (z s)) l (𝓝 w) := by
      have hwn : w ∉ stdTriangleInterior := by
        rw [← sidePath_image] at hw
        obtain ⟨r, -, rfl⟩ := hw
        exact sidePath_notMem_interior _ r
      simpa [hχ w hwn, Function.comp_def] using (χ.continuous.tendsto w).comp hz
    filter_upwards [hz'.eventually (eventually_mem_stdTriangleSector hw), hzi] with s hs hzs
    refine ⟨χ (z s), hs ((mapsTo_stdTriangleInterior hχ).1 hzs.1), ?_⟩
    rw [hp, ← hψχ _ (stdTriangleInterior_subset hzs.1), hzs.2]
    rfl
  · filter_upwards [hgerm] with s hs
    obtain ⟨w, hw, he⟩ := hs
    refine ⟨w, hw, ?_⟩
    show _ = ψ (γ s)
    rw [← he, hψ]
    rintro ⟨w', hw', he'⟩
    exact hp (T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hw' he'.symm).1

/-- A move supported in an open face, given there by a map of the triangle fixing the boundary,
keeps transversality. -/
theorem IsTransverse.comp_supported (htr : T.IsTransverse γ) (hγ : IsMarkedPath γ)
    (hχ : ∀ w ∉ stdTriangleInterior, χ w = w) (hψ : ∀ x ∉ T.openFace f, ψ x = x)
    (hψχ : ∀ w ∈ stdTriangle, ψ (T.face f w) = T.face f (χ w)) : T.IsTransverse (ψ ∘ γ) := by
  refine ⟨by rw [edgeHits_comp_of_supported hψ]; exact htr.1, fun t ht => ?_⟩
  rw [edgeHits_comp_of_supported hψ] at ht
  obtain ⟨p, q, hne, hs, hm, hl, hr⟩ := htr.2 t ht
  refine ⟨p, q, hne, hs, ?_, eventually_supported hχ hψ hψχ hl fun hp => ?_,
    eventually_supported hχ hψ hψχ hr fun hq => ?_⟩
  · show ψ (γ t) ∈ _
    rwa [hψ]
    exact fun h => disjoint_left.1 (T.edge_face_disjoint _ f) hm h
  · obtain ⟨u, hu₀, hut, hu, hnu⟩ := htr.exists_hit_lt ht.1.1
    obtain ⟨g, z, hz⟩ := exists_isFacePiece hγ htr hu₀ hut ht.1.2.le hu (.inr ht) hnu
    obtain ⟨hg, hside⟩ := hz.right_side ht hl
    obtain rfl : g = f := hg.symm.trans hp
    refine ⟨z, _, hside, (hz.continuousOn t (right_mem_Icc.2 hut.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hut) Ioo_subset_Icc_self), ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hut] with s hs
    exact ⟨hz.mapsTo hs, hz.face_eq s (Ioo_subset_Icc_self hs)⟩
  · obtain ⟨v, htv, hv₁, hv, hnv⟩ := htr.exists_hit_gt ht.1.2
    obtain ⟨g, z, hz⟩ := exists_isFacePiece hγ htr ht.1.1.le htv hv₁ (.inr ht) hv hnv
    obtain ⟨hg, hside⟩ := hz.left_side ht hr
    obtain rfl : g = f := hg.symm.trans hq
    refine ⟨z, _, hside, (hz.continuousOn t (left_mem_Icc.2 htv.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT htv) Ioo_subset_Icc_self), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT htv] with s hs
    exact ⟨hz.mapsTo hs, hz.face_eq s (Ioo_subset_Icc_self hs)⟩

end Canon.IdealTriangulation

end
