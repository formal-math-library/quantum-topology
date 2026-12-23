import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Cusp
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeHits
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress

/-!
# The pieces of a transverse path between two hits

A path from marked point to marked point that is transverse to a triangulation is cut by its hits
into finitely many pieces, each of which is the image of a path across one triangle: it runs in the
open triangle and its ends are on the sides of the crossings, or at a corner where the path starts
or stops.

## Main results

* `Canon.IdealTriangulation.exists_isFacePiece`
* `Canon.IdealTriangulation.IsFacePiece.exists_vertex_eq`
* `Canon.IdealTriangulation.IsFacePiece.left_side`,
  `Canon.IdealTriangulation.IsFacePiece.right_side`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {S : MarkedSurface} {T : IdealTriangulation S} {γ : ℝ → S.carrier} {u v : ℝ}
  {f : Fin T.numFaces} {z : ℝ → E}

/-- A path between marked points which is injective and free of marked points strictly between. -/
structure IsMarkedPath (γ : ℝ → S.carrier) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  zero_mem : γ 0 ∈ S.marked
  one_mem : γ 1 ∈ S.marked
  notMem_marked : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S.marked
  injOn : InjOn γ (Ioo 0 1)

/-- A homeomorphism that fixes the marked points keeps marked paths. -/
lemma IsMarkedPath.comp (h : IsMarkedPath γ) (φ : S.carrier ≃ₜ S.carrier)
    (hφ : ∀ p ∈ S.marked, φ p = p) : IsMarkedPath (φ ∘ γ) where
  continuousOn := φ.continuous.comp_continuousOn h.continuousOn
  zero_mem := by rw [Function.comp_apply, hφ _ h.zero_mem]; exact h.zero_mem
  one_mem := by rw [Function.comp_apply, hφ _ h.one_mem]; exact h.one_mem
  notMem_marked t ht hm := h.notMem_marked t ht (φ.injective (hφ _ hm) ▸ hm)
  injOn := φ.injective.injOn.comp h.injOn (mapsTo_univ _ _)

/-- An ideal arc is a marked path. -/
lemma _root_.Canon.IdealArc.isMarkedPath (a : IdealArc S) : IsMarkedPath a :=
  ⟨a.continuousOn, a.zero_mem, a.one_mem, a.notMem_marked, a.injOn⟩

/-- In an interval between hits the path runs in the open triangle `f`, given by `z`. -/
structure IsFacePiece (T : IdealTriangulation S) (γ : ℝ → S.carrier) (f : Fin T.numFaces)
    (u v : ℝ) (z : ℝ → E) : Prop where
  nonneg : 0 ≤ u
  lt : u < v
  le_one : v ≤ 1
  continuousOn : ContinuousOn z (Icc u v)
  mapsTo : MapsTo z (Ioo u v) stdTriangleInterior
  face_eq : ∀ s ∈ Icc u v, T.face f (z s) = γ s

/-- The times of a piece are times of the path. -/
lemma IsFacePiece.Ioo_subset (h : T.IsFacePiece γ f u v z) : Ioo u v ⊆ Ioo 0 1 :=
  Ioo_subset_Ioo h.nonneg h.le_one

/-- A piece stays in the closed triangle. -/
lemma IsFacePiece.mem_stdTriangle (h : T.IsFacePiece γ f u v z) {s : ℝ} (hs : s ∈ Icc u v) :
    z s ∈ stdTriangle := by
  have hcl : z s ∈ closure (z '' Ioo u v) :=
    ((h.continuousOn s hs).mono Ioo_subset_Icc_self).mem_closure_image
      (by rwa [closure_Ioo h.lt.ne])
  exact closure_minimal ((image_subset_iff.2 h.mapsTo).trans fun _ hw =>
    stdTriangleInterior_subset hw) isCompact_stdTriangle.isClosed hcl

/-- A piece has no hit inside. -/
lemma IsFacePiece.notMem_edgeHits (h : T.IsFacePiece γ f u v z) {s : ℝ} (hs : s ∈ Ioo u v) :
    s ∉ T.edgeHits γ := by
  rintro ⟨-, i, hi⟩
  rw [← h.face_eq s (Ioo_subset_Icc_self hs)] at hi
  exact disjoint_left.1 (T.edge_face_disjoint i f) hi (mem_image_of_mem _ (h.mapsTo hs))

/-- A piece of an injective path is injective in the open interval. -/
lemma IsFacePiece.injOn (h : T.IsFacePiece γ f u v z) (hγ : IsMarkedPath γ) :
    InjOn z (Ioo u v) := fun s hs t ht e =>
  hγ.injOn (h.Ioo_subset hs) (h.Ioo_subset ht) (by
    rw [← h.face_eq s (Ioo_subset_Icc_self hs), ← h.face_eq t (Ioo_subset_Icc_self ht), e])

/-- An end at a marked point is a corner of the triangle. -/
lemma IsFacePiece.exists_vertex_eq (h : T.IsFacePiece γ f u v z) {s : ℝ} (hs : s ∈ Icc u v)
    (hm : γ s ∈ S.marked) : ∃ n, z s = stdTriangleVertex n := by
  rw [← h.face_eq s hs] at hm
  obtain ⟨n, hn⟩ := (T.face_mem_marked_iff (h.mem_stdTriangle hs)).1 hm
  exact ⟨n, hn.symm⟩

/-- The interior of an open sector is where the point of the open triangle is nearest to one
side: near a point of that side this holds. -/
lemma eventually_mem_stdTriangleSector {k : Fin 3} {w : E} (hw : w ∈ stdTriangleSide k) :
    ∀ᶠ y in 𝓝 w, y ∈ stdTriangleInterior → y ∈ stdTriangleSector k := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, sidePath k r = w := by
    rwa [← sidePath_image, mem_image] at hw
  have h2 : stdTriangleCoord (k + 2) (sidePath k r) = 0 := by
    rw [stdTriangleCoord_sidePath]
    fin_cases k <;> simp
  have h0 : stdTriangleCoord k (sidePath k r) = 1 - r := by
    rw [stdTriangleCoord_sidePath, if_pos rfl]
  have h1 : stdTriangleCoord (k + 1) (sidePath k r) = r := by
    rw [stdTriangleCoord_sidePath]
    fin_cases k <;> simp
  filter_upwards [((isOpen_lt (continuous_stdTriangleCoord (k + 2))
      (continuous_stdTriangleCoord k)).mem_nhds
        (show stdTriangleCoord (k + 2) (sidePath k r) < stdTriangleCoord k (sidePath k r) by
          linarith [hr.2])),
    ((isOpen_lt (continuous_stdTriangleCoord (k + 2))
      (continuous_stdTriangleCoord (k + 1))).mem_nhds
        (show stdTriangleCoord (k + 2) (sidePath k r) < stdTriangleCoord (k + 1) (sidePath k r) by
          linarith [hr.1]))] with y hy hy' hyI
  exact ⟨hyI, hy, hy'⟩

/-- The piece before a hit ends on the side by whose sector the path comes. -/
lemma IsFacePiece.right_side (h : T.IsFacePiece γ f u v z) (hv : v ∈ T.edgeHits γ)
    {p : Fin T.numFaces × Fin 3}
    (hl : ∀ᶠ s in 𝓝[<] v, γ s ∈ T.face p.1 '' stdTriangleSector p.2) :
    p.1 = f ∧ z v ∈ stdTriangleSide p.2 := by
  obtain ⟨i, hi⟩ := hv.2
  have hvI : v ∈ Icc u v := right_mem_Icc.2 h.lt.le
  rw [← h.face_eq v hvI] at hi
  obtain ⟨k, hk, -⟩ := T.exists_side_of_face_mem_inner (h.mem_stdTriangle hvI) hi
  have hz : ∀ᶠ s in 𝓝[<] v, z s ∈ stdTriangleSector k ∧ s ∈ Ioo u v := by
    have h1 : Tendsto z (𝓝[<] v) (𝓝 (z v)) :=
      (h.continuousOn v hvI).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT h.lt) Ioo_subset_Icc_self)
    filter_upwards [h1.eventually (eventually_mem_stdTriangleSector hk), Ioo_mem_nhdsLT h.lt]
      with s hs hs'
    exact ⟨hs (h.mapsTo hs'), hs'⟩
  obtain ⟨s, ⟨w, hw, he⟩, hsk, hs⟩ := (hl.and hz).exists
  rw [← h.face_eq s (Ioo_subset_Icc_self hs)] at he
  obtain ⟨e₁, e₂⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) (h.mapsTo hs) he
  rw [e₂] at hw
  exact ⟨e₁, stdTriangleSector_inj hsk (stdTriangleSector_subset_closedSector _ hw) ▸ hk⟩

/-- The piece after a hit starts on the side by whose sector the path leaves. -/
lemma IsFacePiece.left_side (h : T.IsFacePiece γ f u v z) (hu : u ∈ T.edgeHits γ)
    {p : Fin T.numFaces × Fin 3}
    (hr : ∀ᶠ s in 𝓝[>] u, γ s ∈ T.face p.1 '' stdTriangleSector p.2) :
    p.1 = f ∧ z u ∈ stdTriangleSide p.2 := by
  obtain ⟨i, hi⟩ := hu.2
  have huI : u ∈ Icc u v := left_mem_Icc.2 h.lt.le
  rw [← h.face_eq u huI] at hi
  obtain ⟨k, hk, -⟩ := T.exists_side_of_face_mem_inner (h.mem_stdTriangle huI) hi
  have hz : ∀ᶠ s in 𝓝[>] u, z s ∈ stdTriangleSector k ∧ s ∈ Ioo u v := by
    have h1 : Tendsto z (𝓝[>] u) (𝓝 (z u)) :=
      (h.continuousOn u huI).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT h.lt) Ioo_subset_Icc_self)
    filter_upwards [h1.eventually (eventually_mem_stdTriangleSector hk), Ioo_mem_nhdsGT h.lt]
      with s hs hs'
    exact ⟨hs (h.mapsTo hs'), hs'⟩
  obtain ⟨s, ⟨w, hw, he⟩, hsk, hs⟩ := (hr.and hz).exists
  rw [← h.face_eq s (Ioo_subset_Icc_self hs)] at he
  obtain ⟨e₁, e₂⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) (h.mapsTo hs) he
  rw [e₂] at hw
  exact ⟨e₁, stdTriangleSector_inj hsk (stdTriangleSector_subset_closedSector _ hw) ▸ hk⟩

/-- If the values near a time stay in a compact set, in which only `w₀` goes to the limit, the
values tend to `w₀`. -/
private lemma tendsto_of_fibre {l : Filter ℝ} {F : E → S.carrier} {z : ℝ → E} {K : Set E}
    {y : S.carrier} {w₀ : E} (hK : IsCompact K) (hF : ContinuousOn F K)
    (hzK : ∀ᶠ s in l, z s ∈ K) (hlim : Tendsto (F ∘ z) l (𝓝 y))
    (huniq : ∀ w ∈ K, F w = y → w = w₀) : Tendsto z l (𝓝 w₀) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hzK fun w hw hc => huniq w hw ?_
  have hc' : ClusterPt w (Filter.map z l ⊓ 𝓟 K) := by
    rwa [inf_eq_left.2 (le_principal_iff.2 hzK : Filter.map z l ≤ 𝓟 K)]
  have := hc'.neBot
  have h1 : Tendsto F (𝓝 w ⊓ (Filter.map z l ⊓ 𝓟 K)) (𝓝 (F w)) :=
    (hF w hw).mono_left (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  exact tendsto_nhds_unique h1
    (Tendsto.mono_left (tendsto_map'_iff.2 hlim) (inf_le_right.trans inf_le_left))

/-- A path coming to a marked point through an open face runs to one corner of the triangle. -/
private lemma exists_tendsto_vertex {l : Filter ℝ} [l.NeBot] {z : ℝ → E} {y : S.carrier}
    (hy : y ∈ S.marked) (hzi : ∀ᶠ s in l, z s ∈ stdTriangleInterior)
    (hlim : Tendsto (fun s => T.face f (z s)) l (𝓝 y))
    (hconn : ∀ s : Set ℝ, s ∈ l → ∃ t ⊆ s, t ∈ l ∧ IsPreconnected t ∧ ContinuousOn z t) :
    ∃ n, Tendsto z l (𝓝 (stdTriangleVertex n)) := by
  set V : Fin 3 → Set E := fun n => {w | 2 / 3 < stdTriangleCoord n w}
  have hV : ∀ n, IsOpen (V n) := fun n => isOpen_lt continuous_const (continuous_stdTriangleCoord n)
  have hevV : ∀ᶠ s in l, z s ∈ ⋃ n, V n := by
    by_contra hne
    set K := stdTriangle \ ⋃ n, V n
    have hK : IsCompact K := isCompact_stdTriangle.diff (isOpen_iUnion hV)
    have hfr : ∃ᶠ s in l, z s ∈ K := ((not_eventually.1 hne).and_eventually hzi).mono
      fun s hs => ⟨stdTriangleInterior_subset hs.2, hs.1⟩
    have : (l ⊓ 𝓟 (z ⁻¹' K)).NeBot := frequently_mem_iff_neBot.1 hfr
    obtain ⟨w, hwK, hw⟩ := hK (f := Filter.map z (l ⊓ 𝓟 (z ⁻¹' K)))
      (le_principal_iff.2 (mem_inf_of_right (mem_principal_self _)))
    have hwy : T.face f w = y := by
      have := hw.neBot
      have h1 : Tendsto (T.face f) (𝓝 w ⊓ Filter.map z (l ⊓ 𝓟 (z ⁻¹' K))) (𝓝 (T.face f w)) :=
        ((T.face_continuousOn f).mono sdiff_subset w hwK).mono_left (le_inf inf_le_left
          (inf_le_right.trans (le_principal_iff.2 (mem_inf_of_right (mem_principal_self _)))))
      exact tendsto_nhds_unique h1 (Tendsto.mono_left (tendsto_map'_iff.2 hlim)
        (inf_le_right.trans (Filter.map_mono inf_le_left)))
    obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hwK.1).1 (hwy ▸ hy)
    refine hwK.2 (mem_iUnion.2 ⟨n, ?_⟩)
    show 2 / 3 < stdTriangleCoord n (stdTriangleVertex n)
    rw [stdTriangleCoord_vertex, if_pos rfl]
    norm_num
  obtain ⟨t, hts, htl, htc, hzc⟩ := hconn _ (hevV.and hzi)
  obtain ⟨s₀, hs₀⟩ := Filter.nonempty_of_mem htl
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hts hs₀).1
  refine ⟨n, tendsto_of_fibre (K := stdTriangle ∩ {w | 2 / 3 ≤ stdTriangleCoord n w})
    (isCompact_stdTriangle.inter_right
      (isClosed_le continuous_const (continuous_stdTriangleCoord n)))
    ((T.face_continuousOn f).mono inter_subset_left) ?_ hlim fun w hw he => ?_⟩
  · have himg := IsPreconnected.subset_left_of_subset_union (hV n)
      (isOpen_biUnion fun m (_ : m ∈ ({n}ᶜ : Set (Fin 3))) => (hV m).inter
        (isOpen_lt (continuous_stdTriangleCoord n) continuous_const))
      (disjoint_left.2 fun w hw hw' => ?_)
      (?_ : z '' t ⊆ V n ∪ ⋃ m ∈ ({n}ᶜ : Set (Fin 3)),
        V m ∩ {w | stdTriangleCoord n w < 2 / 3})
      ⟨z s₀, mem_image_of_mem z hs₀, hn⟩ (htc.image z hzc)
    · filter_upwards [htl, hzi] with s hs hsi
      exact ⟨stdTriangleInterior_subset hsi, le_of_lt (α := ℝ) (himg (mem_image_of_mem z hs))⟩
    · obtain ⟨m, hm, -, hlt⟩ := mem_iUnion₂.1 hw'
      exact lt_irrefl (2 / 3 : ℝ) ((show 2 / 3 < stdTriangleCoord n w from hw).trans hlt)
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hts hs).1
      rcases eq_or_ne m n with rfl | hne
      · exact .inl hm
      · refine .inr (mem_iUnion₂.2 ⟨m, hne, hm, ?_⟩)
        have hp := mem_stdTriangleInterior_iff_coord.1 (hts hs).2
        have hsum := sum_stdTriangleCoord (z s)
        have hm' : 2 / 3 < stdTriangleCoord m (z s) := hm
        show stdTriangleCoord n (z s) < 2 / 3
        have := hp 0; have := hp 1; have := hp 2
        fin_cases m <;> fin_cases n <;> first | exact absurd rfl hne | (simp at hm' ⊢; linarith)
  · obtain ⟨m, rfl⟩ := (T.face_mem_marked_iff hw.1).1 (he ▸ hy)
    have hm : 2 / 3 ≤ stdTriangleCoord n (stdTriangleVertex m) := hw.2
    rw [stdTriangleCoord_vertex] at hm
    split_ifs at hm with e
    · rw [e]
    · norm_num at hm

/-- A path coming to a point of an edge through a sector runs to one point of that side. -/
lemma exists_tendsto_side {l : Filter ℝ} [l.NeBot] {z : ℝ → E} {y : S.carrier}
    {i : Fin T.numEdges} (hy : y ∈ (T.edge i).inner) {p : Fin T.numFaces × Fin 3}
    (hzi : ∀ᶠ s in l, z s ∈ stdTriangleInterior)
    (hlim : Tendsto (fun s => T.face f (z s)) l (𝓝 y))
    (hgerm : ∀ᶠ s in l, T.face f (z s) ∈ T.face p.1 '' stdTriangleSector p.2) :
    ∃ w, Tendsto z l (𝓝 w) := by
  have hK := isCompact_stdTriangleClosedSector p.2
  have hsec : ∀ᶠ s in l, z s ∈ stdTriangleClosedSector p.2 ∧ p.1 = f := by
    filter_upwards [hgerm, hzi] with s ⟨w, hw, he⟩ hs
    obtain ⟨e₁, e₂⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hs he
    exact ⟨e₂ ▸ stdTriangleSector_subset_closedSector _ hw, e₁⟩
  obtain ⟨w₀, hw₀, hc⟩ := hK (f := Filter.map z l) (le_principal_iff.2 (hsec.mono fun s hs => hs.1))
  have key : ∀ w ∈ stdTriangleClosedSector p.2, T.face f w = y → w ∈ stdTriangleSide p.2 := by
    intro w hw he
    obtain ⟨k, hk, -⟩ := T.exists_side_of_face_mem_inner hw.1 (he ▸ hy)
    exact eq_of_mem_side_of_mem_closedSector hk hw ▸ hk
  have hw₀y : T.face f w₀ = y := by
    have hc' : ClusterPt w₀ (Filter.map z l ⊓ 𝓟 (stdTriangleClosedSector p.2)) := by
      rwa [inf_eq_left.2 (le_principal_iff.2 (hsec.mono fun s hs => hs.1) :
        Filter.map z l ≤ 𝓟 (stdTriangleClosedSector p.2))]
    have := hc'.neBot
    exact tendsto_nhds_unique
      (((T.face_continuousOn f).mono (fun w hw => hw.1) w₀ hw₀).mono_left
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (Tendsto.mono_left (tendsto_map'_iff.2 hlim) (inf_le_right.trans inf_le_left))
  exact ⟨w₀, tendsto_of_fibre hK ((T.face_continuousOn f).mono fun w hw => hw.1)
    (hsec.mono fun s hs => hs.1) hlim fun w hw he => (T.face_side f p.2).injOn (key w hw he)
      (key w₀ hw₀ hw₀y) (he.trans hw₀y.symm)⟩

/-- Off the skeleton a path has a continuous lift to the open triangle of one face. -/
lemma exists_openTriangle_lift (hγ : ContinuousOn γ (Ioo u v)) (huv : u < v)
    (hd : ∀ s ∈ Ioo u v, γ s ∉ T.skeleton) :
    ∃ f g, ContinuousOn g (Ioo u v) ∧
      ∀ s ∈ Ioo u v, g s ∈ stdTriangleInterior ∧ T.face f (g s) = γ s := by
  classical
  obtain ⟨f, hf⟩ := T.exists_subset_openFace (isPreconnected_Ioo.image γ hγ)
    ((nonempty_Ioo.2 huv).image γ) (disjoint_left.2 fun x hx hsk => by
      obtain ⟨s, hs, rfl⟩ := hx
      exact hd s hs hsk)
  refine ⟨f, fun s => Function.invFunOn (T.face f) stdTriangleInterior (γ s), ?_⟩
  set g : ℝ → E := fun s => Function.invFunOn (T.face f) stdTriangleInterior (γ s)
  have hmem : ∀ s ∈ Ioo u v, g s ∈ stdTriangleInterior ∧ T.face f (g s) = γ s := fun s hs => by
    obtain ⟨w, hw, he⟩ := hf (mem_image_of_mem γ hs)
    exact Function.invFunOn_pos ⟨w, hw, he⟩
  refine ⟨?_, hmem⟩
  have hI : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  intro s hs
  refine ContinuousAt.continuousWithinAt (tendsto_nhds.2 fun O hO hgO => ?_)
  have hK : IsClosed (T.face f '' (stdTriangle \ (O ∩ stdTriangleInterior))) :=
    ((isCompact_stdTriangle.diff (hO.inter hI)).image_of_continuousOn
      ((T.face_continuousOn f).mono sdiff_subset)).isClosed
  have hne : γ s ∉ T.face f '' (stdTriangle \ (O ∩ stdTriangleInterior)) := by
    rintro ⟨w, hw, he⟩
    rw [← (hmem s hs).2] at he
    obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior hw.1 (hmem s hs).1 he
    exact hw.2 ⟨hgO, (hmem s hs).1⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs, (hγ.continuousAt (isOpen_Ioo.mem_nhds hs))
    (hK.isOpen_compl.mem_nhds hne)] with t ht ht'
  by_contra hgt
  exact ht' ⟨g t, ⟨stdTriangleInterior_subset (hmem t ht).1, fun h => hgt h.1⟩, (hmem t ht).2⟩

/-- A lift to the open triangle with limits at both ends lifts the path on the closed interval. -/
lemma exists_triangle_lift_Icc {g : ℝ → E} (hγ : ContinuousOn γ (Icc u v)) (huv : u < v)
    (hg : ContinuousOn g (Ioo u v))
    (hmem : ∀ s ∈ Ioo u v, g s ∈ stdTriangleInterior ∧ T.face f (g s) = γ s) {w₀ w₁ : E}
    (h₀ : Tendsto g (𝓝[>] u) (𝓝 w₀)) (h₁ : Tendsto g (𝓝[<] v) (𝓝 w₁)) :
    ∃ z, ContinuousOn z (Icc u v) ∧ MapsTo z (Ioo u v) stdTriangleInterior ∧
      MapsTo z (Icc u v) stdTriangle ∧ ∀ s ∈ Icc u v, T.face f (z s) = γ s := by
  have hc := continuousOn_Icc_extendFrom_Ioo hg h₀ h₁
  have hcl : MapsTo (extendFrom (Ioo u v) g) (Icc u v) stdTriangle := fun s hs => by
    refine closure_minimal (s := extendFrom (Ioo u v) g '' Ioo u v) ?_
      isCompact_stdTriangle.isClosed (((hc s hs).mono Ioo_subset_Icc_self).mem_closure_image
        (by rwa [closure_Ioo huv.ne]))
    rintro _ ⟨t, ht, rfl⟩
    rw [extendFrom_extends hg t ht]
    exact stdTriangleInterior_subset (hmem t ht).1
  refine ⟨_, hc, fun s hs => ?_, hcl, ?_⟩
  · rw [extendFrom_extends hg s hs]
    exact (hmem s hs).1
  · have heq : EqOn (fun s => T.face f (extendFrom (Ioo u v) g s)) γ (Icc u v) :=
      EqOn.of_subset_closure
        (fun s hs => show T.face f (extendFrom (Ioo u v) g s) = γ s by
          rw [extendFrom_extends hg s hs, (hmem s hs).2])
        ((T.face_continuousOn f).comp hc hcl) hγ Ioo_subset_Icc_self (closure_Ioo huv.ne).ge
    exact fun s hs => heq hs

/-- Between consecutive hits, or a hit and an end, the path is a piece in one face. -/
theorem exists_isFacePiece (hγ : IsMarkedPath γ) (htr : T.IsTransverse γ) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (huh : u = 0 ∨ u ∈ T.edgeHits γ)
    (hvh : v = 1 ∨ v ∈ T.edgeHits γ) (hno : ∀ s ∈ Ioo u v, s ∉ T.edgeHits γ) :
    ∃ f z, T.IsFacePiece γ f u v z := by
  have hsub : Ioo u v ⊆ Ioo 0 1 := Ioo_subset_Ioo hu hv
  have hsub' : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu hv
  have hγc : ContinuousOn γ (Ioo u v) := hγ.continuousOn.mono (hsub.trans Ioo_subset_Icc_self)
  obtain ⟨f, g, hgc, hmem⟩ := T.exists_openTriangle_lift hγc huv fun s hs hsk => by
    rcases hsk with h | h
    · exact hγ.notMem_marked s (hsub hs) h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hno s hs ⟨hsub hs, i, hi⟩
  have hlim : ∀ {t : ℝ}, t ∈ Icc u v → ∀ {l : Filter ℝ}, l ≤ 𝓝 t → Ioo u v ∈ l →
      Tendsto (fun s => T.face f (g s)) l (𝓝 (γ t)) := fun {t} ht {l} hl hmem' => by
    refine Tendsto.congr' (eventuallyEq_of_mem hmem' fun s hs => ((hmem s hs).2).symm) ?_
    exact Tendsto.mono_left (hγ.continuousOn t (hsub' ht))
      (le_inf hl (le_principal_iff.2 (mem_of_superset hmem' (hsub.trans Ioo_subset_Icc_self))))
  obtain ⟨w₀, hw₀⟩ : ∃ w, Tendsto g (𝓝[>] u) (𝓝 w) := by
    have hI := Ioo_mem_nhdsGT huv
    have hzi : ∀ᶠ s in 𝓝[>] u, g s ∈ stdTriangleInterior :=
      mem_of_superset hI fun s hs => (hmem s hs).1
    have hl := hlim (left_mem_Icc.2 huv.le) nhdsWithin_le_nhds hI
    rcases huh with rfl | huh
    · obtain ⟨n, hn⟩ := exists_tendsto_vertex hγ.zero_mem hzi hl fun s hs => by
        obtain ⟨r, hr, hrs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem hs hI)
        exact ⟨Ioo 0 r, hrs.trans inter_subset_left, Ioo_mem_nhdsGT hr, isPreconnected_Ioo,
          hgc.mono (hrs.trans inter_subset_right)⟩
      exact ⟨_, hn⟩
    · obtain ⟨p, q, -, -, hin, -, hq⟩ := htr.2 u huh
      exact exists_tendsto_side hin hzi hl (by
        filter_upwards [hq, hI] with s hs hs'; rwa [(hmem s hs').2])
  obtain ⟨w₁, hw₁⟩ : ∃ w, Tendsto g (𝓝[<] v) (𝓝 w) := by
    have hI := Ioo_mem_nhdsLT huv
    have hzi : ∀ᶠ s in 𝓝[<] v, g s ∈ stdTriangleInterior :=
      mem_of_superset hI fun s hs => (hmem s hs).1
    have hl := hlim (right_mem_Icc.2 huv.le) nhdsWithin_le_nhds hI
    rcases hvh with rfl | hvh
    · obtain ⟨n, hn⟩ := exists_tendsto_vertex hγ.one_mem hzi hl fun s hs => by
        obtain ⟨r, hr, hrs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem hs hI)
        exact ⟨Ioo r 1, hrs.trans inter_subset_left, Ioo_mem_nhdsLT hr, isPreconnected_Ioo,
          hgc.mono (hrs.trans inter_subset_right)⟩
      exact ⟨_, hn⟩
    · obtain ⟨p, q, -, -, hin, hp, -⟩ := htr.2 v hvh
      exact exists_tendsto_side hin hzi hl (by
        filter_upwards [hp, hI] with s hs hs'; rwa [(hmem s hs').2])
  obtain ⟨z, hzc, hzI, -, hz⟩ :=
    exists_triangle_lift_Icc (hγ.continuousOn.mono hsub') huv hgc hmem hw₀ hw₁
  exact ⟨f, z, hu, huv, hv, hzc, hzI, hz⟩

end Canon.IdealTriangulation

end
