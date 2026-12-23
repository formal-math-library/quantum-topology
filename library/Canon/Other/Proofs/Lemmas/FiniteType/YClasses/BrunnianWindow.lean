import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PushTaming
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusArcs
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationObstacles
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationStage
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Refine
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.TreeSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed

/-!
# A realised word in a window of a presenting closed braid

A window of a closed braid is a chart of a box that the closure crosses in straight slots, and
that the closure of a second braid crosses in the strands of a word, the two being equal outside.
When surgery on a tree in the box realises the word, the tree carried by the chart is simple for
the first closure and surgery on it gives the second up to an isotopy. So the homology spheres
presented by the two braids, with the same numbers, are `Y`-equivalent of the degree of the tree.

## Main results

* `Canon.exists_ambientIsotopy_carried`
* `Canon.BraidGroup.IsClosureClass.exists_presentation_of_matching`
* `Canon.BraidGroup.ofClass_eq_of_window`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open UnknotTube (V)
open SlabTangle (slot slotBox)

/-- A diffeomorphism of space fixed outside a compact part of an open set, carried by a positive
embedding of that set, is the end of an ambient isotopy. -/
theorem exists_ambientIsotopy_carried {U : Set V} (hU : IsOpen U) {e : V → V}
    (he : Clasper.IsPositiveEmbeddingOn (standardOrientation 3) U e) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ U) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (hΦ : ∀ x ∉ K, Φ x = x) :
    ∃ A : AmbientIsotopy,
      (∀ p ∈ U, A.toFun 1 (e p) = e (Φ p)) ∧ ∀ x ∉ e '' K, A.toFun 1 x = x := by
  have hp := he.isOpenPush hU
  let E := OpenPartialHomeomorph.ofContinuousOpenRestrict (hp.injOn.toPartialEquiv e U)
    he.2.1.continuousOn hp.isOpenEmbedding.isOpenMap hU
  have hsymm : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ E.symm E.target := by
    rintro _ ⟨p, hpU, rfl⟩
    have hb := bijective_differential (hp.isLocalDiffeomorphAt p hpU) (by simp)
    exact (map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hU he.2.1 hp.injOn hpU
      hb).2.contMDiffWithinAt
  obtain ⟨Ψ, hΨ, hout⟩ := exists_diffeomorph_transplant (e := E) he.2.1 hsymm Φ hK hKU hΦ
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem _).1
    (hK.image_of_continuousOn (he.2.1.continuousOn.mono hKU)).ne_univ
  have hev : (Ψ : V → V) =ᶠ[𝓝 x₀] id := Filter.eventually_of_mem
    ((hK.image_of_continuousOn (he.2.1.continuousOn.mono hKU)).isClosed.isOpen_compl.mem_nhds hx₀)
    fun y hy => hout y hy
  have hd : ∀ x, HasFDerivAt Ψ.symm (fderiv ℝ Ψ.symm x) x := fun x =>
    (Ψ.symm.contDiff.differentiable (by simp) x).hasFDerivAt
  have hne : ∀ x, (fderiv ℝ Ψ x).det ≠ 0 := fun x => by
    refine right_ne_zero_of_mul_eq_one (a := (fderiv ℝ Ψ.symm (Ψ x)).det) ?_
    have h := ((hd (Ψ x)).comp x (Ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (Ψ.symm : V → V) ∘ Ψ = id from funext Ψ.symm_apply_apply, fderiv_id] at h
    have := congrArg ContinuousLinearMap.det h
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    exact this.symm
  have h0 : 0 < (fderiv ℝ Ψ 0).det := by
    have hc : Continuous fun y => (fderiv ℝ Ψ y).det :=
      ContinuousLinearMap.continuous_det.comp (Ψ.contDiff.continuous_fderiv (by simp))
    have h1 : (fderiv ℝ Ψ x₀).det = 1 := by
      rw [hev.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : V)) (mem_univ x₀)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
    exact hne y hy
  obtain ⟨A, hA⟩ := AmbientIsotopy.exists_eq_of_det_pos Ψ.contDiff Ψ.symm.contDiff
    Ψ.symm_apply_apply Ψ.apply_symm_apply h0
  exact ⟨A, fun p hp' => (hA _).trans (hΨ p hp'), fun x hx => (hA _).trans (hout x hx)⟩

/-- The taming map of a clasper carries a link that the clasper is for to a link. -/
theorem GraphClasper.exists_link_curve_eq_comp {G : GraphClasper (standardOrientation 3)}
    {ψ : V → V} (h : G.IsTamingMap ψ) (L : Link) (hL : G.IsFor L.image) :
    ∃ (L' : Link) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      ∀ i, L'.curve (e i) = ψ ∘ L.curve i := by
  obtain ⟨τ, σ, ⟨-, hτ⟩, hg, -⟩ := h
  have hmem : ∀ i t, L.curve i t ∈ (⋃ c, coreCircle (τ c))ᶜ := fun i t hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact notMem_halfEdgeImage_hairpin hL c ((hτ c).2.1 ▸ hc)
      (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hsm : ∀ p ∈ (⋃ c, coreCircle (τ c))ᶜ, ContDiffAt ℝ ∞ ψ p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 (hg.contMDiffOn.contMDiffAt (hg.isOpen_compl_core.mem_nhds hp))
  refine ⟨{
    numComponents := L.numComponents
    curve := fun i => ψ ∘ L.curve i
    smooth := fun i => contDiff_iff_contDiffAt.2 fun t =>
      (hsm _ (hmem i t)).comp t (L.smooth i).contDiffAt
    periodic := fun i t => congrArg ψ (L.periodic i t)
    deriv_ne_zero := fun i t => ?_
    eq_imp := fun i j s t e => L.eq_imp i j s t (hg.injOn (hmem i s) (hmem j t) e) },
    Equiv.refl _, fun i => rfl⟩
  rw [fderiv_comp_deriv t ((hsm _ (hmem i t)).differentiableAt (by simp))
    ((L.smooth i).differentiable (by simp) t)]
  have hd := (bijective_differential (hg.isLocalDiffeomorphAt (hmem i t)) (by simp)).1
  rw [differential, mfderiv_eq_fderiv] at hd
  exact fun e => L.deriv_ne_zero i t (hd (e.trans (map_zero _).symm))

namespace BraidGroup

/-- A link matched with the closure of a word carries, framed by the numbers of the positions, a
presentation of the class of the word. -/
theorem IsClosureClass.exists_presentation_of_matching {m : ℕ} {u : BraidWord m} {φ : Fin m → ℤ}
    {c : HomologySphereClass} (h : IsClosureClass (ofWord u) φ c) {L : Link}
    {f : Fin m → Fin L.numComponents}
    (hm : u.closedLink.IsIsotopicMatching L u.componentAt f) :
    Surjective f ∧ ∃ k : Fin L.numComponents → ℤ, (∀ p, k (f p) = φ p) ∧
      ∀ (v : Fin L.numComponents → ℝ → V) (hv : ∀ i, IsFraming (L.curve i) (v i)),
        (∀ i, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ i = k i) →
          ∃ M : OrientedHomologySphere,
            SpatialFramedLink.IsSurgeryPresentation ⟨L, v, hv⟩ M.orientation ∧ M.toClass = c := by
  obtain ⟨a, ha, M, hφ, hM, hMc⟩ := h.exists_closedLink rfl
  obtain ⟨e, ψ, g, hg, he⟩ := hm
  refine ⟨fun i => ?_,
    fun i => SpatialFramedLink.framingNumber ⟨u.closedLink, a, ha⟩ (e.symm i), fun p => ?_,
    fun v hv hn => ⟨M, hM.of_isIsotopicUnoriented ?_, hMc⟩⟩
  · obtain ⟨p, hp⟩ := u.componentAt_surjective (e.symm i)
    exact ⟨p, by rw [← he, hp, e.apply_symm_apply]⟩
  · simp only [← he, e.symm_apply_apply, hφ]
  · refine SpatialFramedLink.IsIsotopic.isIsotopicUnoriented (SpatialFramedLink.IsIsotopic.symm ?_)
    exact ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨u.closedLink, a, ha⟩)
      (G := ⟨L, v, hv⟩) e ψ g hg fun i => (hn _).trans (by simp)⟩

/-- Braids whose closures agree outside a window, where one crosses in straight slots and the
other in the strands of a word realised with `k` nodes, present `Y_n`-equivalent homology spheres
for `1 ≤ n ≤ k`. -/
theorem ofClass_eq_of_window {N m n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) (h : N ≤ m)
    {u v : BraidWord m} {w : BraidWord N} (hw : SlabTangle.IsRealised k w) {L L' : Link}
    {f : Fin m → Fin L.numComponents} (c : Fin L.numComponents ≃ Fin L'.numComponents)
    {e : V → V} {U : Set V} (hU : IsOpen U) (hbox : slotBox N ⊆ U)
    (he : Clasper.IsPositiveEmbeddingOn (standardOrientation 3) U e)
    (hm : u.closedLink.IsIsotopicMatching L u.componentAt f)
    (hm' : v.closedLink.IsIsotopicMatching L' v.componentAt (c ∘ f))
    (hin : ∀ i, range (L.curve i) ∩ e '' slotBox N =
      e '' ⋃ p, ⋃ (_ : f (Fin.castLE h p) = i), slot p)
    (hin' : ∀ i, range (L'.curve (c i)) ∩ e '' slotBox N =
      e '' ⋃ p, ⋃ (_ : f (Fin.castLE h p) = i), BraidWord.strand w p '' Icc (-1) 2)
    (hoff : ∀ i, range (L.curve i) \ e '' slotBox N = range (L'.curve (c i)) \ e '' slotBox N)
    {φ : Fin m → ℤ} {c₀ c₁ : HomologySphereClass} (h₀ : IsClosureClass (ofWord u) φ c₀)
    (h₁ : IsClosureClass (ofWord v) φ c₁) :
    SphereYClass.ofClass n c₀ = SphereYClass.ofClass n c₁ := by
  obtain ⟨T, -, ψ, Φ, htree, -, hk, hreg, hsimple, -, -, -, hψ, hΦ, hstr⟩ := hw
  have hf := he.isOpenPush hU
  have hTbox : T.region ⊆ slotBox N := hreg.trans interior_subset
  have hslot : ∀ p : Fin N, slot p ⊆ slotBox N := fun p => by
    rintro _ ⟨z, hz, rfl⟩
    exact SlabTangle.strand_mem_slotBox _ p hz
  have hGU : T.region ⊆ U := hTbox.trans hbox
  set G := T.transport hf hGU
  have hregG : G.region ⊆ e '' slotBox N :=
    (T.transport_region hf hGU).trans_subset (image_mono hTbox)
  have hG : G.IsSimpleFor L.image := by
    refine ((T.isFor_transport hf hGU (iUnion_subset fun p => (hslot p).trans hbox)).2
      hsimple).congr_region fun x hx => ⟨?_, fun hm => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨f (Fin.castLE h p), ((hin _).ge
        (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, rfl, hp⟩))).1⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact image_mono (iUnion_subset fun p => iUnion_subset fun _ => subset_iUnion slot p)
        ((hin i).le ⟨hi, hregG hx⟩)
  obtain ⟨χ, hχ, hχe, hχout⟩ := hψ.exists_transport hf hGU
  obtain ⟨A, hA, hAout⟩ := exists_ambientIsotopy_carried hU he
    (SlabTangle.isCompact_slotBox N) hbox Φ hΦ
  obtain ⟨L'', d, hd⟩ := GraphClasper.exists_link_curve_eq_comp hχ L hG.1
  -- the tamed link is the second closure moved by the isotopy
  have hrange : ∀ i, A.toFun 1 '' range (L'.curve (c i)) = range (L''.curve (d i)) := by
    intro i
    rw [hd, range_comp, ← inter_union_sdiff (range (L'.curve (c i))) (e '' slotBox N),
      ← inter_union_sdiff (range (L.curve i)) (e '' slotBox N), image_union, image_union, hin,
      hin', hoff]
    congr 1
    · simp only [image_iUnion]
      refine iUnion_congr fun p => iUnion_congr fun _ => Eq.symm ?_
      rw [image_image, image_congr fun x hx => hχe x (hbox (hslot p hx)), ← image_image e ψ,
        hstr p, image_image e Φ, image_image (fun x => e (Φ x)), image_image (A.toFun 1) e,
        image_image (fun x => A.toFun 1 (e x)),
        image_congr fun z hz => hA _ (hbox (SlabTangle.strand_mem_slotBox w p hz))]
    · refine image_congr fun x hx => (hAout x hx.2).trans (hχout x fun hm => hx.2 ?_).symm
      exact image_mono hTbox hm
  -- presentations
  obtain ⟨hfs, k₀, hkφ, hpres⟩ := h₀.exists_presentation_of_matching hm
  obtain ⟨-, k₁, hk₁φ, hpres'⟩ := h₁.exists_presentation_of_matching hm'
  have hk₁ : ∀ i, k₁ (c i) = k₀ i := fun i => by
    obtain ⟨p, rfl⟩ := hfs i
    exact (hk₁φ p).trans (hkφ p).symm
  obtain ⟨a, ha, hna⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L k₀
  obtain ⟨a', ha', hna'⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L' k₁
  obtain ⟨a'', ha'', hna''⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply L'' fun j => k₀ (d.symm j)
  obtain ⟨M, hM, rfl⟩ := hpres a ha hna
  obtain ⟨M', hM', rfl⟩ := hpres' a' ha' hna'
  have hM'' : SpatialFramedLink.IsSurgeryPresentation ⟨L'', a'', ha''⟩ M'.orientation :=
    hM'.of_isIsotopicUnoriented (SpatialFramedLink.isIsotopicUnoriented_of_image
      (F := ⟨L', a', ha'⟩) (G := ⟨L'', a'', ha''⟩) (c.symm.trans d) A
      (fun j => by
        obtain ⟨i, rfl⟩ := c.surjective j
        simpa using hrange i)
      fun j => by
        obtain ⟨i, rfl⟩ := c.surjective j
        simp [hna', hna'', hk₁]).symm
  rw [SphereYClass.ofClass_toClass, SphereYClass.ofClass_toClass, SphereYClass.mk_eq_mk_iff]
  refine IsYEquivalent.mono hn ?_ (GraphClasper.isYEquivalent_of_isTamingMap (T := G)
    (F := ⟨L, a, ha⟩) (F' := ⟨L'', a'', ha''⟩) hG (T.isConnected_transport hf hGU htree.1) rfl
    ?_ hχ d (fun i t => congrFun (hd i) t) (fun i => by simp [hna, hna'']) hM hM'')
  · exact (hnk.trans hk).trans_eq (T.numNodes_transport hf hGU).symm
  · exact (hn.trans (hnk.trans hk)).trans_eq (T.numNodes_transport hf hGU).symm

end BraidGroup

end Canon

end
