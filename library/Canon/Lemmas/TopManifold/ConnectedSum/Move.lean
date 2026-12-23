/-
Moving the charts of a connected sum.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Shrink
import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# Moving the charts of a connected sum

The interior of a connected manifold is connected, and each of its points is carried to every other
one by a homeomorphism which keeps all orientations.  So the centre of the chart of a connected
summand may be any interior point, and with a homothety and a squeeze the whole chart may lie in a
given open set.

## Main results

* `TopManifold.isPreconnected_manifoldInterior`.
* `TopManifold.exists_homeomorph_apply_eq_carries`: the moves.
* `TopManifold.IsSumBy.exists_range_subset`: the chart of the first summand placed in an open set.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function

noncomputable section

universe u

namespace TopManifold

variable {n : ℕ} [NeZero n]

section Interior

variable {X : Type u} [TopologicalSpace X]

/-- The interior points are dense in a manifold. -/
theorem dense_manifoldInterior (hX : IsTopologicalManifold n X) : Dense (manifoldInterior n X) := by
  rw [show manifoldInterior n X = (boundary n X)ᶜ from
    Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩]
  exact dense_compl_boundary_of_forall_exists_chart hX.exists_halfSpace_chart

/-- **The interior of a connected manifold is preconnected.** -/
theorem isPreconnected_manifoldInterior (hX : IsTopologicalManifold n X) [PreconnectedSpace X] :
    IsPreconnected (manifoldInterior n X) := by
  have hloc : ∀ x : X, ∃ O ∈ 𝓝 x, IsPreconnected (O ∩ manifoldInterior n X) := by
    intro x
    rcases hX.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
      refine ⟨Φ.symm '' ball (Φ x) r,
        (Φ.symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
        ⟨Φ x, mem_ball_self hr, Φ.left_inv hΦ⟩, ?_⟩
      rw [inter_eq_left.2 ?_]
      · exact (convex_ball _ _).isPreconnected.image _ (Φ.continuousOn_symm.mono hsub)
      · rintro _ ⟨v, hv, rfl⟩
        exact fun {_} => notMem_boundary_of_mem_source Φ (Φ.map_target (hsub hv))
    · obtain ⟨S, hS, hSt⟩ := isOpen_induced_iff.1 Φ.open_target
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS (Φ x).1
        (hSt.symm.subset (Φ.map_source hΦ))
      set T : Set (EuclideanHalfSpace n) :=
        Subtype.val ⁻¹' (ball (Φ x).1 r ∩ {y | 0 < y 0}) with hT
      have hTpre : IsPreconnected T := by
        rw [← (IsInducing.isPreconnected_image
          (f := (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n))) ⟨rfl⟩), hT,
          image_preimage_eq_of_subset]
        · exact ((convex_ball _ _).inter (convex_halfSpace_gt
            (f := fun y : EuclideanSpace ℝ (Fin n) => y 0) ⟨fun a b => rfl, fun c a => rfl⟩
              0)).isPreconnected
        · exact fun y hy => ⟨⟨y, le_of_lt hy.2⟩, rfl⟩
      set B : Set (EuclideanHalfSpace n) := Subtype.val ⁻¹' ball (Φ x).1 r with hB
      have hBt : B ⊆ Φ.target := fun y hy => hSt.subset (hsub hy)
      refine ⟨Φ.symm '' B, (Φ.symm.isOpen_image_of_subset_source
        (isOpen_ball.preimage continuous_subtype_val) hBt).mem_nhds
          ⟨Φ x, mem_ball_self hr, Φ.left_inv hΦ⟩, ?_⟩
      have : Φ.symm '' B ∩ manifoldInterior n X = Φ.symm '' T := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨y, hy, rfl⟩, hyI⟩
          have hy0 : y.1 0 ≠ 0 := fun e => hyI ((mem_boundary_iff_of_mem_source Φ
            (Φ.map_target (hBt hy))).2 (by rw [Φ.right_inv (hBt hy)]; exact e))
          exact ⟨y, ⟨hy, lt_of_le_of_ne y.2 (Ne.symm hy0)⟩, rfl⟩
        · rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
          refine ⟨mem_image_of_mem _ hy, fun {_} hb => ?_⟩
          have := (mem_boundary_iff_of_mem_source Φ (Φ.map_target (hBt hy))).1 hb
          rw [Φ.right_inv (hBt hy)] at this
          exact (ne_of_gt hy0) this
      rw [this]
      exact hTpre.image _ (Φ.continuousOn_symm.mono fun y hy => hBt hy.1)
  have hdense := dense_manifoldInterior hX
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  set U := closure (u ∩ manifoldInterior n X)
  set V := closure (v ∩ manifoldInterior n X)
  have hall : univ ⊆ U ∪ V := fun x _ => by
    rw [← closure_union]
    refine closure_mono (fun y hy => ?_) (hdense x)
    rcases huv hy with h | h
    exacts [.inl ⟨h, hy⟩, .inr ⟨h, hy⟩]
  have hUV : univ ∩ (U ∩ V) = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨_, hxU, hxV⟩ => by
    obtain ⟨O, hO, hOc⟩ := hloc x
    obtain ⟨a, haO, hau, haI⟩ := mem_closure_iff_nhds.1 hxU O hO
    obtain ⟨b, hbO, hbv, hbI⟩ := mem_closure_iff_nhds.1 hxV O hO
    obtain ⟨c, ⟨-, hcI⟩, hc⟩ := hOc u v hu hv (fun y hy => huv hy.2) ⟨a, ⟨haO, haI⟩, hau⟩
      ⟨b, ⟨hbO, hbI⟩, hbv⟩
    exact (eq_empty_iff_forall_notMem.1 hd) c ⟨hcI, hc⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ U V isClosed_closure
    isClosed_closure hall hUV with h | h
  · refine .inl fun y hy => (huv hy).resolve_right fun hyv => ?_
    exact (eq_empty_iff_forall_notMem.1 hUV) y
      ⟨mem_univ y, h (mem_univ y), subset_closure ⟨hyv, hy⟩⟩
  · refine .inr fun y hy => (huv hy).resolve_left fun hyu => ?_
    exact (eq_empty_iff_forall_notMem.1 hUV) y
      ⟨mem_univ y, subset_closure ⟨hyu, hy⟩, h (mem_univ y)⟩

/-- An interior point has a chart centred at it. -/
theorem exists_chart_centred (hX : IsTopologicalManifold n X) {x : X}
    (hx : x ∈ manifoldInterior n X) :
    ∃ e : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding e ∧ e 0 = x := by
  rcases hX.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hΦ)
    let e := (OpenPartialHomeomorph.univBall (Φ x) r).trans Φ.symm
    have hes : e.source = univ := eq_univ_of_forall fun v => ⟨by simp, hsub (by
      rw [← OpenPartialHomeomorph.univBall_target (Φ x) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))⟩
    exact ⟨e, e.isOpenEmbedding hes, by simp [e, Φ.left_inv hΦ]⟩
  · exact absurd ⟨Φ, hΦ, h0⟩ hx

/-- An embedding of a chart which keeps the orientations off a compact set keeps them on the whole
chart. -/
theorem carries_chart_of_forall_notMem {Y : Type u} [TopologicalSpace Y]
    (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y)
    {o : TopManifold.Orientation n X} {o' : TopManifold.Orientation n Y} {F : X → Y}
    {e : EuclideanSpace ℝ (Fin n) → X} {K : Set (EuclideanSpace ℝ (Fin n))}
    (he : IsOpenEmbedding e) (hK : IsCompact K) (hF : IsOpenEmbedding ((range e).domRestrict F))
    (h : ∀ x ∉ K, Carries (localClass o) (localClass o') F (e x)) (x : EuclideanSpace ℝ (Fin n)) :
    Carries (localClass o) (localClass o') F (e x) := by
  have := hX.t2Space
  have := hY.t2Space
  have := regularSpace_of_manifold hX
  have := regularSpace_of_manifold hY
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have hFe : IsOpenEmbedding (F ∘ e) := hF.comp he.isEmbedding.toHomeomorph.isOpenEmbedding
  exact carries_of_carries ((isFamilyOn_localClass o hX).mono he.isOpen_range
    (range_subset_iff.2 (mem_manifoldInterior_of_chart he))) (isFamilyOn_localClass o' hY)
    (isPreconnected_range he.continuous) hF
    (forall_mem_range.2 (mem_manifoldInterior_of_chart hFe)) (mem_range_self p) (h p hp)
    (mem_range_self x)

/-- A homeomorphism which rests off a compact part of a chart keeps every orientation. -/
theorem carries_of_forall_notMem_image (hX : IsTopologicalManifold n X)
    (o : TopManifold.Orientation n X) {r : X ≃ₜ X} {e : EuclideanSpace ℝ (Fin n) → X}
    {K : Set (EuclideanSpace ℝ (Fin n))} (he : IsOpenEmbedding e) (hK : IsCompact K)
    (hr : ∀ y ∉ e '' K, r y = y) (x : X) : Carries (localClass o) (localClass o) r x := by
  have := hX.t2Space
  have hcl : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  have hout : ∀ y ∉ e '' K, Carries (localClass o) (localClass o) r y := fun y hy =>
    (Carries.self (localClass o) y).congr (by
      filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
      exact (hr z hz).symm)
  by_cases hxe : x ∈ e '' K
  · obtain ⟨y, -, rfl⟩ := hxe
    exact carries_chart_of_forall_notMem hX hX he hK
      (r.isOpenEmbedding.comp he.isOpen_range.isOpenEmbedding_subtypeVal)
      (fun z hz => hout _ fun ⟨q, hq, hqz⟩ => hz (he.injective hqz ▸ hq)) y
  · exact hout x hxe

omit [NeZero n] in
/-- A homeomorphism of space which rests off a compact convex set is carried along a chart. -/
theorem exists_homeomorph_extend_chart [T2Space X] {e : EuclideanSpace ℝ (Fin n) → X}
    (he : IsOpenEmbedding e) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKc : Convex ℝ K) (r : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hr : ∀ p ∉ K, r p = p) :
    ∃ g : X ≃ₜ X, (∀ p, g (e p) = e (r p)) ∧ ∀ y ∉ e '' K, g y = y := by
  set Φ := he.toOpenPartialHomeomorph e with hΦ
  obtain ⟨g, -, hin, hout⟩ := Φ.symm.exists_homeomorph_homotopic_id hK hKc (by simp [hΦ]) r hr
  have hg : ∀ p, g (e p) = e (r p) := fun p => by
    have hp := hin (e p) (by simp [hΦ])
    rw [← Φ.right_inv hp.1, hp.2]
    exact congrArg (fun q => e (r q)) (Φ.left_inv (mem_univ p))
  refine ⟨g, hg, fun y hy => ?_⟩
  by_cases hye : y ∈ range e
  · obtain ⟨p, rfl⟩ := hye
    rw [hg, hr p fun hp => hy (mem_image_of_mem e hp)]
  · exact hout y (by simpa [hΦ] using hye)

/-- **Moves.**  Each interior point of a connected manifold is carried to every other one by a
homeomorphism which keeps every orientation. -/
theorem exists_homeomorph_apply_eq_carries (hX : IsTopologicalManifold n X) [PreconnectedSpace X]
    {x y : X} (hx : x ∈ manifoldInterior n X) (hy : y ∈ manifoldInterior n X) :
    ∃ g : X ≃ₜ X, g x = y ∧ ∀ (o : TopManifold.Orientation n X) (z : X),
      Carries (localClass o) (localClass o) g z := by
  have := hX.t2Space
  let P : X → X → Prop := fun a b => ∃ g : X ≃ₜ X, g a = b ∧
    (∀ (o : TopManifold.Orientation n X) (z : X), Carries (localClass o) (localClass o) g z) ∧
    ∀ (o : TopManifold.Orientation n X) (z : X), Carries (localClass o) (localClass o) g.symm z
  suffices h : P x y from let ⟨g, hg, hc, _⟩ := h; ⟨g, hg, hc⟩
  refine (isPreconnected_manifoldInterior hX).induction₂ P (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hc, hc'⟩ ⟨g', hg', hd, hd'⟩ => ⟨g.trans g', by simp [hg, hg'],
      fun o z => (hc o z).comp (hd o _), fun o z => (hd' o z).comp (hc' o _)⟩)
    (fun a b _ _ ⟨g, hg, hc, hc'⟩ => ⟨g.symm, g.symm_apply_eq.2 hg.symm, hc', hc⟩) hx hy
  obtain ⟨e, he, rfl⟩ := exists_chart_centred hX ha
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [(he.isOpenMap _ isOpen_ball).mem_nhds
    (mem_image_of_mem e (mem_ball_self one_pos))] with z hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨r, hr0, hr⟩ := exists_homeomorph_push_of_norm_lt 0 (mem_ball_zero_iff.1 hw)
  obtain ⟨g, hg, hfix⟩ := exists_homeomorph_extend_chart he (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) r hr
  exact ⟨g, by rw [hg, hr0, zero_add],
    fun o => carries_of_forall_notMem_image hX o he (isCompact_closedBall 0 1) hfix,
    fun o => carries_of_forall_notMem_image hX o he (isCompact_closedBall 0 1)
      fun y hy => g.symm_apply_eq.2 (hfix y hy).symm⟩

end Interior

namespace IsSumBy

variable {A B P : OrientedManifold.{u} n} {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
  {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} {j₁ : A.carrier → P.carrier}
  {j₂ : B.carrier → P.carrier}

/-- The centre of the first chart moved to another interior point. -/
theorem exists_move (h : IsSumBy i₁ i₂ j₁ j₂) [PreconnectedSpace A.carrier] {q : A.carrier}
    (hq : q ∈ manifoldInterior n A.carrier) :
    ∃ (i₁' : EuclideanSpace ℝ (Fin n) → A.carrier) (j₁' : A.carrier → P.carrier),
      IsSumBy i₁' i₂ j₁' j₂ ∧ i₁' 0 = q := by
  have hA := A.isTopologicalManifold
  have := hA.t2Space
  have := P.isTopologicalManifold.t2Space
  obtain ⟨G, hGq, hG⟩ := exists_homeomorph_apply_eq_carries hA hq
    (mem_manifoldInterior_of_chart h.chart₁ 0)
  have hG0 : (G.symm ∘ i₁) 0 = q := G.symm_apply_eq.2 hGq.symm
  have hmem : ∀ a : ({q}ᶜ : Set A.carrier), G a ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun a e =>
    a.2 (G.injective (e.trans hGq.symm))
  have hemb : IsOpenEmbedding (({q}ᶜ : Set A.carrier).domRestrict (j₁ ∘ G)) :=
    h.piece₁.comp (.of_comp
      (fun a : ({q}ᶜ : Set A.carrier) => (⟨G a, hmem a⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (G.isOpenEmbedding.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
  have himg : (j₁ ∘ G) '' {q}ᶜ = j₁ '' {i₁ 0}ᶜ := by
    rw [image_comp, image_compl_eq G.bijective, image_singleton, hGq]
  refine ⟨G.symm ∘ i₁, j₁ ∘ G, ⟨G.symm.isOpenEmbedding.comp h.chart₁, h.chart₂, hG0 ▸ hemb,
    h.piece₂, ?_, h.preserves₂, ?_, ?_, fun x hx => ?_⟩, hG0⟩
  · rw [hG0]
    refine (preservesOn_iff hA P.isTopologicalManifold isOpen_compl_singleton hemb).2
      fun a ha hai => (hG A.orientation a).comp (h.carries₁ (hmem ⟨a, ha⟩)
        ((mem_manifoldInterior_iff_of_embedding isOpen_univ
          (G.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ a)).2 hai))
  · rw [hG0, himg]
    exact h.cover
  · rw [hG0, himg, h.meet, image_comp G.symm, image_comp j₁ G, ← image_comp G G.symm,
      G.self_comp_symm, image_id]
  · rw [comp_apply, comp_apply, G.apply_symm_apply]
    exact h.glue x hx

/-- **The chart of a connected summand may lie in a given open set** which contains an interior
point. -/
theorem exists_range_subset (h : IsSumBy i₁ i₂ j₁ j₂) [PreconnectedSpace A.carrier]
    {W : Set A.carrier} (hW : IsOpen W) (hWI : (W ∩ manifoldInterior n A.carrier).Nonempty) :
    ∃ (i₁' : EuclideanSpace ℝ (Fin n) → A.carrier) (i₂' : EuclideanSpace ℝ (Fin n) → B.carrier)
      (j₁' : A.carrier → P.carrier) (j₂' : B.carrier → P.carrier),
      IsSumBy i₁' i₂' j₁' j₂' ∧ range i₁' ⊆ W := by
  obtain ⟨q, hqW, hqI⟩ := hWI
  obtain ⟨k, l, hk, rfl⟩ := h.exists_move hqI
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hW.preimage hk.chart₁.continuous) 0 hqW
  refine ⟨_, _, _, _, (hk.scale (half_pos hr)).squeeze, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine hrW (mem_ball_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := norm_squeezeBall_lt x
  nlinarith

end IsSumBy

end TopManifold
