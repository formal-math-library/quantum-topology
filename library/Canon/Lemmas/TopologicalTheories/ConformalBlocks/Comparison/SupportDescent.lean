/-
Diffeomorphisms supported off a seam descend to the cut surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Diffeomorphisms supported off a seam

A diffeomorphism of a glued surface which is the identity outside a compact set missing the seam
is glued from one of the cut surface, the identity outside the collapse of that set.  When the
collapse of the set lies in one summand of a disjoint union, the latter is the identity on the
other summand.

## Main results

* `FarTopology.ConformalBlocks.isMarkedDiffeo_of_support`: supported maps keep markings.
* `FarTopology.ConformalBlocks.exists_descend`: the descended diffeomorphism.
* `FarTopology.ConformalBlocks.eventually_collapse_mem`: the collapse near the seam.
* `FarTopology.ConformalBlocks.exists_isGluedMorphism_of_support`: a supported class is glued.
* `FarTopology.ConformalBlocks.exists_isGluedMorphism_of_support_right`: from one summand.
-/

open Set Function Filter Topology
open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- A diffeomorphism of a connected marked surface which is the identity outside a compact set
missing the marked points and some other point is a diffeomorphism of marked surfaces. -/
theorem isMarkedDiffeo_of_support [ConnectedSpace S.surface.carrier]
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) {K : Set S.surface.carrier}
    (hK : IsCompact K) (hKp : Disjoint K (S.points : Set S.surface.carrier)) (hne : Kᶜ.Nonempty)
    (hfix : ∀ x ∉ K, f x = x) : Morphism.IsMarkedDiffeo S S f := by
  have hev : ∀ x ∉ K, ⇑f =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hfix
  obtain ⟨z, hz⟩ := hne
  have hpts : ∀ x ∈ (S.points : Set S.surface.carrier), f x = x := fun x hx =>
    hfix x fun h => disjoint_left.1 hKp h hx
  refine ⟨fun x => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (by simp) isPreconnected_univ (fun y _ => f.isLocalDiffeomorph y) (mem_univ z) ?_ (mem_univ x),
    (image_congr hpts).trans (image_id' _), fun x hx => ?_⟩
  · exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq (hev z hz).symm
  · refine (Morphism.ray_congr S (hpts x x.2) hx x.2).trans ?_
    generalize S.ray x = V
    induction V using Module.Ray.ind with
    | h v hv =>
      rw [Module.Ray.map_apply]
      congr 1
      change v = mfderiv (𝓡 2) (𝓡 2) f (x : S.surface.carrier) v
      rw [(hev x fun h => disjoint_left.1 hKp h x.2).mfderiv_eq, mfderiv_id]
      rfl

/-- The collapse carries a compact set missing the seam to a compact set missing the two
points. -/
theorem isCompact_collapse_image (G : S.Glueing p q c S') {K : Set S'.surface.carrier}
    (hK : IsCompact K) (hKs : Disjoint K (range G.seam)) :
    IsCompact (G.collapse '' K) ∧ (p : S.surface.carrier) ∉ G.collapse '' K ∧
      (q : S.surface.carrier) ∉ G.collapse '' K := by
  refine ⟨hK.image_of_continuousOn (G.contMDiffOn_collapse.continuousOn.mono
    hKs.subset_compl_right), ?_, ?_⟩ <;> rintro ⟨y, hy, he⟩
  · exact G.bijOn_collapse.mapsTo (disjoint_left.1 hKs hy) (.inl he)
  · exact G.bijOn_collapse.mapsTo (disjoint_left.1 hKs hy) (.inr he)

/-- **A diffeomorphism supported off the seam descends** to the cut surface. -/
theorem exists_descend (G : S.Glueing p q c S')
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier) {K : Set S'.surface.carrier}
    (hK : IsCompact K) (hKs : Disjoint K (range G.seam)) (hfix : ∀ x ∉ K, f x = x) :
    ∃ g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      (∀ x ∉ G.collapse '' K, g x = x) ∧
        ∀ y ∉ range G.seam, G.collapse (f y) = g (G.collapse y) := by
  classical
  have : Nonempty S'.surface.carrier := ⟨G.seam (S.ray p)⟩
  obtain ⟨hL, hpL, hqL⟩ := isCompact_collapse_image G hK hKs
  set L := G.collapse '' K
  have hfix' : ∀ x ∉ K, f.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact f.symm_apply_apply x
  have hoff : ∀ h : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      (∀ x ∉ K, h x = x) → ∀ y ∉ range G.seam, h y ∉ range G.seam := by
    rintro h hh y hy ⟨u, hu⟩
    have hy' : y = G.seam u := h.injective (hu.symm.trans
      (hh _ fun hmem => disjoint_left.1 hKs hmem ⟨u, rfl⟩).symm)
    exact hy ⟨u, hy'.symm⟩
  -- the descent of a supported diffeomorphism
  let d : (S'.surface.carrier → S'.surface.carrier) → S.surface.carrier → S.surface.carrier :=
    fun h x => if x ∈ L then G.collapse (h (invFunOn G.collapse (range G.seam)ᶜ x)) else x
  have hd : ∀ h : S'.surface.carrier → S'.surface.carrier, (∀ x ∉ K, h x = x) →
      ∀ y ∉ range G.seam, d h (G.collapse y) = G.collapse (h y) := by
    intro h hh y hy
    by_cases hyL : G.collapse y ∈ L
    · refine (if_pos hyL).trans ?_
      rw [G.bijOn_collapse.injOn.leftInvOn_invFunOn hy]
    · refine (if_neg hyL).trans ?_
      rw [hh y fun hyK => hyL ⟨y, hyK, rfl⟩]
  have hsmooth : ∀ h : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      (∀ x ∉ K, h x = x) → ContMDiff (𝓡 2) (𝓡 2) ∞ (d h) := by
    intro h hh x
    by_cases hx : x ∈ L
    · obtain ⟨y, hyK, rfl⟩ := hx
      have hy : y ∉ range G.seam := disjoint_left.1 hKs hyK
      have hl := isLocalDiffeomorphAt_collapse G hy
      have hinv : hl.localInverse (G.collapse y) = y :=
        hl.localInverse_left_inv hl.localInverse_mem_target
      refine ContMDiffAt.congr_of_eventuallyEq (f := G.collapse ∘ h ∘ hl.localInverse)
        (((isLocalDiffeomorphAt_collapse G (hoff h hh y hy)).contMDiffAt.comp_of_eq
          (h.contMDiff.contMDiffAt.comp_of_eq hl.localInverse_contMDiffAt hinv) (by
            rw [comp_apply, hinv]))) ?_
      filter_upwards [hl.localInverse_eventuallyEq_right,
        hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
          (G.isClosed_range_seam.isOpen_compl.mem_nhds (by rwa [hinv]))] with z hz hzs
      conv_lhs => rw [← (show G.collapse (hl.localInverse z) = z from hz)]
      exact hd h hh _ hzs
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx) fun z hz => if_neg hz)
  have hinv : ∀ h h' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      (∀ x ∉ K, h x = x) → (∀ x ∉ K, h' x = x) → (∀ y, h' (h y) = y) →
      ∀ x, d h' (d h x) = x := by
    intro h h' hh hh' hhh x
    by_cases hx : x ∈ L
    · obtain ⟨y, hyK, rfl⟩ := hx
      have hy : y ∉ range G.seam := disjoint_left.1 hKs hyK
      rw [hd h hh y hy, hd h' hh' _ (hoff h hh y hy), hhh]
    · rw [show d h x = x from if_neg hx, show d h' x = x from if_neg hx]
  exact ⟨⟨⟨d f, d f.symm, hinv f f.symm hfix hfix' f.symm_apply_apply,
    hinv f.symm f hfix' hfix f.apply_symm_apply⟩, hsmooth f hfix, hsmooth f.symm hfix'⟩,
    fun x hx => if_neg hx, fun y hy => (hd f hfix y hy).symm⟩

/-- Near the seam the collapse takes values near the two points, and near each of its points
values near the first one. -/
theorem eventually_collapse_mem (G : S.Glueing p q c S') {O₁ O₂ : Set S.surface.carrier}
    (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hp : (p : S.surface.carrier) ∈ O₁)
    (hq : (q : S.surface.carrier) ∈ O₂) {y : S'.surface.carrier} (hy : y ∈ range G.seam) :
    (∀ᶠ z in 𝓝 y, z ∈ range G.seam ∨ G.collapse z ∈ O₁ ∪ O₂) ∧
      ∃ᶠ z in 𝓝 y, z ∉ range G.seam ∧ G.collapse z ∈ O₁ := by
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, -, hQ, hQ0, -, -, hΨ, hΨ0, hpos, hneg⟩ := G.exists_polar
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have e : G.seam u = Ψ (0, θ) := by
    rw [hΨ0, hθ]
    exact congrArg G.seam ((Module.Ray.map A).apply_symm_apply u).symm
  rw [e]
  obtain ⟨Φ, hΦ0, hΦ⟩ := hΨ θ
  have hmap : map Ψ (𝓝 (0, θ)) = 𝓝 (Ψ (0, θ)) := by
    have h := Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ0
    rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ0) hΦ), hΦ hΦ0]
    exact h
  have h0 : Tendsto (fun x : ℝ × ℝ => polar x.1 x.2) (𝓝 (0, θ)) (𝓝 0) :=
    tendsto_polar_zero (continuous_fst.tendsto' _ _ rfl) (continuous_snd.tendsto _)
  have h0' : Tendsto (fun x : ℝ × ℝ => polar (-x.1) (-x.2)) (𝓝 (0, θ)) (𝓝 0) :=
    tendsto_polar_zero (continuous_fst.neg.tendsto' _ _ neg_zero) (continuous_snd.neg.tendsto _)
  have hP' : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, θ), P (polar x.1 x.2) ∈ O₁ :=
    h0.eventually (hP.continuous.continuousAt.preimage_mem_nhds (h₁.mem_nhds (hP0 ▸ hp)))
  have hQ' : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, θ), Q (polar (-x.1) (-x.2)) ∈ O₂ :=
    h0'.eventually (hQ.continuous.continuousAt.preimage_mem_nhds (h₂.mem_nhds (hQ0 ▸ hq)))
  have hr : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, θ), -ε < x.1 ∧ x.1 < ε :=
    (continuous_fst.tendsto _).eventually
      (Ioo_mem_nhds (show -ε < (0 : ℝ) by linarith) hε)
  constructor
  · rw [← hmap, eventually_map]
    filter_upwards [hP', hQ', hr] with ⟨r, t⟩ h h' hr
    rcases lt_trichotomy r 0 with hl | rfl | hl
    · exact Or.inr (Or.inr (by rw [hneg r t hr.1 hl]; exact h'))
    · exact Or.inl ⟨_, (hΨ0 t).symm⟩
    · exact Or.inr (Or.inl (by rw [hpos r t hl hr.2]; exact h))
  · rw [frequently_iff]
    intro W hW
    obtain ⟨O, hO, hOo, hmem⟩ := eventually_nhds_iff.1 (((hP'.and hr).and
      (Φ.open_source.mem_nhds hΦ0)).and ((hmap.symm ▸ hW : W ∈ map Ψ (𝓝 (0, θ)))))
    have hO' : (O ∩ {x : ℝ × ℝ | 0 < x.1}).Nonempty := by
      have hline : Tendsto (fun r : ℝ => (r, θ)) (𝓝[>] 0) (𝓝 (0, θ)) :=
        ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨r, hr0, hrO⟩ :=
        (eventually_mem_nhdsWithin.and (hline.eventually (hOo.mem_nhds hmem))).exists
      exact ⟨(r, θ), hrO, hr0⟩
    have hopen : IsOpen (Φ '' (O ∩ {x : ℝ × ℝ | 0 < x.1})) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hOo.inter (isOpen_lt continuous_const continuous_fst)) fun x hx => (hO x hx.1).1.2
    obtain ⟨z, ⟨x, hx, rfl⟩, hzs⟩ :=
      G.dense_compl_range_seam.inter_open_nonempty _ hopen (hO'.image _)
    obtain ⟨⟨⟨hxP, hxr⟩, hxΦ⟩, hxW⟩ := hO x hx.1
    refine ⟨Φ x, ?_, hzs, ?_⟩
    · rw [← hΦ hxΦ]
      exact hxW
    · rw [← hΦ hxΦ, hpos x.1 x.2 hx.2 hxr.2]
      exact hxP

/-- **A mapping class supported off the seam is glued** from one of the cut surface, supported in
the collapse of its support. -/
theorem exists_isGluedMorphism_of_support [ConnectedSpace S.surface.carrier]
    (G : S.Glueing p q c S') (f : Morphism.MarkedDiffeo S' S') {K : Set S'.surface.carrier}
    (hK : IsCompact K) (hKs : Disjoint K (range G.seam))
    (hKp : Disjoint K (S'.points : Set S'.surface.carrier)) (hfix : ∀ x ∉ K, f.1 x = x) :
    ∃ g : Morphism.MarkedDiffeo S S, (∀ x ∉ G.collapse '' K, g.1 x = x) ∧
      (∀ x : S.points, g.1 x = x) ∧
        G.IsGluedMorphism G ⟨Quot.mk _ g, 0⟩ ⟨Quot.mk _ f, 0⟩ := by
  obtain ⟨hL, hpL, hqL⟩ := isCompact_collapse_image G hK hKs
  obtain ⟨g, hg, hgf⟩ := exists_descend G f.1 hK hKs hfix
  have hLp : Disjoint (G.collapse '' K) (S.points : Set S.surface.carrier) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyS
    exact disjoint_left.1 hKp hy ((G.mem_points_iff y).2 ⟨disjoint_left.1 hKs hy, hyS⟩)
  refine ⟨⟨g, isMarkedDiffeo_of_support g hL hLp ⟨_, hpL⟩ hg⟩, hg,
    fun x => hg x fun h => disjoint_left.1 hLp h x.2, rfl, _, f, rfl, rfl, ?_, ?_, hgf⟩
  · exact hg p hpL
  · exact hg q hqL

/-- **A mapping class supported in one summand is glued** from the identity of the other summand
beside a class of that one, which fixes its marked points. -/
theorem exists_isGluedMorphism_of_support_right {R T : MarkedSurface}
    [ConnectedSpace T.surface.carrier] (z : T.points) {a b : (R.union T).points}
    {c' : Module.RaySpace (TangentSpace (𝓡 2) (a : (R.union T).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : (R.union T).surface.carrier))}
    (G : (R.union T).Glueing a b c' S') (f : Morphism.MarkedDiffeo S' S')
    {K : Set S'.surface.carrier} (hK : IsCompact K) (hKs : Disjoint K (range G.seam))
    (hKp : Disjoint K (S'.points : Set S'.surface.carrier)) (hfix : ∀ x ∉ K, f.1 x = x)
    (hKT : G.collapse '' K ⊆ range Sum.inr) :
    ∃ t : Morphism.MarkedDiffeo T T, (∀ x : T.points, t.1 x = x) ∧
      G.IsGluedMorphism G ⟨Quot.mk _ ((idDiffeo R).sum t), 0⟩ ⟨Quot.mk _ f, 0⟩ := by
  obtain ⟨hL, haL, hbL⟩ := isCompact_collapse_image G hK hKs
  obtain ⟨g, hg, hgf⟩ := exists_descend G f.1 hK hKs hfix
  set L := G.collapse '' K
  have hgsymm : ∀ x ∉ L, g.symm x = x := fun x hx => by
    conv_lhs => rw [← hg x hx]
    exact g.symm_apply_apply x
  have hmaps : ∀ h : (R.union T).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (R.union T).surface.carrier,
      (∀ x ∉ L, h x = x) → ∀ y : T.surface.carrier, ∃ w : T.surface.carrier,
        h (Sum.inr y) = Sum.inr w := fun h hh y => by
    rcases hw : h (Sum.inr y) with x | w
    · exact absurd (h.injective (hw.trans (hh _ fun hx => (hKT hx).elim fun w hw' =>
        Sum.inr_ne_inl hw').symm)) Sum.inr_ne_inl
    · exact ⟨w, rfl⟩
  let d : ((R.union T).surface.carrier → (R.union T).surface.carrier) →
      T.surface.carrier → T.surface.carrier :=
    fun h y => Sum.elim (fun _ => (z : T.surface.carrier)) id (h (Sum.inr y))
  have hd : ∀ h : (R.union T).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (R.union T).surface.carrier,
      (∀ x ∉ L, h x = x) → ∀ y : T.surface.carrier, Sum.inr (d h y) = h (Sum.inr y) :=
    fun h hh y => by
      obtain ⟨w, hw⟩ := hmaps h hh y
      show Sum.inr (Sum.elim _ id (h (Sum.inr y))) = _
      rw [hw]
      rfl
  have hsmooth : ∀ h : (R.union T).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (R.union T).surface.carrier,
      ContMDiff (𝓡 2) (𝓡 2) ∞ (d h) := fun h =>
    (contMDiff_const.sumElim contMDiff_id).comp (h.contMDiff.comp ContMDiff.inr)
  let t : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier :=
    ⟨⟨d g, d g.symm, fun y => Sum.inr_injective ((hd g.symm hgsymm _).trans
      ((congrArg g.symm (hd g hg y)).trans (g.symm_apply_apply _))),
      fun y => Sum.inr_injective ((hd g hg _).trans
      ((congrArg g (hd g.symm hgsymm y)).trans (g.apply_symm_apply _)))⟩,
      hsmooth g, hsmooth g.symm⟩
  have ht : ∀ y : T.surface.carrier, Sum.inr y ∉ L → t y = y := fun y hy =>
    Sum.inr_injective ((hd g hg y).trans (hg _ hy))
  have hLp : ∀ x ∈ L, x ∉ ((R.union T).points : Set (R.union T).surface.carrier) := by
    rintro _ ⟨y, hy, rfl⟩ hyS
    exact disjoint_left.1 hKp hy ((G.mem_points_iff y).2 ⟨disjoint_left.1 hKs hy, hyS⟩)
  have hzL : (z : T.surface.carrier) ∉ Sum.inr ⁻¹' L := fun h =>
    hLp _ h (R.sumInr T z).2
  have htM : Morphism.IsMarkedDiffeo T T t :=
    isMarkedDiffeo_of_support t (Topology.IsClosedEmbedding.inr.isCompact_preimage hL)
      (disjoint_left.2 fun y hy hyT => hLp _ hy (R.sumInr T ⟨y, hyT⟩).2) ⟨z, hzL⟩ ht
  have heq : ∀ x, ((idDiffeo R).sum ⟨t, htM⟩).1 x = g x := by
    rintro (x | y)
    · exact (hg _ fun hx => (hKT hx).elim fun w hw => Sum.inr_ne_inl hw).symm
    · exact hd g hg y
  exact ⟨⟨t, htM⟩, fun x => ht x fun h => hLp _ h (R.sumInr T x).2, rfl, _, f, rfl, rfl,
    (heq _).trans (hg _ haL), (heq _).trans (hg _ hbL),
    fun y hy => (hgf y hy).trans (heq _).symm⟩

end FarTopology.ConformalBlocks

end
