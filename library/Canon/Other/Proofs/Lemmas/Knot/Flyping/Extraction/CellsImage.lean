import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsRefine
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex

/-!
# Cells of a frame under a homeomorphism

A homeomorphism of space which is piecewise affine on the cells of a frame carries them to cells
of the same frame: the triangles and chains are first cut so that the map is affine on each, and
the images keep the parity and the sectors and can be cut so that the link is a full subcomplex.

## Main results

* `Canon.Flyping.FrameCells.exists_isImage_of_affine`: the exact image of the triangles.
* `Canon.Flyping.FrameCells.exists_isImage`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {S : FrameCells F E} {G : E ≃ₜ E}

omit [NormedSpace ℝ E] in
private theorem chainEdges_comp (p : ℕ → E) (n : ℕ) :
    chainEdges (fun i => G (p i)) n = (chainEdges p n).image (Finset.image G) := by
  simp [chainEdges, image_image, Function.comp_def]

omit [NormedSpace ℝ E] in
private theorem card_filter_image (A : Finset (Finset E)) (e : Finset E) :
    ((A.image (Finset.image G)).filter (e.image G ⊆ ·)).card = (A.filter (e ⊆ ·)).card := by
  rw [filter_image, card_image_of_injective _ (image_injective G.injective)]
  simp only [image_subset_image_iff G.injective]

omit [NormedSpace ℝ E] in
/-- Relabelling by an injective map keeps discs. -/
private theorem isDisc_image {T : Finset (Finset E)} (h : IsDisc T) :
    IsDisc (T.image (Finset.image G)) where
  toIsSurface := h.toIsSurface.image G.injective.injOn
  connected := h.connected.image G.injective.injOn
  boundary_nonempty := by
    rw [boundary_image G.injective.injOn]
    exact h.boundary_nonempty.image _
  eulerChar_eq := (eulerChar_image G.injective.injOn).trans h.eulerChar_eq

variable (hG : ∀ t ∈ S.triangles, ∃ g : E →ᴬ[ℝ] E, Set.EqOn G g (convexHull ℝ (t : Set E)))

include hG in
private theorem image_hull {t s : Finset E} (ht : t ∈ S.triangles) (hs : s ⊆ t) :
    G '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image G : Finset E) : Set E) := by
  obtain ⟨g, hg⟩ := hG t ht
  have hg' := hg.mono (convexHull_mono (coe_subset.2 hs))
  rw [hg'.image_eq, coe_image, (hg'.mono (subset_convexHull ℝ _)).image_eq]
  exact (g : E →ᵃ[ℝ] E).image_convexHull _

include hG in
private theorem symm_mem_openFace {t s : Finset E} (ht : t ∈ S.triangles) (hs : s ⊆ t) {x : E}
    (hx : x ∈ openFace (s.image G)) : G.symm x ∈ openFace s := by
  obtain ⟨g, hg⟩ := hG t ht
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  rw [sum_image G.injective.injOn] at hw1
  refine ⟨fun v => w (G v), fun v hv => hw _ (mem_image_of_mem G hv), hw1, ?_⟩
  rw [sum_image G.injective.injOn, eq_comm, Homeomorph.symm_apply_eq,
    hg (convexHull_mono (coe_subset.2 hs) (mem_convexHull'.2
      ⟨fun v => w (G v), fun v hv => (hw _ (mem_image_of_mem G hv)).le, hw1, rfl⟩)),
    affine_sum_smul g hw1]
  exact sum_congr rfl fun v hv => by rw [hg (subset_convexHull ℝ _ (hs hv))]

include hG in
private theorem iUnion_image_hull {A : Finset (Finset E)}
    (hA : ∀ s ∈ A, ∃ t ∈ S.triangles, s ⊆ t) :
    ⋃ s ∈ A.image (Finset.image G), convexHull ℝ (s : Set E) =
      G '' ⋃ s ∈ A, convexHull ℝ (s : Set E) := by
  simp only [Set.image_iUnion]
  rw [set_biUnion_finset_image]
  refine Set.iUnion₂_congr fun s hs => ?_
  obtain ⟨t, ht, hst⟩ := hA s hs
  exact (image_hull hG ht hst).symm

include hG in
private theorem parity_eq_symm {B : Set E} (hB : IsPreconnected B)
    (hd : ∀ t ∈ S.triangles, Disjoint B (convexHull ℝ ((t.image G : Finset E) : Set E)))
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) : S.parity (G.symm x) = S.parity (G.symm y) := by
  refine S.parity_eq (G.symm '' B) (hB.image _ G.symm.continuous.continuousOn) (fun t ht => ?_) _
    (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzt
  exact Set.disjoint_left.1 (hd t ht) hz
    (image_hull hG ht subset_rfl ▸ ⟨_, hzt, G.apply_symm_apply z⟩)

variable [FiniteDimensional ℝ E]

include hG in
/-- The parity carried by the map changes across an image triangle. -/
private theorem parity_flip_symm {t : Finset E} (ht : t ∈ S.triangles) {m' : E}
    (hm : m' ∈ openFace (t.image G))
    (huniq : ∀ t' ∈ S.triangles, t' ≠ t → m' ∉ convexHull ℝ ((t'.image G : Finset E) : Set E))
    {d : E} (hd : d ∉ vectorSpan ℝ ((t.image G : Finset E) : Set E)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S.parity (G.symm (m' + ε • d)) + S.parity (G.symm (m' - ε • d)) = 1 := by
  set τ := t.image G with hτdef
  set V := vectorSpan ℝ (τ : Set E) with hVdef
  set m := G.symm m' with hmdef
  have hGm : G m = m' := G.apply_symm_apply m'
  -- a functional which vanishes along the image triangle
  obtain ⟨f, hfd, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hd inferInstance
  set ℓ : E →ₗ[ℝ] ℝ := (f d)⁻¹ • f with hℓdef
  have hℓd : ℓ d = 1 := by simp [ℓ, hfd]
  have hℓV : ∀ v ∈ V, ℓ v = 0 := fun v hv => by
    have hv' : f v ∈ V.map f := Submodule.mem_map_of_mem hv
    rw [hfV, Submodule.mem_bot] at hv'
    simp [ℓ, hv']
  -- a ball that meets no other image triangle
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (isClosed_biUnion_finset (s := S.triangles.erase t) fun t' _ =>
      (t'.image G).finite_toSet.isClosed_convexHull ℝ).isOpen_compl m' (by
        simp only [Set.mem_compl_iff, Set.mem_iUnion₂, not_exists, mem_erase]
        exact fun t' h => huniq t' h.2 h.1)
  have hplane : ∀ y ∈ Metric.ball m' r, ∀ t' ∈ S.triangles,
      y ∈ convexHull ℝ ((t'.image G : Finset E) : Set E) → ℓ y = ℓ m' := by
    intro y hy t' ht' hyt
    by_cases h : t' = t
    · subst h
      have := hℓV _ (sub_mem_vectorSpan_of_mem_convexHull hyt (openFace_subset_convexHull _ hm))
      rwa [map_sub, sub_eq_zero] at this
    · exact absurd (Set.mem_iUnion₂.2 ⟨t', mem_erase.2 ⟨h, ht'⟩, hyt⟩) (hball hy)
  have hside : ∀ (Q : Set E), Convex ℝ Q → (∀ y ∈ Q, ℓ y ≠ ℓ m') →
      ∀ x ∈ Metric.ball m' r ∩ Q, ∀ y ∈ Metric.ball m' r ∩ Q,
        S.parity (G.symm x) = S.parity (G.symm y) := fun Q hQ hne x hx y hy =>
    parity_eq_symm hG ((convex_ball m' r).inter hQ).isPreconnected (fun t' ht' =>
      Set.disjoint_left.2 fun z hz hzt => hne z hz.2 (hplane z hz.1 t' ht' hzt)) hx hy
  have hlim : ∀ (x₀ v : E), ∀ W ∈ 𝓝 x₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      x₀ + ε • v ∈ W ∧ x₀ - ε • v ∈ W := fun x₀ v W hW =>
    have h₁ : Continuous fun ε : ℝ => x₀ + ε • v := by fun_prop
    have h₂ : Continuous fun ε : ℝ => x₀ - ε • v := by fun_prop
    eventually_nhdsWithin_of_eventually_nhds (((h₁.tendsto' 0 x₀ (by simp)).eventually hW).and
      ((h₂.tendsto' 0 x₀ (by simp)).eventually hW))
  filter_upwards [self_mem_nhdsWithin, hlim m' d _ (Metric.ball_mem_nhds m' hr)] with ε hε hεB
  have hpos : ℓ m' < ℓ (m' + ε • d) := by
    rw [map_add, map_smul, hℓd, smul_eq_mul, mul_one]
    exact lt_add_of_pos_right _ hε
  have hneg : ℓ (m' - ε • d) < ℓ m' := by
    rw [map_sub, map_smul, hℓd, smul_eq_mul, mul_one]
    exact sub_lt_self _ hε
  -- every point of the ball off the triangles has the parity of one of the sides
  have key : ∀ y ∈ Metric.ball m' r,
      (∀ t' ∈ S.triangles, y ∉ convexHull ℝ ((t'.image G : Finset E) : Set E)) →
      S.parity (G.symm y) = S.parity (G.symm (m' + ε • d)) ∨
        S.parity (G.symm y) = S.parity (G.symm (m' - ε • d)) := by
    intro y hy hout
    rcases lt_trichotomy (ℓ y) (ℓ m') with h | h | h
    · exact .inr (hside _ (convex_halfSpace_lt ℓ.isLinear _) (fun _ h => h.ne) y ⟨hy, h⟩ _
        ⟨hεB.2, hneg⟩)
    · obtain ⟨ρ, hρ, hρy⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter
        (isClosed_biUnion_finset (s := S.triangles) fun t' _ =>
          (t'.image G).finite_toSet.isClosed_convexHull ℝ).isOpen_compl) y ⟨hy, by
            simpa only [Set.mem_compl_iff, Set.mem_iUnion₂, not_exists] using hout⟩
      obtain ⟨δ, hδ, hδy, -⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
        (hlim y d _ (Metric.ball_mem_nhds y hρ))).exists
      have hgt : ℓ m' < ℓ (y + δ • d) := by
        rw [map_add, map_smul, hℓd, smul_eq_mul, mul_one, h]
        exact lt_add_of_pos_right _ hδ
      refine .inl ((parity_eq_symm hG (convex_ball y ρ).isPreconnected (fun t' ht' =>
        Set.disjoint_left.2 fun z hz hzt => (hρy hz).2 (Set.mem_iUnion₂.2 ⟨t', ht', hzt⟩))
          (Metric.mem_ball_self hρ) hδy).trans ?_)
      exact hside _ (convex_halfSpace_gt ℓ.isLinear _) (fun _ h => h.ne') _
        ⟨(hρy hδy).1, hgt⟩ _ ⟨hεB.1, hpos⟩
    · exact .inl (hside _ (convex_halfSpace_gt ℓ.isLinear _) (fun _ h => h.ne') y ⟨hy, h⟩ _
        ⟨hεB.1, hpos⟩)
  -- a direction across the original triangle
  have hrank : ∀ {s : Finset E}, AffineIndependent ℝ ((↑) : s → E) → s.card = 3 →
      Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = 2 := fun {s} hs h => by
    have := hs.finrank_vectorSpan (n := 2) (by simp [h])
    rwa [Subtype.range_coe_subtype, setOfPred_mem] at this
  have ht3 := S.isEmbedded.card_eq t ht
  obtain ⟨g, hg⟩ := hG t ht
  have hτ3 : τ.card = 3 := (card_image_of_injective _ G.injective).trans ht3
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ ∉ vectorSpan ℝ (t : Set E) := by
    by_contra h
    push Not at h
    have htop : vectorSpan ℝ (t : Set E) = ⊤ := eq_top_iff.2 fun x _ => h x
    have hE : Module.finrank ℝ E = 2 := by
      rw [← finrank_top, ← htop]
      exact hrank (S.isEmbedded.affineIndependent t ht) ht3
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hE, hrank (affineIndependent_image_of_injOn (S.isEmbedded.affineIndependent t ht) hg
        G.injective.injOn) hτ3])
    exact hd (hVtop ▸ trivial)
  have hmt : m ∈ openFace t := symm_mem_openFace hG ht subset_rfl hm
  have hpre : G ⁻¹' Metric.ball m' r ∈ 𝓝 m := G.continuous.continuousAt.preimage_mem_nhds
    (by rw [hGm]; exact Metric.ball_mem_nhds m' hr)
  obtain ⟨δ, hδ, hsum, hδ₁, hδ₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
    ((S.parity_flip t ht m hmt (fun t' ht' hne h => huniq t' ht' hne
      (image_hull hG ht' subset_rfl ▸ ⟨m, h, hGm⟩)) d₀ hd₀).and
      (hlim m d₀ _ hpre))).exists
  have hout : ∀ {z : E}, G z ∈ Metric.ball m' r → z - m ∉ vectorSpan ℝ (t : Set E) →
      ∀ t' ∈ S.triangles, G z ∉ convexHull ℝ ((t'.image G : Finset E) : Set E) := by
    intro z hzB hzV t' ht' hz
    rw [← image_hull hG ht' subset_rfl, G.injective.mem_set_image] at hz
    by_cases h : t' = t
    · exact hzV (h ▸ sub_mem_vectorSpan_of_mem_convexHull hz
        (h.symm ▸ openFace_subset_convexHull t hmt))
    · exact hball hzB (Set.mem_iUnion₂.2 ⟨t', mem_erase.2 ⟨h, ht'⟩,
        image_hull hG ht' subset_rfl ▸ Set.mem_image_of_mem G hz⟩)
  have hne : (δ : ℝ) ≠ 0 := ne_of_gt hδ
  have h₁ := key _ hδ₁ (hout hδ₁ (by
    rwa [add_sub_cancel_left, Submodule.smul_mem_iff _ hne]))
  have h₂ := key _ hδ₂ (hout hδ₂ (by
    rwa [sub_sub_cancel_left, Submodule.neg_mem_iff, Submodule.smul_mem_iff _ hne]))
  simp only [G.symm_apply_apply] at h₁ h₂
  revert hsum h₁ h₂
  generalize S.parity (G.symm (m' + ε • d)) = a, S.parity (G.symm (m' - ε • d)) = b,
    S.parity (m + δ • d₀) = p, S.parity (m - δ • d₀) = q
  revert a b p q
  decide

variable (S G) in
include hG in
/-- The images of cells under a homeomorphism affine on each triangle are cells, with the images
of the triangles and of the chains. -/
theorem exists_isImage_of_affine :
    ∃ S' : FrameCells F E, IsImage G S S' ∧
      S'.triangles = S.triangles.image (Finset.image G) ∧
      (∀ k, S'.white k = (S.white k).image (Finset.image G)) ∧
      (∀ k, S'.black k = (S.black k).image (Finset.image G)) ∧
      (∀ c, S'.axis c = G ∘ S.axis c ∧ S'.axisLength c = S.axisLength c) ∧
      ∀ k, S'.link k = G ∘ S.link k ∧ S'.linkLength k = S.linkLength k := by
  classical
  have hinj : Function.Injective (Finset.image G) := image_injective G.injective
  have hmem : ∀ {A : Finset (Finset E)} {s}, s.image G ∈ A.image (Finset.image G) ↔ s ∈ A :=
    fun {A s} => ⟨fun h => let ⟨_, h', e⟩ := mem_image.1 h; hinj e ▸ h', mem_image_of_mem _⟩
  have hnear : ∀ {x : E} {P Q : E → Prop}, (∀ᶠ y in 𝓝 (G.symm x), P y) →
      (∀ y, P (G.symm y) → Q y) → ∀ᶠ y in 𝓝 x, Q y := fun h hPQ =>
    (G.symm.continuous.continuousAt.eventually h).mono hPQ
  have haxis : ∀ {c} {e}, e ∈ chainEdges (S.axis c) (S.axisLength c) →
      ∃ t ∈ S.triangles, e ⊆ t := fun {c e} he => by
    obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, false) e he).symm ▸ Nat.one_pos)
    exact ⟨t, S.white_subset _ (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  let S' : FrameCells F E := {
    triangles := S.triangles.image (Finset.image G)
    white := fun k => (S.white k).image (Finset.image G)
    black := fun k => (S.black k).image (Finset.image G)
    axis := fun c i => G (S.axis c i)
    axisLength := S.axisLength
    link := fun k i => G (S.link k i)
    linkLength := S.linkLength
    parity := fun x => S.parity (G.symm x)
    upper := fun k => G '' S.upper k
    lower := fun k => G '' S.lower k
    mem_triangles := fun τ => by
      constructor
      · intro h
        obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        exact ((S.mem_triangles t).1 ht).imp (fun ⟨k, hk⟩ => ⟨k, hmem.2 hk⟩)
          fun ⟨k, hk⟩ => ⟨k, hmem.2 hk⟩
      · rintro (⟨k, h⟩ | ⟨k, h⟩) <;> obtain ⟨t, ht, rfl⟩ := mem_image.1 h
        exacts [hmem.2 (S.white_subset k ht), hmem.2 (S.black_subset k ht)]
    isEmbedded := by
      refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun σ hσ τ hτ => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
        exact (card_image_of_injective _ G.injective).trans (S.isEmbedded.card_eq t ht)
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
        obtain ⟨g, hg⟩ := hG t ht
        exact affineIndependent_image_of_injOn (S.isEmbedded.affineIndependent t ht) hg
          G.injective.injOn
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 hσ
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
        have h := S.isEmbedded.convexHull_inter s hs t ht
        simp only [Set.image_id] at h ⊢
        rw [← image_hull hG hs subset_rfl, ← image_hull hG ht subset_rfl,
          ← Set.image_inter G.injective, ← image_inter _ _ G.injective,
          ← image_hull hG hs inter_subset_left]
        exact Set.image_mono h
    isDisc_white := fun k => isDisc_image (S.isDisc_white k)
    isDisc_black := fun k => isDisc_image (S.isDisc_black k)
    white_next := fun k => by rw [S.white_next]
    black_next := fun k => by rw [S.black_next]
    white_apart := fun k l τ hk hl => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
      exact S.white_apart k l t ht (hmem.1 hl)
    black_apart := fun k l τ hk hl => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
      exact S.black_apart k l t ht (hmem.1 hl)
    disjoint_white_black := fun k l => Finset.disjoint_left.2 fun τ hk hl => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
      exact Finset.disjoint_left.1 (S.disjoint_white_black k l) ht (hmem.1 hl)
    white_meet := fun k l v hk hl => by
      rw [vertices_image, mem_image] at hk hl
      obtain ⟨⟨a, ha, rfl⟩, b, hb, hba⟩ := And.intro hk hl
      refine (S.white_meet k l a ha (G.injective hba ▸ hb)).imp id ?_
      rintro ⟨c, ⟨i, hi, rfl⟩, h⟩
      exact ⟨c, ⟨i, hi, rfl⟩, h⟩
    black_meet := fun k l v hk hl => by
      rw [vertices_image, mem_image] at hk hl
      obtain ⟨⟨a, ha, rfl⟩, b, hb, hba⟩ := And.intro hk hl
      refine (S.black_meet k l a ha (G.injective hba ▸ hb)).imp id ?_
      rintro ⟨c, ⟨i, hi, rfl⟩, h⟩
      exact ⟨c, ⟨i, hi, rfl⟩, h⟩
    axisLength_pos := S.axisLength_pos
    linkLength_pos := S.linkLength_pos
    axis_injOn := fun c => G.injective.comp_injOn (S.axis_injOn c)
    link_injOn := fun k => G.injective.comp_injOn (S.link_injOn k)
    link_zero := fun k => congrArg G (S.link_zero k)
    link_last := fun k => congrArg G (S.link_last k)
    eq_of_mem_axis := fun c c' e he he' => by
      rw [chainEdges_comp] at he he'
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact S.eq_of_mem_axis c c' ρ hρ (hmem.1 he')
    eq_of_mem_link := fun k k' e he he' => by
      rw [chainEdges_comp] at he he'
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact S.eq_of_mem_link k k' ρ hρ (hmem.1 he')
    card_white_axis := fun k e he => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact (card_filter_image _ ρ).trans (S.card_white_axis k ρ hρ)
    card_black_axis := fun k e he => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact (card_filter_image _ ρ).trans (S.card_black_axis k ρ hρ)
    exists_of_mem_axis := fun c e he τ hτ heτ => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      obtain ⟨b, hb⟩ := S.exists_of_mem_axis c ρ hρ t ht
        ((image_subset_image_iff G.injective).1 heτ)
      exact ⟨b, hb.imp hmem.2 hmem.2⟩
    card_white_link := fun k e he => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact (card_filter_image _ ρ).trans (S.card_white_link k ρ hρ)
    card_black_link := fun k e he => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact (card_filter_image _ ρ).trans (S.card_black_link k ρ hρ)
    mem_of_mem_link := fun k e he τ hτ heτ => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      exact (S.mem_of_mem_link k ρ hρ t ht ((image_subset_image_iff G.injective).1 heτ)).imp
        hmem.2 hmem.2
    card_inner := fun e he ha hl => by
      rw [edges_image G.injective.injOn] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      exact (card_filter_image _ ρ).trans (S.card_inner ρ hρ
        (fun c hc => ha c (chainEdges_comp (G := G) _ _ ▸ hmem.2 hc))
        fun k hk => hl k (chainEdges_comp (G := G) _ _ ▸ hmem.2 hk))
    same_face := fun e he ha hl σ hσ τ hτ heσ heτ k => by
      rw [edges_image G.injective.injOn] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hσ
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      simp only [hmem]
      exact S.same_face ρ hρ (fun c hc => ha c (chainEdges_comp (G := G) _ _ ▸ hmem.2 hc))
        (fun j hj => hl j (chainEdges_comp (G := G) _ _ ▸ hmem.2 hj)) s hs t ht
        ((image_subset_image_iff G.injective).1 heσ) ((image_subset_image_iff G.injective).1 heτ) k
    parity_eq := fun B hB hd x hx y hy =>
      parity_eq_symm hG hB (fun t ht => hd _ (hmem.2 ht)) hx hy
    parity_flip := fun τ hτ m hm huniq d hd => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      exact parity_flip_symm hG ht hm
        (fun t' ht' hne => huniq _ (hmem.2 ht') fun e => hne (hinj e)) hd
    isOpen_upper := fun k => G.isOpen_image.2 (S.isOpen_upper k)
    isOpen_lower := fun k => G.isOpen_image.2 (S.isOpen_lower k)
    parity_upper := fun k x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      rw [G.symm_apply_apply, S.parity_upper k y hy]
    parity_lower := fun k x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      rw [G.symm_apply_apply, S.parity_lower k y hy]
    disjoint_upper := fun k => (Set.disjoint_image_iff G.injective).2 (S.disjoint_upper k)
    disjoint_lower := fun k => (Set.disjoint_image_iff G.injective).2 (S.disjoint_lower k)
    near_axis := fun c e he x hx => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨t, ht, hρt⟩ := haxis hρ
      refine hnear (S.near_axis c ρ hρ _ (symm_mem_openFace hG ht hρt hx)) fun y hy => ?_
      rcases hy with ⟨t', ht', hy⟩ | ⟨b, hy⟩
      · exact .inl ⟨_, hmem.2 ht',
          image_hull hG ht' subset_rfl ▸ ⟨_, hy, G.apply_symm_apply y⟩⟩
      · exact .inr ⟨b, hy.imp (fun h => ⟨_, h, G.apply_symm_apply y⟩)
          fun h => ⟨_, h, G.apply_symm_apply y⟩⟩
    near_white := fun k e he τ hτ heτ x hx => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      have ht' := S.white_subset k ht
      refine hnear (S.near_white k ρ hρ t ht ((image_subset_image_iff G.injective).1 heτ) _
        (symm_mem_openFace hG ht' subset_rfl hx)) fun y hy => ?_
      exact hy.imp (fun h => image_hull hG ht' subset_rfl ▸ ⟨_, h, G.apply_symm_apply y⟩)
        (Or.imp (fun h => ⟨_, h, G.apply_symm_apply y⟩) fun h => ⟨_, h, G.apply_symm_apply y⟩)
    near_black := fun k e he τ hτ heτ x hx => by
      rw [chainEdges_comp] at he
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hτ
      have ht' := S.black_subset k ht
      refine hnear (S.near_black k ρ hρ t ht ((image_subset_image_iff G.injective).1 heτ) _
        (symm_mem_openFace hG ht' subset_rfl hx)) fun y hy => ?_
      exact hy.imp (fun h => image_hull hG ht' subset_rfl ▸ ⟨_, h, G.apply_symm_apply y⟩)
        (Or.imp (fun h => ⟨_, h, G.apply_symm_apply y⟩) fun h => ⟨_, h, G.apply_symm_apply y⟩) }
  refine ⟨S', ?_, rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  exact
    { white_space := fun k => iUnion_image_hull hG fun s hs =>
        ⟨s, S.white_subset k hs, subset_rfl⟩
      black_space := fun k => iUnion_image_hull hG fun s hs =>
        ⟨s, S.black_subset k hs, subset_rfl⟩
      axis_space := fun c => by
        rw [show chainEdges (S'.axis c) (S'.axisLength c) = _ from chainEdges_comp _ _]
        exact iUnion_image_hull hG fun s hs => haxis hs
      link_space := fun k => by
        rw [show chainEdges (S'.link k) (S'.linkLength k) = _ from chainEdges_comp _ _]
        refine iUnion_image_hull hG fun s hs => ?_
        obtain ⟨t, ht⟩ := card_pos.1 ((S.card_black_link k s hs).symm ▸ Nat.one_pos)
        exact ⟨t, S.black_subset _ (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
      axis_zero := fun _ => rfl
      axis_last := fun _ => rfl
      parity_apply := fun x => congrArg S.parity (G.symm_apply_apply x)
      upper_eq := fun _ => rfl
      lower_eq := fun _ => rfl }

omit hG in
/-- A homeomorphism of space which is piecewise affine on the cells of a frame carries them to
cells of the frame: face by face, chain by chain and sector by sector, with the same parity. Each
face of the new cells with all its vertices on the link lies in the link. -/
theorem exists_isImage (S : FrameCells F E) (G : E ≃ₜ E)
    (hG : IsPiecewiseAffineOn G S.space) :
    ∃ S' : FrameCells F E, IsImage G S S' ∧ ∀ t ∈ S'.triangles, ∀ a ⊆ t,
      (a : Set E) ⊆ S'.linkSet → convexHull ℝ (a : Set E) ⊆ S'.linkSet := by
  have hK := S.isEmbedded.complex_space
  obtain ⟨K', hK', hsub, haff⟩ := exists_subdivision_affineOn S.isEmbedded.finite_complex
    (f := G) (by rwa [hK])
  obtain ⟨S₁, hfaces, h₁⟩ := exists_refine S hK' hsub
  obtain ⟨S', h', -⟩ := exists_isImage_of_affine S₁ G fun t ht => haff t (hfaces t ht)
  obtain ⟨S₂, h₂, hfull⟩ := exists_refine_full S'
  exact ⟨S₂, (h₁.comp h').comp h₂, hfull⟩

end Canon.Flyping.FrameCells
