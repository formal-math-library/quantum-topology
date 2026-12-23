import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripGerm

/-!
# The pieces of a strip

Between two nodes a strip is one triangle on the edge of its core. An affine function that
vanishes on that edge and is positive at the tip keeps every moved surface, near all inner points
of the edge, out of its nonpositive side, whatever the vertices of the surface there. With the
germs at the nodes this settles every point of the core at once.

## Main definitions

* `Canon.Flyping.IsStripPiece`

## Main results

* `Canon.Flyping.IsStripPiece.isStripVertex`
* `Canon.Flyping.eventually_forall_meetsOnlyIn`
-/

noncomputable section

namespace Canon.Flyping

open Set Filter TriangleSurface PLDisc
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : Finset (Finset E)} {P W Q : Set E} {p₀ p₁ a x : E} {l : E →ᴬ[ℝ] ℝ}

/-- Between the nodes `p₀` and `p₁`, vertices of the surface, the surface is one triangle with
tip `a` and the core is the segment. -/
structure IsStripPiece (T : Finset (Finset E)) (P : Set E) (p₀ p₁ a : E) : Prop where
  mem₀ : p₀ ∈ vertices T
  mem₁ : p₁ ∈ vertices T
  subset_core : segment ℝ p₀ p₁ ⊆ P
  near : ∀ m ∈ openSegment ℝ p₀ p₁, ∀ᶠ y in 𝓝 m,
    (∃ t ∈ T, y ∈ convexHull ℝ (t : Set E)) ↔ y ∈ convexHull ℝ ({p₀, p₁, a} : Set E)
  near_core : ∀ m ∈ openSegment ℝ p₀ p₁, ∀ᶠ y in 𝓝 m, y ∈ P ↔ y ∈ segment ℝ p₀ p₁

/-- An open edge of an embedded surface holds no vertex. -/
theorem notMem_openFace_of_mem_vertices (hT : IsEmbedded T id) {e : Finset E} (he : e ∈ edges T)
    (hx : x ∈ vertices T) : x ∉ openFace e := by
  intro hxe
  let K := hT.complex
  have hKf : ∀ s, s ∈ K.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
  obtain ⟨s, hs, hxs⟩ := mem_vertices.1 hx
  have hKe : e ∈ K.faces := (hKf e).2 ⟨Finset.card_pos.1 (by omega), t, ht, het⟩
  have hKx : ({x} : Finset E) ∈ K.faces :=
    (hKf _).2 ⟨Finset.singleton_nonempty x, s, hs, Finset.singleton_subset_iff.2 hxs⟩
  have := face_eq_of_mem_openFace hKe hKx hxe (by rw [openFace_singleton]; rfl)
  rw [this, Finset.card_singleton] at he2
  omega

namespace IsStripPiece

variable (h : IsStripPiece T P p₀ p₁ a)
include h

/-- An edge in the core that meets the open piece lies in it. -/
theorem openFace_subset (hT : IsEmbedded T id) {e : Finset E} (he : e ∈ edges T)
    (heP : convexHull ℝ (e : Set E) ⊆ P) {m : E} (hm : m ∈ openFace e)
    (hms : m ∈ openSegment ℝ p₀ p₁) : openFace e ⊆ openSegment ℝ p₀ p₁ := by
  have hend : ∀ y ∈ openFace e, y ∈ segment ℝ p₀ p₁ → y ∈ openSegment ℝ p₀ p₁ := fun y hy hys =>
    mem_openSegment_of_ne_left_right
      (fun e' => notMem_openFace_of_mem_vertices hT he (e' ▸ h.mem₀) hy)
      (fun e' => notMem_openFace_of_mem_vertices hT he (e' ▸ h.mem₁) hy) hys
  intro y hy
  refine hend y hy (by_contra fun hys => ?_)
  obtain ⟨v, hv, hvU, hvV⟩ := (convex_openFace e).isPreconnected
    (interior {y | y ∈ P → y ∈ segment ℝ p₀ p₁}) (segment ℝ p₀ p₁)ᶜ isOpen_interior
    (by
      rw [← convexHull_pair]
      exact ((toFinite ({p₀, p₁} : Set E)).isClosed_convexHull ℝ).isOpen_compl)
    (fun v hv => (em (v ∈ segment ℝ p₀ p₁)).imp (fun hvs => mem_interior_iff_mem_nhds.2
      ((h.near_core v (hend v hv hvs)).mono fun _ hw => hw.1)) id)
    ⟨m, hm, mem_interior_iff_mem_nhds.2 ((h.near_core m hms).mono fun _ hw => hw.1)⟩ ⟨y, hy, hys⟩
  exact hvV (interior_subset (s := {y | y ∈ P → y ∈ segment ℝ p₀ p₁}) hvU
    (heP (openFace_subset_convexHull e hv)))

/-- An edge in the core on the piece has the affine function zero at it and positive at the third
corner of a triangle there. -/
theorem zero_and_pos (hT : IsEmbedded T id) (hl₀ : l p₀ = 0) (hl₁ : l p₁ = 0) (hla : 0 < l a)
    {e t : Finset E} (ht : t ∈ T) (het : e ⊆ t) (he2 : e.card = 2)
    (heP : convexHull ℝ (e : Set E) ⊆ P) {m : E} (hm : m ∈ openFace e)
    (hms : m ∈ openSegment ℝ p₀ p₁) :
    (∀ v ∈ e, l v = 0) ∧ ∀ v ∈ t, v ∉ e → 0 < l v := by
  have he : e ∈ edges T := mem_edges.2 ⟨he2, t, ht, het⟩
  have hsub := h.openFace_subset hT he heP hm hms
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 he2
  have hzero : ∀ r : ℝ, 0 < r → r < 1 → l (u + r • (w - u)) = 0 := fun r hr hr₁ =>
    eq_zero_of_mem_segment hl₀ hl₁ (openSegment_subset_segment ℝ p₀ p₁
      (hsub (add_smul_mem_openFace_pair huw hr hr₁)))
  obtain ⟨hu0, hw0⟩ : l u = 0 ∧ l w = 0 := by
    have e₁ := hzero 2⁻¹ (by norm_num) (by norm_num)
    have e₂ := hzero 4⁻¹ (by norm_num) (by norm_num)
    rw [affine_apply_add_smul, affine_contLinear_sub] at e₁ e₂
    constructor <;> linarith
  refine ⟨by simp [hu0, hw0], fun v hv hve => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve
  obtain ⟨f, hf, hf₁, rfl⟩ := hm
  rw [Finset.sum_pair huw] at hf₁ hms
  set m := f u • u + f w • w with hm
  have hfu : 0 < f u := hf u (by simp)
  have hfw : 0 < f w := hf w (by simp)
  have hmu : m = u + f w • (w - u) := by
    rw [hm, show f u = 1 - f w by linarith]; module
  have hlm : l m = 0 := eq_zero_of_mem_segment hl₀ hl₁ (openSegment_subset_segment ℝ p₀ p₁ hms)
  obtain ⟨ε, ⟨hin, hcore⟩, hε⟩ := (((eventually_nhdsGT_add_smul (h.near m hms) (v - m)).and
    (eventually_nhdsGT_add_smul (h.near_core m hms) (v - m))).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hopen : m + ε • (v - m) ∈ openFace ({u, w, v} : Finset E) := by
    convert add_smul_mem_openFace_triple huw (Ne.symm hve.1) (Ne.symm hve.2)
      (α := f w * (1 - ε)) (β := ε) (mul_pos hfw (by linarith [hε.2])) hε.1
      (by nlinarith [hε.1, hε.2]) using 1
    rw [hmu]
    module
  have hsubt : ({u, w, v} : Finset E) ⊆ t := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨het (by simp), het (by simp), hv⟩
  have htri := hin.1 ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hsubt)
    (openFace_subset_convexHull _ hopen)⟩
  have hle : l (m + ε • (v - m)) = ε * l v := by
    rw [affine_apply_add_smul, affine_contLinear_sub, hlm]
    ring
  by_contra hlv
  have hseg : m + ε • (v - m) ∈ segment ℝ p₀ p₁ := mem_segment_of_nonpos hl₀ hl₁.ge hla htri
    (by rw [hle]; nlinarith [hε.1, not_lt.1 hlv])
  -- so the triangle would be on the line of its edge
  obtain ⟨c, hc⟩ : ∃ c : ℝ, v - m = c • (w - u) := by
    have hline : ∀ y ∈ segment ℝ p₀ p₁, ∃ k : ℝ, y = p₀ + k • (p₁ - p₀) := fun y hy => by
      rw [segment_eq_image'] at hy
      exact ⟨_, hy.choose_spec.2.symm⟩
    obtain ⟨k₀, hk₀⟩ := hline _ hseg
    obtain ⟨k₁, hk₁⟩ := hline _ (openSegment_subset_segment ℝ p₀ p₁ hms)
    obtain ⟨k₂, hk₂⟩ := hline _ (openSegment_subset_segment ℝ p₀ p₁
      (hsub (add_smul_mem_openFace_pair huw (α := f w / 2) (by positivity) (by linarith))))
    have hd : (f w / 2) • (w - u) = (k₁ - k₂) • (p₁ - p₀) := by
      rw [sub_smul, eq_sub_iff_add_eq, ← sub_eq_zero]
      linear_combination (norm := module) hk₁ - hk₂ - hmu
    have hk : k₁ - k₂ ≠ 0 := fun h0 => by
      rw [h0, zero_smul, smul_eq_zero, sub_eq_zero] at hd
      exact hd.elim (by positivity) (Ne.symm huw)
    refine ⟨(k₀ - k₁) / ε * ((f w / 2) / (k₁ - k₂)), ?_⟩
    have hp : p₁ - p₀ = ((f w / 2) / (k₁ - k₂)) • (w - u) := by
      rw [div_eq_inv_mul _ (k₁ - k₂), mul_smul, hd, smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hv' : ε • (v - m) = (k₀ - k₁) • (p₁ - p₀) := by
      linear_combination (norm := module) hk₀ - hk₁
    rw [mul_smul, ← hp, div_eq_inv_mul, mul_smul, ← hv', smul_smul, inv_mul_cancel₀ hε.1.ne',
      one_smul]
  have hind : AffineIndependent ℝ ((↑) : t → E) := hT.affineIndependent t ht
  obtain ⟨ε', hε', hε''⟩ : ∃ δ : ℝ, δ ∈ Ioo (0 : ℝ) 1 ∧ f w + δ * c ∈ Ioo (0 : ℝ) 1 := by
    have hcont : ContinuousAt (fun δ : ℝ => f w + δ * c) 0 := by fun_prop
    obtain ⟨δ, hδ, hδ'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      ((hcont.eventually_mem (Ioo_mem_nhds (a := 0) (b := 1) (by simpa using hfw)
        (by simp; linarith))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨δ, hδ, hδ'⟩
  have hopen' : m + ε' • (v - m) ∈ openFace ({u, w, v} : Finset E) := by
    convert add_smul_mem_openFace_triple huw (Ne.symm hve.1) (Ne.symm hve.2)
      (α := f w * (1 - ε')) (β := ε') (mul_pos hfw (by linarith [hε'.2])) hε'.1
      (by nlinarith [hε'.1, hε'.2]) using 1
    rw [hmu]
    module
  have hpair : m + ε' • (v - m) ∈ openFace ({u, w} : Finset E) := by
    convert add_smul_mem_openFace_pair huw hε''.1 hε''.2 using 1
    rw [hc, hmu]
    module
  have hmem : v ∈ ({u, w} : Finset E) := subset_of_mem_openFace hind hsubt
    (het) hopen' (openFace_subset_convexHull _ hpair) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.elim hve.1 hve.2

/-- A vertex inside a piece is a strip vertex with one tip. -/
theorem isStripVertex {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hKf : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) (hT : IsEmbedded T id)
    (hfull : ∀ r ∈ K.faces, (openFace r ∩ P).Nonempty → convexHull ℝ (r : Set E) ⊆ P)
    (hfullv : ∀ r ∈ K.faces, (r : Set E) ⊆ P → convexHull ℝ (r : Set E) ⊆ P)
    (hx : x ∈ openSegment ℝ p₀ p₁) (hxv : x ∈ vertices T) :
    IsStripVertex K P x p₀ p₁ a a a := by
  obtain ⟨s, hs, hxs⟩ := mem_vertices.1 hxv
  obtain ⟨r, r', hr, hr', hrr, rfl⟩ := hx
  have hsplit : ∀ y, y ∈ convexHull ℝ ({p₀, p₁, a} : Set E) ↔
      y ∈ convexHull ℝ ({r • p₀ + r' • p₁, p₀, a} : Set E) ∨
        y ∈ convexHull ℝ ({r • p₀ + r' • p₁, p₁, a} : Set E) := fun y => by
    constructor
    · intro hy
      obtain ⟨α, β, hα, hβ, hab, rfl⟩ := exists_coords_of_mem_triangle hy
      obtain rfl : r = 1 - r' := by linarith
      rcases le_or_gt α (r' * (1 - β)) with hle | hlt
      · left
        convert mem_triangle_of_coords (x := (1 - r') • p₀ + r' • p₁) (a := p₀) (b := a)
          (α := 1 - β - α / r') (β := β) (by rw [sub_nonneg, div_le_iff₀ hr']; linarith) hβ
          (by linarith [div_nonneg hα hr'.le]) using 1
        match_scalars <;> field_simp <;> ring
      · right
        convert mem_triangle_of_coords (x := (1 - r') • p₀ + r' • p₁) (a := p₁) (b := a)
          (α := (α - r' * (1 - β)) / (1 - r')) (β := β) (div_nonneg (by linarith) hr.le) hβ
          (by rw [div_add' _ _ _ hr.ne', div_le_one hr]; nlinarith) using 1
        match_scalars <;> field_simp <;> ring
    · have hmem : r • p₀ + r' • p₁ ∈ convexHull ℝ ({p₀, p₁, a} : Set E) :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) hr.le hr'.le hrr
      rintro (hy | hy) <;> refine convexHull_min ?_ (convex_convexHull ℝ _) hy <;>
        simp [Set.insert_subset_iff, hmem, subset_convexHull ℝ ({p₀, p₁, a} : Set E) _]
  have hseg : ∀ y, y ∈ segment ℝ p₀ p₁ ↔ y ∈ segment ℝ (r • p₀ + r' • p₁) p₀ ∨
      y ∈ segment ℝ (r • p₀ + r' • p₁) p₁ := fun y => by
    obtain rfl : r = 1 - r' := by linarith
    rw [segment_symm ℝ _ p₀]
    simp only [segment_eq_image', mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      rcases le_or_gt θ r' with hle | hlt
      · exact .inl ⟨θ / r', ⟨div_nonneg hθ.1 hr'.le, (div_le_one hr').2 hle⟩, by
          match_scalars <;> field_simp <;> ring⟩
      · exact .inr ⟨(θ - r') / (1 - r'),
          ⟨div_nonneg (by linarith) hr.le, (div_le_one hr).2 (by linarith [hθ.2])⟩, by
          match_scalars <;> field_simp <;> ring⟩
    · rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
      · exact ⟨θ * r', ⟨mul_nonneg hθ.1 hr'.le, by nlinarith [hθ.2]⟩, by module⟩
      · exact ⟨r' + θ * (1 - r'), ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩, by module⟩
  refine ⟨hK, (hKf _).2 ⟨Finset.singleton_nonempty _, s, hs, Finset.singleton_subset_iff.2 hxs⟩,
    fun t ht _ => ?_, ?_, ?_, hfull, hfullv⟩
  · obtain ⟨-, u, hu, htu⟩ := (hKf t).1 ht
    exact (Finset.card_le_card htu).trans (hT.card_eq u hu).le
  · refine (h.near _ ⟨r, r', hr, hr', hrr, rfl⟩).mono fun y hy => ?_
    have hK' : y ∈ K.space ↔ ∃ t ∈ T, y ∈ convexHull ℝ (t : Set E) := by
      rw [Geometry.SimplicialComplex.mem_space_iff]
      exact ⟨fun ⟨f, hf, hyf⟩ => have ⟨_, t, ht, hft⟩ := (hKf f).1 hf
          ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hft) hyf⟩,
        fun ⟨t, ht, hyt⟩ => ⟨t, (hKf t).2 ⟨Finset.card_pos.1 (by
          rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩, hyt⟩⟩
    have haa : convexHull ℝ ({r • p₀ + r' • p₁, a, a} : Set E) ⊆
        convexHull ℝ ({r • p₀ + r' • p₁, p₀, a} : Set E) := convexHull_mono (by
      simp [Set.insert_subset_iff])
    rw [hK', hy, hsplit]
    exact ⟨fun h => h.imp id fun h => .inr (.inr h), fun h => h.elim .inl
      (Or.rec (fun h => .inl (haa h)) (Or.rec (fun h => .inl (haa h)) .inr))⟩
  · exact (h.near_core _ ⟨r, r', hr, hr', hrr, rfl⟩).mono fun y hy => hy.trans (hseg y)

end IsStripPiece

/-- **The whole core at once.** If each point of the core off `Q` is a node with its germ or lies
in a piece with an affine function whose nonpositive side holds `W` there, then every surface
moved little enough meets `W` near each point of the core off `Q` in the core only. -/
theorem eventually_forall_meetsOnlyIn (hT : IsEmbedded T id)
    (hfull : ∀ t ∈ T, ∀ r ⊆ t, (openFace r ∩ P).Nonempty → convexHull ℝ (r : Set E) ⊆ P)
    (hfullv : ∀ t ∈ T, ∀ r ⊆ t, (r : Set E) ⊆ P → convexHull ℝ (r : Set E) ⊆ P)
    (hbd : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = P) (hQ : Q ⊆ vertices T)
    (hcover : ∀ x ∈ P, x ∉ Q →
      (x ∈ vertices T ∧ ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) →
        Set.InjOn q (vertices T : Set E) → IsEmbedded (T.image (Finset.image q)) id →
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) W P x) ∨
      ∃ p₀ p₁ a, IsStripPiece T P p₀ p₁ a ∧ x ∈ openSegment ℝ p₀ p₁ ∧ ∃ l : E →ᴬ[ℝ] ℝ,
        l p₀ = 0 ∧ l p₁ = 0 ∧ 0 < l a ∧
          ∀ m ∈ openSegment ℝ p₀ p₁, ∀ᶠ y in 𝓝 m, y ∈ W → l y ≤ 0) :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id → ∀ x ∈ P, x ∉ Q →
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) W P x := by
  classical
  let K := hT.complex
  have hK := hT.finite_complex
  have hKf : ∀ s, s ∈ K.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  have hKfull : ∀ r ∈ K.faces, (openFace r ∩ P).Nonempty → convexHull ℝ (r : Set E) ⊆ P :=
    fun r hr => have ⟨_, t, ht, hrt⟩ := (hKf r).1 hr; hfull t ht r hrt
  have hKfullv : ∀ r ∈ K.faces, (r : Set E) ⊆ P → convexHull ℝ (r : Set E) ⊆ P :=
    fun r hr => have ⟨_, t, ht, hrt⟩ := (hKf r).1 hr; hfullv t ht r hrt
  have hv : ∀ x ∈ vertices T, ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) →
      Set.InjOn q (vertices T : Set E) → IsEmbedded (T.image (Finset.image q)) id → x ∈ P →
      x ∉ Q → MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) W P x := by
    intro x hxv
    by_cases hx : x ∈ P ∧ x ∉ Q
    · rcases hcover x hx.1 hx.2 with ⟨-, h⟩ | ⟨p₀, p₁, a, h, hxs, l, h0, h1, ha, hW⟩
      · exact h.mono fun q hq a b c _ _ => hq a b c
      · have hlx := eq_zero_of_mem_segment h0 h1 (openSegment_subset_segment ℝ p₀ p₁ hxs)
        exact ((h.isStripVertex hK hKf hT hKfull hKfullv hxs hxv).eventually_meetsOnlyIn hKf hlx
          h0.ge h1.ge ha ha ha).mono fun q hq a b c _ _ => (hq a b c).mono (hW x hxs)
    · exact .of_forall fun q _ _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ hx
  have he : ∀ e ∈ boundary T, ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) →
      Set.InjOn q (vertices T : Set E) → IsEmbedded (T.image (Finset.image q)) id →
      ∀ m ∈ openFace e,
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) W P m := by
    intro e he
    obtain ⟨hee, hdeg⟩ := mem_boundary.1 he
    obtain ⟨he2, t, ht, het⟩ := mem_edges.1 hee
    have heP : convexHull ℝ (e : Set E) ⊆ P :=
      hbd ▸ subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) he
    obtain ⟨m, hm⟩ := openFace_nonempty (s := e) (Finset.card_pos.1 (by omega))
    have hmv : m ∉ vertices T := fun hmv => notMem_openFace_of_mem_vertices hT hee hmv hm
    obtain ⟨p₀, p₁, a, h, hms, l, h0, h1, ha, hW⟩ :=
      (hcover m (heP (openFace_subset_convexHull e hm)) fun hq => hmv (hQ hq)).resolve_left
        fun h => hmv h.1
    obtain ⟨hle, hlv⟩ := h.zero_and_pos hT h0 h1 ha ht het he2 heP hm hms
    refine (eventually_meetsOnlyIn_openFace ht het (fun s hs hes => ?_) heP hle hlv).mono
      fun q hq a b c m' hm' =>
        (hq a b c m' hm').mono (hW m' (h.openFace_subset hT hee heP hm hms hm'))
    have hone : (T.filter (e ⊆ ·)).card = 1 := hdeg
    exact Finset.card_le_one.1 hone.le s (Finset.mem_filter.2 ⟨hs, hes⟩) t
      (Finset.mem_filter.2 ⟨ht, het⟩)
  filter_upwards [(vertices T).eventually_all.2 hv, (boundary T).eventually_all.2 he]
    with q hqv hqe hP hinj hemb x hx hxQ
  rw [← hbd] at hx
  obtain ⟨e, he', hxe⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨g, hge, hg, hxg⟩ := Canon.exists_mem_openFace hxe
  have hxP : x ∈ P := hbd ▸ Set.mem_biUnion he' hxe
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 (mem_boundary.1 he').1
  rcases (show g.card = 1 ∨ g.card = 2 by
    have := hg.card_pos; have := Finset.card_le_card hge; omega) with hg1 | hg2
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hg1
    rw [openFace_singleton] at hxg
    obtain rfl : x = v := hxg
    exact hqv x (mem_vertices.2 ⟨t, ht, het (Finset.singleton_subset_iff.1 hge)⟩) hP hinj hemb hxP
      hxQ
  · exact hqe e he' hP hinj hemb x
      (Finset.eq_of_subset_of_card_le hge (by omega) ▸ hxg)

end Canon.Flyping
