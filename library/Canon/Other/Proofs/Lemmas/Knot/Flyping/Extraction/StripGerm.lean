import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripBend
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex

/-!
# Germs of a moved surface along a strip

A surface of triangles moves a little, a set `P` in it being fixed. Near a point of `P` it is
asked to meet a given set in `P` only, or in `P` and one ray that starts on a given side. At a
vertex where the surface is a strip this follows from the signs of the spokes, and along an edge
in `P` from one affine function that is positive at the third corner.

## Main definitions

* `Canon.Flyping.MeetsOnlyIn`, `Canon.Flyping.MeetsInRay`

## Main results

* `Canon.Flyping.IsStripVertex.eventually_meetsOnlyIn`,
  `Canon.Flyping.IsStripVertex.eventually_meetsOnlyIn_bend`,
  `Canon.Flyping.IsStripVertex.eventually_meetsInRay`
* `Canon.Flyping.eventually_meetsOnlyIn_openFace`
-/

noncomputable section

namespace Canon.Flyping

open Set Filter TriangleSurface PLDisc
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M W W' P side side' : Set E}
  {x : E}

/-- Near `x` the sets `M` and `W` meet in `P` only. -/
def MeetsOnlyIn (M W P : Set E) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ M → y ∈ W → y ∈ P

/-- Near `x` the sets `M` and `W` meet in `P` and one ray from `x`, which starts off `P` in `M`
and in `side`. -/
def MeetsInRay (M W side P : Set E) (x : E) : Prop :=
  ∃ u : E, (∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • u ∉ P ∧ x + ε • u ∈ M ∧ x + ε • u ∈ side) ∧
    ∀ᶠ y in 𝓝 x, y ∈ M → y ∈ W → y ∈ P ∨ ∃ ε : ℝ, 0 < ε ∧ y = x + ε • u

omit [NormedSpace ℝ E] in
/-- A smaller set is met less. -/
theorem MeetsOnlyIn.mono (h : MeetsOnlyIn M W P x) (hW : ∀ᶠ y in 𝓝 x, y ∈ W' → y ∈ W) :
    MeetsOnlyIn M W' P x :=
  (Filter.Eventually.and h hW).mono fun _ hy hM hW' => hy.1 hM (hy.2 hW')

omit [NormedSpace ℝ E] in
/-- Two sets are met in `P` only when each is. -/
theorem MeetsOnlyIn.union (h : MeetsOnlyIn M W P x) (h' : MeetsOnlyIn M W' P x) :
    MeetsOnlyIn M (W ∪ W') P x :=
  (Filter.Eventually.and h h').mono fun _ hy hM => Or.rec (hy.1 hM) (hy.2 hM)

/-- A smaller set, and a larger side. -/
theorem MeetsInRay.mono (h : MeetsInRay M W side P x) (hW : ∀ᶠ y in 𝓝 x, y ∈ W' → y ∈ W)
    (hside : ∀ᶠ y in 𝓝 x, y ∈ side → y ∈ side') : MeetsInRay M W' side' P x := by
  obtain ⟨u, hu, hnear⟩ := h
  exact ⟨u, (hu.and (eventually_nhdsGT_add_smul hside u)).mono fun ε hε =>
    ⟨hε.1.1, hε.1.2.1, hε.2 hε.1.2.2⟩,
    (hnear.and hW).mono fun y hy hM hW' => hy.1 hM (hy.2 hW')⟩

/-- A set that avoids the side of the ray is met in `P` only. -/
theorem MeetsInRay.meetsOnlyIn (h : MeetsInRay M W side P x) (hxP : x ∈ P)
    (hside : ∀ᶠ y in 𝓝 x, y ∈ side → y ∉ W) : MeetsOnlyIn M W P x := by
  obtain ⟨u, hu, hnear⟩ := h
  obtain ⟨δ, hδ, hδ'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (hu.and (eventually_nhdsGT_add_smul hside u))
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => by
    obtain ⟨ε, hε⟩ := hu.exists
    exact hε.1 (by simpa [h0] using hxP)
  filter_upwards [hnear, Metric.ball_mem_nhds x (mul_pos hδ hu0)] with y hy hyb hM hW
  refine (hy hM hW).resolve_right fun ⟨ε, hε, hye⟩ => ?_
  subst hye
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le] at hyb
  have := hδ' ⟨hε, lt_of_mul_lt_mul_right hyb hu0.le⟩
  exact this.2 this.1.2.2 hW

omit [NormedSpace ℝ E] in
/-- The two sets change roles. -/
theorem MeetsOnlyIn.symm {M' : Set E} (h : MeetsOnlyIn M W P x)
    (hM : ∀ᶠ y in 𝓝 x, y ∈ M' → y ∈ M) : MeetsOnlyIn W M' P x :=
  (Filter.Eventually.and h hM).mono fun _ hy hW hM' => hy.1 (hy.2 hM') hW

/-- The two sets change roles when the side of the ray is in the second one and the first one is
in the new side. -/
theorem MeetsInRay.symm {M' : Set E} (h : MeetsInRay M W side P x)
    (hside : ∀ᶠ y in 𝓝 x, y ∈ side → y ∈ W) (hM : ∀ᶠ y in 𝓝 x, y ∈ M' → y ∈ M)
    (hM₀ : ∀ᶠ y in 𝓝 x, y ∈ M → y ∈ side') : MeetsInRay W M' side' P x := by
  obtain ⟨u, hu, hnear⟩ := h
  exact ⟨u, ((hu.and (eventually_nhdsGT_add_smul hside u)).and
      (eventually_nhdsGT_add_smul hM₀ u)).mono fun ε hε =>
      ⟨hε.1.1.1, hε.1.2 hε.1.1.2.2, hε.2 hε.1.1.2.1⟩,
    (hnear.and hM).mono fun y hy hW hM' => hy.1 (hy.2 hM') hW⟩

variable [DecidableEq E] {T : Finset (Finset E)} {K : Geometry.SimplicialComplex ℝ E}

/-- What holds of every complex of the images of the faces at a vertex holds of the moved
surface. -/
theorem eventually_of_imageComplex {p : (E → E) → Set E → Prop}
    (hKf : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) (hxK : ({x} : Finset E) ∈ K.faces)
    (hxP : x ∈ P)
    (h : ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → ∀ K' : Geometry.SimplicialComplex ℝ E,
      K'.faces.Finite → ({x} : Finset E) ∈ K'.faces →
      (∀ r ∈ K.faces, x ∈ r → r.image q ∈ K'.faces) →
      (∀ s ∈ K'.faces, x ∈ s → ∃ r ∈ K.faces, x ∈ r ∧ s = r.image q) → p q K'.space) :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id →
      p q (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) := by
  refine h.mono fun q hq hP hinj hemb => ?_
  let K' := hemb.complex
  have hK' := hemb.finite_complex
  have hK'f : ∀ s, s ∈ K'.faces ↔ _ := fun _ => IsEmbedded.mem_complex
  have hto : ∀ r ∈ K.faces, r.image q ∈ K'.faces := fun r hr => by
    obtain ⟨hne, t, ht, hrt⟩ := (hKf r).1 hr
    exact (hK'f _).2 ⟨hne.image q, _, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hrt⟩
  have hsp : K'.space = ⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E) := by
    ext y
    simp only [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hy⟩
      obtain ⟨-, t, ht, hst⟩ := (hK'f s).1 hs
      exact ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) hy⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨t, (hK'f t).2 ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy⟩), t, ht,
        subset_rfl⟩, hy⟩
  have hvert : ∀ {r}, r ∈ K.faces → ∀ w ∈ r, w ∈ (vertices T : Set E) := fun hr w hw => by
    obtain ⟨-, t, ht, hrt⟩ := (hKf _).1 hr
    exact mem_vertices.2 ⟨t, ht, hrt hw⟩
  rw [← hsp]
  refine hq hP K' hK' (by simpa [hP x hxP] using hto _ hxK) (fun r hr _ => hto r hr)
    fun s hs hxs => ?_
  obtain ⟨hne, t', ht', hst⟩ := (hK'f s).1 hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
  obtain ⟨r, hrt, rfl⟩ := Finset.subset_image_iff.1 hst
  have hr : r ∈ K.faces := (hKf r).2 ⟨Finset.image_nonempty.1 hne, t, ht, hrt⟩
  obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 hxs
  refine ⟨r, hr, ?_, rfl⟩
  rwa [← hinj (hvert hr w hw) (hvert hxK x (Finset.mem_singleton_self x)) (by rw [hwx, hP x hxP])]

namespace IsStripVertex

variable {p₀ p₁ a b b' : E} (h : IsStripVertex K P x p₀ p₁ a b b')
  (hKf : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t)
include h hKf

/-- **A separated vertex.** -/
theorem eventually_meetsOnlyIn {l : E →ᴬ[ℝ] ℝ} (hx : l x = 0) (h₀ : 0 ≤ l p₀) (h₁ : 0 ≤ l p₁)
    (ha : 0 < l a) (hb : 0 < l b) (hb' : 0 < l b') :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) {y | l y ≤ 0} P x :=
  eventually_of_imageComplex (p := fun _ M => MeetsOnlyIn M {y | l y ≤ 0} P x) hKf h.vertex
    h.mem_core ((h.eventually_separated hx h₀ h₁ ha hb hb').mono
      fun _ hq hP K' hK' hv _ hfrom => hq hP K' hK' hv hfrom)

/-- **A separated bend.** -/
theorem eventually_meetsOnlyIn_bend {l₀ l₁ : E →ᴬ[ℝ] ℝ} (hx₀ : l₀ x = 0) (hp₀ : l₀ p₀ = 0)
    (hp₀' : l₁ p₀ < 0) (ha₀ : 0 < l₀ a) (hb₀ : 0 < l₀ b) (hx₁ : l₁ x = 0) (hp₁ : l₁ p₁ = 0)
    (hp₁' : l₀ p₁ < 0) (hb₁ : 0 < l₁ b) (hb₁' : 0 < l₁ b') :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id →
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E))
        {y | l₀ y ≤ 0 ∧ l₁ y ≤ 0} P x :=
  eventually_of_imageComplex (p := fun _ M => MeetsOnlyIn M {y | l₀ y ≤ 0 ∧ l₁ y ≤ 0} P x) hKf
    h.vertex h.mem_core
    ((h.eventually_separated_bend hx₀ hp₀ hp₀' ha₀ hb₀ hx₁ hp₁ hp₁' hb₁ hb₁').mono
      fun _ hq hP K' hK' hv _ hfrom => (hq hP K' hK' hv hfrom).mono
        fun _ hm hM hW => hm hM hW.1 hW.2)

/-- **A change of side.** The vertices around `x` off `P` are to leave the plane. -/
theorem eventually_meetsInRay {z y : E →ᴬ[ℝ] ℝ} (hx : z x = 0) (h₀ : z p₀ = 0) (h₁ : z p₁ = 0)
    (hyx : y x = 0) (hy₀ : y p₀ = 0) (hy₁ : y p₁ = 0) (ha : z a < 0) (hb : 0 < z b)
    (hb' : 0 < z b') (hside : 0 < z b * y a - z a * y b) :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id →
      (∀ v ∈ vertices T, v ∉ P → z (q v) ≠ 0) →
      MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) {m | z m = 0}
        {m | z m = 0 ∧ 0 < y m} P x := by
  have hPy : ∀ᶠ m in 𝓝 x, m ∈ P → y m = 0 := h.near_core.mono fun m hm hmP =>
    (hm.1 hmP).elim (eq_zero_of_mem_segment hyx hy₀) (eq_zero_of_mem_segment hyx hy₁)
  have hvert : ∀ r ∈ K.faces, ∀ v ∈ r, v ∈ vertices T := fun r hr v hv => by
    obtain ⟨-, t, ht, hrt⟩ := (hKf r).1 hr
    exact mem_vertices.2 ⟨t, ht, hrt hv⟩
  refine eventually_of_imageComplex (p := fun q M => (∀ v ∈ vertices T, v ∉ P → z (q v) ≠ 0) →
    MeetsInRay M {m | z m = 0} {m | z m = 0 ∧ 0 < y m} P x) hKf h.vertex h.mem_core
    ((h.eventually_exists_ray hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' hside).mono
      fun q hq hP K' hK' _ hto hfrom hne => ?_)
  obtain ⟨u, hyu, hzu, hnear, hray⟩ :=
    hq hP (fun r hr _ v hv => hne v (hvert r hr v hv)) K' hK' hto hfrom
  refine ⟨u, ?_, hnear.mono fun m hm hM hW => ?_⟩
  · filter_upwards [hray, self_mem_nhdsWithin, eventually_nhdsGT_add_smul hPy u]
      with e he (he0 : 0 < e) heP
    have hye : 0 < y (x + e • u) := by
      rw [affine_apply_add_smul, hyx, zero_add]
      exact mul_pos he0 hyu
    exact ⟨fun hPe => hye.ne' (heP hPe), he,
      by simp [affine_apply_add_smul, hx, hzu], hye⟩
  · rcases hm hM hW with hm | ⟨e, he, rfl⟩
    · exact .inl hm
    · rcases he.eq_or_lt with rfl | he
      · exact .inl (by simpa using h.mem_core)
      · exact .inr ⟨e, he, rfl⟩

end IsStripVertex

/-- **An edge in `P`.** A surface with one triangle at an edge in `P` meets, after a small motion,
the nonpositive side of an affine function that vanishes on the edge and is positive at the third
corner in `P` only, near every inner point of the edge. -/
theorem eventually_meetsOnlyIn_openFace {e t : Finset E} (ht : t ∈ T) (het : e ⊆ t)
    (huniq : ∀ s ∈ T, e ⊆ s → s = t) (heP : convexHull ℝ (e : Set E) ⊆ P) {l : E →ᴬ[ℝ] ℝ}
    (hle : ∀ v ∈ e, l v = 0) (hlv : ∀ v ∈ t, v ∉ e → 0 < l v) :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → Set.InjOn q (vertices T : Set E) →
      IsEmbedded (T.image (Finset.image q)) id → ∀ m ∈ openFace e,
      MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set E)) {y | l y ≤ 0} P m := by
  have hev : ∀ v ∈ t, ∀ᶠ q in 𝓝 (id : E → E), v ∈ e ∨ 0 < l (q v) := fun v hv => by
    by_cases hve : v ∈ e
    · exact .of_forall fun _ => .inl hve
    · exact ((show Continuous fun q : E → E => l (q v) from
        l.continuous.comp (continuous_apply v)).continuousAt.eventually_const_lt
        (show 0 < l ((id : E → E) v) from hlv v hv hve)).mono fun q hq => .inr hq
  filter_upwards [t.eventually_all.2 hev] with q hq hP hinj hemb m hm
  have hfix : ∀ v ∈ e, q v = v := fun v hv => hP v (heP (subset_convexHull ℝ _ hv))
  have het' : e ⊆ t.image q := fun v hv => Finset.mem_image.2 ⟨v, het hv, hfix v hv⟩
  have hti := Finset.mem_image_of_mem (Finset.image q) ht
  -- near `m` only triangles at the edge
  have hnear : ∀ᶠ y in 𝓝 m, ∀ s ∈ T.image (Finset.image q),
      y ∈ convexHull ℝ (s : Set E) → m ∈ convexHull ℝ (s : Set E) := by
    refine (T.image (Finset.image q)).eventually_all.2 fun s _ => ?_
    by_cases hms : m ∈ convexHull ℝ (s : Set E)
    · exact .of_forall fun _ _ => hms
    · exact ((s.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.eventually_mem hms).mono
        fun y hy h => absurd h hy
  refine hnear.mono fun y hy hyM hyl => ?_
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 hyM
  have hsub : e ⊆ s := by
    have hmem := hemb.convexHull_inter s hs (t.image q) hti
    simp only [Set.image_id] at hmem
    obtain ⟨g, hg, -, hmg⟩ := Canon.exists_mem_openFace
      (hmem ⟨hy s hs hys, convexHull_mono (Finset.coe_subset.2 het')
        (openFace_subset_convexHull e hm)⟩)
    exact (subset_of_mem_openFace (hemb.affineIndependent _ hti) het'
      (hg.trans Finset.inter_subset_right) hm (openFace_subset_convexHull g hmg)).trans
      (hg.trans Finset.inter_subset_left)
  obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.1 hs
  have hse : e ⊆ s₀ := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hsub hv)
    rwa [← hinj (mem_vertices.2 ⟨s₀, hs₀, hw⟩) (mem_vertices.2 ⟨t, ht, het hv⟩)
      (by rw [hwv, hfix v hv])]
  obtain rfl := huniq s₀ hs₀ hse
  obtain ⟨w, hw, hw₁, hwy⟩ := Finset.mem_convexHull'.1 hys
  have hpos : ∀ u ∈ s₀.image q, u ∉ e → w u = 0 := fun u hu hue => by
    have hnn : ∀ u ∈ s₀.image q, 0 ≤ l u := fun u hu => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      rcases hq v hv with hve | h'
      exacts [(hfix v hve).symm ▸ (hle v hve).ge, h'.le]
    have hu0 : 0 < l u := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact (hq v hv).resolve_left fun hve => hue (by rwa [hfix v hve])
    by_contra hne
    have hly : 0 < l y := by
      rw [← hwy, affine_sum_smul l hw₁]
      exact Finset.sum_pos' (fun u hu => mul_nonneg (hw u hu) (hnn u hu))
        ⟨u, hu, mul_pos ((hw u hu).lt_of_ne' hne) hu0⟩
    exact hyl.not_gt hly
  refine heP (Finset.mem_convexHull'.2 ⟨w, fun u hu => hw u (het' hu), ?_, ?_⟩)
  · rw [← hw₁]
    exact Finset.sum_subset het' hpos
  · rw [← hwy]
    exact Finset.sum_subset het' fun u hu hue => by rw [hpos u hu hue, zero_smul]

end Canon.Flyping
