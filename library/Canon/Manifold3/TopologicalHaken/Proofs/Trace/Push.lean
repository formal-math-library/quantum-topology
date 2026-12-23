/-
General position from a level that crosses the simplices of a subdivision.
-/
import Canon.Bridge.Proofs.PL.FaceHull
import Canon.Lemmas.NormalSurfaces.Decide.SimplicialPairing
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Position
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Levels

/-!
# General position from rising directions

A function on the space of a gluing of labelled tetrahedra, smooth on the simplices of a
subdivision and critical along none of their open simplices at a zero, rises near each zero in a
direction of the smallest simplex of the tetrahedron at the zero.  Pushing along it joins any two
nearby points on one side of a face, so the function is in general position to the gluing.

## Main definitions and results

* `NormalSurfaces.Haken.HasRisingDirection`: the direction at a point of a tetrahedron.
* `NormalSurfaces.Haken.hasRisingDirection_of_pieces`: it exists at a transverse zero.
* `NormalSurfaces.Haken.isInGeneralPosition_of_hasRisingDirection`: general position.
-/

open Set Filter Topology Metric
open Geometry (SimplicialComplex)
open Canon AbstractSimplicialComplex
open scoped ContDiff

namespace NormalSurfaces.Haken

/-- Near the point `z` of the simplex the function rises along short segments in a direction of
the smallest face at `z`, and these segments stay in the simplex. -/
def HasRisingDirection (G : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ ∑ b, v b = 0 ∧ (∀ b, z b = 0 → v b = 0) ∧ ∃ ρ > 0, ∃ δ > 0,
    ∀ p ∈ stdSimplex ℝ (Fin 4), dist p z < ρ →
      (∀ u ∈ Icc (-δ) δ, p + u • v ∈ stdSimplex ℝ (Fin 4)) ∧
      StrictMonoOn (fun u : ℝ => G (p + u • v)) (Icc (-δ) δ)

/-- A falling direction is a rising one of the negative function. -/
theorem HasRisingDirection.neg {G : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ}
    (h : HasRisingDirection G z) : HasRisingDirection (fun y => -G y) z := by
  obtain ⟨v, hv, hsum, hz, ρ, hρ, δ, hδ, h⟩ := h
  refine ⟨-v, neg_ne_zero.2 hv, by simp [hsum], fun b hb => by simp [hz b hb], ρ, hρ, δ, hδ,
    fun p hp hd => ⟨fun u hu => ?_, fun a ha b hb hab => neg_lt_neg ?_⟩⟩
  · simpa using (h p hp hd).1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · simpa using (h p hp hd).2 (show -b ∈ Icc (-δ) δ by constructor <;> linarith [hb.1, hb.2])
      (show -a ∈ Icc (-δ) δ by constructor <;> linarith [ha.1, ha.2]) (neg_lt_neg hab)

/-- On a face, near a zero with a rising direction, the points of the positive side are joined in
it and come up to the zero. -/
theorem HasRisingDirection.exists_joinedIn {G : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ}
    (h : HasRisingDirection G z) (hG : ContinuousOn G (stdSimplex ℝ (Fin 4)))
    (hz : z ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4} (ha : z a = 0) (h0 : G z = 0) :
    ∃ ρ > 0, (∀ p ∈ stdSimplex ℝ (Fin 4), ∀ q ∈ stdSimplex ℝ (Fin 4), dist p z < ρ →
        dist q z < ρ → p a = 0 → q a = 0 → 0 < G p → 0 < G q →
        JoinedIn {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y a = 0 ∧ 0 < G y} p q) ∧
      z ∈ closure {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y a = 0 ∧ 0 < G y} := by
  obtain ⟨v, -, -, hv, ρ, hρ, δ, hδ, h⟩ := h
  obtain ⟨hstay, hmono⟩ := h z hz (by simpa using hρ)
  have hup : ∀ u ∈ Ioc (0 : ℝ) δ, 0 < G (z + u • v) := fun u hu => by
    simpa [h0] using hmono (show (0 : ℝ) ∈ Icc (-δ) δ by simp [hδ.le])
      ⟨by linarith [hu.1], hu.2⟩ hu.1
  obtain ⟨r, hr, hrpos⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hG _ (hstay δ ⟨by linarith, le_rfl⟩)).eventually_const_lt (hup δ ⟨hδ, le_rfl⟩)))
  refine ⟨min ρ r, lt_min hρ hr, fun p hp q hq hpz hqz hpa hqa hp0 hq0 => ?_, ?_⟩
  · have hside : ∀ y ∈ stdSimplex ℝ (Fin 4), dist y z < min ρ r → y a = 0 → 0 < G y →
        JoinedIn {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y a = 0 ∧ 0 < G y} y (y + δ • v) := by
      intro y hy hyz hya hy0
      obtain ⟨hys, hym⟩ := h y hy (hyz.trans_le (min_le_left _ _))
      refine JoinedIn.of_segment_subset ?_
      rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      have hu : θ * δ ∈ Icc (-δ) δ := ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
      dsimp only
      rw [show y + θ • (y + δ • v - y) = y + (θ * δ) • v by rw [add_sub_cancel_left, smul_smul]]
      refine ⟨hys _ hu, by simp [hya, hv a ha], lt_of_lt_of_le hy0 ?_⟩
      simpa using hym.monotoneOn (show (0 : ℝ) ∈ Icc (-δ) δ by simp [hδ.le]) hu
        (mul_nonneg hθ.1 hδ.le)
    refine ((hside p hp hpz hpa hp0).trans (JoinedIn.of_segment_subset ?_)).trans
      (hside q hq hqz hqa hq0).symm
    rintro y hy
    obtain ⟨y₀, hy₀, rfl⟩ : ∃ y₀ ∈ segment ℝ p q, y₀ + δ • v = y := by
      rw [add_comm p, add_comm q, ← segment_translate_image] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      exact ⟨y₀, hy₀, add_comm _ _⟩
    have hmem := (convex_stdSimplex ℝ (Fin 4)).segment_subset hp hq hy₀
    have hd : dist y₀ z < min ρ r := by
      have := (convex_ball z (min ρ r)).segment_subset (mem_ball.2 hpz) (mem_ball.2 hqz) hy₀
      exact mem_ball.1 this
    have hy₀a : y₀ a = 0 := by
      obtain ⟨c, d, -, -, -, rfl⟩ := hy₀
      simp [hpa, hqa]
    have hys := (h y₀ hmem (hd.trans_le (min_le_left _ _))).1 δ ⟨by linarith, le_rfl⟩
    exact ⟨hys, by simp [hy₀a, hv a ha],
      hrpos (by rw [dist_add_right]; exact hd.trans_le (min_le_right _ _)) hys⟩
  · have ht : Tendsto (fun u : ℝ => z + u • v) (𝓝[>] 0) (𝓝 z) := by
      simpa using ((show Continuous fun u : ℝ => z + u • v by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT hδ] with u hu
    exact ⟨hstay u ⟨by linarith [hu.1], hu.2⟩, by simp [ha, hv a ha], hup u hu⟩

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A function with a rising direction at a zero on an edge changes its sign there. -/
theorem eventually_mul_neg_of_hasRisingDirection {f : g.space → ℝ} (G : τ → (Fin 4 → ℝ) → ℝ)
    (hG : ∀ t (p : stdSimplex ℝ (Fin 4)), G t p = readTetrahedron f t p) {t : τ} {x y : Fin 4}
    (hxy : x ≠ y) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hrise : HasRisingDirection (G t) (edgeParam x y s : Fin 4 → ℝ))
    (h0 : readTetrahedron f t (edgeParam x y s) = 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), readTetrahedron f t (edgeParam x y (s - u)) *
      readTetrahedron f t (edgeParam x y (s + u)) < 0 := by
  obtain ⟨v, hv, hsum, hvz, ρ, hρ, δ, hδ, h⟩ := hrise
  obtain ⟨hstay, hmono⟩ := h (edgeParam x y s : Fin 4 → ℝ) (edgeParam x y s).2
    (by rw [dist_self]; exact hρ)
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, (edgeParam x y u : Fin 4 → ℝ) =
      (1 - u) • Pi.single x 1 + u • Pi.single y 1 := fun u hu => by
    show (1 - (projIcc 0 1 zero_le_one u : ℝ)) • (Pi.single x 1 : Fin 4 → ℝ) + _ = _
    rw [projIcc_of_mem _ hu]
  have hzero : ∀ b, b ≠ x → b ≠ y → v b = 0 := fun b hbx hby =>
    hvz b (by simp [hval s (Ioo_subset_Icc_self hs), hbx, hby])
  have hvx : v x = -v y := by
    have := hsum.symm.trans (Finset.sum_eq_add (s := Finset.univ) x y hxy
      (fun b _ hb => hzero b hb.1 hb.2) (by simp) (by simp))
    linarith
  have hc : v y ≠ 0 := fun hc => hv (funext fun b => by
    rcases eq_or_ne b x with rfl | hbx
    · simp [hvx, hc]
    rcases eq_or_ne b y with rfl | hby
    · exact hc
    · exact hzero b hbx hby)
  have hdir : v = v y • (Pi.single y 1 - Pi.single x 1 : Fin 4 → ℝ) := funext fun b => by
    rcases eq_or_ne b x with rfl | hbx
    · simp [hxy, hvx]
    rcases eq_or_ne b y with rfl | hby
    · simp [hbx]
    · simp [hzero b hbx hby, hbx, hby]
  -- the values near the zero along the edge
  have hline : ∀ u, s + u ∈ Icc (0 : ℝ) 1 →
      (edgeParam x y (s + u) : Fin 4 → ℝ) = edgeParam x y s + (u / v y) • v := fun u hu => by
    rw [show (u / v y) • v = u • (Pi.single y 1 - Pi.single x 1 : Fin 4 → ℝ) by
      conv_lhs => arg 2; rw [hdir]
      rw [smul_smul, div_mul_cancel₀ _ hc]]
    rw [hval _ hu, hval s (Ioo_subset_Icc_self hs)]
    module
  have hsign : ∀ u, |u| < δ → u ≠ 0 →
      0 < u * G t ((edgeParam x y s : Fin 4 → ℝ) + u • v) := fun u hu hu0 => by
    have hmem : u ∈ Icc (-δ) δ := ⟨(abs_lt.1 hu).1.le, (abs_lt.1 hu).2.le⟩
    have h00 : G t (edgeParam x y s) = 0 := (hG t _).trans h0
    rcases hu0.lt_or_gt with h' | h'
    · have := hmono hmem (show (0 : ℝ) ∈ Icc (-δ) δ by simp [hδ.le]) h'
      simp only [zero_smul, add_zero, h00] at this
      exact mul_pos_of_neg_of_neg h' this
    · have := hmono (show (0 : ℝ) ∈ Icc (-δ) δ by simp [hδ.le]) hmem h'
      simp only [zero_smul, add_zero, h00] at this
      exact mul_pos h' this
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hs.1 (sub_pos.2 hs.2))
    (mul_pos hδ (abs_pos.2 hc)))] with u hu
  obtain ⟨hu0, hu⟩ := hu
  simp only [lt_min_iff] at hu
  have h1 := hline u ⟨by linarith [hs.1], by linarith⟩
  have h2 := hline (-u) ⟨by linarith, by linarith [hs.2]⟩
  rw [← sub_eq_add_neg] at h2
  rw [← hG, ← hG, h1, h2]
  have hlt : |u / v y| < δ := by
    rw [abs_div, abs_of_pos hu0, div_lt_iff₀ (abs_pos.2 hc)]
    exact hu.2
  have hp := hsign _ hlt (div_ne_zero hu0.ne' hc)
  have hn := hsign (-u / v y) (by rwa [neg_div, abs_neg]) (div_ne_zero (neg_ne_zero.2 hu0.ne') hc)
  rw [neg_div] at hn ⊢
  have hsq : 0 < u / v y * (u / v y) := mul_self_pos.2 (div_ne_zero hu0.ne' hc)
  by_contra! hnot
  nlinarith [mul_pos hp hn, mul_nonneg hsq.le hnot]

/-- A function read on a tetrahedron with rising directions at its zeros is in general position. -/
theorem isInGeneralPosition_of_hasRisingDirection {f : g.space → ℝ} (hf : Continuous f)
    (G : τ → (Fin 4 → ℝ) → ℝ) (hG : ∀ t (p : stdSimplex ℝ (Fin 4)),
      G t p = readTetrahedron f t p)
    (hrise : ∀ t (z : stdSimplex ℝ (Fin 4)), readTetrahedron f t z = 0 →
      HasRisingDirection (G t) z) : IsInGeneralPosition g f := by
  have hGc : ∀ t, ContinuousOn (G t) (stdSimplex ℝ (Fin 4)) := fun t => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.comp (continuous_quot_mk.comp continuous_sigmaMk)).congr fun p => (hG t p).symm
  refine ⟨hf, fun t a ha => ?_, fun t x y hxy s hs h0 => ?_, fun φ z hz => ?_⟩
  · -- at a vertex there is no direction
    obtain ⟨v, hv, hsum, hvz, -⟩ := hrise t ⟨_, single_mem_stdSimplex ℝ a⟩ ha
    refine hv (funext fun b => ?_)
    have hoff : ∀ b ≠ a, v b = 0 := fun b hb => hvz b (Pi.single_eq_of_ne hb _)
    rcases eq_or_ne b a with rfl | hb
    · rwa [Finset.sum_eq_single b (fun c _ hc => hoff c hc) (by simp)] at hsum
    · exact hoff b hb
  · exact eventually_mul_neg_of_hasRisingDirection G hG hxy hs (hrise t _ h0) h0
  · obtain ⟨hza, hz0⟩ := hz
    have h0 : G φ.1 z = 0 := (hG _ _).trans hz0
    obtain ⟨ρ, hρ, hpos, hcl⟩ :=
      (hrise φ.1 z hz0).exists_joinedIn (hGc φ.1) z.2 hza h0
    obtain ⟨ρ', hρ', hneg, hcl'⟩ :=
      (hrise φ.1 z hz0).neg.exists_joinedIn (hGc φ.1).neg z.2 hza (by simp [h0])
    -- the sides as sets of coordinates
    have himg : ∀ A : Set ℝ, Subtype.val '' faceSide f φ A =
        {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y φ.2 = 0 ∧ G φ.1 y ∈ A} := fun A => by
      ext y
      refine ⟨?_, fun ⟨hy, hya, hyA⟩ => ⟨⟨y, hy⟩, ⟨hya, hG φ.1 ⟨y, hy⟩ ▸ hyA⟩, rfl⟩⟩
      rintro ⟨p, ⟨hpa, hpA⟩, rfl⟩
      exact ⟨p.2, hpa, (hG φ.1 p).symm ▸ hpA⟩
    have hi : IsInducing (Subtype.val : stdSimplex ℝ (Fin 4) → Fin 4 → ℝ) :=
      IsInducing.subtypeVal
    refine ⟨ball z (min ρ ρ'), ball_mem_nhds z (lt_min hρ hρ'), ?_, ?_, ?_, ?_⟩
    · intro p hp q hq
      rw [← hi.joinedIn_image hp.2 hq.2, himg]
      exact hpos p p.2 q q.2 ((mem_ball.1 hp.1).trans_le (min_le_left _ _))
        ((mem_ball.1 hq.1).trans_le (min_le_left _ _)) hp.2.1 hq.2.1
        ((hG _ _).symm ▸ hp.2.2) ((hG _ _).symm ▸ hq.2.2)
    · intro p hp q hq
      rw [← hi.joinedIn_image hp.2 hq.2, himg]
      convert hneg p p.2 q q.2 ((mem_ball.1 hp.1).trans_le (min_le_right _ _))
        ((mem_ball.1 hq.1).trans_le (min_le_right _ _)) hp.2.1 hq.2.1
        (neg_pos.2 ((hG _ _).symm ▸ hp.2.2)) (neg_pos.2 ((hG _ _).symm ▸ hq.2.2)) using 2
      · simp
      · rfl
      · rfl
    · rw [closure_subtype, himg]
      exact hcl
    · rw [closure_subtype, himg]
      convert hcl' using 2
      · simp
      · rfl

variable {n N : ℕ} {g : TetrahedralGluing (Fin n)} {V : Fin n → Fin 4 → Fin N}

/-- The map of labels carries the points with corners among given labels into their simplex. -/
theorem linearMap_mem_closedSimplex (t : Fin n) {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    {q : Finset (Fin N)} (hq : ∀ b, y b ≠ 0 → V t b ∈ q) :
    FunOnFinite.linearMap ℝ ℝ (V t) y ∈ closedSimplex q := by
  refine ⟨(stdSimplex.map (V t) ⟨y, hy⟩).2, fun l hl => ?_⟩
  classical
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_contra hne
  exact hl ((Finset.mem_filter.1 hb).2 ▸ hq b hne)

/-- The map of labels of a tetrahedron keeps the weight of each corner. -/
theorem linearMap_apply_corner {t : Fin n} (hV : Function.Injective (V t)) (y : Fin 4 → ℝ)
    (b : Fin 4) : FunOnFinite.linearMap ℝ ℝ (V t) y (V t b) = y b := by
  classical
  rw [FunOnFinite.linearMap_apply_apply, show Finset.univ.filter (fun c => V t c = V t b) = {b} by
    ext c; simp [hV.eq_iff], Finset.sum_singleton]

/-- A point of a tetrahedron lies in an open simplex of a subdivision within the smallest face at
the point. -/
theorem exists_face_subset_support {R : SimplicialComplex ℝ (Fin N → ℝ)}
    (hspace : R.space = (spanComplex (range (tetraSet V))).space)
    (hsub : ∀ σ ∈ R.faces, ∃ s ∈ (spanComplex (range (tetraSet V))).faces,
      convexHull ℝ (σ : Set (Fin N → ℝ)) ⊆ convexHull ℝ (s : Set (Fin N → ℝ)))
    (t : Fin n) {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    ∃ σ ∈ R.faces, FunOnFinite.linearMap ℝ ℝ (V t) z ∈ openFace σ ∧
      convexHull ℝ (σ : Set (Fin N → ℝ)) ⊆
        closedSimplex ((Finset.univ.filter fun b => z b ≠ 0).image (V t)) := by
  classical
  set q : Finset (Fin N) := (Finset.univ.filter fun b => z b ≠ 0).image (V t)
  have hzq : FunOnFinite.linearMap ℝ ℝ (V t) z ∈
      convexHull ℝ (↑(q.map unitVertex) : Set (Fin N → ℝ)) := by
    rw [convexHull_map_unitVertex]
    exact linearMap_mem_closedSimplex t hz fun b hb =>
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)
  have hqK : q.map unitVertex ∈ (spanComplex (range (tetraSet V))).faces := by
    refine map_mem_faces_spanComplex.2 ⟨?_, _, ⟨t, rfl⟩, Finset.image_subset_image (by simp)⟩
    obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
      by_contra! h
      simpa [h] using hz.2
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)⟩
  obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R
    (hspace ▸ (spanComplex (range (tetraSet V))).convexHull_subset_space hqK hzq :
      FunOnFinite.linearMap ℝ ℝ (V t) z ∈ R.space)
  obtain ⟨r, hr, hσr⟩ := hsub σ hσ
  refine ⟨σ, hσ, hxσ, ?_⟩
  rw [← convexHull_map_unitVertex]
  exact convexHull_subset_of_openFace_mem hr hqK ((subset_convexHull ℝ _).trans hσr) hxσ hzq

/-- At a zero of a function that is smooth on the simplices of a subdivision and critical along
none at a zero, the function read on the tetrahedron has a rising direction. -/
theorem hasRisingDirection_of_pieces (hV : ∀ i, Function.Injective (V i))
    {R : SimplicialComplex ℝ (Fin N → ℝ)} (hR : R.faces.Finite)
    (hspace : R.space = (spanComplex (range (tetraSet V))).space)
    (hsub : ∀ σ ∈ R.faces, ∃ s ∈ (spanComplex (range (tetraSet V))).faces,
      convexHull ℝ (σ : Set (Fin N → ℝ)) ⊆ convexHull ℝ (s : Set (Fin N → ℝ)))
    {F : (Fin N → ℝ) → ℝ}
    (hF : ∀ σ ∈ R.faces, ∀ x ∈ convexHull ℝ (σ : Set (Fin N → ℝ)),
      ∃ G : (Fin N → ℝ) → ℝ, ∃ U ∈ 𝓝 x, (∀ y ∈ U, ContDiffAt ℝ ∞ G y) ∧
        EqOn G F (U ∩ convexHull ℝ (σ : Set (Fin N → ℝ))))
    (hreg : ∀ σ ∈ R.faces, ∀ x ∈ openFace σ, F x = 0 →
      ∃ w ∈ vectorSpan ℝ (σ : Set (Fin N → ℝ)), deriv (fun u : ℝ => F (x + u • w)) 0 ≠ 0)
    (t : Fin n) {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4))
    (h0 : F (FunOnFinite.linearMap ℝ ℝ (V t) z) = 0) :
    HasRisingDirection (F ∘ FunOnFinite.linearMap ℝ ℝ (V t)) z := by
  classical
  set L := FunOnFinite.linearMap ℝ ℝ (V t)
  obtain ⟨σ, hσ, hxσ, hσq⟩ := exists_face_subset_support hspace hsub t hz
  set q : Finset (Fin N) := (Finset.univ.filter fun b => z b ≠ 0).image (V t)
  obtain ⟨w, -, hw0, ρ, hρ, δ, hδ, hstay, hmono⟩ :=
    exists_rising_direction hR hF hσ hxσ (hreg σ hσ _ hxσ h0)
  have hxq : L z ∈ closedSimplex q := hσq (openFace_subset_convexHull σ hxσ)
  have hxw : L z + δ • w ∈ closedSimplex q := hσq (hstay δ ⟨by linarith, le_rfl⟩)
  have hwq : ∀ l ∉ q, w l = 0 := fun l hl => by
    simpa [hxq.2 l hl, hδ.ne'] using hxw.2 l hl
  set v : Fin 4 → ℝ := fun b => w (V t b)
  have hw : L v = w := funext fun l => by
    by_cases hl : ∃ b, V t b = l
    · obtain ⟨b, rfl⟩ := hl
      exact linearMap_apply_corner (hV t) v b
    · push Not at hl
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_zero fun b hb =>
        absurd (Finset.mem_filter.1 hb).2 (hl b), hwq l fun h => ?_]
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      exact hl b hb
  have hvz : ∀ b, z b = 0 → v b = 0 := fun b hb => hwq _ fun h => by
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 h
    exact (Finset.mem_filter.1 hc).2 (hV t hcb ▸ hb)
  have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hw, h, map_zero])
  have hsum : ∑ b, v b = 0 := by
    have hw1 : ∑ l, w l = 0 := by
      have := hxw.1.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hxq.1.2,
        ← Finset.mul_sum, add_eq_left, mul_eq_zero, hδ.ne', false_or] at this
      exact this
    rw [← hw1, ← hw]
    simp only [L, FunOnFinite.linearMap_apply_apply]
    exact (Finset.sum_fiberwise Finset.univ (V t) v).symm
  -- short segments stay in the simplex
  have hev : ∀ᶠ p in 𝓝 ((z, 0) : (Fin 4 → ℝ) × ℝ),
      L p.1 ∈ ball (L z) ρ ∧ ∀ b, z b ≠ 0 → 0 ≤ p.1 b + p.2 * v b := by
    have hLc : Continuous fun p : (Fin 4 → ℝ) × ℝ => L p.1 :=
      (LinearMap.continuous_of_finiteDimensional L).comp continuous_fst
    refine Eventually.and (hLc.tendsto (z, 0) (ball_mem_nhds (L z) hρ))
      (eventually_all.2 fun b => ?_)
    by_cases hb : z b = 0
    · exact Eventually.of_forall fun p h => absurd hb h
    exact (Filter.Tendsto.eventually_const_lt (f := fun p : (Fin 4 → ℝ) × ℝ => p.1 b + p.2 * v b)
      (show (0 : ℝ) < z b + 0 * v b by simpa using lt_of_le_of_ne (hz.1 b) (Ne.symm hb))
      (ContinuousAt.tendsto (x := ((z, 0) : (Fin 4 → ℝ) × ℝ)) (by fun_prop))).mono
        fun p hp _ => hp.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨v, hv0, hsum, hvz, ε, hε, min (ε / 2) δ, by positivity,
    fun p hp hd => ⟨fun u hu => ⟨fun b => ?_, ?_⟩, ?_⟩⟩
  · have hb := (hball (y := (p, u)) (by
      rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
      exact ⟨hd, ((abs_le.2 hu).trans (min_le_left _ _)).trans_lt (by linarith)⟩)).2 b
    by_cases hzb : z b = 0
    · simpa [hvz b hzb] using hp.1 b
    · simpa using hb hzb
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hp.2]
  · have hpL : L p ∈ R.space := by
      rw [hspace, space_spanComplex]
      exact mem_biUnion ⟨t, rfl⟩
        (linearMap_mem_closedSimplex t hp fun b _ => (mem_tetraSet V).2 ⟨b, rfl⟩)
    have hb := (hball (y := (p, 0)) (by simpa [Prod.dist_eq] using hd)).1
    refine ((hmono (L p) ⟨hb, hpL⟩).mono (Icc_subset_Icc (neg_le_neg (min_le_right _ _))
      (min_le_right _ _))).congr fun u _ => ?_
    show F (L p + u • w) = F (L (p + u • v))
    rw [map_add, map_smul, hw]

end NormalSurfaces.Haken
