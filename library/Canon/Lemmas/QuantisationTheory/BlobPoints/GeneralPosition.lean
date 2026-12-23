/-
Moving finitely many interior points off a closed set without interior.
-/
import Canon.Lemmas.BlobComplex.MoveOff

/-!
# General position of finitely many points

In a compact manifold finitely many interior points are moved off any closed set with empty
interior by homeomorphisms as near to the identity as wanted and isotopic to it relative to the
boundary.  The image of a seam is such a set.

## Main results

* `QuantisationTheory.BlobPoints.exists_push`: each point near a given one is pushed onto it,
  continuously in the point.
* `QuantisationTheory.BlobPoints.exists_isotopic_avoid_closed`: a closed set without interior is
  moved off finitely many interior points.
* `QuantisationTheory.BlobPoints.interior_image_seam`: the image of a seam has no interior.
-/

open Set Metric Filter Topology
open scoped unitInterval NNReal

noncomputable section

namespace QuantisationTheory.BlobPoints

open BlobComplex

/-- In a chart each point near a given one is pushed onto it, by homeomorphisms that depend
continuously on a small vector, are the identity for the zero vector and rest outside a given
neighbourhood. -/
theorem exists_push {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {U : Set X} (hU : IsOpen U) {p : X}
    (hp : p ∈ ψ.source) (hpU : p ∈ U) :
    ∃ (ε : ℝ) (_ : 0 < ε) (H : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) ε × X, X)),
      (∀ v, IsHomeomorph fun x => H (v, x)) ∧
      (∀ v, ∀ x ∉ U, H (v, x) = x) ∧
      (∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) ε, (v : EuclideanSpace ℝ (Fin n)) = 0 →
        ∀ x, H (v, x) = x) ∧
      ∃ ν : EuclideanSpace ℝ (Fin n) → closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
        ContinuousAt ν (ψ p) ∧ (ν (ψ p) : EuclideanSpace ℝ (Fin n)) = 0 ∧
          ∀ᶠ w in 𝓝 (ψ p), H (ν w, ψ.symm w) = p := by
  classical
  set a := ψ p with ha
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (ψ.open_target.mem_nhds (ψ.map_source hp))
    ((ψ.continuousAt_symm (ψ.map_source hp)).preimage_mem_nhds
      (by rw [ψ.left_inv hp]; exact hU.mem_nhds hpU)))
  let T := closedBall (0 : EuclideanSpace ℝ (Fin n)) (r / 2)
  let φ : T → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v z =>
    max 0 (1 - ‖z - a‖ / r) • (v : EuclideanSpace ℝ (Fin n))
  have hφ : ∀ v, LipschitzWith (1 / 2 : ℝ≥0) (φ v) := fun v => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ ≤ r / 2 := mem_closedBall_zero_iff.1 v.2
    have h1 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - ‖x - a‖ / r - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r by ring, abs_div,
        abs_of_pos hr]
      refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq ?_) hr.le
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    calc |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| * ‖(v : EuclideanSpace ℝ (Fin n))‖
        ≤ ‖x - y‖ / r * (r / 2) := mul_le_mul h1 hv (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ≥0) * ‖x - y‖ := by push_cast; field_simp
  let G : T → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v z => z + φ v z
  have hbij : ∀ v, Function.Bijective (G v) := fun v =>
    TopManifold.bijective_add_of_lipschitzWith (K := 1 / 2) (by norm_num) (hφ v)
  have hout : ∀ v, ∀ z ∉ closedBall a r, G v z = z := fun v z hz => by
    rw [mem_closedBall, dist_eq_norm, not_le, ← one_lt_div hr] at hz
    simp [G, φ, max_eq_left (sub_nonpos.2 hz.le)]
  have hin : ∀ v, ∀ z ∈ closedBall a r, G v z ∈ closedBall a r := fun v z hz => by
    by_contra h
    exact h (by rwa [(hbij v).1 (hout v _ h)])
  have hG : Continuous fun z : T × EuclideanSpace ℝ (Fin n) => G z.1 z.2 := by
    show Continuous fun z : T × EuclideanSpace ℝ (Fin n) =>
      z.2 + max 0 (1 - ‖z.2 - a‖ / r) • (z.1 : EuclideanSpace ℝ (Fin n))
    fun_prop
  have hC : closedBall a r ⊆ ψ.target := fun z hz => (hball hz).1
  let act : T → X → X := fun v x => if x ∈ ψ.source then ψ.symm (G v (ψ x)) else x
  let H : C(T × X, X) := ⟨fun z => act z.1 z.2,
    ψ.continuous_extend_id (isCompact_closedBall a r) hC hG hout hin⟩
  have hmaps : ∀ v z, z ∈ ψ.target → G v z ∈ ψ.target := fun v z hz => by
    by_cases h : z ∈ closedBall a r
    exacts [hC (hin v z h), (hout v z h).symm ▸ hz]
  have hstab : ∀ v z, G v z ∈ ψ.target → z ∈ ψ.target := fun v z hz => by
    by_cases h : z ∈ closedBall a r
    exacts [hC h, hout v z h ▸ hz]
  have hsrc : ∀ v x, act v x ∈ ψ.source ↔ x ∈ ψ.source := fun v x => by
    by_cases hx : x ∈ ψ.source
    · simp [act, hx, ψ.map_target (hmaps v _ (ψ.map_source hx))]
    · simp [act, hx]
  have hψact : ∀ v x, x ∈ ψ.source → ψ (act v x) = G v (ψ x) := fun v x hx => by
    simp [act, hx, ψ.right_inv (hmaps v _ (ψ.map_source hx))]
  have hH : ∀ v, IsHomeomorph fun x => H (v, x) := fun v => by
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨H.continuous.comp (Continuous.prodMk_right v), fun x y hxy => ?_, fun y => ?_⟩
    · change act v x = act v y at hxy
      by_cases hx : x ∈ ψ.source
      · have hy : y ∈ ψ.source := (hsrc v y).1 (hxy ▸ (hsrc v x).2 hx)
        refine ψ.injOn hx hy ((hbij v).1 ?_)
        rw [← hψact v x hx, ← hψact v y hy, hxy]
      · have hy : y ∉ ψ.source := fun hy => hx ((hsrc v x).1 (hxy ▸ (hsrc v y).2 hy))
        simpa [act, hx, hy] using hxy
    · by_cases hy : y ∈ ψ.source
      · obtain ⟨z, hz⟩ := (hbij v).2 (ψ y)
        have hzt : z ∈ ψ.target := hstab v z (hz ▸ ψ.map_source hy)
        exact ⟨ψ.symm z, by
          show act v (ψ.symm z) = y
          simp [act, ψ.map_target hzt, ψ.right_inv hzt, hz, ψ.left_inv hy]⟩
      · exact ⟨y, by show act v y = y; simp [act, hy]⟩
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w =>
    (1 - ‖w - a‖ / r)⁻¹ • (a - w)
  have hu : ContinuousAt u a := by
    have h1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) => 1 - ‖w - a‖ / r) a := by fun_prop
    have h2 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) => a - w) a := by fun_prop
    exact (h1.inv₀ (by simp)).smul h2
  have hu0 : u a = 0 := by simp [u]
  have hsmall : ∀ᶠ w in 𝓝 a, u w ∈ T := by
    refine hu.eventually_mem ?_
    rw [hu0]
    exact closedBall_mem_nhds 0 (half_pos hr)
  let ν : EuclideanSpace ℝ (Fin n) → T := fun w =>
    if h : u w ∈ T then ⟨u w, h⟩ else ⟨0, mem_closedBall_self (half_pos hr).le⟩
  have hν : ∀ᶠ w in 𝓝 a, (ν w : EuclideanSpace ℝ (Fin n)) = u w :=
    hsmall.mono fun w hw => by simp [ν, hw]
  refine ⟨r / 2, half_pos hr, H, hH, fun v x hx => ?_, fun v hv x => ?_, ν,
    IsEmbedding.subtypeVal.continuousAt_iff.2 (hu.congr (hν.mono fun w hw => hw.symm)),
    hν.self_of_nhds.trans hu0, ?_⟩
  · show act v x = x
    by_cases hxs : x ∈ ψ.source
    · have h : ψ x ∉ closedBall a r := fun h => hx (ψ.left_inv hxs ▸ (hball h).2)
      simp [act, hxs, hout v _ h, ψ.left_inv hxs]
    · simp [act, hxs]
  · show act v x = x
    by_cases hx : x ∈ ψ.source <;> simp [act, G, φ, hx, hv, ψ.left_inv]
  · filter_upwards [hν, ball_mem_nhds a hr, ψ.open_target.mem_nhds (ψ.map_source hp)] with w hw hwr hwt
    show act (ν w) (ψ.symm w) = p
    have hlt : ‖w - a‖ / r < 1 := (div_lt_one hr).2 (mem_ball_iff_norm.1 hwr)
    have hG : G (ν w) w = a := by
      show w + max 0 (1 - ‖w - a‖ / r) • (ν w : EuclideanSpace ℝ (Fin n)) = a
      rw [hw, max_eq_right (sub_nonneg.2 hlt.le), smul_inv_smul₀ (sub_pos.2 hlt).ne']
      abel
    simp [act, ψ.map_target hwt, ψ.right_inv hwt, hG, ha, ψ.left_inv hp]

variable {k : ℕ}

/-- The inverse of a homeomorphism isotopic to the identity relative to the boundary is so
too. -/
theorem isIsotopicRelBoundary_symm {W : Manifold (k + 1)} {e : W ≃ₜ W}
    (he : IsIsotopicRelBoundary e) : IsIsotopicRelBoundary e.symm := by
  obtain ⟨H, hH, h0, h1, hb⟩ := he
  let F : I × W ≃ₜ I × W := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun q : I × W => (q.1, H q))
      ⟨fun ⟨t, x⟩ ⟨t', x'⟩ h => by
        obtain ⟨rfl, h⟩ : t = t' ∧ H (t, x) = H (t', x') := Prod.mk.injEq .. ▸ h
        exact congrArg (Prod.mk t) ((hH t).injective h),
      fun ⟨t, y⟩ => by
        obtain ⟨x, hx⟩ := (hH t).surjective y
        exact ⟨(t, x), Prod.ext rfl hx⟩⟩)
    (continuous_fst.prodMk H.continuous)
  have hF : ∀ t x, F.symm (t, H (t, x)) = (t, x) := fun t x => F.symm_apply_apply (t, x)
  have hK : ∀ t x, (F.symm (t, H (t, x))).2 = x := fun t x => by rw [hF]
  refine ⟨⟨fun q => (F.symm q).2, continuous_snd.comp F.symm.continuous⟩, fun t => ?_,
    fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · refine isHomeomorph_iff_continuous_bijective.2
      ⟨continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right t)),
        fun y y' h => ?_, fun x => ⟨H (t, x), hK t x⟩⟩
    obtain ⟨x, rfl⟩ := (hH t).surjective y
    obtain ⟨x', rfl⟩ := (hH t).surjective y'
    simp only [ContinuousMap.coe_mk, hK] at h
    rw [h]
  · conv_lhs => rw [← h0 x]
    exact hK 0 x
  · conv_lhs => rw [show x = H (1, e.symm x) by rw [h1, e.apply_symm_apply]]
    exact hK 1 (e.symm x)
  · conv_lhs => rw [← hb t x]
    exact hK t x.1

/-- Near the identity there is a homeomorphism, isotopic to it relative to the boundary, that moves
a closed set without interior off finitely many interior points. -/
theorem exists_isotopic_avoid_closed (W : Manifold (k + 1)) {A B : Set W} (hA : A.Finite)
    (hB : IsClosed B) (hBint : interior B = ∅) {O : Set C(W, W)}
    (hO : O ∈ 𝓝 (ContinuousMap.id W)) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧ (⟨e, e.continuous⟩ : C(W, W)) ∈ O ∧
      ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → a ∉ e '' B := by
  obtain ⟨O', hO'O, hO'open, hid⟩ := _root_.mem_nhds_iff.1 hO
  suffices h : ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧ (⟨e, e.continuous⟩ : C(W, W)) ∈ O' ∧
      ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → a ∉ e '' B by
    obtain ⟨e, he, heO, hav⟩ := h
    exact ⟨e, he, hO'O heO, hav⟩
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl W, ⟨⟨Prod.snd, continuous_snd⟩, fun _ => (Homeomorph.refl W).isHomeomorph,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, hid, fun _ h => h.elim⟩
  | @insert c A _ hA ih =>
    obtain ⟨e, he, heO, hav⟩ := ih
    by_cases hc : c ∈ TopManifold.boundary (k + 1) W
    · refine ⟨e, he, heO, fun a ha hab => ?_⟩
      rcases mem_insert_iff.1 ha with rfl | ha
      exacts [absurd hc hab, hav a ha hab]
    obtain ⟨ψ, hψ⟩ := exists_chart_of_notMem_boundary W hc
    obtain ⟨ε, hε, H, hH, hHfix, hH0, ν, hν, hν0, hHν⟩ :=
      exists_push ψ W.isClosed_boundarySet.isOpen_compl hψ hc
    let γ : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ε → C(W, W) := fun v =>
      (H.curry v).comp ⟨e, e.continuous⟩
    have hγ : Continuous γ :=
      (ContinuousMap.continuous_precomp (Z := W) ⟨e, e.continuous⟩).comp H.curry.continuous
    have hgood : ∀ᶠ v in 𝓝 (ν (ψ c)), γ v ∈ O' ∧
        ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → ∀ x ∈ e '' B, H (v, x) ≠ a := by
      refine (hγ.continuousAt.eventually ?_).and ((hA.eventually_all).2 fun a ha => ?_)
      · have : γ (ν (ψ c)) = ⟨e, e.continuous⟩ := ContinuousMap.ext fun x => hH0 _ hν0 (e x)
        rw [this]
        exact hO'open.mem_nhds heO
      by_cases hab : a ∈ TopManifold.boundary (k + 1) W
      · exact .of_forall fun v h => absurd hab h
      · refine (IsCompact.eventually_forall_of_forall_eventually (hB.isCompact.image e.continuous)
          fun x hx => H.continuous.continuousAt.eventually (isOpen_ne.mem_nhds ?_)).mono
          fun v hv _ => hv
        rw [hH0 _ hν0]
        exact fun h => hav a ha hab (h ▸ hx)
    have hfreq : ∃ᶠ w in 𝓝 (ψ c), ψ.symm w ∉ e '' B := by
      refine fun hev => ?_
      simp only [not_not] at hev
      obtain ⟨V, hVB, hV, hVc⟩ := _root_.mem_nhds_iff.1
        (inter_mem hev (ψ.open_target.mem_nhds (ψ.map_source hψ)))
      have hsub : ψ.symm '' V ⊆ interior (e '' B) :=
        interior_maximal (image_subset_iff.2 fun w hw => (hVB hw).1)
          (ψ.isOpen_image_symm_of_subset_target hV fun w hw => (hVB hw).2)
      have hmem := hsub ⟨_, hVc, rfl⟩
      rw [← e.image_interior, hBint, image_empty] at hmem
      exact hmem
    obtain ⟨w, hwB, ⟨hwO, hwA⟩, hwc⟩ :=
      (hfreq.and_eventually ((hν.eventually hgood).and hHν)).exists
    let v := ν w
    let h : W ≃ₜ W := (hH v).homeomorph
    have hline : ∀ t : I, (t : ℝ) • (v : EuclideanSpace ℝ (Fin (k + 1))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ε := fun t => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 v.2)
    let line : C(I, closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ε) :=
      ⟨fun t => ⟨(t : ℝ) • v, hline t⟩, Continuous.subtype_mk (by fun_prop) _⟩
    obtain ⟨K, hK, hK0, hK1, hKb⟩ := he
    refine ⟨e.trans h, ⟨⟨fun q => H (line q.1, K q), by fun_prop⟩, fun t => ?_, fun x => ?_,
      fun x => ?_, fun t x => ?_⟩, hwO, ?_⟩
    · exact (hH (line t)).comp (hK t)
    · show H (line 0, K (0, x)) = x
      rw [hK0, hH0 (line 0) (by simp [line])]
    · show H (line 1, K (1, x)) = H (v, e x)
      rw [hK1, show line 1 = v from Subtype.ext (by simp [line])]
    · show H (line t, K (t, x.1)) = x.1
      rw [hKb]
      exact hHfix _ _ fun h => h x.2
    · rintro b hb hbb ⟨y, hy, hyb⟩
      change H (v, e y) = b at hyb
      rcases mem_insert_iff.1 hb with rfl | hb
      · exact hwB ⟨y, hy, (hH v).injective (hyb.trans hwc.symm)⟩
      · exact hwA b hb hbb _ (mem_image_of_mem e hy) hyb

/-- The points of a seam in the glued manifold. -/
def seamImage {X W : Manifold (k + 1)} (g : Gluing X W) : Set W :=
  range fun p => g.proj (g.fst p).1

/-- The image of a seam is closed. -/
theorem isClosed_seamImage {X W : Manifold (k + 1)} (g : Gluing X W) :
    IsClosed (seamImage g) :=
  (isCompact_range
    (g.proj.continuous.comp (continuous_subtype_val.comp g.fst.continuous))).isClosed

/-- The image of a seam has no interior. -/
theorem interior_image_seam {X W : Manifold (k + 1)} (g : Gluing X W) :
    interior (seamImage g) = ∅ := by
  have hdense : Dense (TopManifold.boundary (k + 1) X)ᶜ :=
    TopManifold.dense_compl_boundary_of_forall_exists_chart
      X.isTopologicalManifold.exists_halfSpace_chart
  have hsub : g.proj ⁻¹' seamImage g ⊆ TopManifold.boundary (k + 1) X := by
    rintro x ⟨p, hp⟩
    rcases (g.proj_eq_iff _ x).1 hp with h | ⟨q, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h ▸ (g.fst p).2
    · exact h ▸ (g.snd q).2
    · exact h ▸ (g.fst q).2
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨x, rfl⟩ := g.proj_surjective y
  obtain ⟨x', hx', hx'b⟩ :=
    dense_iff_inter_open.1 hdense _ (isOpen_interior.preimage g.proj.continuous) ⟨x, hy⟩
  exact hx'b (hsub (interior_subset (s := seamImage g) hx'))

/-- Near any homeomorphism there is one, differing by an isotopy relative to the boundary, that
carries the seam off finitely many interior points. -/
theorem exists_isotopic_seam_avoid {X W : Manifold (k + 1)} (g : Gluing X W) {A : Set W}
    (hA : A.Finite) (f₀ : W ≃ₜ W) {O : Set C(W, W)}
    (hO : O ∈ 𝓝 (⟨f₀, f₀.continuous⟩ : C(W, W))) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧
      (⟨f₀.trans e, (f₀.trans e).continuous⟩ : C(W, W)) ∈ O ∧
      ∀ a ∈ A, a ∉ TopManifold.boundary (k + 1) W → ∀ p, e (f₀ (g.proj (g.fst p).1)) ≠ a := by
  have hpre : {e : C(W, W) | e.comp ⟨f₀, f₀.continuous⟩ ∈ O} ∈ 𝓝 (ContinuousMap.id W) :=
    (ContinuousMap.continuous_precomp (Z := W) ⟨f₀, f₀.continuous⟩).continuousAt.preimage_mem_nhds
      (by rwa [ContinuousMap.id_comp])
  obtain ⟨e, he, heO, hav⟩ := exists_isotopic_avoid_closed W hA
    (f₀.isClosedMap _ (isClosed_seamImage g))
    (by rw [← f₀.image_interior, interior_image_seam, image_empty]) hpre
  exact ⟨e, he, heO, fun a ha hab p h => hav a ha hab ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, h⟩⟩

end QuantisationTheory.BlobPoints

end
