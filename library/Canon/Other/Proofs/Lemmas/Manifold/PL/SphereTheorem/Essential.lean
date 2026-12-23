import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.SphereSides

/-!
# A separating sphere is essential

If a sphere onto a surface with a separating lift were null-homotopic, the null homotopy would lift
to a map of the ball with the sphere going onto the lift, and one of the two sides would be compact
and free of the boundary.
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold unitInterval

namespace Canon.SphereTheorem

universe u v

variable {M : Type u} {X : Type v} {E : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : X → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ}

omit [IsPLManifold (𝓡∂ 3) M] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [FiniteDimensional ℝ E] in
/-- The zero set on a face with at most three vertices of an affine function without zeros at them
lies on a line. -/
theorem exists_line_of_face {t : Finset E} (ht : t ∈ K.faces) (hcard : t.card ≤ 3)
    (hP : ∀ v ∈ t, P v ≠ 0) :
    ∃ Q : Finset E, Q.card ≤ 2 ∧
      ∀ y ∈ convexHull ℝ (t : Set E), vertexMap K P y = 0 → y ∈ affineSpan ℝ (Q : Set E) := by
  classical
  by_cases hex : ∃ y ∈ convexHull ℝ (t : Set E), vertexMap K P y = 0
  swap
  · exact ⟨∅, by simp, fun y hy h0 ↦ absurd ⟨y, hy, h0⟩ hex⟩
  obtain ⟨y₀, hy₀, h0⟩ := hex
  obtain ⟨hb, -, hb1, -⟩ := bary_spec ht hy₀
  rw [vertexMap_eq_sum ht hy₀] at h0
  simp only [smul_eq_mul] at h0
  set pos := t.filter fun v ↦ 0 < P v
  set neg := t.filter fun v ↦ ¬ 0 < P v
  have hne : ∀ c : ℝ, c ≠ 0 → ∃ v ∈ t, 0 < c * P v := fun c hc ↦ by
    by_contra hall
    push Not at hall
    have hterm : ∀ v ∈ t, c * (bary K v y₀ * P v) ≤ 0 := fun v hv ↦ by
      nlinarith [hb v, hall v hv]
    have hsum : ∑ v ∈ t, c * (bary K v y₀ * P v) = 0 := by rw [← Finset.mul_sum, h0, mul_zero]
    have := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hsum
    have hzero : ∀ v ∈ t, bary K v y₀ = 0 := fun v hv ↦ by simpa [hc, hP v hv] using this v hv
    rw [Finset.sum_congr rfl hzero] at hb1
    simp at hb1
  obtain ⟨v₁, hv₁, hp₁⟩ := hne 1 one_ne_zero
  obtain ⟨v₂, hv₂, hp₂⟩ := hne (-1) (by norm_num)
  have hpos : pos.Nonempty := ⟨v₁, Finset.mem_filter.2 ⟨hv₁, by simpa using hp₁⟩⟩
  have hneg : neg.Nonempty :=
    ⟨v₂, Finset.mem_filter.2 ⟨hv₂, fun h ↦ by simp at hp₂; linarith⟩⟩
  obtain ⟨a, hat, ha⟩ : ∃ a ∈ t, ∀ v ∈ t, v ≠ a → P v / P a < 0 := by
    have hsum : pos.card + neg.card = t.card := Finset.card_filter_add_card_filter_not _
    have hp := hpos.card_pos
    have hn := hneg.card_pos
    have key : pos.card = 1 ∨ neg.card = 1 := by omega
    rcases key with h | h <;> obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    · have hat : a ∈ pos := ha ▸ Finset.mem_singleton_self a
      refine ⟨a, (Finset.mem_filter.1 hat).1, fun v hv hva ↦ div_neg_of_neg_of_pos ?_
        (Finset.mem_filter.1 hat).2⟩
      refine (hP v hv).lt_or_gt.resolve_right fun h ↦ hva ?_
      have hv' : v ∈ pos := Finset.mem_filter.2 ⟨hv, h⟩
      rwa [ha, Finset.mem_singleton] at hv'
    · have hat : a ∈ neg := ha ▸ Finset.mem_singleton_self a
      obtain ⟨hat, hna⟩ := Finset.mem_filter.1 hat
      refine ⟨a, hat, fun v hv hva ↦ div_neg_of_pos_of_neg ?_
        ((hP a hat).lt_or_gt.resolve_right hna)⟩
      by_contra h
      have hv' : v ∈ neg := Finset.mem_filter.2 ⟨hv, h⟩
      rw [ha, Finset.mem_singleton] at hv'
      exact hva hv'
  let q : E → E := fun v ↦ (1 - P v / P a)⁻¹ • (v - (P v / P a) • a)
  refine ⟨(t.erase a).image q, Finset.card_image_le.trans
    (by rw [Finset.card_erase_of_mem hat]; omega), fun y hy hy0 ↦ ?_⟩
  obtain ⟨hw, -, hw1, hwy⟩ := bary_spec ht hy
  rw [vertexMap_eq_sum ht hy] at hy0
  simp only [smul_eq_mul] at hy0
  rw [← Finset.add_sum_erase _ _ hat] at hy0 hw1 hwy
  have hk : ∀ v ∈ t.erase a, 0 < 1 - P v / P a := fun v hv ↦ by
    linarith [ha v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)]
  have hwa : bary K a y = -∑ v ∈ t.erase a, bary K v y * (P v / P a) := by
    rw [Finset.sum_congr rfl fun v _ ↦ (mul_div_assoc _ _ _).symm, ← Finset.sum_div,
      eq_neg_iff_add_eq_zero, ← mul_div_cancel_right₀ (bary K a y) (hP a hat), ← add_div, hy0,
      zero_div]
  refine convexHull_subset_affineSpan _ ?_
  have hy' : ∑ v ∈ t.erase a, (bary K v y * (1 - P v / P a)) • q v = y := by
    conv_rhs => rw [← hwy, hwa, neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mul_smul, smul_inv_smul₀ (hk v hv).ne', smul_sub, smul_smul]
  rw [← hy']
  refine (convex_convexHull ℝ _).sum_mem (fun v hv ↦ mul_nonneg (hw v) (hk v hv).le) ?_
    fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem q hv))
  rw [hwa] at hw1
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

omit [FiniteDimensional ℝ E] in
/-- Near a point over the interior of the polyhedron, coordinates continuous and injective on the
polyhedron give a chart of the covering. -/
theorem IsSeparatingSurface.exists_coordinateChart (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) {z : X} {y : E} (hy : y ∈ K.space \ plBoundary 3 K.space)
    (hyz : p z = ρ y) {U : Set E} (hU : IsOpen U) (hyU : y ∈ U) {c : E → Fin 3 → ℝ}
    (hc : ContinuousOn c (K.space ∩ U)) (hci : InjOn c (K.space ∩ U)) :
    ∃ φ : OpenPartialHomeomorph X (Fin 3 → ℝ), z ∈ φ.source ∧
      ∀ w ∈ φ.source, ∃ y' ∈ K.space ∩ U, ρ y' = p w ∧ φ w = c y' := by
  classical
  have : Nonempty E := ⟨0⟩
  have hK : IsCompact K.space := by
    unfold SimplicialComplex.space
    exact hS.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨χ₀, hχ₀⟩ : ρ y ∈ manifoldInterior 3 M := by
    have := disjoint_left.1 hS.interior_off_boundary (mem_image_of_mem ρ hy)
    rw [← manifoldBoundary_eq_boundary] at this
    exact not_not.1 this
  let χ := χ₀.transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hχ : χ.source = χ₀.source := rfl
  set O := (ρ '' (K.space \ plBoundary 3 K.space) \ ρ '' (K.space \ U)) ∩ χ.source
  have hO : IsOpen O := (hS.isOpen_interior.sdiff ((hK.diff hU).image_of_continuousOn
    (hS.isPLMapOn.1.mono sdiff_subset)).isClosed).inter χ.open_source
  have hyO : p z ∈ O := by
    refine ⟨⟨hyz ▸ mem_image_of_mem ρ hy, ?_⟩, hyz ▸ hχ ▸ hχ₀⟩
    rintro ⟨y', hy', he⟩
    exact hy'.2 ((hS.injOn hy'.1 hy.1 (he.trans hyz)).symm ▸ hyU)
  let r := Function.invFunOn ρ K.space
  have hr : ∀ m ∈ O, r m ∈ K.space ∩ U ∧ ρ (r m) = m := fun m hm ↦ by
    obtain ⟨y', hy', rfl⟩ := hm.1.1
    rw [show r (ρ y') = y' from hS.injOn.leftInvOn_invFunOn hy'.1]
    exact ⟨⟨hy'.1, by_contra fun hU' ↦ hm.1.2 ⟨y', ⟨hy'.1, hU'⟩, rfl⟩⟩, rfl⟩
  have hcr : ContinuousOn (c ∘ r) O := hc.comp ((continuousOn_invFunOn hK hS.isPLMapOn.1
    hS.injOn).mono fun m hm ↦ image_mono sdiff_subset hm.1.1) fun m hm ↦ (hr m hm).1
  have hcri : InjOn (c ∘ r) O := fun a ha b hb he ↦ by
    rw [← (hr a ha).2, ← (hr b hb).2, hci (hr a ha).1 (hr b hb).1 he]
  have hopen : ∀ V ⊆ O, IsOpen V → IsOpen ((c ∘ r) '' V) := fun V hVO hV ↦ by
    have hVs : V ⊆ χ.source := hVO.trans inter_subset_right
    have e : (c ∘ r) '' V = (c ∘ r ∘ χ.symm) '' (χ '' V) := by
      rw [← image_comp]
      exact image_congr fun m hm ↦ by simp [χ.left_inv (hVs hm)]
    rw [e]
    refine isOpen_image_of_continuousOn_injOn (χ.isOpen_image_of_subset_source hV hVs)
      ((hcr.mono hVO).comp (χ.continuousOn_symm.mono ?_) ?_) ?_
    · exact (image_mono hVs).trans χ.image_source_eq_target.subset
    · rintro _ ⟨m, hm, rfl⟩
      rwa [χ.left_inv (hVs hm)]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
      simp only [Function.comp_apply, χ.left_inv (hVs ha), χ.left_inv (hVs hb)] at he
      rw [hcri (hVO ha) (hVO hb) he]
  obtain ⟨e, hez, rfl⟩ := hp.isLocalHomeomorph z
  have : Nonempty X := ⟨z⟩
  set W := e.source ∩ e ⁻¹' O
  have hW : IsOpen W := e.isOpen_inter_preimage hO
  have hψc : ContinuousOn ((c ∘ r) ∘ e) W :=
    hcr.comp (e.continuousOn.mono inter_subset_left) fun w hw ↦ hw.2
  have hψi : InjOn ((c ∘ r) ∘ e) W := hcri.comp (e.injOn.mono inter_subset_left) fun w hw ↦ hw.2
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hψi.toPartialEquiv hψc
    (fun V hV ↦ ?_) hW, ⟨hez, hyO⟩, fun w hw ↦ ⟨r (e w), (hr _ hw.2).1, (hr _ hw.2).2, rfl⟩⟩
  rw [show hψi.toPartialEquiv.source.domRestrict hψi.toPartialEquiv '' V =
    (c ∘ r) '' (e '' (Subtype.val '' V)) from by
      rw [← image_comp, ← image_comp]; rfl]
  have hsub : Subtype.val '' V ⊆ W := Subtype.coe_image_subset _ _
  exact hopen _ (image_subset_iff.2 fun w hw ↦ (hsub hw).2)
    (e.isOpen_image_of_subset_source (hW.isOpenMap_subtype_val V hV) (hsub.trans inter_subset_left))

/-- A point of the lift inside a tetrahedron is flat: there is a chart in which the sign of the
function is that of the first coordinate. -/
theorem IsSeparatingSurface.exists_flat_chart (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) {z : X} (hz : h z = 0)
    (hskel : p z ∉ ρ '' ⋃ t ∈ {t ∈ K.faces | t.card ≤ 3}, convexHull ℝ (t : Set E)) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), z ∈ φ.source ∧
      ∀ w ∈ φ.source, SignType.sign (h w) = SignType.sign (φ w 0) := by
  classical
  obtain ⟨y, hyS, hyz⟩ := hS.image_zero.subset (mem_image_of_mem p hz)
  obtain ⟨U₀, -, hSU⟩ := hS.exists_isOpen
  obtain ⟨-, hyK, hy0⟩ := hSU.subset hyS
  obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyK
  obtain ⟨U', f, hf, hyU'⟩ := hS.manifold y hyK
  have hcard : s.card = 4 := by
    refine le_antisymm (card_le hS.finite hf hys hyU' hs subset_rfl) ?_
    by_contra hlt
    exact hskel (hyz ▸ mem_image_of_mem ρ (mem_biUnion
      (show s ∈ {t ∈ K.faces | t.card ≤ 3} from ⟨hs, by omega⟩)
      (openFace_subset_convexHull s hys)))
  obtain ⟨U, hU, hyU, hUt⟩ := exists_star_nhds hS.finite hs hys
  have hUs : ∀ y' ∈ K.space ∩ U, y' ∈ openFace s := fun y' hy' ↦ by
    obtain ⟨t, ht, hst, hyt⟩ := hUt y' hy'
    rwa [Finset.eq_of_subset_of_card_le hst
      (hcard ▸ card_le hS.finite hf hys hyU' ht hst)]
  obtain ⟨π, hπ, Ω, hΩ, hΩs⟩ := exists_openFace_param (m := 3) (K.indep hs) hcard
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) P
  have hval : ∀ y' ∈ openFace s, vertexMap K P y' = g y' := fun y' hy' ↦
    vertexMap_eq_affine hs (openFace_subset_convexHull s hy') hg
  set A₀ := g.comp π
  obtain ⟨i, hi⟩ : ∃ i, A₀.contLinear (Pi.single i (1 : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hlin : ∀ a, A₀.contLinear a = 0 := fun a ↦ by
      rw [pi_eq_sum_univ' a, map_sum]
      simp [hall]
    have hzero : ∀ y' ∈ openFace s, g y' = 0 := fun y' hy' ↦ by
      obtain ⟨a, -, rfl⟩ := hΩs.superset hy'
      obtain ⟨a₀, -, ha₀⟩ := hΩs.superset hys
      have e1 := congrFun A₀.decomp a
      have e2 := congrFun A₀.decomp a₀
      simp only [Pi.add_apply, hlin, zero_add] at e1 e2
      calc g (π a) = A₀ a := rfl
        _ = A₀ a₀ := e1.trans e2.symm
        _ = g y := congrArg g ha₀
        _ = 0 := (hval y hys).symm.trans hy0
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine hS.ne_zero s hs v hv ?_
    have hcl : v ∈ closure (openFace s) := mem_closure_of_tendsto
      (f := fun a : ℝ ↦ a • y + (1 - a) • v) (b := 𝓝[>] 0)
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((show Continuous fun a : ℝ ↦ a • y + (1 - a) • v by fun_prop).tendsto' 0 _ (by simp)))
      (by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
        rw [add_comm]
        exact combo_mem_openFace (subset_convexHull ℝ _ hv) hys ha.1 ha.2)
    rw [← hg v hv]
    exact closure_minimal (fun y' hy' ↦ hzero y' hy') (isClosed_eq g.continuous continuous_const)
      hcl
  let c : E → Fin 3 → ℝ := fun x k ↦ if k = 0 then g x else r x (Equiv.swap 0 i k)
  have hcc : Continuous c := continuous_pi fun k ↦ by
    by_cases hk : k = 0
    · simpa [c, hk] using g.continuous
    · simpa [c, hk, Function.comp_def] using
        (continuous_apply (Equiv.swap 0 i k)).comp r.continuous
  have hci : InjOn c (K.space ∩ U) := fun x hx x' hx' he ↦ by
    obtain ⟨a, -, rfl⟩ := hΩs.superset (hUs x hx)
    obtain ⟨b, -, rfl⟩ := hΩs.superset (hUs x' hx')
    have hab : ∀ j, j ≠ i → a j = b j := fun j hj ↦ by
      have hne : Equiv.swap 0 i j ≠ 0 := fun h ↦
        hj (by simpa using congrArg (Equiv.swap 0 i) h)
      simpa [c, hne, hr] using congrFun he (Equiv.swap 0 i j)
    have hdiff : a - b = (a i - b i) • Pi.single i (1 : ℝ) := funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj, hab j hj]
    have hA : A₀ a = A₀ b := by simpa [c, A₀] using congrFun he 0
    rw [congrFun A₀.decomp a, congrFun A₀.decomp b, Pi.add_apply, Pi.add_apply,
      Function.const_apply, Function.const_apply, add_left_inj,
      ← sub_eq_zero, ← map_sub, hdiff, map_smul, smul_eq_mul, mul_eq_zero] at hA
    have h0 := hA.resolve_right hi
    rw [h0, zero_smul, sub_eq_zero] at hdiff
    rw [hdiff]
  obtain ⟨φ, hφz, hφ⟩ := hS.exists_coordinateChart hp
    ⟨hyK, disjoint_left.1 hS.subset_interior hyS⟩ hyz.symm hU hyU hcc.continuousOn hci
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (hS.sign_eq z hz)
  refine ⟨(φ.restrOpen V hVo).transHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.symm,
    ⟨hφz, hzV⟩, fun w hw ↦ ?_⟩
  obtain ⟨y', hy', hρ, hc⟩ := hφ w hw.1
  rw [hV hw.2 y' hy'.1 hρ, hval y' (hUs y' hy')]
  show _ = SignType.sign (φ w 0)
  rw [hc]
  simp [c]

omit [FiniteDimensional ℝ E] in
/-- Near the lift, its part over the faces of at most three vertices lies on finitely many lines of
a chart of the covering. -/
theorem IsSeparatingSurface.exists_chart_lines (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) {z : X} (hz : h z = 0) :
    ∃ (φ : OpenPartialHomeomorph X (Fin 3 → ℝ)) (Qs : Set (Finset (Fin 3 → ℝ))),
      z ∈ φ.source ∧ Qs.Finite ∧ (∀ Q ∈ Qs, Q.card ≤ 2) ∧
      ∀ w ∈ φ.source, h w = 0 →
        p w ∈ ρ '' (⋃ t ∈ {t ∈ K.faces | t.card ≤ 3}, convexHull ℝ (t : Set E)) →
        φ w ∈ ⋃ Q ∈ Qs, (affineSpan ℝ (Q : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  classical
  obtain ⟨y, hyS, hyz⟩ := hS.image_zero.subset (mem_image_of_mem p hz)
  obtain ⟨U₀, -, hSU⟩ := hS.exists_isOpen
  have hSK : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ (hSU.subset hy).2
  obtain ⟨U, f, hf, hyU⟩ := hS.manifold y (hSK y hyS).1
  obtain ⟨N, hN, A, hA, hNA⟩ := hf.isPiecewiseAffineOn.2 y ⟨(hSK y hyS).1, hyU⟩
  obtain ⟨O, hO, hyO, hON⟩ := mem_nhdsWithin.1 hN
  obtain ⟨φ, hφz, hφ⟩ := hS.exists_coordinateChart hp
    ⟨(hSK y hyS).1, disjoint_left.1 hS.subset_interior hyS⟩ hyz.symm (hf.isOpen.inter hO)
    ⟨hyU, hyO⟩ (hf.continuousOn.mono (inter_subset_inter_right _ inter_subset_left))
    (hf.injOn.mono (inter_subset_inter_right _ inter_subset_left))
  have hQ : ∀ t : {t : Finset E // t ∈ K.faces ∧ t.card ≤ 3}, ∃ Q : Finset E, Q.card ≤ 2 ∧
      ∀ y ∈ convexHull ℝ (t.1 : Set E), vertexMap K P y = 0 → y ∈ affineSpan ℝ (Q : Set E) :=
    fun t ↦ exists_line_of_face t.2.1 t.2.2 (hS.ne_zero _ t.2.1)
  choose Q hQc hQ using hQ
  have : Finite {t : Finset E // t ∈ K.faces ∧ t.card ≤ 3} :=
    (hS.finite.sep _).to_subtype
  refine ⟨φ, image2 (fun (g : E →ᴬ[ℝ] (Fin 3 → ℝ)) t ↦ (Q t).image g) A univ, hφz,
    hA.image2 _ finite_univ, ?_, fun w hw hw0 hwG ↦ ?_⟩
  · rintro _ ⟨g, -, t, -, rfl⟩
    exact Finset.card_image_le.trans (hQc t)
  obtain ⟨y', hy', hρ, hφw⟩ := hφ w hw
  obtain ⟨y₁, hy₁, hy₁w⟩ := hS.image_zero.subset (mem_image_of_mem p hw0)
  obtain rfl : y' = y₁ := hS.injOn hy'.1 (hSK y₁ hy₁).1 (hρ.trans hy₁w.symm)
  obtain ⟨y₂, hy₂, hy₂w⟩ := hwG
  obtain ⟨t, ht, hy₂t⟩ := mem_iUnion₂.1 hy₂
  obtain rfl : y' = y₂ :=
    hS.injOn hy'.1 (K.convexHull_subset_space ht.1 hy₂t) (hρ.trans hy₂w.symm)
  obtain ⟨g, hg, hfg⟩ := hNA y' (hON ⟨hy'.2.2, hy'.1, hy'.2.1⟩)
  refine mem_biUnion (mem_image2_of_mem hg (mem_univ ⟨t, ht⟩)) ?_
  rw [hφw, hfg, Finset.coe_image]
  exact (congrArg SetLike.coe (AffineSubspace.map_span g.toAffineMap _)).subset
    ⟨y', hQ ⟨t, ht⟩ y' hy₂t (hSK y' hy₁).2, rfl⟩

/-- A map of the sphere onto a surface with a separating lift is not null-homotopic. -/
theorem IsSeparatingSurface.not_nullhomotopic (hS : IsSeparatingSurface p K ρ P S h)
    (hp : IsCoveringMap p) [SimplyConnectedSpace X] {g : C(plSphere 2, M)}
    (hinj : Function.Injective g) (hg : range g = ρ '' S) : ¬ g.Nullhomotopic := by
  classical
  rintro ⟨m, ⟨H⟩⟩
  let E₃ := EuclideanSpace ℝ (Fin 3)
  -- the null homotopy as a map of the round ball
  have hpl : ∀ x : Fin 3 → ℝ, x ∈ plSphere 2 ↔ ‖x‖ = 1 := fun x ↦ by
    constructor
    · rintro ⟨hx, i, hi⟩
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hx) (hi ▸ norm_le_pi_norm x i)
    · intro hx
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖) Finset.univ_nonempty
      refine ⟨fun j ↦ hx ▸ norm_le_pi_norm x j, i, le_antisymm (hx ▸ norm_le_pi_norm x i) ?_⟩
      exact hx ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hi j (Finset.mem_univ j)
  have hne : ∀ t : sphere (0 : E₃) 1, ‖(t : E₃).ofLp‖ ≠ 0 := fun t ↦ norm_ne_zero_iff.2 fun h ↦ by
    have : (t : E₃) = 0 := by rw [← WithLp.toLp_ofLp (p := 2) (t : E₃), h]; rfl
    simpa [this] using mem_sphere_zero_iff_norm.1 t.2
  let q : C(sphere (0 : E₃) 1, plSphere 2) :=
    ⟨fun t ↦ ⟨‖(t : E₃).ofLp‖⁻¹ • (t : E₃).ofLp, (hpl _).2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne t)])⟩,
      Continuous.subtype_mk (((continuous_norm.comp ((PiLp.continuous_ofLp 2 _).comp
        continuous_subtype_val)).inv₀ hne).smul ((PiLp.continuous_ofLp 2 _).comp
        continuous_subtype_val)) _⟩
  have hqb : Function.Bijective q := by
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · have hab' : ‖(a : E₃).ofLp‖⁻¹ • (a : E₃) = ‖(b : E₃).ofLp‖⁻¹ • (b : E₃) := by
        have := congrArg (WithLp.toLp 2) (congrArg Subtype.val hab)
        simpa [q] using this
      have hn := congrArg norm hab'
      simp only [norm_smul, mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2,
        norm_inv, norm_norm, mul_one, inv_inj] at hn
      rw [hn] at hab'
      exact smul_right_injective E₃ (inv_ne_zero (hne b)) hab'
    · have hx0 : ‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖ ≠ 0 := fun h ↦ by
        have := (hpl x).1 x.2
        rw [norm_eq_zero] at h
        rw [show (x : Fin 3 → ℝ) = 0 from by simpa using h] at this
        simp at this
      refine ⟨⟨‖WithLp.toLp 2 (x : Fin 3 → ℝ)‖⁻¹ • WithLp.toLp 2 (x : Fin 3 → ℝ), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]⟩,
        Subtype.ext ?_⟩
      simp only [q, ContinuousMap.coe_mk, WithLp.ofLp_smul, norm_smul, norm_inv, norm_norm,
        (hpl x).1 x.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hx0, one_smul]
  let π : C(I × sphere (0 : E₃) 1, closedBall (0 : E₃) 1) :=
    ⟨fun a ↦ ⟨(1 - (a.1 : ℝ)) • (a.2 : E₃), by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 a.2.2, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 a.1.2.2)]
      linarith [a.1.2.1]⟩, by fun_prop⟩
  obtain ⟨t₀, ht₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E₃))).2 (zero_le_one' ℝ)
  have hπs : Function.Surjective π := fun ⟨v, hv⟩ ↦ by
    by_cases hv0 : v = 0
    · exact ⟨(1, ⟨t₀, ht₀⟩), Subtype.ext (by simp [π, hv0])⟩
    · refine ⟨(⟨1 - ‖v‖, sub_nonneg.2 (mem_closedBall_zero_iff.1 hv), by simp⟩,
        ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩), Subtype.ext ?_⟩
      simp [π, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0)]
  have hπq : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  let Hq : C(I × sphere (0 : E₃) 1, M) :=
    H.toContinuousMap.comp ⟨fun a ↦ (a.1, q a.2), by fun_prop⟩
  have hfact : Function.FactorsThrough Hq π := fun a b hab ↦ by
    have hab' : (1 - (a.1 : ℝ)) • (a.2 : E₃) = (1 - (b.1 : ℝ)) • (b.2 : E₃) :=
      congrArg Subtype.val hab
    have hn := congrArg norm hab'
    simp only [norm_smul, mem_sphere_zero_iff_norm.1 a.2.2, mem_sphere_zero_iff_norm.1 b.2.2,
      mul_one, Real.norm_of_nonneg (sub_nonneg.2 a.1.2.2),
      Real.norm_of_nonneg (sub_nonneg.2 b.1.2.2)] at hn
    have h1 : a.1 = b.1 := Subtype.ext (by linarith)
    by_cases ha : a.1 = 1
    · show H (a.1, q a.2) = H (b.1, q b.2)
      rw [← h1, ha, H.apply_one, H.apply_one]
      rfl
    · have ha' : (1 : ℝ) - (a.1 : ℝ) ≠ 0 := sub_ne_zero.2 fun h ↦ ha (Subtype.ext h.symm)
      rw [← h1] at hab'
      rw [show a = b from Prod.ext h1 (Subtype.ext (smul_right_injective E₃ ha' hab'))]
  let F₀ : C(closedBall (0 : E₃) 1, M) := hπq.lift Hq hfact
  have hF₀ : ∀ t : sphere (0 : E₃) 1,
      F₀ ⟨t, sphere_subset_closedBall t.2⟩ = g (q t) := fun t ↦ by
    rw [show (⟨(t : E₃), sphere_subset_closedBall t.2⟩ : closedBall (0 : E₃) 1) = π (0, t) from
      Subtype.ext (by simp [π])]
    exact (DFunLike.congr_fun (hπq.lift_comp Hq hfact) (0, t)).trans (H.apply_zero _)
  -- its lift
  have : T2Space M := IsPLManifold.toT2Space (𝓡∂ 3)
  have : SecondCountableTopology M := IsPLManifold.toSecondCountableTopology (𝓡∂ 3)
  have hball : Convex ℝ (closedBall (0 : E₃) 1) := convex_closedBall _ _
  have := hball.contractibleSpace ⟨0, by simp⟩
  have := hball.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀, hz₀p⟩ :=
    (hS.image_zero.trans hg.symm).superset (mem_range_self (q ⟨t₀, ht₀⟩))
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts F₀
    ⟨t₀, sphere_subset_closedBall ht₀⟩ z₀ (hz₀p.trans (hF₀ ⟨t₀, ht₀⟩).symm)
  let Fs : C(sphere (0 : E₃) 1, X) :=
    F.comp ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  have hFs : ∀ t, p (Fs t) = g (q t) := fun t ↦ (congrFun hF _).trans (hF₀ t)
  have hFsi : Function.Injective Fs := fun a b hab ↦
    hqb.1 (hinj (by rw [← hFs a, ← hFs b, hab]))
  obtain ⟨U₀, -, hSU⟩ := hS.exists_isOpen
  have hSK : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ (hSU.subset hy).2
  have hopen : ∀ z, h z = 0 → ∀ᶠ w in 𝓝 z, p w ∈ ρ '' S → h w = 0 := fun z hz ↦
    (hS.sign_eq z hz).mono fun w hw ⟨y, hy, hyw⟩ ↦ sign_eq_zero_iff.1 <| by
      rw [hw y (hSK y hy).1 hyw, (hSK y hy).2, sign_zero]
  have hsub : ∀ t, h (Fs t) = 0 := by
    have := Subtype.preconnectedSpace (isConnected_sphere (E := E₃)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
    have hcl : IsClopen {t | h (Fs t) = 0} :=
      ⟨isClosed_eq (hS.continuous.comp Fs.continuous) continuous_const,
        isOpen_iff_mem_nhds.2 fun t ht ↦ (Fs.continuous.continuousAt.eventually
          (hopen _ ht)).mono fun t' h' ↦ h' (hg ▸ hFs t' ▸ mem_range_self _)⟩
    exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨⟨t₀, ht₀⟩, by
      show h (F _) = 0
      exact (congrArg h hF0).trans hz₀⟩)
  have hzero : range Fs = {z | h z = 0} := by
    refine Subset.antisymm (range_subset_iff.2 hsub) ?_
    have := Subtype.preconnectedSpace hS.isConnected_zero.isPreconnected
    have hcl : IsClopen ((Subtype.val : {z | h z = 0} → X) ⁻¹' range Fs) := by
      have := t2Space_of_isCoveringMap hp
      refine ⟨(isCompact_range Fs.continuous).isClosed.preimage continuous_subtype_val,
        isOpen_iff_mem_nhds.2 ?_⟩
      rintro ⟨z, hz⟩ ⟨t, (rfl : Fs t = z)⟩
      obtain ⟨e, hez, he⟩ := hp.isLocalHomeomorph (Fs t)
      set T := {t' | Fs t' ∉ e.source}
      have hT : IsCompact T := (e.open_source.preimage Fs.continuous).isClosed_compl.isCompact
      have hW : (e.source ∩ p ⁻¹' ((fun t' ↦ g (q t')) '' T)ᶜ) ∈ 𝓝 (Fs t) := by
        refine inter_mem (e.open_source.mem_nhds hez) (((hT.image (by fun_prop)).isClosed
          |>.isOpen_compl.preimage hp.continuous).mem_nhds ?_)
        rintro ⟨t', ht', he'⟩
        exact ht' (hqb.1 (hinj (he'.trans (hFs t))) ▸ hez)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hW] with w hw
      obtain ⟨x, hx⟩ := hg.superset (hS.image_zero.subset (mem_image_of_mem p w.2))
      obtain ⟨t', rfl⟩ := hqb.2 x
      have ht' : Fs t' ∈ e.source := by_contra fun h ↦ hw.2 ⟨t', h, hx⟩
      exact ⟨t', e.injOn ht' hw.1 (by rw [← he, hFs, hx])⟩
    intro z hz
    exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨⟨_, hsub ⟨t₀, ht₀⟩⟩, ⟨_, rfl⟩⟩) ⟨z, hz⟩
  -- the sides
  have := t2Space_of_isCoveringMap hp
  have := secondCountableTopology_of_isCoveringMap hp
  have := small_of_secondCountableTopology (X := X)
  have hX : IsTopologicalManifoldWithBoundary 3 X := ⟨inferInstance, inferInstance, fun w ↦ by
    obtain ⟨e, hew, he⟩ := hp.isLocalHomeomorph w
    exact ⟨e.trans (chartAt (EuclideanHalfSpace 3) (e w)),
      hew, mem_chart_source (EuclideanHalfSpace 3) (e w)⟩⟩
  have hbd : ∀ z, z ∈ manifoldBoundary 3 X ↔ p z ∈ (𝓡∂ 3).boundary M := fun z ↦ by
    obtain ⟨e, hez, he⟩ := hp.isLocalHomeomorph z
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hez, manifoldBoundary_eq_boundary, he]
  set G := {z | h z = 0} ∩
    p ⁻¹' (ρ '' ⋃ t ∈ {t ∈ K.faces | t.card ≤ 3}, convexHull ℝ (t : Set E))
  have hD : ∀ Qs : Set (Finset (Fin 3 → ℝ)), Qs.Finite → (∀ Q ∈ Qs, Q.card ≤ 2) →
      interior (⋃ Q ∈ Qs, (affineSpan ℝ (Q : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) = ∅ :=
    fun Qs hQs hc ↦ interior_biUnion_eq_empty hQs
      (fun Q _ ↦ AffineSubspace.closed_of_finiteDimensional _)
      fun Q hQ ↦ interior_affineSpan_eq_empty Q ((hc Q hQ).trans (by norm_num))
  have hGint : interior G = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨φ, Qs, hφz, hQs, hc, hφ⟩ := hS.exists_chart_lines hp (interior_subset hz).1
    have := interior_maximal (s := ⋃ Q ∈ Qs, (affineSpan ℝ (Q : Set (Fin 3 → ℝ)) :
        Set (Fin 3 → ℝ))) (image_subset_iff.2 fun w hw ↦
      hφ w hw.1 (interior_subset hw.2).1 (interior_subset hw.2).2)
      (φ.isOpen_image_of_subset_source (φ.open_source.inter _root_.isOpen_interior)
        inter_subset_left)
      (mem_image_of_mem φ (show z ∈ φ.source ∩ interior G from ⟨hφz, hz⟩))
    rw [hD Qs hQs hc] at this
    exact this
  have hGloc : ∀ z ∈ G, ∃ B, IsOpen B ∧ z ∈ B ∧ IsPreconnected (B \ G) := fun z hz ↦ by
    obtain ⟨φ, Qs, hφz, hQs, hc, hφ⟩ := hS.exists_chart_lines hp hz.1
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hφz)
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ z) ε, φ.isOpen_inter_preimage isOpen_ball,
      ⟨hφz, mem_ball_self hε⟩, ?_⟩
    have himg : (φ.source ∩ φ ⁻¹' ball (φ z) ε) \ G =
        φ.symm '' (ball (φ z) ε \ φ '' (φ.source ∩ G)) := by
      ext w
      constructor
      · rintro ⟨⟨hw, hwb⟩, hwG⟩
        refine ⟨φ w, ⟨hwb, ?_⟩, φ.left_inv hw⟩
        rintro ⟨w', ⟨hw', hw'G⟩, he⟩
        exact hwG (φ.injOn hw' hw he ▸ hw'G)
      · rintro ⟨a, ⟨hab, haG⟩, rfl⟩
        have hat := hεt hab
        refine ⟨⟨φ.map_target hat, ?_⟩, fun h' ↦ haG ⟨_, ⟨φ.map_target hat, h'⟩, φ.right_inv hat⟩⟩
        simpa [φ.right_inv hat] using hab
    rw [himg]
    refine IsPreconnected.image ?_ _ (φ.continuousOn_symm.mono (sdiff_subset.trans hεt))
    refine (isPreconnected_diff_affineSpan (convex_ball _ _)
      (by rw [isOpen_ball.interior_eq]; exact ⟨φ z, mem_ball_self hε⟩) hQs
      fun Q hQ ↦ Nat.succ_le_succ (hc Q hQ)).subset_closure ?_ ?_
    · refine fun a ha ↦ ⟨ha.1, ?_⟩
      rintro ⟨w, ⟨hw, hwG⟩, rfl⟩
      exact ha.2 (hφ w hw hwG.1 hwG.2)
    · refine sdiff_subset.trans (subset_trans ?_
        (closure_mono (show ball (φ z) ε ∩ _ᶜ ⊆ ball (φ z) ε \ _ from subset_rfl)))
      exact (interior_eq_empty_iff_dense_compl.1 (hD Qs hQs hc)).open_subset_closure_inter
        isOpen_ball
  rcases exists_side_of_ball hX F hS.continuous
    (by rw [← hzero]; ext w; constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v.1, hv⟩, rfl⟩
        · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, sphere_subset_closedBall t.2⟩, t.2, rfl⟩)
    (fun a ha b hb hab ↦ Subtype.ext (congrArg Subtype.val
      (hFsi (a₁ := ⟨a.1, ha⟩) (a₂ := ⟨b.1, hb⟩) hab) :))
    (G := G) inter_subset_left
    ((isClosed_eq hS.continuous continuous_const).inter
      ((((hS.finite.sep _).isCompact_biUnion fun t _ ↦
        t.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn (hS.isPLMapOn.1.mono
          (iUnion₂_subset fun t ht ↦ K.convexHull_subset_space ht.1))).isClosed.preimage
            hp.continuous))
    hGint hGloc (fun z hz hzG ↦ hS.exists_flat_chart hp hz fun h' ↦ hzG ⟨hz, h'⟩) with
    ⟨hc, hoff⟩ | ⟨hc, hoff⟩
  all_goals
    obtain ⟨z, hz, hzb⟩ := (by first | exact hS.large_pos hc | exact hS.large_neg hc)
    rcases hz.lt_or_eq with hlt | heq
    · exact hoff z hlt ((hbd z).2 hzb)
    · obtain ⟨y, hy, hyz⟩ := hS.image_zero.subset
        (mem_image_of_mem p (show h z = 0 by first | exact heq | exact heq.symm))
      exact disjoint_left.1 hS.interior_off_boundary (hyz ▸ mem_image_of_mem ρ
        ⟨(hSK y hy).1, disjoint_left.1 hS.subset_interior hy⟩) hzb

end Canon.SphereTheorem
