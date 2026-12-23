import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Topology.CircleMapExtension

/-!
# Sections of a Seifert fibration off finitely many points

Over the regular part of the space of fibres the projection is a circle bundle.  In the trivial
bundle over a disc a section is a circle valued map of the plane, so a section given near some
finite set extends to all of a compact space of fibres off a larger finite set, and the singular
points can be moved within the regular part.

* `Manifold3.SeifertFibration.IsSectionOn`: a section on `U` off the finite set `F`.
* `Manifold3.SeifertFibration.exists_isSectionOn_univ`: a section with given models near a finite
  set and with at most one further singular point.
-/

open Set Filter Topology Metric
open Jordan (dir)

namespace Manifold3

/-- The point of the tube of type `(p, q)` over `v` on the curve of degrees `(a, c)` around the
core. -/
noncomputable def tubeSectionPoint (q : ℕ) (a c : ℤ) (v : ℂ) : ℂ × Circle :=
  (((‖v‖ ^ (q : ℝ)⁻¹ : ℝ) : ℂ) * ((dir v ^ a : Circle) : ℂ), dir v ^ c)

/-- The curve of degrees `(a, c)` with `a q - c p = 1` lies over the identity. -/
theorem tubeProj_tubeSectionPoint {p a c : ℤ} {q : ℕ} (hq : q ≠ 0) (hdet : a * q - c * p = 1)
    {v : ℂ} (hv : v ≠ 0) : tubeProj p q (tubeSectionPoint q a c v) = v := by
  rw [tubeProj, tubeSectionPoint, mul_pow, ← Complex.ofReal_pow,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hq, ← Circle.coe_pow, mul_assoc, ← Circle.coe_mul,
    ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
    show a * q + c * -p = 1 by linear_combination hdet, zpow_one, Jordan.norm_mul_dir hv]

/-- The curve is continuous off the centre. -/
theorem continuousOn_tubeSectionPoint {q : ℕ} {a c : ℤ} :
    ContinuousOn (tubeSectionPoint q a c) {0}ᶜ :=
  (((Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ =>
      Or.inr (by positivity))).continuousOn).mul ((continuous_circleCoe :
      Continuous fun u : Circle => (u : ℂ)).comp_continuousOn
    ((continuous_zpow a).comp_continuousOn Jordan.continuousOn_dir))).prodMk
    ((continuous_zpow c).comp_continuousOn Jordan.continuousOn_dir)

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- A section of the projection to the space of fibres on the set `U` off the finite set `F`. -/
structure SeifertFibration.IsSectionOn (U F : Set (Quotient S.fibres))
    (s : Quotient S.fibres → M) : Prop where
  /-- The singular set is finite. -/
  finite : F.Finite
  /-- The section is continuous. -/
  continuousOn : ContinuousOn s (U \ F)
  /-- It is a right inverse of the projection. -/
  fibreMk_eq : ∀ b ∈ U \ F, S.fibreMk (s b) = b

/-- A disc of regular fibres: a chart of the space of fibres and a tube of type `(0, 1)` over
it. -/
structure SeifertFibration.IsRegularDisc (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres) :
    Prop where
  /-- The tube. -/
  isTube : S.IsTube 0 1 φ
  /-- The chart. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- The tube lies over the chart. -/
  fibreMk_eq : ∀ a, S.fibreMk (φ a) = j a.1

/-- Every regular point is the centre of a disc of regular fibres in a given neighbourhood. -/
theorem SeifertFibration.exists_isRegularDisc {b : Quotient S.fibres} (hb : b ∈ S.regularPart)
    {U : Set (Quotient S.fibres)} (hU : U ∈ 𝓝 b) :
    ∃ φ j, S.IsRegularDisc φ j ∧ j 0 = b ∧ range j ⊆ U := by
  obtain ⟨φ, hφ, hbφ⟩ := hb
  obtain ⟨c, hc, hcφ, hcr⟩ := hφ.exists_chart
  have hcφ' : ∀ a, S.fibreMk (φ a) = c a.1 := fun a => by
    rw [← hcφ a]
    simp [tubeProj]
  obtain ⟨z, rfl⟩ : b ∈ range c := by
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hbφ
    exact ⟨a.1, (hcφ' a).symm⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨φ ∘ Prod.map (discMap z r) id, c ∘ discMap z r,
    ⟨⟨hφ.isOpenEmbedding.comp ((isOpenEmbedding_discMap z hr).prodMap IsOpenEmbedding.id),
      hφ.isCoprime, hφ.ne_zero, fun a x => ?_⟩, hc.comp (isOpenEmbedding_discMap z hr),
      fun a => hcφ' _⟩, by simp [discMap_zero], ?_⟩
  · simp [hφ.rel_iff, tubeAct, Prod.map]
  · rintro _ ⟨v, rfl⟩
    exact hsub (discMap_mem_ball z hr v)

variable {S}

/-- The image of a disc of regular fibres is regular. -/
theorem SeifertFibration.IsRegularDisc.range_subset {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsRegularDisc φ j) : range j ⊆ S.regularPart := by
  rintro _ ⟨v, rfl⟩
  exact ⟨φ, h.isTube, φ (v, 1), mem_range_self _, h.fibreMk_eq _⟩

/-- A section read in a disc of regular fibres. -/
theorem SeifertFibration.IsRegularDisc.exists_coord {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsRegularDisc φ j) {U F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn U F s) :
    ∃ g : ℂ → Circle, ContinuousOn g (j ⁻¹' (U \ F)) ∧
      ∀ v ∈ j ⁻¹' (U \ F), φ (v, g v) = s (j v) := by
  let e := h.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ
  have hmem : ∀ v ∈ j ⁻¹' (U \ F), ∃ a, φ a = s (j v) ∧ a.1 = v := by
    intro v hv
    obtain ⟨θ, hθ⟩ := (h.isTube.rel_iff (v, 1) (s (j v))).1 (S.fibreMk_eq_iff.1
      ((h.fibreMk_eq _).trans (hs.fibreMk_eq _ hv).symm))
    exact ⟨_, hθ.symm, by simp [tubeAct]⟩
  refine ⟨fun v => (e.symm (s (j v))).2, ?_, fun v hv => ?_⟩
  · refine continuous_snd.comp_continuousOn (e.continuousOn_symm.comp
      (hs.continuousOn.comp h.isOpenEmbedding.continuous.continuousOn fun v hv => hv)
        fun v hv => ?_)
    obtain ⟨a, ha, -⟩ := hmem v hv
    exact ⟨a, by simpa [e] using ha⟩
  · obtain ⟨a, ha, ha1⟩ := hmem v hv
    have he : e.symm (s (j v)) = a := by
      rw [← ha]
      exact h.isTube.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    simp only [he]
    rw [show (v, a.2) = a from Prod.ext ha1.symm rfl, ha]

/-- A section and a section over an open set in a disc of regular fibres that agree where both
are defined give one on the union. -/
theorem SeifertFibration.IsRegularDisc.exists_glue {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsRegularDisc φ j) {U F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hU : IsOpen U) (hs : S.IsSectionOn U F s) {O F₀ : Set ℂ}
    (hO : IsOpen O) (hF₀ : F₀.Finite) {G : ℂ → Circle} (hG : ContinuousOn G (O \ F₀))
    (heq : ∀ v ∈ O \ F₀, j v ∈ U \ F → φ (v, G v) = s (j v)) :
    ∃ s', S.IsSectionOn (U ∪ j '' O) (F ∪ j '' F₀) s' ∧ EqOn s' s (U \ (F ∪ j '' F₀)) ∧
      ∀ v ∈ O, s' (j v) = φ (v, G v) := by
  classical
  let e := h.isOpenEmbedding.toOpenPartialHomeomorph j
  let s' : Quotient S.fibres → M := fun b =>
    if b ∈ j '' O then φ (e.symm b, G (e.symm b)) else s b
  have he : ∀ v, e.symm (j v) = v := fun v =>
    h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hin : ∀ v ∈ O, s' (j v) = φ (v, G v) := fun v hv => by
    simp only [s', if_pos (mem_image_of_mem j hv), he]
  have hout : EqOn s' s (U \ (F ∪ j '' F₀)) := fun b hb => by
    by_cases hbO : b ∈ j '' O
    · obtain ⟨v, hv, rfl⟩ := hbO
      rw [hin v hv]
      exact heq v ⟨hv, fun hv' => hb.2 (Or.inr (mem_image_of_mem j hv'))⟩
        ⟨hb.1, fun hbF => hb.2 (Or.inl hbF)⟩
    · exact if_neg hbO
  refine ⟨s', ⟨hs.finite.union (hF₀.image j), fun b hb => ?_, fun b hb => ?_⟩, hout, hin⟩
  · rcases hb.1 with hbU | ⟨v, hv, rfl⟩
    · have hcl : IsClosed (F ∪ j '' F₀) :=
        have := S.t2Space_fibreSpace
        (hs.finite.union (hF₀.image j)).isClosed
      refine ((hs.continuousOn.mono fun y hy => ⟨hy.1, fun hF => hy.2 (Or.inl hF)⟩).congr hout
        |>.continuousAt ((hU.sdiff hcl).mem_nhds ⟨hbU, hb.2⟩)).continuousWithinAt
    · have hv0 : v ∈ O \ F₀ := ⟨hv, fun hv' => hb.2 (Or.inr (mem_image_of_mem j hv'))⟩
      have h1 : ContinuousAt (fun v => φ (v, G v)) v :=
        h.isTube.isOpenEmbedding.continuous.continuousAt.comp
          (continuousAt_id.prodMk (hG.continuousAt ((hO.sdiff hF₀.isClosed).mem_nhds hv0)))
      refine ContinuousAt.continuousWithinAt ?_
      rw [← h.isOpenEmbedding.continuousAt_iff]
      exact h1.congr (eventuallyEq_of_mem (hO.mem_nhds hv) fun w hw => (hin w hw).symm)
  · by_cases hbO : b ∈ j '' O
    · obtain ⟨v, hv, rfl⟩ := hbO
      rw [hin v hv, h.fibreMk_eq]
    · have hbU : b ∈ U := hb.1.resolve_right hbO
      rw [hout ⟨hbU, hb.2⟩]
      exact hs.fibreMk_eq b ⟨hbU, fun hF => hb.2 (Or.inl hF)⟩

/-- A section on a neighbourhood of a compact set extends over any compact set of regular
points, without new singular points in the first set. -/
theorem SeifertFibration.exists_isSectionOn_extension (hM : TopManifold.boundary 3 M = ∅)
    {U A F K : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hU : IsOpen U)
    (hA : IsCompact A) (hAU : A ⊆ U) (hs : S.IsSectionOn U F s) (hK : IsCompact K)
    (hKR : K ⊆ S.regularPart) :
    ∃ U' F' s', IsOpen U' ∧ A ∪ K ⊆ U' ∧ S.IsSectionOn U' F' s' ∧ EqOn s' s (A \ F) ∧
      F' ∩ A ⊆ F := by
  have := S.t2Space_fibreSpace
  have := S.locallyCompactSpace_fibreSpace hM
  suffices hP : ∀ K' ⊆ K, ∀ (U A F : Set (Quotient S.fibres)) (s : Quotient S.fibres → M),
      IsOpen U → IsCompact A → A ⊆ U → S.IsSectionOn U F s → K' = K →
      ∃ U' F' s', IsOpen U' ∧ A ∪ K' ⊆ U' ∧ S.IsSectionOn U' F' s' ∧ EqOn s' s (A \ F) ∧
        F' ∩ A ⊆ F from hP K subset_rfl U A F s hU hA hAU hs rfl
  suffices hQ : ∃ K'', IsCompact K'' ∧ K ⊆ K'' ∧ ∀ (U A F : Set (Quotient S.fibres))
      (s : Quotient S.fibres → M), IsOpen U → IsCompact A → A ⊆ U → S.IsSectionOn U F s →
      ∃ U' F' s', IsOpen U' ∧ A ∪ K'' ⊆ U' ∧ S.IsSectionOn U' F' s' ∧ EqOn s' s (A \ F) ∧
        F' ∩ A ⊆ F by
    intro K' _ U A F s hU hA hAU hs hK'
    obtain ⟨K'', -, hKK, h⟩ := hQ
    obtain ⟨U', F', s', h1, h2, h3⟩ := h U A F s hU hA hAU hs
    exact ⟨U', F', s', h1, (union_subset_union_right A (hK' ▸ hKK)).trans h2, h3⟩
  refine hK.induction_on (p := fun K => ∃ K'', IsCompact K'' ∧ K ⊆ K'' ∧
    ∀ (U A F : Set (Quotient S.fibres))
      (s : Quotient S.fibres → M), IsOpen U → IsCompact A → A ⊆ U → S.IsSectionOn U F s →
      ∃ U' F' s', IsOpen U' ∧ A ∪ K'' ⊆ U' ∧ S.IsSectionOn U' F' s' ∧ EqOn s' s (A \ F) ∧
        F' ∩ A ⊆ F) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, subset_rfl, fun U A F s hU _ hAU hs =>
      ⟨U, F, s, hU, by simpa using hAU, hs, fun _ _ => rfl, inter_subset_left⟩⟩
  · rintro s t hst ⟨K'', h1, h2, h3⟩
    exact ⟨K'', h1, hst.trans h2, h3⟩
  · rintro s₁ s₂ ⟨K₁, hK₁, hs₁, h₁⟩ ⟨K₂, hK₂, hs₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset_union hs₁ hs₂, fun U A F s hU hA hAU hs => ?_⟩
    obtain ⟨U', F', s', hU', hsub', hs', he', hF'⟩ := h₁ U A F s hU hA hAU hs
    obtain ⟨U'', F'', s'', hU'', hsub'', hs'', he'', hF''⟩ :=
      h₂ U' (A ∪ K₁) F' s' hU' (hA.union hK₁) hsub' hs'
    refine ⟨U'', F'', s'', hU'', union_assoc A K₁ K₂ ▸ hsub'', hs'', fun b hb => ?_,
      fun b hb => hF' ⟨hF'' ⟨hb.1, Or.inl hb.2⟩, hb.2⟩⟩
    rw [he'' ⟨Or.inl hb.1, fun h => hb.2 (hF' ⟨h, hb.1⟩)⟩, he' hb]
  · intro b hb
    obtain ⟨φ, j, h, hj0, -⟩ := S.exists_isRegularDisc (hKR hb) univ_mem
    refine ⟨j '' closedBall 0 1, mem_nhdsWithin_of_mem_nhds ?_, _,
      (isCompact_closedBall (0 : ℂ) 1).image h.isOpenEmbedding.continuous, subset_rfl,
      fun U A F s hU hA hAU hs => ?_⟩
    · rw [← hj0]
      exact h.isOpenEmbedding.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 one_pos)
    obtain ⟨A₂, hA₂, hAA₂, hA₂U⟩ := exists_compact_between hA hU hAU
    obtain ⟨g, hg, hgs⟩ := h.exists_coord hs
    have hA₂' : IsCompact (closedBall 0 2 ∩ j ⁻¹' A₂) := (isCompact_closedBall _ _).inter_right
      (hA₂.isClosed.preimage h.isOpenEmbedding.continuous)
    obtain ⟨F₀, G, hF₀, hG, hGg, hF₀A⟩ := Circle.exists_extension_finite
      (hU.preimage h.isOpenEmbedding.continuous)
      (hs.finite.preimage h.isOpenEmbedding.injective.injOn) (hg.mono fun v hv => ⟨hv.1, hv.2⟩)
      hA₂' (fun v hv => hA₂U hv.2) (isCompact_closedBall (0 : ℂ) 2)
    have hF₁ : ((F₀ ∪ j ⁻¹' F) ∩ closedBall 0 2).Finite :=
      (hF₀.union (hs.finite.preimage h.isOpenEmbedding.injective.injOn)).subset inter_subset_left
    obtain ⟨s', hs', heq, -⟩ := h.exists_glue isOpen_interior
      (U := interior A₂) ⟨hs.finite, hs.continuousOn.mono (sdiff_subset_sdiff_left
        (interior_subset.trans hA₂U)), fun b hb => hs.fibreMk_eq b
          ⟨hA₂U (interior_subset hb.1), hb.2⟩⟩
      (O := ball 0 2) isOpen_ball hF₁
      (G := G) (hG.mono fun v hv => ⟨ball_subset_closedBall hv.1, fun hv' =>
        hv.2 ⟨Or.inl hv', ball_subset_closedBall hv.1⟩⟩) fun v hv hvU => by
        rw [hGg ⟨⟨ball_subset_closedBall hv.1, show j v ∈ A₂ from interior_subset hvU.1⟩, hvU.2⟩,
          hgs v ⟨hA₂U (interior_subset hvU.1), hvU.2⟩]
    have hnew : ∀ b' ∈ A, b' ∈ F ∪ j '' ((F₀ ∪ j ⁻¹' F) ∩ closedBall 0 2) → b' ∈ F := by
      rintro b' hb' (hF | ⟨v, ⟨hv | hv, hv2⟩, rfl⟩)
      · exact hF
      · exact hF₀A ⟨hv, hv2, show j v ∈ A₂ from interior_subset (hAA₂ hb')⟩
      · exact hv
    refine ⟨interior A₂ ∪ j '' ball 0 2, _, s', isOpen_interior.union
      (h.isOpenEmbedding.isOpenMap _ isOpen_ball), union_subset_union hAA₂ (image_mono
        (closedBall_subset_ball one_lt_two)), hs',
      fun b' hb' => heq ⟨hAA₂ hb'.1, fun h => hb'.2 (hnew b' hb'.1 h)⟩,
      fun b' hb' => hnew b' hb'.2 hb'.1⟩

/-- The model section near the image of the core of a tube. -/
theorem SeifertFibration.IsTube.isSectionOn_model {p a c : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube p q φ) {j : ℂ → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (hφ : ∀ x, j (tubeProj p q x) = S.fibreMk (φ x)) (hdet : a * q - c * p = 1) :
    S.IsSectionOn (range j) {j 0}
      (φ ∘ tubeSectionPoint q a c ∘ (hj.toOpenPartialHomeomorph j).symm) := by
  have he : ∀ v, (hj.toOpenPartialHomeomorph j).symm (j v) = v := fun v =>
    hj.toOpenPartialHomeomorph_left_inv
  refine ⟨finite_singleton _, h.isOpenEmbedding.continuous.comp_continuousOn
    (continuousOn_tubeSectionPoint.comp ((hj.toOpenPartialHomeomorph j).continuousOn_symm.mono
      fun b hb => by simpa using hb.1) ?_), ?_⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩ hv0
    rw [mem_singleton_iff, he] at hv0
    exact hv (by rw [hv0]; rfl)
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    simp only [Function.comp_apply, he, ← hφ]
    rw [tubeProj_tubeSectionPoint h.ne_zero hdet fun h0 => hv (by rw [h0]; rfl)]

/-- Inside a disc of regular fibres all singular points of a section are replaced by one. -/
theorem SeifertFibration.IsRegularDisc.exists_move {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsRegularDisc φ j) {F : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : S.IsSectionOn univ F s) {z z' : ℂ} (hz : z ∈ ball 0 1)
    (hz' : z' ∈ ball 0 1) :
    ∃ F' s', S.IsSectionOn univ F' s' ∧ F' ⊆ (F \ {j z}) ∪ {j z'} ∧
      EqOn s' s ((j '' closedBall 0 2)ᶜ \ F) ∧ j z ∉ F' \ {j z'} := by
  have := S.t2Space_fibreSpace
  have hFj : (j ⁻¹' F).Finite := hs.finite.preimage h.isOpenEmbedding.injective.injOn
  obtain ⟨R, ⟨hR1, hR2⟩, hRF⟩ := ((Ioo_infinite (one_lt_two (α := ℝ))).sdiff
    (hFj.image fun v => ‖v‖)).nonempty
  obtain ⟨g, hg, hgs⟩ := h.exists_coord hs
  have hR0 : 0 < R := one_pos.trans hR1
  have hsph : sphere (0 : ℂ) R ⊆ j ⁻¹' (univ \ F) := fun v hv => ⟨trivial, fun hvF =>
    hRF ⟨v, hvF, mem_sphere_zero_iff_norm.1 hv⟩⟩
  have hz'R : z' ∈ ball 0 R := ball_subset_ball hR1.le hz'
  have hd : ∀ {T : Set ℂ}, z' ∉ T → ContinuousOn (fun v => dir (v - z')) T := fun hT =>
    (Circle.continuousOn_dir_sub z').mono fun v hv hvz => hT (hvz ▸ hv)
  have hz's : z' ∉ sphere (0 : ℂ) R := fun hm => (mem_ball.1 hz'R).ne (mem_sphere.1 hm)
  set k := Circle.winding g 0 R
  set g' : ℂ → Circle := fun v => g v * dir (v - z') ^ (-k)
  have hg' : ContinuousOn g' (sphere 0 R) :=
    (hg.mono hsph).mul ((continuous_zpow (-k)).comp_continuousOn (hd hz's))
  obtain ⟨H, hH, hHg⟩ := Circle.exists_extension_disc hR0 hg' (by
    rw [Circle.winding_mul_zpow hR0.le (hg.mono hsph) (hd hz's),
      Circle.winding_dir_sub_of_mem_ball hz'R]
    ring)
  set G : ℂ → Circle := fun v => H v * dir (v - z') ^ k
  have hGg : ∀ v, v ∉ ball 0 R → G v = g v := fun v hv => by
    simp only [G, g', hHg hv, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  set F₀ : Set ℂ := insert z' (j ⁻¹' F \ ball 0 R)
  have hz'F₀ : z' ∈ F₀ := mem_insert z' _
  have hG : ContinuousOn G (ball 0 2 \ F₀) := by
    intro v hv
    by_cases hvR : v ∈ closedBall 0 R
    · have hin : ContinuousWithinAt G (closedBall 0 R \ {z'}) v :=
        ((hH.mono sdiff_subset).mul ((continuous_zpow k).comp_continuousOn
          (hd (T := closedBall 0 R \ {z'}) fun hm => hm.2 rfl))) v
            ⟨hvR, fun h0 => hv.2 (h0 ▸ hz'F₀)⟩
      rcases (mem_closedBall.1 hvR).lt_or_eq with hlt | heq
      · exact (hin.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
          (closedBall_mem_nhds_of_mem (mem_ball.2 hlt))
          (isOpen_compl_singleton.mem_nhds fun h0 => hv.2 (h0 ▸ hz'F₀)))))
      · have hvb : v ∉ ball 0 R := fun hb => (mem_ball.1 hb).ne heq
        have hout : ContinuousWithinAt G ((ball 0 2 \ F₀) \ ball 0 R) v :=
          ((hg.mono fun w hw => ⟨trivial, fun hwF => hw.1.2 (Or.inr ⟨hwF, hw.2⟩)⟩).congr
            fun w hw => hGg w hw.2) v ⟨hv, hvb⟩
        refine (hin.union hout).mono fun w hw => ?_
        by_cases hwb : w ∈ ball 0 R
        · exact Or.inl ⟨ball_subset_closedBall hwb, fun h0 => hw.2 (h0 ▸ hz'F₀)⟩
        · exact Or.inr ⟨hw, hwb⟩
    · have hopen : IsOpen ((closedBall (0 : ℂ) R)ᶜ \ j ⁻¹' F) :=
        isClosed_closedBall.isOpen_compl.sdiff hFj.isClosed
      have hvF : v ∈ (closedBall (0 : ℂ) R)ᶜ \ j ⁻¹' F :=
        ⟨hvR, fun hvF => hv.2 (Or.inr ⟨hvF, fun hb => hvR (ball_subset_closedBall hb)⟩)⟩
      exact (((hg.mono fun w hw => ⟨trivial, hw.2⟩).congr fun w hw =>
        hGg w fun hb => hw.1 (ball_subset_closedBall hb)).continuousAt
          (hopen.mem_nhds hvF)).continuousWithinAt
  set D := j '' closedBall 0 R
  have hD : IsClosed D :=
    ((isCompact_closedBall _ _).image h.isOpenEmbedding.continuous).isClosed
  obtain ⟨s', hs', heq, -⟩ := h.exists_glue hD.isOpen_compl (U := Dᶜ) (F := F \ D) (s := s)
    ⟨hs.finite.sdiff, hs.continuousOn.mono fun b hb => ⟨trivial, fun hF => hb.2 ⟨hF, hb.1⟩⟩,
      fun b hb => hs.fibreMk_eq b ⟨trivial, fun hF => hb.2 ⟨hF, hb.1⟩⟩⟩
    (O := ball 0 2) isOpen_ball ((hFj.sdiff).insert z' : F₀.Finite) hG fun v hv hvD => by
      have hvR : v ∉ ball 0 R := fun hb => hvD.1 ⟨v, ball_subset_closedBall hb, rfl⟩
      rw [hGg v hvR, hgs v ⟨trivial, fun hF => hvD.2 ⟨hF, hvD.1⟩⟩]
  have hF' : F \ D ∪ j '' F₀ ⊆ F \ j '' ball 0 R ∪ {j z'} := by
    rintro b (hb | ⟨v, rfl | hv, rfl⟩)
    · exact Or.inl ⟨hb.1, fun hb' => hb.2 (image_mono ball_subset_closedBall hb')⟩
    · exact Or.inr rfl
    · refine Or.inl ⟨hv.1, ?_⟩
      rintro ⟨w, hw, hwv⟩
      exact hv.2 (h.isOpenEmbedding.injective hwv ▸ hw)
  have hsub : D ⊆ j '' closedBall 0 2 := image_mono (closedBall_subset_closedBall hR2.le)
  have hzD : j z ∈ j '' ball 0 R := mem_image_of_mem j (ball_subset_ball hR1.le hz)
  have huniv : Dᶜ ∪ j '' ball 0 2 = univ := eq_univ_of_forall fun b => by
    by_cases hb : b ∈ D
    · exact Or.inr (image_mono (closedBall_subset_ball hR2) hb)
    · exact Or.inl hb
  rw [huniv] at hs'
  refine ⟨_, s', hs', fun b hb => ?_, fun b hb => heq ⟨fun hbD => hb.1 (hsub hbD), ?_⟩, ?_⟩
  · rcases hF' hb with h1 | h1
    · exact Or.inl ⟨h1.1, fun hbz => h1.2 (by rw [mem_singleton_iff.1 hbz]; exact hzD)⟩
    · exact Or.inr h1
  · rintro (⟨hF, -⟩ | ⟨v, rfl | ⟨hv, -⟩, rfl⟩)
    · exact hb.2 hF
    · exact hb.1 (mem_image_of_mem j
        (closedBall_subset_closedBall one_le_two (ball_subset_closedBall hz')))
    · exact hb.2 hv
  · rintro ⟨hm, hne⟩
    rcases hF' hm with h1 | h1
    · exact h1.2 hzD
    · exact hne h1

/-- A section with given models at the centres `j i 0`, and with at most one further singular
point `x₀`. -/
theorem SeifertFibration.exists_isSectionOn_univ [CompactSpace M]
    (hM : TopManifold.boundary 3 M = ∅)
    (hconn : ∀ E : Set (Quotient S.fibres), E.Finite → IsPreconnected Eᶜ) {ι : Type*} [Finite ι]
    {p a c : ι → ℤ} {q : ι → ℕ} {φ : ι → ℂ × Circle → M} {j : ι → ℂ → Quotient S.fibres}
    (hφ : ∀ i, S.IsTube (p i) (q i) (φ i)) (hj : ∀ i, IsOpenEmbedding (j i))
    (hjφ : ∀ i x, j i (tubeProj (p i) (q i) x) = S.fibreMk (φ i x))
    (hinj : Function.Injective fun i => j i 0) (hdet : ∀ i, a i * q i - c i * p i = 1)
    (hexc : ∀ b, b ∉ S.regularPart → ∃ i, j i 0 = b) {x₀ : Quotient S.fibres}
    (hx₀ : ∀ i, j i 0 ≠ x₀) :
    ∃ F s, S.IsSectionOn univ F s ∧ F ⊆ range (fun i => j i 0) ∪ {x₀} ∧
      ∀ i, ∀ᶠ v in 𝓝[≠] (0 : ℂ), s (j i v) = φ i (tubeSectionPoint (q i) (a i) (c i) v) := by
  classical
  have := S.t2Space_fibreSpace
  have : CompactSpace (Quotient S.fibres) := Quotient.compactSpace
  set E := range fun i => j i 0
  have hE : E.Finite := finite_range _
  have hER : Eᶜ ⊆ S.regularPart := fun b hb => by
    by_contra h
    exact hb (hexc b h)
  -- the models on disjoint discs
  obtain ⟨W, hW, hWd⟩ := hE.t2_separation
  have hrad : ∀ i, ∃ r : ℝ, 0 < r ∧ j i '' closedBall 0 r ⊆ W (j i 0) := fun i => by
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (((hW (j i 0)).2.preimage (hj i).continuous).mem_nhds (hW (j i 0)).1)
    exact ⟨r, hr, image_subset_iff.2 hsub⟩
  choose r hr hrW using hrad
  have hsep : ∀ i i' b, b ∈ j i '' closedBall 0 (r i) → b ∈ j i' '' closedBall 0 (r i') → i = i' :=
    fun i i' b hb hb' => hinj (hWd.elim_set (mem_range_self i) (mem_range_self i') b
      (hrW i hb) (hrW i' hb'))
  let m : ι → Quotient S.fibres → M := fun i =>
    φ i ∘ tubeSectionPoint (q i) (a i) (c i) ∘ ((hj i).toOpenPartialHomeomorph (j i)).symm
  obtain ⟨x₁, -⟩ := S.fibreMk_surjective x₀
  let s₀ : Quotient S.fibres → M := fun b =>
    if h : ∃ i, b ∈ j i '' ball 0 (r i) then m h.choose b else x₁
  have hs₀m : ∀ i, EqOn s₀ (m i) (j i '' ball 0 (r i)) := fun i b hb => by
    have h : ∃ i, b ∈ j i '' ball 0 (r i) := ⟨i, hb⟩
    simp only [s₀, dif_pos h]
    rw [hsep _ i b (image_mono ball_subset_closedBall h.choose_spec)
      (image_mono ball_subset_closedBall hb)]
  set U₀ := ⋃ i, j i '' ball 0 (r i)
  have hm : ∀ i, S.IsSectionOn (range (j i)) {j i 0} (m i) := fun i =>
    (hφ i).isSectionOn_model (hj i) (hjφ i) (hdet i)
  have hs₀ : S.IsSectionOn U₀ E s₀ := by
    refine ⟨hE, fun b hb => ?_, fun b hb => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hb.1
    · have hopen : IsOpen (j i '' ball 0 (r i) \ E) :=
        ((hj i).isOpenMap _ isOpen_ball).sdiff hE.isClosed
      exact ((((hm i).continuousOn.mono fun y hy => ⟨image_subset_range _ _ hy.1, fun h =>
        hy.2 ⟨i, (mem_singleton_iff.1 h).symm⟩⟩).congr fun y hy => hs₀m i hy.1).continuousAt
          (hopen.mem_nhds ⟨hi, hb.2⟩)).continuousWithinAt
    · rw [hs₀m i hi]
      exact (hm i).fibreMk_eq b ⟨image_subset_range _ _ hi,
        fun h => hb.2 ⟨i, (mem_singleton_iff.1 h).symm⟩⟩
  set A := ⋃ i, j i '' closedBall 0 (r i / 2)
  set K := (⋃ i, j i '' ball 0 (r i / 2))ᶜ
  obtain ⟨U, F₁, s₁, -, hcov, hs₁, heq₁, hF₁⟩ := S.exists_isSectionOn_extension hM (A := A)
    (isOpen_iUnion fun i => (hj i).isOpenMap _ isOpen_ball)
    (isCompact_iUnion fun i => (isCompact_closedBall _ _).image (hj i).continuous)
    (iUnion_mono fun i => image_mono (closedBall_subset_ball (half_lt_self (hr i)))) hs₀
    (isOpen_iUnion fun i => (hj i).isOpenMap _ isOpen_ball).isClosed_compl.isCompact (K := K)
    fun b hb => hER fun ⟨i, hi⟩ => hb (mem_iUnion.2
      ⟨i, hi ▸ mem_image_of_mem _ (mem_ball_self (half_pos (hr i)))⟩)
  have hAK : A ∪ K = univ := eq_univ_of_forall fun b => by
    by_cases hb : b ∈ ⋃ i, j i '' ball 0 (r i / 2)
    · exact Or.inl (iUnion_mono (fun i => image_mono ball_subset_closedBall) hb)
    · exact Or.inr hb
  obtain rfl : U = univ := eq_univ_of_univ_subset (hAK ▸ hcov)
  -- the singular points other than the centres are moved to `x₀`
  let Good : (Quotient S.fibres → M) → Prop := fun s =>
    ∀ i, ∀ᶠ v in 𝓝[≠] (0 : ℂ), s (j i v) = φ i (tubeSectionPoint (q i) (a i) (c i) v)
  have hgood₁ : Good s₁ := fun i => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos (hr i))),
      self_mem_nhdsWithin] with v hv hv0
    have hvA : j i v ∈ A := mem_iUnion.2 ⟨i, mem_image_of_mem _ (ball_subset_closedBall hv)⟩
    have hvr : j i v ∈ j i '' ball 0 (r i) :=
      mem_image_of_mem _ (ball_subset_ball (half_le_self (hr i).le) hv)
    rw [heq₁ ⟨hvA, fun ⟨i', hi'⟩ => ?_⟩, hs₀m i hvr]
    · exact congrArg (φ i ∘ tubeSectionPoint _ _ _) (hj i).toOpenPartialHomeomorph_left_inv
    · obtain rfl := hsep i' i (j i v) ⟨0, mem_closedBall_self (hr i').le, hi'⟩
        (image_mono ball_subset_closedBall hvr)
      exact hv0 ((hj i').injective hi').symm
  let Rel : Quotient S.fibres → Quotient S.fibres → Prop := fun b b' => ∀ F s,
    S.IsSectionOn univ F s → Good s → ∃ F' s', S.IsSectionOn univ F' s' ∧ Good s' ∧
      F' ⊆ F \ {b} ∪ {b'}
  have hrel : ∀ b ∈ Eᶜ, Rel b x₀ := by
    intro b hb
    refine ((hconn E hE).induction₂ (fun u v => Rel u v ∧ Rel v u) (fun u hu => ?_)
      (fun u v w _ _ _ huv hvw => ?_) (fun u v _ _ h => ⟨h.2, h.1⟩) hb
      (fun ⟨i, hi⟩ => hx₀ i hi)).1
    · obtain ⟨ψ, k, hk, hk0, hkE⟩ :=
        S.exists_isRegularDisc (hER hu) (hE.isClosed.isOpen_compl.mem_nhds hu)
      have hmove : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1, Rel (k z) (k z') := by
        intro z hz z' hz' F s hs hgood
        obtain ⟨F', s', hs', hF', heq, -⟩ := hk.exists_move hs hz hz'
        refine ⟨F', s', hs', fun i => ?_, hF'⟩
        have hfar : (j i) ⁻¹' (k '' closedBall 0 2)ᶜ ∈ 𝓝 (0 : ℂ) :=
          (((isCompact_closedBall _ _).image hk.isOpenEmbedding.continuous).isClosed.isOpen_compl
            |>.preimage (hj i).continuous).mem_nhds fun h =>
              hkE (image_subset_range _ _ h) (mem_range_self i)
        filter_upwards [hgood i, mem_nhdsWithin_of_mem_nhds hfar, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (((hs.finite.preimage (hj i).injective.injOn).sdiff (t := {0})
            ).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with v hv hvk hv0 hvF
        rw [heq ⟨hvk, fun h => hvF ⟨h, hv0⟩⟩, hv]
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hk0 ▸ hk.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos))]
      rintro _ ⟨v, hv, rfl⟩
      rw [← hk0]
      exact ⟨hmove 0 (mem_ball_self one_pos) v hv, hmove v hv 0 (mem_ball_self one_pos)⟩
    · have hcomp : ∀ {u v w}, Rel u v → Rel v w → Rel u w := fun huv hvw F s hs hgood => by
        obtain ⟨F', s', hs', hg', hF'⟩ := huv F s hs hgood
        obtain ⟨F'', s'', hs'', hg'', hF''⟩ := hvw F' s' hs' hg'
        refine ⟨F'', s'', hs'', hg'', fun y hy => ?_⟩
        rcases hF'' hy with h | h
        · exact (hF' h.1).imp_right fun h' => absurd h' h.2
        · exact Or.inr h
      exact ⟨hcomp huv.1 hvw.1, hcomp hvw.2 huv.2⟩
  suffices hind : ∀ T : Set (Quotient S.fibres), T.Finite → ∀ F s, S.IsSectionOn univ F s →
      Good s → F ⊆ E ∪ {x₀} ∪ T →
      ∃ F' s', S.IsSectionOn univ F' s' ∧ F' ⊆ E ∪ {x₀} ∧ Good s' by
    exact hind F₁ hs₁.finite F₁ s₁ hs₁ hgood₁ subset_union_right
  intro T hT
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun F s hs hg hF => ⟨F, s, hs, by simpa using hF, hg⟩
  | @insert b T _ _ ih =>
    intro F s hs hg hF
    by_cases hb : b ∈ E
    · refine ih F s hs hg fun y hy => ?_
      rcases hF hy with h | rfl | h
      exacts [Or.inl h, Or.inl (Or.inl hb), Or.inr h]
    obtain ⟨F', s', hs', hg', hF'⟩ := hrel b hb F s hs hg
    refine ih F' s' hs' hg' fun y hy => ?_
    rcases hF' hy with ⟨hyF, hyb⟩ | h
    · exact (hF hyF).imp_right fun h => h.resolve_left hyb
    · exact Or.inl (Or.inr h)

end Manifold3
