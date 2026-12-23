/-
Common coordinates of the fibres of a continuous family of curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Necks
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.System
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct

/-!
# Coordinates of a family of nodal curves

The fibres of a map `π` of topological spaces are nodal curves.  Near a smooth point of a fibre the
total space is a product with a disc, near a node it is the family `u v = t`, by functions that are
holomorphic on the fibres.  Then nearby fibres have common coordinates.

## Main definitions

* `StableMappingClass.Moduli.IsNodalFibre`: a nodal curve as a fibre.
* `StableMappingClass.Moduli.HasFibreChart`, `StableMappingClass.Moduli.HasNodeChart`: the two kinds
  of points.

## Main results

* `StableMappingClass.Moduli.exists_isCommonSystem`
-/

open Function Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n} {E B : Type*} [TopologicalSpace E]
  {i : C.carrier → E} {π : E → B} {p : B}

/-- The nodal curve `C` is the fibre of `π` at `p`: the map `i` is onto the fibre and identifies
just the two branches of each node. -/
structure IsNodalFibre (π : E → B) (p : B) (i : C.carrier → E) : Prop where
  continuous : Continuous i
  apply_eq_iff : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y
  range_eq : range i = π ⁻¹' {p}

namespace IsNodalFibre

variable (hi : IsNodalFibre π p i)

include hi

/-- The curve lies in the fibre. -/
theorem apply_eq (x : C.carrier) : π (i x) = p :=
  hi.range_eq.subset (mem_range_self x)

/-- The curve is the fibre. -/
theorem exists_eq {y : E} (hy : π y = p) : ∃ x, i x = y :=
  hi.range_eq.superset hy

/-- A function that is holomorphic on a fibre, and separates its points, is a chart of the
normalisation. -/
theorem exists_chart {O : Set E} (hO : IsOpen O) {u : E → ℂ}
    (hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => u (i x)) (i ⁻¹' O))
    (h : ∀ y ∈ O, ∀ y' ∈ O, π y = π y' → u y = u y' → y = y') (hne : (i ⁻¹' O).Nonempty) :
    ∃ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, z.source = i ⁻¹' O ∧
      ∀ x, z x = u (i x) := by
  have hV := hO.preimage hi.continuous
  obtain ⟨z, hz, hs, -, he⟩ := Necks.exists_chart_of_injOn hV hu
    (injOn_of_notMem_branchSet hV hu fun x hx y hy hxy hxS => eq_of_toGlued_eq hxS
      ((hi.apply_eq_iff x y).1 (h _ hx _ hy ((hi.apply_eq x).trans (hi.apply_eq y).symm) hxy))) hne
  exact ⟨z, hz, hs, he⟩

end IsNodalFibre

variable {α : Type*} {l : Filter α} [TopologicalSpace B]

section Surfaces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]

/-- Near the point `x` a function, holomorphic on the fibres `X` and `Y a`, and the projection `π`
are coordinates. -/
def HasFibreChart (l : Filter α) (i : X → E) (j : ∀ a, Y a → E) (π : E → B) (x : E) : Prop :=
  ∃ e : OpenPartialHomeomorph E (ℂ × B), x ∈ e.source ∧ (∀ y ∈ e.source, (e y).2 = π y) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (i y)).1) (i ⁻¹' e.source) ∧
    ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (j a y)).1) (j a ⁻¹' e.source)

/-- Near the point `x` two functions, holomorphic on the fibres `X` and `Y a`, and the projection
`π` are coordinates on the family `u v = t`, with `x` the origin. -/
def HasNodeChart (l : Filter α) (i : X → E) (j : ∀ a, Y a → E) (π : E → B) (x : E) : Prop :=
  ∃ (t : B → ℂ) (e : OpenPartialHomeomorph E {q : (Bool → ℂ) × B // q.1 false * q.1 true = t q.2}),
    ContinuousAt t (π x) ∧ x ∈ e.source ∧ (e x).1.1 = 0 ∧ (∀ y ∈ e.source, (e y).1.2 = π y) ∧
      ∀ β, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (i y)).1.1 β) (i ⁻¹' e.source) ∧
        ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (j a y)).1.1 β) (j a ⁻¹' e.source)

end Surfaces

variable {D : α → StableNodalCurve g n} {j : ∀ a, (D a).carrier → E} {b : α → B}

/-- Coordinates map neighbourhoods to neighbourhoods. -/
theorem eventually_exists_apply_eq_of_isInducing {F Q : Type*} [TopologicalSpace F]
    [TopologicalSpace Q] {ι : Q → F × B} (hι : IsInducing ι) (e : OpenPartialHomeomorph E Q) {x : E}
    (hx : x ∈ e.source) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝 (ι (e x)), ∀ q, ι q = r → ∃ y ∈ N, y ∈ e.source ∧ e y = q := by
  have h := e.image_mem_nhds hx (inter_mem hN (e.open_source.mem_nhds hx))
  rw [hι.nhds_eq_comap] at h
  obtain ⟨M, hM, h⟩ := h
  filter_upwards [hM] with r hr q hq
  obtain ⟨y, hy, he⟩ := h (show ι q ∈ M from hq ▸ hr)
  exact ⟨y, hy.1, hy.2, he⟩

/-- **Smooth points of the fibres** have common charts. -/
theorem HasFibreChart.exists_isCommonChart (hi : IsNodalFibre π p i) (hb : Tendsto b l (𝓝 p))
    (hj : ∀ᶠ a in l, IsNodalFibre π (b a) (j a)) {x : C.carrier} (h : HasFibreChart l i j π (i x))
    {W : Set E} (hW : IsOpen W) (hxW : i x ∈ W) :
    ∃ O u z φ, IsCommonChart l i j O u z φ ∧ O ⊆ W ∧ z.source = i ⁻¹' O ∧ x ∈ z.source ∧ z x = 0 ∧
      closedBall 0 1 ⊆ z.target := by
  obtain ⟨e, hxe, heπ, hC, hD⟩ := h
  set O := e.source ∩ W
  have hO : IsOpen O := e.open_source.inter hW
  set c := (e (i x)).1
  have hx : e (i x) = (c, p) := Prod.ext rfl ((heπ _ hxe).trans (hi.apply_eq x))
  have hsurj {y : E} (hy : y ∈ e.source) {N : Set E} (hN : N ∈ 𝓝 y) :
      ∀ᶠ r in 𝓝 (e y), ∃ y' ∈ N, y' ∈ e.source ∧ e y' = r :=
    (eventually_exists_apply_eq_of_isInducing .id e hy hN).mono fun r hr => hr r rfl
  -- the scaled coordinate
  obtain ⟨R, hR, hRO⟩ : ∃ R > 0, ∀ w ∈ closedBall c R, ∃ y ∈ O, e y = (w, p) := by
    have h1 : Tendsto (fun w => (w, p)) (𝓝 c) (𝓝 (e (i x))) :=
      hx ▸ (Continuous.prodMk_left p).tendsto c
    obtain ⟨R, hR, h2⟩ := nhds_basis_closedBall.eventually_iff.1
      (h1.eventually (hsurj hxe (hO.mem_nhds ⟨hxe, hxW⟩)))
    exact ⟨R, hR, fun w hw => (h2 hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let u : E → ℂ := fun y => ((e y).1 - c) / R
  have hu (y) : (e y).1 = c + R * u y := by
    rw [mul_div_cancel₀ _ hR0, add_sub_cancel]
  have hinj : ∀ y ∈ O, ∀ y' ∈ O, π y = π y' → u y = u y' → y = y' := fun y hy y' hy' h1 h2 =>
    e.injOn hy.1 hy'.1 (Prod.ext (by rw [hu, hu, h2]) (by rw [heπ y hy.1, heπ y' hy'.1, h1]))
  have hlim : ∀ y ∈ O, π y = p → ∀ N ∈ 𝓝 y, ∀ᶠ r in l ×ˢ 𝓝 (u y),
      ∃ y', j r.1 y' ∈ O ∩ N ∧ u (j r.1 y') = r.2 := fun y hy hyp N hN => by
    have h1 : Tendsto (fun r : α × ℂ => (c + R * r.2, b r.1)) (l ×ˢ 𝓝 (u y)) (𝓝 (e y)) := by
      have h2 : e y = (c + R * u y, p) := Prod.ext (hu y) ((heπ y hy.1).trans hyp)
      rw [h2]
      exact ((tendsto_snd.const_mul _).const_add _).prodMk_nhds (hb.comp tendsto_fst)
    filter_upwards [h1.eventually (hsurj hy.1 (inter_mem (hO.mem_nhds hy) hN)),
      tendsto_fst.eventually hj] with r ⟨y', hy', hys, he⟩ hr
    obtain ⟨y'', rfl⟩ := hr.exists_eq ((heπ y' hys).symm.trans (congrArg Prod.snd he))
    exact ⟨y'', hy', mul_left_cancel₀ hR0 (add_left_cancel
      ((hu _).symm.trans (congrArg Prod.fst he)))⟩
  -- the charts
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => (w - c) / R :=
    ((differentiable_id.sub_const c).div_const _).mdifferentiable
  obtain ⟨z, hz, hzs, hze⟩ := hi.exists_chart hO (u := u) (hd.comp_mdifferentiableOn
    (hC.mono (preimage_mono inter_subset_left))) hinj ⟨x, hxe, hxW⟩
  have key (a) : ∃ φ : OpenPartialHomeomorph (D a).carrier ℂ, IsNodalFibre π (b a) (j a) →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (j a y)).1) (j a ⁻¹' e.source) →
      (j a ⁻¹' O).Nonempty → φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧
        φ.source = j a ⁻¹' O ∧ ∀ y, φ y = u (j a y) := by
    by_cases h : IsNodalFibre π (b a) (j a) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (j a y)).1) (j a ⁻¹' e.source) ∧
        (j a ⁻¹' O).Nonempty
    · obtain ⟨φ, h1, h2⟩ := h.1.exists_chart hO (u := u) (hd.comp_mdifferentiableOn
        (h.2.1.mono (preimage_mono inter_subset_left))) hinj h.2.2
      exact ⟨φ, fun _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨chartAt ℂ (nonempty_carrier (D a)).some, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose φ hφ using key
  have hchart : ∀ᶠ a in l, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧
      (φ a).source = j a ⁻¹' O ∧ ∀ y, φ a y = u (j a y) := by
    filter_upwards [hj, hD, (hlim _ ⟨hxe, hxW⟩ (hi.apply_eq x) univ univ_mem).curry] with a h1 h2 h3
    obtain ⟨w, y, hy, -⟩ := h3.exists
    exact hφ a h1 h2 ⟨y, hy.1⟩
  refine ⟨O, u, z, φ, ⟨hO, ?_, hz, fun y hy => hzs.subset hy, fun y _ => hze y,
    hchart.mono fun a h => ⟨h.1, h.2.1, fun y _ => h.2.2 y⟩, fun y hy N hN => ?_⟩,
    inter_subset_right, hzs, hzs.superset ⟨hxe, hxW⟩, (hze x).trans ?_, fun w hw => ?_⟩
  · exact hd.continuous.comp_continuousOn (continuous_fst.comp_continuousOn
      (e.continuousOn.mono inter_subset_left))
  · have h1 := hlim _ (hzs.subset hy) (hi.apply_eq y) N hN
    rw [← hze] at h1
    filter_upwards [h1, tendsto_fst.eventually hchart] with r ⟨y', hy', he⟩ h2
    have h3 : y' ∈ (φ r.1).source := h2.2.1.superset hy'.1
    rw [← he, ← h2.2.2, (φ r.1).left_inv h3]
    exact ⟨(φ r.1).map_source h3, hy'.2⟩
  · exact (congrArg (· / (R : ℂ)) (sub_self c)).trans (zero_div _)
  · obtain ⟨y, hy, he⟩ := hRO (c + R * w) (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.1 hw))
    obtain ⟨y, rfl⟩ := hi.exists_eq ((heπ y hy.1).symm.trans (congrArg Prod.snd he))
    have h1 : z y = w := (hze y).trans (mul_left_cancel₀ hR0 (add_left_cancel
      ((hu _).symm.trans (congrArg Prod.fst he))))
    exact h1 ▸ z.map_source (hzs.superset hy)

/-- Coordinates on the family `u v = t` are node coordinates on the fibres. -/
theorem IsNodalFibre.isNodeCoordinate (hi : IsNodalFibre π p i) {t : B → ℂ}
    {e : OpenPartialHomeomorph E {q : (Bool → ℂ) × B // q.1 false * q.1 true = t q.2}}
    (heπ : ∀ y ∈ e.source, (e y).1.2 = π y)
    (hC : ∀ β, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e (i y)).1.1 β) (i ⁻¹' e.source)) {O : Set E}
    (hO : IsOpen O) (hOe : O ⊆ e.source) {R : ℝ} (hR : 0 < R)
    (hRO : ∀ q : {q : (Bool → ℂ) × B // q.1 false * q.1 true = t q.2}, q.1.2 = p → ‖q.1.1‖ ≤ R →
      ∃ y ∈ O, e y = q) :
    IsNodeCoordinate i O (fun β y => (e y).1.1 β / R) (t p / R ^ 2) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have he2 (y) (hy : i y ∈ O) : (e (i y)).1.2 = p := (heπ _ (hOe hy)).trans (hi.apply_eq y)
  refine ⟨hi.continuous, hi.apply_eq_iff, hO, fun β => ?_, fun y hy => ?_, fun y y' hy hy' h => ?_,
    fun v hv hvt => ?_, fun y hy h0 N hN => ?_⟩
  · exact ((differentiable_id.div_const (R : ℂ)).mdifferentiable).comp_mdifferentiableOn
      ((hC β).mono (preimage_mono hOe))
  · rw [div_mul_div_comm, (e (i y)).2, he2 y hy, sq]
  · refine e.injOn (hOe hy) (hOe hy') (Subtype.ext (Prod.ext (funext fun β => ?_)
      ((he2 y hy).trans (he2 y' hy').symm)))
    exact (div_left_inj' hR0).1 (h β)
  · obtain ⟨y, hy, he⟩ := hRO ⟨(fun β => R * v β, p), by
      rw [mul_mul_mul_comm, hvt, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hR0)]⟩ rfl
      ((pi_norm_le_iff_of_nonneg hR.le).2 fun β => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le (hv β))
    obtain ⟨y, rfl⟩ := hi.exists_eq ((heπ y (hOe hy)).symm.trans (by rw [he]))
    exact ⟨y, hy, fun β => by rw [he, mul_div_cancel_left₀ _ hR0]⟩
  · have h1 : (e (i y)).1 = (0, p) := Prod.ext (funext fun β =>
      (div_eq_zero_iff.1 (h0 β)).resolve_right hR0) (he2 y hy)
    have h2 : Tendsto (fun v : Bool → ℂ => (v, p)) (𝓝 0) (𝓝 (e (i y)).1) :=
      h1 ▸ (Continuous.prodMk_left p).tendsto 0
    obtain ⟨δ, hδ, h3⟩ := nhds_basis_ball.eventually_iff.1
      (h2.eventually (eventually_exists_apply_eq_of_isInducing .subtypeVal e (hOe hy) hN))
    refine ⟨δ / R, div_pos hδ hR, fun y' hy' h => ?_⟩
    have h4 : (e (i y')).1.1 ∈ ball 0 δ := mem_ball_zero_iff.2 <| (pi_norm_lt_iff hδ).2 fun β => by
      have := h β
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_div_iff_of_pos_right hR]
        at this
    obtain ⟨y₁, hy₁, hs, he⟩ := h3 h4 (e (i y')) (Prod.ext rfl (he2 y' hy'))
    exact e.injOn hs (hOe hy') he ▸ hy₁

/-- **Nodes of the fibres** have common node coordinates. -/
theorem HasNodeChart.exists_isCommonNode (hi : IsNodalFibre π p i) (hb : Tendsto b l (𝓝 p))
    (hj : ∀ᶠ a in l, IsNodalFibre π (b a) (j a)) {x : E} (hxp : π x = p)
    (h : HasNodeChart l i j π x) {W : Set E} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ O u t, IsCommonNode l i j O u t ∧ O ⊆ W ∧ x ∈ O ∧ ∀ β, u β x = 0 := by
  obtain ⟨t, e, ht, hxe, hx0, heπ, hCD⟩ := h
  set O := e.source ∩ W
  have hO : IsOpen O := e.open_source.inter hW
  have hx : (e x).1 = (0, p) := Prod.ext hx0 ((heπ x hxe).trans hxp)
  have ht0 : t p = 0 := by
    have h1 := (e x).2
    rw [hx] at h1
    exact h1.symm.trans (zero_mul _)
  have h0 := eventually_exists_apply_eq_of_isInducing .subtypeVal e hxe (hO.mem_nhds ⟨hxe, hxW⟩)
  rw [hx, nhds_prod_eq] at h0
  obtain ⟨pa, ha, pb, hpb, h0⟩ := eventually_prod_iff.1 h0
  obtain ⟨R, hR, hRa⟩ := nhds_basis_closedBall.eventually_iff.1 ha
  have hRO (b') (hb' : pb b') (q : {q : (Bool → ℂ) × B // q.1 false * q.1 true = t q.2})
      (hq : q.1.2 = b') (hqR : ‖q.1.1‖ ≤ R) : ∃ y ∈ O, e y = q :=
    (h0 (hRa (mem_closedBall_zero_iff.2 hqR)) (hq ▸ hb') q rfl).imp fun y hy => ⟨hy.1, hy.2.2⟩
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨O, fun β y => (e y).1.1 β / R, fun a => t (b a) / R ^ 2, ⟨fun β => ?_, ?_, ?_, ?_,
    fun x' hx' N hN => ?_⟩, inter_subset_right, ⟨hxe, hxW⟩, fun β => ?_⟩
  · have h1 : Continuous fun q : {q : (Bool → ℂ) × B // q.1 false * q.1 true = t q.2} =>
        q.1.1 β / R := by fun_prop
    exact h1.comp_continuousOn (e.continuousOn.mono inter_subset_left)
  · have h1 := hi.isNodeCoordinate heπ (fun β => (hCD β).1) hO inter_subset_left hR
      (hRO p hpb.self_of_nhds)
    rwa [ht0, zero_div] at h1
  · filter_upwards [hj, eventually_all.2 fun β => (hCD β).2, hb.eventually hpb] with a h1 h2 h3
    exact h1.isNodeCoordinate heπ h2 hO inter_subset_left hR (hRO _ h3)
  · have h1 := ((hxp ▸ ht).tendsto.comp hb).div_const ((R : ℂ) ^ 2)
    rwa [ht0, zero_div] at h1
  · have h1 : Tendsto (fun r : α × (Bool → ℂ) => ((fun β => R * r.2 β), b r.1))
        (l ×ˢ 𝓝 fun β => (e (i x')).1.1 β / R) (𝓝 (e (i x')).1) := by
      have h2 : (e (i x')).1 = ((fun β => R * ((e (i x')).1.1 β / R)), p) :=
        Prod.ext (funext fun β => (mul_div_cancel₀ _ hR0).symm)
          ((heπ _ hx'.1).trans (hi.apply_eq x'))
      have h3 : Continuous fun v : Bool → ℂ => fun β => R * v β := by fun_prop
      exact (((h3.tendsto _).comp tendsto_snd).prodMk_nhds (hb.comp tendsto_fst)).trans_eq
        (congrArg 𝓝 h2.symm)
    filter_upwards [h1.eventually (eventually_exists_apply_eq_of_isInducing .subtypeVal e hx'.1 hN),
      tendsto_fst.eventually hj] with r hr h2 y hy h3
    obtain ⟨y₁, hy₁, hs, he⟩ := hr (e (j r.1 y)) (Prod.ext (funext fun β =>
      (mul_div_cancel₀ _ hR0).symm.trans (congrArg ((R : ℂ) * ·) (h3 β)))
        ((heπ _ hy.1).trans (h2.apply_eq y)))
    exact e.injOn hs hy.1 he ▸ hy₁
  · exact (congrArg (· / (R : ℂ)) (congrFun hx0 β)).trans (zero_div _)

section Branches

variable {O : Set E} {u : Bool → E → ℂ} {t : ℂ} {ψ : Bool → OpenPartialHomeomorph C.carrier ℂ}

/-- The node coordinates in the other order. -/
theorem IsNodeCoordinate.swap (h : IsNodeCoordinate i O u t) :
    IsNodeCoordinate i O (fun β => u !β) t where
  continuous := h.continuous
  apply_eq_iff := h.apply_eq_iff
  isOpen := h.isOpen
  mdifferentiableOn _ := h.mdifferentiableOn _
  mul_eq _ hy := h.mul_not_eq true hy
  ext y y' hy hy' he := h.ext y y' hy hy' fun β => by simpa using he !β
  exists_eq v hv hvt := (h.exists_eq (fun β => v !β) (fun β => hv _)
    ((mul_comm _ _).trans hvt)).imp fun y hy => ⟨hy.1, fun β => by simpa using hy.2 !β⟩
  eventually_mem y hy h0 N hN := (h.eventually_mem y hy (fun β => by simpa using h0 !β) N hN).imp
    fun δ hδ => ⟨hδ.1, fun y' hy' hβ => hδ.2 y' hy' fun β => by simpa using hβ !β⟩

omit [TopologicalSpace E] in
/-- The charts at the branches in the other order. -/
theorem IsBranchChart.swap (h : IsBranchChart i O u t ψ) :
    IsBranchChart i O (fun β => u !β) t fun β => ψ !β where
  mem_atlas _ := h.mem_atlas _
  apply_eq _ := h.apply_eq _
  mem_source _ := h.mem_source _
  mem_target _ := h.mem_target _
  mem_nodePairs ht := Sym2.eq_swap ▸ h.mem_nodePairs ht
  cover y hy := (h.cover y hy).elim fun β hβ => ⟨!β, by simpa using hβ⟩

/-- The common node coordinates in the other order. -/
theorem IsCommonNode.swap {t : α → ℂ} (h : IsCommonNode l i j O u t) :
    IsCommonNode l i j O (fun β => u !β) t where
  continuousOn _ := h.continuousOn _
  isNodeCoordinate := h.isNodeCoordinate.swap
  eventually_isNodeCoordinate := h.eventually_isNodeCoordinate.mono fun _ h => h.swap
  tendsto_zero := h.tendsto_zero
  eventually_mem x hx N hN := by
    have h1 : Continuous fun v : Bool → ℂ => fun β => v !β := by fun_prop
    have h2 := (tendsto_fst (f := l)).prodMk ((h1.tendsto fun β => u (!β) (i x)).comp tendsto_snd)
    simp only [Bool.not_not] at h2
    filter_upwards [h2.eventually (h.eventually_mem x hx N hN)] with r hr y hy he
    exact hr y hy fun β => by simpa using he !β

variable (h : IsNodeCoordinate i O u 0) (hψ : IsBranchChart i O u 0 ψ)

include h hψ

/-- Both coordinates vanish at the node. -/
theorem IsNodeCoordinate.apply_symm_zero (β β' : Bool) : u β' (i ((ψ β).symm 0)) = 0 := by
  obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
  · exact (hψ.apply_symm (hψ.mem_target β' 0 le_rfl (by simp))).2
  · exact h.apply_not_eq_zero hψ rfl (by simp)

/-- The charts at the two branches are disjoint. -/
theorem IsNodeCoordinate.disjoint_source : Disjoint (ψ false).source (ψ true).source := by
  refine disjoint_left.2 fun y hy hy' => ?_
  have hs (β) : y ∈ (ψ β).source := by cases β <;> assumption
  have h0 (β) : u β (i y) = 0 := by
    obtain ⟨β', h1⟩ : ∃ β', u β' (i y) = 0 := by
      rcases mul_eq_zero.1 (h.mul_eq y (hψ.apply_eq false y hy).1) with h1 | h1
      exacts [⟨_, h1⟩, ⟨_, h1⟩]
    rw [← hψ.symm_apply (hs β'), h1, h.apply_symm_zero hψ]
  refine not_isDiag_of_mem_nodePairs (hψ.mem_nodePairs rfl) (Eq.trans ?_ (?_ : y = _))
  · rw [← h0 false, hψ.symm_apply hy]
  · rw [← h0 true, hψ.symm_apply hy']

/-- The points where both coordinates vanish are the branches of the node. -/
theorem IsNodeCoordinate.mem_pair {x : C.carrier} (hx : i x ∈ O) (h0 : ∀ β, u β (i x) = 0) :
    x ∈ s((ψ false).symm 0, (ψ true).symm 0) := by
  have h1 := hψ.mem_nodePairs rfl
  rcases toGlued_eq_iff.1 ((h.apply_eq_iff _ _).1 (h.ext _ _ hx
    (hψ.apply_symm (hψ.mem_target false 0 le_rfl (by simp))).1 fun β =>
      (h0 β).trans (h.apply_symm_zero hψ false β).symm)) with h2 | h2
  · exact h2 ▸ Sym2.mem_mk_left _ _
  · exact eq_of_mem_nodePairs h2 h1 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) ▸
      Sym2.mem_mk_left _ _

end Branches

variable [T2Space E]

/-- A node of the fibre has common node coordinates in the order of its branches. -/
theorem HasNodeChart.exists_isBranchChart (hi : IsNodalFibre π p i) (hb : Tendsto b l (𝓝 p))
    (hj : ∀ᶠ a in l, IsNodalFibre π (b a) (j a)) {k : Fin C.nodes}
    (h : HasNodeChart l i j π (i (C.node k).1)) {W : Set E} (hW : IsOpen W)
    (hkW : i (C.node k).1 ∈ W) :
    ∃ O u t ψ, IsCommonNode l i j O u t ∧ O ⊆ W ∧ IsBranchChart i O u 0 ψ ∧
      ∀ β, (ψ β).symm 0 = (toNodalCurve C).branch (k, β) := by
  obtain ⟨O, u, t, h1, hOW, hx, hx0⟩ := h.exists_isCommonNode hi hb hj (hi.apply_eq _) hW hkW
  obtain ⟨ψ, hψ⟩ := h1.isNodeCoordinate.exists_isBranchChart (by simp)
  have h2 : s((ψ false).symm 0, (ψ true).symm 0) = s((C.node k).1, (C.node k).2) :=
    eq_of_mem_nodePairs (hψ.mem_nodePairs rfl) ⟨k, rfl⟩ (h1.isNodeCoordinate.mem_pair hψ hx hx0)
      (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨O, u, t, ψ, h1, hOW, hψ, fun β => by cases β; exacts [h3, h4]⟩
  · exact ⟨O, _, t, _, h1.swap, hOW, hψ.swap, fun β => by cases β; exacts [h4, h3]⟩

/-- A point of the surface at which the fibre has node coordinates is a branch of a node. -/
theorem HasNodeChart.mem_branchSet (hi : IsNodalFibre π p i) (hb : Tendsto b l (𝓝 p))
    (hj : ∀ᶠ a in l, IsNodalFibre π (b a) (j a)) {x : C.carrier} (h : HasNodeChart l i j π (i x)) :
    x ∈ C.branchSet := by
  obtain ⟨O, u, t, h1, -, hxO, hx0⟩ :=
    h.exists_isCommonNode hi hb hj (hi.apply_eq x) isOpen_univ (mem_univ _)
  obtain ⟨ψ, hψ⟩ := h1.isNodeCoordinate.exists_isBranchChart (by simp)
  exact mem_branchSet_iff.2 ⟨_, hψ.mem_nodePairs rfl, h1.isNodeCoordinate.mem_pair hψ hxO hx0⟩

/-- **Common coordinates exist** for the fibres near a given one. -/
theorem exists_isCommonSystem (hi : IsNodalFibre π p i) (hb : Tendsto b l (𝓝 p))
    (hj : ∀ᶠ a in l, IsNodalFibre π (b a) (j a))
    (h : ∀ x, π x = p → HasFibreChart l i j π x ∨ HasNodeChart l i j π x) :
    (∀ x ∉ C.branchSet, ∃ O u z φ, IsCommonChart l i j O u z φ ∧ x ∈ z.source) ∧
      ∃ z O u t P v φ, IsCommonSystem l i j z O u t P v φ := by
  have hsm (x) (hx : x ∉ C.branchSet) : HasFibreChart l i j π (i x) :=
    (h _ (hi.apply_eq x)).resolve_right fun h' => hx (h'.mem_branchSet hi hb hj)
  have hno (k) : HasNodeChart l i j π (i (C.node k).1) := by
    refine (h _ (hi.apply_eq _)).resolve_left fun h' => ?_
    obtain ⟨O, u, z, φ, h1, -, hz, hx, -⟩ :=
      h'.exists_isCommonChart hi hb hj isOpen_univ (mem_univ _)
    have he : i (C.node k).1 = i (C.node k).2 :=
      (hi.apply_eq_iff _ _).2 (toGlued_eq_of_mem_nodePairs ⟨k, rfl⟩)
    have hx' : (C.node k).2 ∈ z.source := hz.superset (he.subst (motive := (· ∈ O)) (hz.subset hx))
    exact not_isDiag_of_mem_nodePairs (C := C) ⟨k, rfl⟩
      (z.injOn hx hx' (by rw [h1.apply_eq _ hx, h1.apply_eq _ hx', he]))
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨O, u, z, φ, h1, -, -, h2, -⟩ :=
      (hsm x hx).exists_isCommonChart hi hb hj isOpen_univ (mem_univ _)
    exact ⟨O, u, z, φ, h1, h2⟩
  -- disjoint neighbourhoods of the nodes and marks
  let q : Fin C.nodes ⊕ Fin n → E := Sum.elim (fun k => i (C.node k).1) fun m => i (C.mark m)
  have hq : Injective q := by
    rintro (k | m) (k' | m') he
    all_goals have he' := (hi.apply_eq_iff _ _).1 he
    · have h1 : ∃ β, (toNodalCurve C).branch (k, false) = (toNodalCurve C).branch (k', β) := by
        rcases toGlued_eq_iff.1 he' with h2 | h2
        · exact ⟨false, h2⟩
        have h3 : s((C.node k).1, (C.node k').1) = s((C.node k').1, (C.node k').2) :=
          eq_of_mem_nodePairs h2 ⟨k', rfl⟩ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
        exacts [⟨false, h4⟩, ⟨true, h4⟩]
      obtain ⟨β, h1⟩ := h1
      exact congrArg (fun s : Fin C.nodes × Bool => Sum.inl s.1) (C.injective_branch h1)
    · exact (C.mark_ne_branch m' (k, false)
        (eq_of_toGlued_eq (mark_notMem_branchSet C m') he'.symm)).elim
    · exact (C.mark_ne_branch m (k', false)
        (eq_of_toGlued_eq (mark_notMem_branchSet C m) he')).elim
    · exact congrArg _ (C.injective_mark (eq_of_toGlued_eq (mark_notMem_branchSet C m) he'))
  obtain ⟨W, hW, hWd⟩ := (finite_range q).t2_separation
  choose O u t ψ hO hOW hψ hψ0 using fun k =>
    (hno k).exists_isBranchChart hi hb hj (hW (q (.inl k))).2 (hW _).1
  choose P v z φ hP hPW hzs hzm hz0 hz1 using fun m =>
    (hsm _ (mark_notMem_branchSet C m)).exists_isCommonChart hi hb hj (hW (q (.inr m))).2 (hW _).1
  have hd : Pairwise (Disjoint on Sum.elim O P) := fun s s' hs => by
    have h1 (s) : Sum.elim O P s ⊆ W (q s) := by
      cases s
      exacts [hOW _, hPW _]
    exact (hWd (mem_range_self s) (mem_range_self s') (hq.ne hs)).mono (h1 s) (h1 s')
  let Z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ :=
    Sum.elim (fun s => ψ s.1 s.2) z
  have hZ (s) : Z s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧ specialPoint C s ∈ (Z s).source ∧
      Z s (specialPoint C s) = 0 ∧ closedBall 0 1 ⊆ (Z s).target := by
    rcases s with ⟨k, β⟩ | m
    · have h1 : 0 ∈ (ψ k β).target := (hψ k).mem_target β 0 le_rfl (by simp)
      rw [show specialPoint C (.inl (k, β)) = (ψ k β).symm 0 from (hψ0 k β).symm]
      exact ⟨(hψ k).mem_atlas β, (ψ k β).map_target h1, (ψ k β).right_inv h1, fun w hw =>
        (hψ k).mem_target β w (by simp) (mem_closedBall_zero_iff.1 hw)⟩
    · exact ⟨(hP m).mem_atlas, hzm m, hz0 m, hz1 m⟩
  have hs : Pairwise (Disjoint on fun s => (Z s).source) := fun s s' hss => by
    have h1 (s) : (Z s).source ⊆ i ⁻¹' Sum.elim O P (Sum.map Prod.fst id s) := by
      rcases s with ⟨k, β⟩ | m
      exacts [fun y hy => ((hψ k).apply_eq β y hy).1, (hzs m).subset]
    by_cases h2 : Sum.map Prod.fst id s = Sum.map Prod.fst id s'
    · rcases s with ⟨k, β⟩ | m <;> rcases s' with ⟨k', β'⟩ | m' <;> cases h2
      · have h3 := (hO k).isNodeCoordinate.disjoint_source (hψ k)
        cases β <;> cases β'
        exacts [absurd rfl hss, h3, h3.symm, absurd rfl hss]
      · exact absurd rfl hss
    · exact ((hd h2).preimage i).mono (h1 s) (h1 s')
  have hZs (s) : (Z s).symm '' closedBall 0 1 ⊆ (Z s).source :=
    image_subset_iff.2 fun w hw => (Z s).map_target ((hZ s).2.2.2 hw)
  exact ⟨Z, O, u, t, P, v, φ, ⟨hZ, fun s s' hss => (hs hss).mono (hZs s) (hZs s')⟩, hO, hψ, hP, hd⟩

end StableMappingClass.Moduli
