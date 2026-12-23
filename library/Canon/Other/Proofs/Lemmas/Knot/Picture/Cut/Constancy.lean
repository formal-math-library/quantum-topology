import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Motion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Transport

/-!
# The piece outside the disc of a column is constant

The motion of a column carries the piece outside its disc at the first time to the piece at the
last: the crossings move by an isotopy of the plane that keeps the disc, and the numbered ends,
their flags, the pairing and the circles go along.

## Main definitions

* `LinkCobordism.ColumnMotion.planeMap`, `LinkCobordism.ColumnMotion.spaceMap`: the motion from
  the first time to the last.

## Main results

* `LinkCobordism.IsColumn.exists_piece_transport`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private lemma pos_iff_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hne : ∀ σ ∈ Icc a b, f σ ≠ 0) : 0 < f a ↔ 0 < f b := by
  constructor <;> intro h <;> by_contra hneg
  · obtain ⟨σ, hσ, h0⟩ := intermediate_value_Icc' hab hf ⟨not_lt.1 hneg, h.le⟩
    exact hne σ hσ h0
  · obtain ⟨σ, hσ, h0⟩ := intermediate_value_Icc hab hf ⟨not_lt.1 hneg, h.le⟩
    exact hne σ hσ h0

private lemma hasDerivAt_shadow (L : Link) (i : Fin L.numComponents) (s : ℝ) :
    HasDerivAt (L.shadow i) (deriv (L.curve i) s 0, deriv (L.curve i) s 1) s := by
  have h := ((L.smooth i).differentiable (by simp) s).hasDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s h)

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

namespace ColumnMotion

variable (M : T.ColumnMotion c r c₀ ρ a b)

private lemma shadowTime_section (x : (ℝ × ℝ) × ℝ) :
    shadowTime ((!₂[x.1.1, x.1.2, 0], x.2) : SpaceTime) = x := by
  simp [shadowTime_apply, shadowPoint]

lemma planeFlow_zero (x : (ℝ × ℝ) × ℝ) : M.planeFlow 0 x = x := by
  conv_lhs => rw [← shadowTime_section x]
  rw [← M.shadowTime_flow, M.flow_zero, shadowTime_section]

lemma planeFlow_add (s t : ℝ) (x : (ℝ × ℝ) × ℝ) :
    M.planeFlow (s + t) x = M.planeFlow s (M.planeFlow t x) := by
  conv_lhs => rw [← shadowTime_section x]
  conv_rhs => rw [← shadowTime_section x]
  rw [← M.shadowTime_flow, M.flow_add, M.shadowTime_flow, M.shadowTime_flow]

lemma planeFlow_time (t : ℝ) (x : (ℝ × ℝ) × ℝ) : (M.planeFlow t x).2 = x.2 + t := by
  conv_lhs => rw [← shadowTime_section x]
  rw [← M.shadowTime_flow]
  exact M.flow_time t _

lemma shadowPoint_flow (t : ℝ) (p : SpaceTime) :
    shadowPoint (M.flow t p) = (M.planeFlow t (shadowPoint p, p.2)).1 :=
  congrArg Prod.fst (M.shadowTime_flow t p)

private lemma planeFlow_back {t : ℝ} {σ σ' : ℝ} (h : σ + t = σ') (P : ℝ × ℝ) :
    (M.planeFlow (-t) ((M.planeFlow t (P, σ)).1, σ')).1 = P := by
  have e : ((M.planeFlow t (P, σ)).1, σ') = M.planeFlow t (P, σ) :=
    Prod.ext rfl (by rw [M.planeFlow_time]; exact h.symm)
  rw [e, ← M.planeFlow_add, neg_add_cancel, M.planeFlow_zero]

private lemma flow_back {t : ℝ} {σ σ' : ℝ} (h : σ + t = σ') (x : EuclideanSpace ℝ (Fin 3)) :
    (M.flow (-t) ((M.flow t (x, σ)).1, σ')).1 = x := by
  have e : ((M.flow t (x, σ)).1, σ') = M.flow t (x, σ) :=
    Prod.ext rfl (by rw [M.flow_time]; exact h.symm)
  rw [e, ← M.flow_add, neg_add_cancel, M.flow_zero]

/-- The motion of the plane from the first time to the last. -/
def planeMap : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun P := (M.planeFlow (b - a) (P, a)).1
  invFun P := (M.planeFlow (-(b - a)) (P, b)).1
  left_inv P := M.planeFlow_back (by ring) P
  right_inv P := by simpa using M.planeFlow_back (t := -(b - a)) (σ := b) (σ' := a) (by ring) P
  continuous_toFun := (M.continuous_planeFlow.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (M.continuous_planeFlow.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

/-- The motion of space from the first time to the last. -/
def spaceMap : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := (M.flow (b - a) (x, a)).1
  invFun x := (M.flow (-(b - a)) (x, b)).1
  left_inv x := M.flow_back (by ring) x
  right_inv x := by simpa using M.flow_back (t := -(b - a)) (σ := b) (σ' := a) (by ring) x
  continuous_toFun := (M.contDiff_flow.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (M.contDiff_flow.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

lemma flow_eq_spaceMap (x : EuclideanSpace ℝ (Fin 3)) :
    M.flow (b - a) (x, a) = (M.spaceMap x, b) :=
  Prod.ext rfl ((M.flow_time _ _).trans (add_sub_cancel a b))

lemma spaceMap_shadow (x : EuclideanSpace ℝ (Fin 3)) :
    (M.spaceMap x 0, M.spaceMap x 1) = M.planeMap (x 0, x 1) :=
  M.shadowPoint_flow (b - a) (x, a)

lemma planeMap_mem_openRoundDisc_iff (P : ℝ × ℝ) :
    M.planeMap P ∈ openRoundDisc c r ↔ P ∈ openRoundDisc c r :=
  M.mem_openRoundDisc_iff (b - a) (P, a)

lemma planeMap_of_notMem {P : ℝ × ℝ} (hP : P ∉ openRoundDisc c₀ ρ) : M.planeMap P = P :=
  M.eq_of_notMem (b - a) (P, a) hP

lemma planeMap_mem_large_iff (P : ℝ × ℝ) :
    M.planeMap P ∈ openRoundDisc c₀ ρ ↔ P ∈ openRoundDisc c₀ ρ := by
  refine ⟨fun h => by_contra fun hP => hP (M.planeMap_of_notMem hP ▸ h), fun hP => ?_⟩
  by_contra h
  exact h (by rwa [M.planeMap.injective (M.planeMap_of_notMem h)])

/-- A motion keeps the moving part of the picture. -/
lemma isMovingPart_iff (t : ℝ) (x : (ℝ × ℝ) × ℝ) :
    T.IsMovingPart c r a b (M.planeFlow t x).1 ↔ T.IsMovingPart c r a b x.1 :=
  or_congr_left (not_congr (M.mem_openRoundDisc_iff t x))

/-- The orbit of a moving point of the picture on the surface stays on it and moving. -/
lemma orbit_mem {p : SpaceTime} (hp : p ∈ T.carrier) (ht : p.2 ∈ Icc a b)
    (hmov : T.IsMovingPart c r a b (shadowPoint p)) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    M.flow (σ - p.2) p ∈ T.carrier ∧ (M.flow (σ - p.2) p).2 = σ ∧
      T.IsMovingPart c r a b (shadowPoint (M.flow (σ - p.2) p)) :=
  ⟨(M.eventually_flow_mem p hp ht hmov).self_of_nhds hp ht σ hσ,
    (M.flow_time _ _).trans (add_sub_cancel _ _), by
      rw [M.shadowPoint_flow, M.isMovingPart_iff]
      exact hmov⟩

/-- Over the moving part of the picture the motion carries the slice at the first time onto the
one at the last. -/
lemma spaceMap_mem_image_iff (hab : a < b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {x : EuclideanSpace ℝ (Fin 3)} (hx : T.IsMovingPart c r a b (x 0, x 1)) :
    M.spaceMap x ∈ L'.image ↔ x ∈ L.image := by
  rw [← hL.1, ← hL'.1]
  constructor <;> intro h
  · have h' := (M.orbit_mem (p := (M.spaceMap x, b)) h (right_mem_Icc.2 hab.le)
      (by
        show T.IsMovingPart c r a b (M.spaceMap x 0, M.spaceMap x 1)
        rw [M.spaceMap_shadow]
        exact (M.isMovingPart_iff (b - a) ((x 0, x 1), a)).2 hx)
      (left_mem_Icc.2 hab.le)).1
    rwa [← M.flow_eq_spaceMap, M.flow_time, add_sub_cancel, ← M.flow_add, sub_add_sub_cancel,
      sub_self, M.flow_zero] at h'
  · have h' := (M.orbit_mem (p := (x, a)) h (left_mem_Icc.2 hab.le) hx (right_mem_Icc.2 hab.le)).1
    rwa [M.flow_eq_spaceMap] at h'

/-- The path of a point of the first slice. -/
def track (L : Link) (i : Fin L.numComponents) (s σ : ℝ) : SpaceTime :=
  M.flow (σ - a) (L.curve i s, a)

/-- The velocity of the moved strand. -/
def trackVelocity (L : Link) (i : Fin L.numComponents) (s σ : ℝ) : SpaceTime :=
  fderiv ℝ (fun z : ℝ × SpaceTime => M.flow z.1 z.2) (σ - a, (L.curve i s, a))
    (0, (deriv (L.curve i) s, 0))

lemma continuous_track (i : Fin L.numComponents) (s : ℝ) : Continuous (M.track L i s) :=
  M.contDiff_flow.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)

lemma continuous_trackVelocity (i : Fin L.numComponents) (s : ℝ) :
    Continuous (M.trackVelocity L i s) :=
  ((M.contDiff_flow.continuous_fderiv (by simp)).comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)).clm_apply continuous_const

lemma track_start (i : Fin L.numComponents) (s : ℝ) : M.track L i s a = (L.curve i s, a) := by
  simp [track, M.flow_zero]

lemma track_end (i : Fin L.numComponents) (s : ℝ) :
    M.track L i s b = (M.spaceMap (L.curve i s), b) :=
  M.flow_eq_spaceMap _

lemma track_time (i : Fin L.numComponents) (s σ : ℝ) : (M.track L i s σ).2 = σ :=
  (M.flow_time _ _).trans (add_sub_cancel _ _)

lemma hasDerivAt_track (i : Fin L.numComponents) (s σ : ℝ) :
    HasDerivAt (fun u => M.track L i u σ) (M.trackVelocity L i s σ) s :=
  ((M.contDiff_flow.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_const s (σ - a)).prodMk
      (((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a)))

lemma trackVelocity_time (i : Fin L.numComponents) (s σ : ℝ) :
    (M.trackVelocity L i s σ).2 = 0 := by
  have h := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt s
    (M.hasDerivAt_track i s σ)
  have h' : HasDerivAt (fun u => (M.track L i u σ).2) (M.trackVelocity L i s σ).2 s := h
  simp only [M.track_time] at h'
  exact h'.unique (hasDerivAt_const s σ)

lemma trackVelocity_start (i : Fin L.numComponents) (s : ℝ) :
    M.trackVelocity L i s a = (deriv (L.curve i) s, 0) := by
  have h := M.hasDerivAt_track (L := L) i s a
  simp only [M.track_start] at h
  exact h.unique
    (((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a))

lemma trackVelocity_ne_zero (i : Fin L.numComponents) (s σ : ℝ) :
    M.trackVelocity L i s σ ≠ 0 := fun h0 => by
  have hflow : Differentiable ℝ fun p : SpaceTime => M.flow (-(σ - a)) p :=
    (M.contDiff_flow.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h := (hflow (M.track L i s σ)).hasFDerivAt.comp_hasDerivAt s (M.hasDerivAt_track i s σ)
  rw [h0, map_zero] at h
  have heq : (fun p => M.flow (-(σ - a)) p) ∘ (fun u => M.track L i u σ) =
      fun u => (L.curve i u, a) := funext fun u => by
    simp only [comp_apply, track, ← M.flow_add, neg_add_cancel, M.flow_zero]
  rw [heq] at h
  exact L.deriv_ne_zero i s (congrArg Prod.fst
    ((((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a)).unique h))

/-- The facts along the track of a moving point. -/
lemma track_mem (hab : a < b) (hL : T.IsSliceAt a L) {i : Fin L.numComponents} {s : ℝ}
    (hs : T.IsMovingPart c r a b (L.shadow i s)) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    M.track L i s σ ∈ T.carrier ∧ T.IsMovingPart c r a b (shadowPoint (M.track L i s σ)) ∧
      M.trackVelocity L i s σ ∈ tangentSpan T.carrier (M.track L i s σ) ∧
      M.field (M.track L i s σ) ∈ tangentSpan T.carrier (M.track L i s σ) ∧
      LinearIndependent ℝ ![M.field (M.track L i s σ), M.trackVelocity L i s σ] := by
  have hT : ∀ u, ((L.curve i u, a) : SpaceTime) ∈ T.carrier := fun u =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)
  obtain ⟨hmem, htime, hout⟩ := M.orbit_mem (p := (L.curve i s, a)) (hT s) (left_mem_Icc.2 hab.le)
    hs hσ
  have hev : ∀ᶠ u in 𝓝 s, M.track L i u σ ∈ T.carrier := by
    have hc : ContinuousAt (fun u => ((L.curve i u, a) : SpaceTime)) s :=
      ((L.smooth i).continuous.prodMk continuous_const).continuousAt
    filter_upwards [hc.eventually
      (M.eventually_flow_mem (L.curve i s, a) (hT s) (left_mem_Icc.2 hab.le) hs)] with u hu
    exact hu (hT u) (left_mem_Icc.2 hab.le) σ hσ
  refine ⟨hmem, hout, mem_tangentSpan_of_eventually (γ := fun u => M.track L i u σ) (a := s)
      (M.hasDerivAt_track i s σ) hev,
    M.field_mem _ hmem (htime.symm ▸ hσ) hout, LinearIndependent.pair_iff.2 fun p q h => ?_⟩
  have h2 := congrArg Prod.snd h
  simp only [Prod.snd_add, Prod.smul_snd, M.field_time, M.trackVelocity_time, smul_eq_mul, mul_one,
    mul_zero, add_zero, Prod.snd_zero] at h2
  simp only [h2, zero_smul, zero_add, smul_eq_zero] at h
  exact ⟨h2, h.resolve_right (M.trackVelocity_ne_zero i s σ)⟩

/-- Two independent tangent vectors combine to every other. -/
private lemma exists_eq_smul {p v w x : SpaceTime} (hp : p ∈ T.carrier)
    (hv : v ∈ tangentSpan T.carrier p) (hw : w ∈ tangentSpan T.carrier p)
    (hx : x ∈ tangentSpan T.carrier p) (hli : LinearIndependent ℝ ![v, w]) :
    ∃ α β : ℝ, x = α • v + β • w := by
  obtain ⟨c₁, c₂, hcl, hspan, -⟩ := T.exists_curves hp
  have hr : ∀ x y : SpaceTime, Set.range ![x, y] = {x, y} := fun x y =>
    Matrix.range_cons_cons_empty x y ![]
  have heq : Submodule.span ℝ {v, w} = tangentSpan T.carrier p := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro z (rfl | rfl)
      exacts [hv, hw]
    · rw [hspan, ← hr, ← hr, finrank_span_eq_card hcl, finrank_span_eq_card hli]
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.1 (heq ▸ hx)
  exact ⟨α, β, h.symm⟩

/-- The motion carries the first slice forwards onto the last. -/
lemma exists_forward (hab : a < b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {i : Fin L.numComponents} {s : ℝ} (hs : T.IsMovingPart c r a b (L.shadow i s))
    {j : Fin L'.numComponents} {t : ℝ} (hjt : L'.curve j t = M.spaceMap (L.curve i s)) :
    ∃ k : ℝ, 0 < k ∧ M.trackVelocity L i s b = k • ((deriv (L'.curve j) t, 0) : SpaceTime) := by
  have hstart : T.IsPositiveFrame (M.track L i s a) (M.field (M.track L i s a))
      (M.trackVelocity L i s a) := by
    obtain ⟨hmem, -, hvel, hfield, hli⟩ := M.track_mem hab hL hs (left_mem_Icc.2 hab.le)
    obtain ⟨w, hw2, hw⟩ := hL.2 i s
    rw [M.trackVelocity_start] at hvel hli ⊢
    rw [M.track_start] at hmem hvel hfield hli ⊢
    obtain ⟨hwT, -⟩ := T.mem_tangentSpan_of_isPositiveFrame hw
    obtain ⟨α, β, hαβ⟩ := exists_eq_smul hmem hfield hvel hwT hli
    have hα : α = w.2 := by simpa [M.field_time] using (congrArg Prod.snd hαβ).symm
    refine (T.isPositiveFrame_of_combination hfield hvel (a := α) (b := β) (c := 1)
      (by rwa [one_smul, ← hαβ])).1 ?_
    rwa [mul_one, hα]
  obtain ⟨hmem, -, hvel, hfield, hli⟩ := M.track_mem hab hL hs (right_mem_Icc.2 hab.le)
  have hend : T.IsPositiveFrame (M.track L i s b) (M.field (M.track L i s b))
      (M.trackVelocity L i s b) :=
    (T.isPositiveFrame_iff_of_path hab.le (M.continuous_track i s).continuousOn
      (M.continuous_field.comp (M.continuous_track i s)).continuousOn
      (M.continuous_trackVelocity i s).continuousOn fun σ hσ =>
        let ⟨h1, _, h3, h4, h5⟩ := M.track_mem hab hL hs hσ
        ⟨h1, h4, h3, h5⟩).1 hstart
  obtain ⟨w, hw2, hw⟩ := hL'.2 j t
  rw [hjt, ← M.track_end] at hw
  obtain ⟨hwT, hxT⟩ := T.mem_tangentSpan_of_isPositiveFrame hw
  set x : SpaceTime := (deriv (L'.curve j) t, 0)
  obtain ⟨α, β, hαβ⟩ := exists_eq_smul hmem hfield hvel hxT hli
  have hα : α = 0 := by
    simpa [x, M.field_time, M.trackVelocity_time] using (congrArg Prod.snd hαβ).symm
  rw [hα, zero_smul, zero_add] at hαβ
  obtain ⟨α', β', hw'⟩ := exists_eq_smul hmem hfield hvel hwT hli
  have hα' : α' = w.2 := by
    simpa [M.field_time, M.trackVelocity_time] using (congrArg Prod.snd hw').symm
  have hx0 : x ≠ 0 := fun h => L'.deriv_ne_zero j t (congrArg Prod.fst h)
  have hβ : β ≠ 0 := fun h => hx0 (by rw [hαβ, h, zero_smul])
  rcases hβ.lt_or_gt with hneg | hpos
  · exact absurd hend (fun he => T.not_isPositiveFrame_swap he
      ((T.isPositiveFrame_of_combination hfield hvel (a := α') (b := β') (c := β)
        (by rwa [← hw', ← hαβ])).2 (mul_neg_of_pos_of_neg (hα' ▸ hw2) hneg)))
  · exact ⟨β⁻¹, inv_pos.2 hpos, by rw [hαβ, smul_smul, inv_mul_cancel₀ hβ, one_smul]⟩

lemma hasDerivAt_spaceMap_curve (i : Fin L.numComponents) (s : ℝ) :
    HasDerivAt (fun u => M.spaceMap (L.curve i u)) (M.trackVelocity L i s b).1 s :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt s
    (M.hasDerivAt_track i s b)

/-- The flags and the numbering by angle at a kept circle of the moving part go along. -/
lemma isRimList_map_of_keeps (hab : a < b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {c₁ : ℝ × ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hmov : ∀ P : ℝ × ℝ, (P.1 - c₁.1) ^ 2 + (P.2 - c₁.2) ^ 2 = r₁ ^ 2 → T.IsMovingPart c r a b P)
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c₁.1) ^ 2 + (p.1 1 - c₁.2) ^ 2 = r₁ ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c₁.1) * v.1 0 + (p.1 1 - c₁.2) * v.1 1 = 0 → v = 0)
    (hkeep : (∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c₁ r₁ ↔ x.1 ∈ openRoundDisc c₁ r₁) ∧
      (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c₁ r₁ ↔ x.1 ∈ roundDisc c₁ r₁) ∧
      ∀ x θ, x.1 = circlePlanePoint c₁ r₁ θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u x).1 = circlePlanePoint c₁ r₁ (φ u))
    {k : ℕ} {e : Fin k → PictureEnd} (he : L.IsRimList c₁ r₁ e) :
    L'.IsRimList c₁ r₁ fun j => Prod.map M.spaceMap id (e j) := by
  have houtside : ∀ P : ℝ × ℝ, (P.1 - c₁.1) ^ 2 + (P.2 - c₁.2) ^ 2 = r₁ ^ 2 →
      P ∉ openRoundDisc c₁ r₁ := fun P hP h => lt_irrefl _ (hP.symm.trans_lt h)
  refine ⟨fun m => ?_, fun j t hjt => ?_, ?_⟩
  · obtain ⟨i, s, hs, hne, hflag⟩ := he.1 m
    have hon : ((L.shadow i s).1 - c₁.1) ^ 2 + ((L.shadow i s).2 - c₁.2) ^ 2 = r₁ ^ 2 := by
      simpa only [Link.shadow, hs] using he.sq_add_sq m
    have hnot := houtside _ hon
    have hout : T.IsMovingPart c r a b (L.shadow i s) := hmov _ hon
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff hab hL hL'
      (x := L.curve i s) hout).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨μ, hμ, hvel⟩ := M.exists_forward hab hL hL' hout hjt
    set q := M.track L i s
    set v := M.trackVelocity L i s
    let f : ℝ → ℝ := fun σ => ((q σ).1 0 - c₁.1) * (v σ).1 0 + ((q σ).1 1 - c₁.2) * (v σ).1 1
    have hf : Continuous f := by
      have h1 := (M.continuous_track (L := L) i s).fst
      have h2 := (M.continuous_trackVelocity (L := L) i s).fst
      fun_prop
    have hzero : ∀ σ ∈ Icc a b, f σ ≠ 0 := fun σ hσ h0 => by
      obtain ⟨h1, -, h3, -, -⟩ := M.track_mem hab hL hout hσ
      have h2 : shadowPoint (M.track L i s σ) ∉ openRoundDisc c₁ r₁ := by
        rw [track, M.shadowPoint_flow, hkeep.1]
        exact hnot
      refine M.trackVelocity_ne_zero i s σ (hrimT _ h1
        ((M.track_time i s σ).symm ▸ hσ) (le_antisymm ?_ (not_lt.1 h2)) _ h3
        (M.trackVelocity_time i s σ) h0)
      show shadowPoint (M.track L i s σ) ∈ roundDisc c₁ r₁
      rw [track, M.shadowPoint_flow, hkeep.2.1]
      exact le_of_eq hon
    have ha : f a = L.radialSpeed c₁ i s := by
      simp only [f, q, v, M.track_start, M.trackVelocity_start, Link.radialSpeed,
        (hasDerivAt_shadow L i s).deriv, Link.shadow]
    have hb : f b = μ * L'.radialSpeed c₁ j t := by
      simp only [f, q, v, M.track_end, hvel, Link.radialSpeed, (hasDerivAt_shadow L' j t).deriv,
        Link.shadow, hjt, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨j, t, hjt.trans (congrArg M.spaceMap hs), fun h => hzero b (right_mem_Icc.2 hab.le)
      (by rw [hb, h, mul_zero]), ?_⟩
    show (e m).2 = true ↔ _
    rw [hflag, ← ha, pos_iff_of_continuousOn hab.le hf.continuousOn hzero, hb,
      mul_pos_iff_of_pos_left hμ]
  · have hclosed : ((M.spaceMap.symm (L'.curve j t) 0, M.spaceMap.symm (L'.curve j t) 1) :
        ℝ × ℝ) ∈ roundDisc c₁ r₁ := by
      refine (hkeep.2.1 (b - a) (_, a)).1 ?_
      show M.planeMap _ ∈ _
      rw [← M.spaceMap_shadow, M.spaceMap.apply_symm_apply]
      exact le_of_eq hjt
    have hout : ((M.spaceMap.symm (L'.curve j t) 0, M.spaceMap.symm (L'.curve j t) 1) : ℝ × ℝ) ∉
        openRoundDisc c₁ r₁ := fun h => by
      have := (hkeep.1 (b - a) (_, a)).2 h
      change M.planeMap _ ∈ _ at this
      rw [← M.spaceMap_shadow, M.spaceMap.apply_symm_apply] at this
      exact houtside _ hjt this
    have hmem : M.spaceMap.symm (L'.curve j t) ∈ L.image :=
      (M.spaceMap_mem_image_iff hab hL hL'
        (hmov _ (le_antisymm hclosed (not_lt.1 hout)))).1
        (by rw [M.spaceMap.apply_symm_apply]; exact mem_iUnion.2 ⟨j, t, rfl⟩)
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hmem
    obtain ⟨m, hm⟩ := he.2.1 i s (by
      show (L.curve i s 0 - c₁.1) ^ 2 + (L.curve i s 1 - c₁.2) ^ 2 = r₁ ^ 2
      rw [hs]
      exact le_antisymm hclosed (not_lt.1 hout))
    exact ⟨m, by simp only [Prod.map_fst, hm, hs, M.spaceMap.apply_symm_apply]⟩
  · obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
    choose φ hφc hφ0 hφ using fun m =>
      hkeep.2.2 (((e m).1 0, (e m).1 1), a) (θ m) (hθ m)
    have hpi := Real.two_pi_pos
    have hgap : ∀ m m', m < m' → φ m' (b - a) - φ m (b - a) ∈ Ioo 0 (2 * Real.pi) := by
      intro m m' hlt
      set g : ℝ → ℝ := fun u => φ m' u - φ m u
      have hg : Continuous g := (hφc m').sub (hφc m)
      have hne : ∀ u, g u ≠ 0 ∧ g u ≠ 2 * Real.pi := fun u => by
        have key : ¬ circlePlanePoint c₁ r₁ (φ m' u) = circlePlanePoint c₁ r₁ (φ m u) := fun h => by
          rw [← hφ, ← hφ] at h
          have h' : M.planeFlow u (((e m').1 0, (e m').1 1), a) =
              M.planeFlow u (((e m).1 0, (e m).1 1), a) :=
            Prod.ext h (by rw [M.planeFlow_time, M.planeFlow_time])
          have h'' := congrArg (M.planeFlow (-u)) h'
          simp only [← M.planeFlow_add, neg_add_cancel, M.planeFlow_zero, Prod.mk.injEq] at h''
          exact hlt.ne' (he.injective_shadow hr₁ (Prod.ext h''.1.1 h''.1.2))
        refine ⟨fun h => key (by rw [sub_eq_zero.1 h]), fun h => key ?_⟩
        rw [sub_eq_iff_eq_add'.1 h]
        simp [circlePlanePoint]
      have h0 : g 0 ∈ Ioo 0 (2 * Real.pi) := by
        simp only [g, hφ0]
        exact ⟨sub_pos.2 (hmono hlt), by linarith [hspan m m']⟩
      constructor <;> by_contra hnot
      · obtain ⟨u, -, hu⟩ := intermediate_value_Icc' (sub_nonneg.2 hab.le) hg.continuousOn
          ⟨not_lt.1 hnot, h0.1.le⟩
        exact (hne u).1 hu
      · obtain ⟨u, -, hu⟩ := intermediate_value_Icc (sub_nonneg.2 hab.le) hg.continuousOn
          ⟨h0.2.le, not_lt.1 hnot⟩
        exact (hne u).2 hu
    refine ⟨fun m => φ m (b - a), fun m m' hlt => sub_pos.1 (hgap m m' hlt).1, fun m m' => ?_,
      fun m => (M.spaceMap_shadow _).trans (hφ m (b - a))⟩
    rcases lt_trichotomy m m' with h | rfl | h
    · linarith [(hgap m m' h).2]
    · linarith
    · linarith [(hgap m' m h).1]

/-- The flags at the disc and the numbering by angle go along. -/
lemma isRimList_map (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {k : ℕ} {e : Fin k → PictureEnd} (he : L.IsRimList c r e) :
    L'.IsRimList c r fun j => Prod.map M.spaceMap id (e j) :=
  M.isRimList_map_of_keeps hcol.lt hL hL' hcol.radius_pos
    (fun _ hP => .inl fun h => lt_irrefl _ (hP.symm.trans_lt h)) hcol.rim_transverse
    ⟨M.mem_openRoundDisc_iff, M.mem_roundDisc_iff, M.exists_angle⟩ he

/-- The slots at a moving crossing go along. -/
lemma isSlotList_map (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {P : ℝ × ℝ} (hP : T.IsMovingPart c r a b P) {k : ℕ} {e : Fin k → PictureEnd}
    (he : L.IsSlotList P e) :
    L'.IsSlotList (M.planeMap P) fun j => Prod.map M.spaceMap id (e j) := by
  have hab := hcol.lt
  obtain ⟨hk, ⟨i, s⟩, ⟨i', s'⟩, positive, hu, hw, hz, hcr, hpos, honly, hlist⟩ := he
  dsimp only at hu hw hz hcr hpos honly hlist
  have hout : T.IsMovingPart c r a b (L.shadow i s) := hu ▸ hP
  have hout' : T.IsMovingPart c r a b (L.shadow i' s') := hw ▸ hP
  obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff hab hL hL'
    (x := L.curve i s) hout).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
  obtain ⟨j', t', hjt'⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff hab hL hL'
    (x := L.curve i' s') hout').2 (mem_iUnion.2 ⟨i', s', rfl⟩))
  obtain ⟨μ, hμ, hvel⟩ := M.exists_forward hab hL hL' hout hjt
  obtain ⟨μ', hμ', hvel'⟩ := M.exists_forward hab hL hL' hout' hjt'
  have hsame : ∀ σ, shadowPoint (M.track L i s σ) = shadowPoint (M.track L i' s' σ) := fun σ => by
    simp only [track, M.shadowPoint_flow]
    exact congrArg (fun Q => (M.planeFlow (σ - a) (Q, a)).1) (hu.trans hw.symm)
  have hne : ∀ σ, M.track L i s σ ≠ M.track L i' s' σ := fun σ h => by
    have h' := congrArg (M.flow (-(σ - a))) h
    simp only [track, ← M.flow_add, neg_add_cancel, M.flow_zero, Prod.mk.injEq, and_true] at h'
    rw [h'] at hz
    exact lt_irrefl _ hz
  -- the heights keep their order and the crossing its sign
  let g : ℝ → ℝ := fun σ => (M.track L i s σ).1 2 - (M.track L i' s' σ).1 2
  have hg : Continuous g := by
    have h1 := (M.continuous_track (L := L) i s).fst
    have h2 := (M.continuous_track (L := L) i' s').fst
    fun_prop
  have hg0 : ∀ σ ∈ Icc a b, g σ ≠ 0 := fun σ _ h0 => hne σ (by
    have hxy := hsame σ
    simp only [shadowPoint, Prod.mk.injEq] at hxy
    refine Prod.ext ?_ ((M.track_time i s σ).trans (M.track_time i' s' σ).symm)
    ext m
    fin_cases m
    exacts [hxy.1, hxy.2, sub_eq_zero.1 h0])
  let f : ℝ → ℝ := fun σ => Link.planeCross (shadowPoint (M.trackVelocity L i s σ))
    (shadowPoint (M.trackVelocity L i' s' σ))
  have hf : Continuous f := by
    have h1 := (M.continuous_trackVelocity (L := L) i s).fst
    have h2 := (M.continuous_trackVelocity (L := L) i' s').fst
    simp only [f, Link.planeCross, shadowPoint]
    fun_prop
  have hf0 : ∀ σ ∈ Icc a b, f σ ≠ 0 := fun σ hσ h0 => by
    obtain ⟨h1, h2, h3, -, -⟩ := M.track_mem hab hL hout hσ
    obtain ⟨h1', h2', h3', -, -⟩ := M.track_mem hab hL hout' hσ
    rcases (hcol.generic_moving hσ).2.1 _ ⟨h1, M.track_time i s σ, h2⟩ _
      ⟨h1', M.track_time i' s' σ, h2'⟩ (hsame σ) (hne σ) _ h3 _ h3' (M.trackVelocity_time i s σ)
      (M.trackVelocity_time i' s' σ) h0 with h | h
    exacts [M.trackVelocity_ne_zero i s σ h, M.trackVelocity_ne_zero i' s' σ h]
  have hfa : f a = Link.planeCross (deriv (L.shadow i) s) (deriv (L.shadow i') s') := by
    simp only [f, M.trackVelocity_start, shadowPoint, (hasDerivAt_shadow L i s).deriv,
      (hasDerivAt_shadow L i' s').deriv]
  have hfb : f b = μ * μ' * Link.planeCross (deriv (L'.shadow j) t) (deriv (L'.shadow j') t') := by
    simp only [f, hvel, hvel', shadowPoint, (hasDerivAt_shadow L' j t).deriv,
      (hasDerivAt_shadow L' j' t').deriv, Link.planeCross, Prod.smul_fst, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hshadow : ∀ x, (M.spaceMap x 0, M.spaceMap x 1) = M.planeMap (x 0, x 1) := M.spaceMap_shadow
  refine ⟨hk, (j, t), (j', t'), positive, ?_, ?_, ?_, fun h => hf0 b (right_mem_Icc.2 hab.le)
    (by rw [hfb, h, mul_zero]), ?_, fun m u hm => ?_, fun m => ?_⟩
  · show (L'.curve j t 0, L'.curve j t 1) = _
    rw [hjt, hshadow]
    exact congrArg M.planeMap hu
  · show (L'.curve j' t' 0, L'.curve j' t' 1) = _
    rw [hjt', hshadow]
    exact congrArg M.planeMap hw
  · have h := (pos_iff_of_continuousOn hab.le hg.continuousOn hg0).1 (by
      simp only [g, M.track_start]
      linarith)
    simp only [g, M.track_end, sub_pos] at h
    rwa [← hjt, ← hjt'] at h
  · rw [hpos, ← hfa, pos_iff_of_continuousOn hab.le hf.continuousOn hf0, hfb,
      mul_pos_iff_of_pos_left (mul_pos hμ hμ')]
  · have hx :
        ((M.spaceMap.symm (L'.curve m u) 0, M.spaceMap.symm (L'.curve m u) 1) : ℝ × ℝ) = P := by
      refine M.planeMap.injective ?_
      rw [← hshadow, M.spaceMap.apply_symm_apply]
      exact hm
    obtain ⟨l, v, hlv⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff hab hL hL'
      (x := M.spaceMap.symm (L'.curve m u)) (hx ▸ hP)).1
      (by rw [M.spaceMap.apply_symm_apply]; exact mem_iUnion.2 ⟨m, u, rfl⟩))
    refine (honly l v (by rw [← hx, ← hlv]; rfl)).imp (fun h => ?_) fun h => ?_
    · rw [hjt, ← h, hlv, M.spaceMap.apply_symm_apply]
    · rw [hjt', ← h, hlv, M.spaceMap.apply_symm_apply]
  · show Prod.map _ id (e m) = _
    rw [hlist m]
    generalize Fin.cast hk m = n
    fin_cases n <;> simp [hjt, hjt']

end ColumnMotion

variable {d : ℕ} {k : Fin d → ℕ} {l n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}

/-- A motion carries along a piece whose discs it keeps and whose interior, ends and rims are in
its moving part. -/
theorem ColumnMotion.isPiece_map (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') {c₀' : ℝ × ℝ} {ρ' : ℝ} (M : T.ColumnMotion c r c₀' ρ' a b)
    (h : L.IsPiece R hole rim circle arc)
    (hlarge : ∀ x, M.planeMap x ∈ openRoundDisc R.centre R.radius ↔
      x ∈ openRoundDisc R.centre R.radius)
    (hrim : L'.IsRimList R.centre R.radius fun o => Prod.map M.spaceMap id (rim o))
    (hint : ∀ P ∈ R.interior, T.IsMovingPart c r a b P)
    (hends : ∀ x, T.IsMovingPart c r a b
      ((setsOff hole rim x).1 0, (setsOff hole rim x).1 1))
    (hdiscs : ∀ i c₁ r₁, R.hole i = .disc c₁ r₁ →
      ((∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c₁ r₁ ↔ x.1 ∈ openRoundDisc c₁ r₁) ∧
        (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c₁ r₁ ↔ x.1 ∈ roundDisc c₁ r₁) ∧
        ∀ x θ, x.1 = circlePlanePoint c₁ r₁ θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
          ∀ u, (M.planeFlow u x).1 = circlePlanePoint c₁ r₁ (φ u)) ∧
      (∀ P : ℝ × ℝ, (P.1 - c₁.1) ^ 2 + (P.2 - c₁.2) ^ 2 = r₁ ^ 2 → T.IsMovingPart c r a b P) ∧
      ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
        ((p.1 0 - c₁.1) ^ 2 + (p.1 1 - c₁.2) ^ 2 = r₁ ^ 2) →
        ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - c₁.1) * v.1 0 + (p.1 1 - c₁.2) * v.1 1 = 0 → v = 0)
    (hcross : ∀ i P, R.hole i = .crossing P → T.IsMovingPart c r a b P) :
    L'.IsPiece (R.map M.planeMap) (fun i j => Prod.map M.spaceMap id (hole i j))
      (fun o => Prod.map M.spaceMap id (rim o)) (fun j => M.spaceMap '' circle j) arc := by
  refine h.map M.spaceMap (Ω := {P | T.IsMovingPart c r a b P}) hlarge
    (fun i c₁ r₁ hi x => (hdiscs i c₁ r₁ hi).1.2.1 (b - a) (x, a)) M.spaceMap_shadow hint hends
    (fun x hx => M.spaceMap_mem_image_iff hcol.lt hL hL' hx)
    (fun i s hs j t hjt => ?_) (fun i => ?_) hrim
  · obtain ⟨μ, hμ, hvel⟩ := M.exists_forward hcol.lt hL hL' hs hjt
    refine ⟨μ, hμ, ?_⟩
    have hd := M.hasDerivAt_spaceMap_curve (L := L) i s
    rwa [hvel] at hd
  · have hm := h.isHoleList i
    cases hi : R.hole i with
    | disc c₁ r₁ =>
      rw [hi] at hm
      obtain ⟨hk, hmov, hT⟩ := hdiscs i c₁ r₁ hi
      exact M.isRimList_map_of_keeps hcol.lt hL hL' (h.proper.hole_radius_pos i c₁ r₁ hi) hmov hT
        hk hm
    | crossing P =>
      rw [hi] at hm
      exact M.isSlotList_map hcol hL hL' (hcross i P hi) hm

/-- **The piece outside the disc of a column is constant.** A motion of the column carries the
piece outside the disc at the first time to one at the last, with the same pairing. -/
theorem IsColumn.exists_piece_transport (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (h : L.IsPiece R hole rim circle arc)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc R.centre R.radius)
    {i₀ : Fin d} (hi₀ : R.hole i₀ = .disc c r)
    (hdisc : ∀ i c' r', R.hole i = .disc c' r' → i = i₀) :
    ∃ M : T.ColumnMotion c r R.centre R.radius a b,
      L'.IsPiece (R.map M.planeMap) (fun i j => Prod.map M.spaceMap id (hole i j))
        (fun o => Prod.map M.spaceMap id (rim o)) (fun j => M.spaceMap '' circle j) arc := by
  have hsub : roundDisc c r ⊆ openRoundDisc R.centre R.radius := by
    have := h.proper.subset i₀
    rwa [hi₀] at this
  obtain ⟨M⟩ := hcol.exists_motion hbig hsub
  have hab := hcol.lt
  refine ⟨M, ?_⟩
  have hnone : ∀ o : Fin l, False := fun o => by
    obtain ⟨i, s, hs, -⟩ := h.isRimList.1 o
    have := hbig (L.curve i s, a) (hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩))
      (left_mem_Icc.2 hab.le)
    rw [shadowPoint, hs] at this
    exact h.isRimList.notMem_openRoundDisc o this
  have hcross : ∀ i P, R.hole i = .crossing P → P ∉ roundDisc c r := fun i P hi hP => by
    have hne : i₀ ≠ i := fun he => by rw [← he, hi₀] at hi; simp at hi
    refine Set.disjoint_left.1 (h.proper.disjoint hne)
      (show P ∈ (R.hole i₀).carrier by rw [hi₀]; exact hP) ?_
    rw [hi]
    rfl
  refine M.isPiece_map hcol hL hL' h M.planeMap_mem_large_iff
    ⟨fun o => (hnone o).elim, fun j t hjt => ?_, fun o => (hnone o).elim, fun o => (hnone o).elim,
      fun o => (hnone o).elim, fun o => (hnone o).elim⟩
    (fun x hx => .inl fun hxo => hx.2 (mem_iUnion.2 ⟨i₀, ?_⟩)) (fun x => ?_)
    (fun i c' r' hi => ?_) fun i P hi => .inl fun hP => hcross i P hi (le_of_lt (α := ℝ) hP)
  · have hin := hbig (L'.curve j t, b) (hL'.1.symm.subset (mem_iUnion.2 ⟨j, t, rfl⟩))
      (right_mem_Icc.2 hab.le)
    exact absurd hin fun hlt => lt_irrefl _ (hjt.symm.trans_lt hlt)
  · rw [hi₀]
    exact le_of_lt (α := ℝ) hxo
  · refine .inl ?_
    rcases x with ⟨i, m⟩ | o
    · have hm := h.isHoleList i
      cases hi : R.hole i with
      | disc c' r' =>
        obtain rfl := hdisc i c' r' hi
        rw [hi₀] at hm
        exact hm.notMem_openRoundDisc m
      | crossing P =>
        rw [hi] at hm
        intro hmem
        rw [show setsOff hole rim (Sum.inl ⟨i, m⟩) = hole i m from rfl, hm.shadow_eq m] at hmem
        exact hcross i P hi (le_of_lt (α := ℝ) hmem)
    · exact (hnone o).elim
  · obtain rfl := hdisc i c' r' hi
    rw [hi₀, PictureHole.disc.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨⟨M.mem_openRoundDisc_iff, M.mem_roundDisc_iff, M.exists_angle⟩,
      fun _ hP => .inl fun h => lt_irrefl _ (hP.symm.trans_lt h), hcol.rim_transverse⟩

end LinkCobordism

end Canon
