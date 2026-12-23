/-
The two sides of a wall.
-/
import Canon.Lemmas.TQFT.Defect.ChartTransitions

/-!
# The two sides of a wall

* `SidesAt`: the bulk strata on the two sides of some wall chart at a point.
* `SidesAt.neg`: the other sign exchanges them.
* `SidesAt.unique`, `existsUnique_isSourceTarget`: they depend on the surface stratum and the sign
  alone.
-/

open Set Filter Topology TopologicalSpace SignedModel Metric

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e e' : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X} {σ : ℤˣ}
  {β γ β' γ' T : Set X}

/-- In some wall chart of sign `σ` at `x` the bulk stratum `β` is on the side `y₀ < 0` and `γ` on
the side `0 < y₀`. -/
def SidesAt (S : Stratification halfSpace 3 X) (σ : ℤˣ) (x : X) (β γ : Set X) : Prop :=
  ∃ e, S.IsWallChart σ x e ∧
    ∀ᶠ y in 𝓝 x, (coords e y 0 < 0 → y ∈ β) ∧ (0 < coords e y 0 → y ∈ γ)

theorem IsWallChart.mem_source (h : S.IsWallChart σ x e) : x ∈ e.source :=
  h.1.2.1

theorem IsWallChart.coords_zero (h : S.IsWallChart σ x e) : coords e x 0 = 0 :=
  (h.2.2 x h.mem_source).1.1 h.2.1

theorem IsWallChart.move (h : S.IsWallChart σ x e) {y : X} (hy : y ∈ e.source)
    (hy2 : y ∈ S.stratum 2) : S.IsWallChart σ y e :=
  ⟨⟨h.1.1, hy, h.1.2.2⟩, hy2, h.2.2⟩

/-- Every neighbourhood of a point `c` of the plane `y₀ = 0` in the half space meets both sides
above height zero. -/
theorem frequently_side {c : Fin 3 → ℝ} (hc : c ∈ halfSpace 3) (h0 : c 0 = 0) {s : ℝ}
    (hs : s ≠ 0) : ∃ᶠ v in 𝓝[halfSpace 3] c, 0 < s * v 0 := by
  let f : ℝ → Fin 3 → ℝ := fun t => c + Pi.single 0 (s * t)
  have hf : Tendsto f (𝓝[>] 0) (𝓝[halfSpace 3] c) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous f from
      continuous_const.add ((continuous_single _).comp (by fun_prop))).tendsto' 0 c (by simp [f])).mono_left
      nhdsWithin_le_nhds, Eventually.of_forall fun t => by
        show 0 ≤ f t 2
        simpa [f] using mem_halfSpace_three.1 hc⟩
  refine hf.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [f, Pi.add_apply, Pi.single_eq_same, h0, zero_add, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hs) ht

theorem IsWallChart.frequently_side (h : S.IsWallChart σ x e) {s : ℝ} (hs : s ≠ 0) :
    ∃ᶠ y in 𝓝 x, 0 < s * coords e y 0 ∧ y ∈ S.stratum 3 := by
  have h1 : ∃ᶠ y in 𝓝 x, 0 < s * coords e y 0 := by
    have := Stratification.frequently_side (show coords e x ∈ halfSpace 3 from (e x).2.2)
      h.coords_zero hs
    rwa [← map_coords h.mem_source, frequently_map] at this
  refine (h1.and_eventually (e.open_source.mem_nhds h.mem_source)).mono fun y hy => ?_
  exact ⟨hy.1, (h.2.2 y hy.2).2.1.2 fun h0 => by simp [h0] at hy⟩

theorem IsWallChart.exists_sidesAt (h : S.IsWallChart σ x e) :
    ∃ β ∈ S.strataOfDim 3, ∃ γ ∈ S.strataOfDim 3,
      ∀ᶠ y in 𝓝 x, (coords e y 0 < 0 → y ∈ β) ∧ (0 < coords e y 0 → y ∈ γ) := by
  obtain ⟨δ, hδ, l, hl, hle, hev⟩ := h.1.exists_lift
  have side : ∀ s : ℝ, s ≠ 0 → ∃ β ∈ S.strataOfDim 3,
      ∀ᶠ y in 𝓝 x, 0 < s * coords e y 0 → y ∈ β := by
    intro s hs
    let A := ball (coords e x) δ ∩ halfSpace 3 ∩ {v | 0 < s * v 0}
    have hA : IsPreconnected A := by
      refine ((convex_ball _ _).inter ?_ |>.inter ?_).isPreconnected
      · exact convex_halfSpace_ge (LinearMap.proj (Fin.last 2)).isLinear 0
      · exact convex_halfSpace_gt (s • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin 3)).isLinear 0
    obtain ⟨y₀, ⟨h0, -⟩, h1, h2⟩ := ((h.frequently_side hs).and_eventually hev).exists
    have hsub : l '' A ⊆ S.stratum 3 := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hs', hv'⟩ := hle v hv.1
      refine (h.2.2 _ hs').2.1.2 fun hz => ?_
      simp [A, show v 0 = 0 from hv' ▸ hz] at hv
    have hy₀ : y₀ ∈ l '' A := ⟨coords e y₀, ⟨h1, h0⟩, h2⟩
    refine ⟨_, mem_strataOfDim (hsub hy₀), ?_⟩
    filter_upwards [hev] with y hy hys
    exact (hA.image l (hl.mono inter_subset_left)).subset_connectedComponentIn hy₀ hsub
      ⟨coords e y, ⟨hy.1, hys⟩, hy.2⟩
  obtain ⟨β, hβ, hβ'⟩ := side (-1) (by norm_num)
  obtain ⟨γ, hγ, hγ'⟩ := side 1 one_ne_zero
  refine ⟨β, hβ, γ, hγ, ?_⟩
  filter_upwards [hβ', hγ'] with y h1 h2
  exact ⟨fun h => h1 (by linarith), fun h => h2 (by linarith)⟩

theorem SidesAt.eventually_sidesAt (h : S.SidesAt σ x β γ) :
    ∀ᶠ y in 𝓝 x, y ∈ S.stratum 2 → S.SidesAt σ y β γ := by
  obtain ⟨e, he, hev⟩ := h
  filter_upwards [e.open_source.mem_nhds he.mem_source, hev.eventually_nhds] with y hy hy' hy2
  exact ⟨e, he.move hy hy2, hy'⟩

/-- Every point of a surface next to the boundary has interior points of the surface nearby. -/
theorem IsWallChart.frequently_pos (h : S.IsWallChart σ x e) :
    ∃ᶠ y in 𝓝 x, y ∈ S.stratum 2 ∧ 0 < coords e y 2 := by
  let f : ℝ → Fin 3 → ℝ := fun t => coords e x + Pi.single 2 t
  have hc : 0 ≤ coords e x 2 := coords_nonneg x
  have hf : Tendsto f (𝓝[>] 0) (𝓝[halfSpace 3] (coords e x)) :=
    tendsto_nhdsWithin_iff.2 ⟨((show Continuous f from
      continuous_const.add ((continuous_single _).comp (by fun_prop))).tendsto' 0 _ (by simp [f])).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        show 0 ≤ f t 2
        simp [f]
        linarith [show (0 : ℝ) < t from ht]⟩
  have h1 : ∃ᶠ v in 𝓝[halfSpace 3] (coords e x), v 0 = 0 ∧ 0 < v 2 := by
    refine hf.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by simp [f, h.coords_zero], by simp [f]; linarith [show (0 : ℝ) < t from ht]⟩
  rw [← map_coords h.mem_source, frequently_map] at h1
  refine (h1.and_eventually (e.open_source.mem_nhds h.mem_source)).mono fun y hy => ?_
  exact ⟨(h.2.2 y hy.2).1.2 hy.1.1, hy.1.2⟩

theorem tail_eq (v : Fin 3 → ℝ) : Fin.tail v = ![v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

/-- Two wall charts of the same sign agree on the sides at an interior point. -/
theorem IsWallChart.eventually_mul_pos (h : S.IsWallChart σ x e) (h' : S.IsWallChart σ x e')
    (hpos : 0 < coords e x 2) :
    ∀ᶠ y in 𝓝 x, coords e y 0 ≠ 0 → 0 < coords e' y 0 * coords e y 0 := by
  obtain ⟨hpos', g, hg, hge⟩ := exists_transition h.1 h'.1 hpos
  obtain ⟨k, A, hk, hA, hke⟩ := ((h.2.2 x h.mem_source).2.2.1 h.2.1).exists_transition
    ((h'.2.2 x h'.mem_source).2.2.1 h'.2.1)
  rw [Int.units_mul_self, sign_one, one_mul] at hA
  have hgx : g (coords e x) = coords e' x := hge.self_of_nhds
  have key : ∀ {P : (Fin 3 → ℝ) → Prop},
      (∀ᶠ v in 𝓝 (coords e x), P v) ↔ ∀ᶠ y in 𝓝 x, P (coords e y) := by
    intro P
    rw [← map_coords_of_pos h.mem_source hpos, eventually_map]
  have hmap : 𝓝 (g (coords e x)) ≤ map g (𝓝 (coords e x)) := by
    rw [hgx, ← map_coords_of_pos h'.mem_source hpos', ← map_coords_of_pos h.mem_source hpos,
      Filter.map_map]
    exact le_of_eq (map_congr (hge.mono fun y hy => hy.symm))
  have hs := e.open_source.mem_nhds h.mem_source
  have hs' := e'.open_source.mem_nhds h'.mem_source
  have hplane : ∀ᶠ v in 𝓝 (coords e x), g v 0 = 0 ↔ v 0 = 0 := key.2 <| by
    filter_upwards [hge, hs, hs'] with y hy h1 h2
    rw [hy, ← (h.2.2 y h1).1, ← (h'.2.2 y h2).1]
  have htail : ∀ᶠ v in 𝓝 (coords e x), v 0 = 0 → Fin.tail (g v) = k (Fin.tail v) := key.2 <| by
    filter_upwards [hge, hs, hke] with y hy h1 h2 h0
    rw [hy, tail_eq, tail_eq, h2 ((h.2.2 y h1).1.2 h0)]
  have := key.1 (hg.eventually_side hmap h.coords_zero hplane (by rw [tail_eq]; exact hk) hA.ne'
    htail)
  filter_upwards [this, hge] with y hy hy' h0
  have := hy h0
  rw [hy'] at this
  exact (mul_pos_iff_of_pos_right hA).1 this

theorem SidesAt.unique_aux (h : S.SidesAt σ x β γ) (h' : S.SidesAt σ x β' γ')
    (hint : ∀ e, S.IsWallChart σ x e → 0 < coords e x 2) :
    (β ∩ β').Nonempty ∧ (γ ∩ γ').Nonempty := by
  obtain ⟨e, he, hev⟩ := h
  obtain ⟨e', he', hev'⟩ := h'
  have hm := he.eventually_mul_pos he' (hint e he)
  constructor
  · obtain ⟨y, ⟨h1, -⟩, h2, h3, h4⟩ :=
      ((he.frequently_side (show (-1 : ℝ) ≠ 0 by norm_num)).and_eventually
        (hev.and (hev'.and hm))).exists
    have h5 : coords e y 0 < 0 := by linarith
    refine ⟨y, h2.1 h5, h3.1 ?_⟩
    by_contra hcon
    nlinarith [h4 h5.ne]
  · obtain ⟨y, ⟨h1, -⟩, h2, h3, h4⟩ :=
      ((he.frequently_side one_ne_zero).and_eventually (hev.and (hev'.and hm))).exists
    have h5 : 0 < coords e y 0 := by linarith
    exact ⟨y, h2.2 h5, h3.2 ((mul_pos_iff_of_pos_right h5).1 (h4 h5.ne'))⟩

theorem pos_of_mem_interior (h : S.IsPositiveChart x e) (h' : S.IsPositiveChart x e')
    (hpos : 0 < coords e x 2) : 0 < coords e' x 2 :=
  (exists_transition h h' hpos).1

/-- The sides at a point are unique. -/
theorem SidesAt.unique (h : S.SidesAt σ x β γ) (h' : S.SidesAt σ x β' γ')
    (hβ : β ∈ S.strataOfDim 3) (hγ : γ ∈ S.strataOfDim 3) (hβ' : β' ∈ S.strataOfDim 3)
    (hγ' : γ' ∈ S.strataOfDim 3) : β = β' ∧ γ = γ' := by
  obtain ⟨e, he, -⟩ := id h
  obtain ⟨y, ⟨hy2, hpos⟩, h1, h2, hs⟩ := (he.frequently_pos.and_eventually
    (h.eventually_sidesAt.and (h'.eventually_sidesAt.and
      (e.open_source.mem_nhds he.mem_source)))).exists
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := (h1 hy2).unique_aux (h2 hy2)
    fun e' he' => pos_of_mem_interior (he.move hs hy2).1 he'.1 hpos
  exact ⟨eq_of_mem_strataOfDim hβ hβ' ha ha', eq_of_mem_strataOfDim hγ hγ' hb hb'⟩

/-- The reflection in the last two coordinates of the plane of a wall. -/
def turn : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 2 then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ

/-- The reflection of the first coordinate of a plane. -/
def flip : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 1 then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ

theorem turn_apply (v : Fin 3 → ℝ) : turn v = ![-v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> simp [turn]

theorem flip_apply (v : Fin 2 → ℝ) : flip v = ![-v 0, v 1] := by
  ext i
  fin_cases i <;> simp [flip]

theorem det_turn : (turn : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, turn_apply]

theorem det_flip : (flip : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ).det = -1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, flip_apply]

/-- Turning a wall chart by a half turn reverses its sign and exchanges its sides. -/
theorem SidesAt.neg (h : S.SidesAt σ x β γ) : S.SidesAt (-σ) x γ β := by
  obtain ⟨e, ⟨⟨hc, hx, hsign⟩, hx2, hloc⟩, hev⟩ := h
  have hL : ∀ v, turn v (Fin.last 2) = v (Fin.last 2) := fun v => by simp [turn_apply]
  let e₁ := e.trans (linearModel turn hL 1).toOpenPartialHomeomorph
  have hsrc : e₁.source = e.source := by simp [e₁]
  have hco : ∀ y, coords e₁ y = turn (coords e y) := fun y => rfl
  refine ⟨e₁, ⟨⟨S.orientation.trans_mem hc
    (linearModel_mem_degreeGroupoid (by simp [det_turn, sign_one])), hsrc ▸ hx, fun y hy => ?_⟩, hx2,
    fun y hy => ?_⟩, ?_⟩
  · rw [hsrc] at hy
    simp [e₁, linearModel, hsign y hy]
  · rw [hsrc] at hy
    obtain ⟨h2, h3, hq, hb⟩ := hloc y hy
    simp only [hco, turn_apply, Matrix.cons_val_zero, neg_eq_zero, Ne]
    refine ⟨h2, h3, fun hy2 => ?_, fun hy3 => ?_⟩
    · have := (hq hy2).linear flip (fun v => by simp [flip_apply]) (τ := -1)
        (by simp [det_flip, sign])
      simpa [flip_apply, hco, turn_apply] using this
    · have := (hb hy3).linear turn hL (τ := 1) (by simp [det_turn, sign_one])
      rw [one_mul] at this
      exact this.congr (Eventually.of_forall fun z _ => hco z)
  · filter_upwards [hev] with y hy
    simp only [hco, turn_apply, Matrix.cons_val_zero, neg_lt_zero, Left.neg_pos_iff]
    exact ⟨hy.2, hy.1⟩

/-- Source and target of a surface taken with a sign exist and are unique. -/
theorem existsUnique_isSourceTarget (hS : S.IsAdmissible) (σ : ℤˣ) (hT : T ∈ S.strataOfDim 2) :
    ∃! p : Set X × Set X, S.IsSourceTarget σ T p.1 p.2 := by
  obtain ⟨x₀, hx₀, hTeq⟩ := id hT
  have hex : ∀ x ∈ T, ∃ p : Set X × Set X,
      p.1 ∈ S.strataOfDim 3 ∧ p.2 ∈ S.strataOfDim 3 ∧ S.SidesAt σ x p.1 p.2 := by
    intro x hx
    obtain ⟨τ, e, he⟩ := hS.exists_wallChart x (subset_stratum_of_mem_strataOfDim hT hx)
    obtain ⟨β, hβ, γ, hγ, hev⟩ := he.exists_sidesAt
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨(β, γ), hβ, hγ, e, he, hev⟩
    · exact ⟨(γ, β), hγ, hβ, SidesAt.neg ⟨e, he, hev⟩⟩
    · exact ⟨(γ, β), hγ, hβ, by simpa using SidesAt.neg ⟨e, he, hev⟩⟩
    · exact ⟨(β, γ), hβ, hγ, e, he, hev⟩
  obtain ⟨p, ⟨x, hxT, hβ, hγ, e, he, hev⟩, huniq⟩ := existsUnique_of_local
    (isPreconnected_of_mem_strataOfDim hT) ⟨x₀, hTeq ▸ mem_connectedComponentIn hx₀⟩ _ hex
    (fun x _ p q hp hq => Prod.ext_iff.2 (hp.2.2.unique hq.2.2 hp.1 hp.2.1 hq.1 hq.2.1))
    (fun x _ p hp => hp.2.2.eventually_sidesAt.mono fun y hy hyT =>
      ⟨hp.1, hp.2.1, hy (subset_stratum_of_mem_strataOfDim hT hyT)⟩)
  exact ⟨p, ⟨hT, hβ, hγ, x, hxT, e, he, hev⟩,
    fun q ⟨_, h1, h2, y, hy, e', he', hev'⟩ => huniq q ⟨y, hy, h1, h2, e', he', hev'⟩⟩

/-- Reversing the sign exchanges source and target. -/
theorem isSourceTarget_neg_iff : S.IsSourceTarget (-σ) T β γ ↔ S.IsSourceTarget σ T γ β := by
  constructor <;> rintro ⟨hT, hβ, hγ, x, hx, e, he, hev⟩ <;>
    obtain ⟨e', he', hev'⟩ := SidesAt.neg ⟨e, he, hev⟩
  · exact ⟨hT, hγ, hβ, x, hx, e', by simpa using he', hev'⟩
  · exact ⟨hT, hγ, hβ, x, hx, e', he', hev'⟩

/-- Every wall chart at every point of the surface shows its source and its target. -/
theorem IsSourceTarget.eventually_sides (h : S.IsSourceTarget σ T β γ) (hS : S.IsAdmissible)
    (hx : x ∈ T) (he : S.IsWallChart σ x e) :
    ∀ᶠ y in 𝓝 x, (coords e y 0 < 0 → y ∈ β) ∧ (0 < coords e y 0 → y ∈ γ) := by
  obtain ⟨β', hβ', γ', hγ', hev⟩ := he.exists_sidesAt
  have := (existsUnique_isSourceTarget hS σ h.1).unique
    (y₁ := (β, γ)) (y₂ := (β', γ')) h ⟨h.1, hβ', hγ', x, hx, e, he, hev⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 this
  exact hev

end OrientedStratified.Stratification
