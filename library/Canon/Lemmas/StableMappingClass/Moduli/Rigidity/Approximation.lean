/-
Families of curves approximating a stable curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Pieces
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.ShortCircle

/-!
# Approximations

Stable curves approximate a stable curve by maps when they are nearly within it by them, up to
bounds tending to zero, outside discs shrinking to the special points.  Eventually they are then
so outside discs of any fixed radius up to any fixed bound, and the maps embed any compact set
off the special points.

## Main definitions

* `StableMappingClass.Moduli.IsApproximation`: the notion.
* `StableMappingClass.Moduli.openCore`: the surface outside the closed discs of a radius.

## Main results

* `StableMappingClass.Moduli.IsApproximation.eventually_openCore`
* `StableMappingClass.Moduli.IsApproximation.exists_scale`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section OpenCore

variable {X σ : Type*} [TopologicalSpace X] {z : σ → OpenPartialHomeomorph X ℂ}

/-- What is left outside the closed discs of radius `r` of the coordinates. -/
def openCore (z : σ → OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  {x | ∀ s, x ∉ (z s).symm '' closedBall 0 r}

/-- The open core lies in the core. -/
theorem openCore_subset_core (z : σ → OpenPartialHomeomorph X ℂ) (r : ℝ) :
    openCore z r ⊆ core z r := fun _ hx s hs => hx s (image_mono ball_subset_closedBall hs)

/-- A core lies in the open core of a smaller radius. -/
theorem core_subset_openCore (z : σ → OpenPartialHomeomorph X ℂ) {r r' : ℝ} (h : r < r') :
    core z r' ⊆ openCore z r := fun _ hx s hs =>
  hx s (image_mono (closedBall_subset_ball h) hs)

/-- The open core shrinks as the radius grows. -/
theorem openCore_antitone (z : σ → OpenPartialHomeomorph X ℂ) {r r' : ℝ} (h : r ≤ r') :
    openCore z r' ⊆ openCore z r := fun _ hx s hs =>
  hx s (image_mono (closedBall_subset_closedBall h) hs)

variable [ChartedSpace ℂ X] {p : σ → X}

/-- The open core is open. -/
theorem IsCoordinateSystem.isOpen_openCore [T2Space X] [Finite σ] (hz : IsCoordinateSystem p z)
    {r : ℝ} (hr : r ≤ 1) : IsOpen (openCore z r) := by
  simp only [openCore, ofPred_forall]
  exact isOpen_iInter_of_finite fun s => (hz.isCompact_closedDisc hr s).isClosed.isOpen_compl

/-- A core of positive radius misses the special points. -/
theorem IsCoordinateSystem.disjoint_core_range (hz : IsCoordinateSystem p z) {r : ℝ}
    (hr : 0 < r) : Disjoint (core z r) (range p) := by
  refine disjoint_left.2 ?_
  rintro _ hx ⟨s, rfl⟩
  exact hx s ⟨0, mem_ball_self hr, by rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]⟩

/-- A compact set off the special points lies in an open core. -/
theorem IsCoordinateSystem.exists_subset_openCore [T2Space X] [Finite σ]
    (hz : IsCoordinateSystem p z) {K : Set X} (hK : IsCompact K) (hKp : Disjoint K (range p)) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, K ⊆ openCore z ρ := by
  refine hK.induction_on (p := fun s => ∃ ρ ∈ Ioo (0 : ℝ) 1, s ⊆ openCore z ρ)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, empty_subset _⟩
    (fun s t hst ⟨ρ, hρ, ht⟩ => ⟨ρ, hρ, hst.trans ht⟩)
    (fun s t ⟨ρ, hρ, hs⟩ ⟨ρ', hρ', ht⟩ => ⟨min ρ ρ', ⟨lt_min hρ.1 hρ'.1,
      (min_le_left _ _).trans_lt hρ.2⟩, union_subset
        (hs.trans (openCore_antitone z (min_le_left _ _)))
        (ht.trans (openCore_antitone z (min_le_right _ _)))⟩) fun x hx => ?_
  obtain ⟨N, hN, hev⟩ := hz.exists_nhds_subset_core (x := x)
    fun s he => disjoint_left.1 hKp hx ⟨s, he⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨N, mem_nhdsWithin_of_mem_nhds hN, min δ 1 / 4,
    ⟨by positivity, by linarith [min_le_right δ 1]⟩,
    (hball (y := min δ 1 / 2) ?_).trans (core_subset_openCore z (by linarith))⟩
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  linarith [min_le_left δ 1]

end OpenCore

/-- An injective map that is open on an open set is an open partial homeomorphism there. -/
theorem exists_openPartialHomeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {h : X → Y} {V : Set X} (hV : IsOpen V) (hinj : InjOn h V)
    (hmap : ∀ x ∈ V, Filter.map h (𝓝 x) = 𝓝 (h x)) :
    ∃ H : OpenPartialHomeomorph X Y, H.source = V ∧ H.target = h '' V ∧ ⇑H = h := by
  have hto : ∀ x ∈ V, ContinuousAt h x := fun x hx => (hmap x hx).le
  refine ⟨{ toPartialEquiv := hinj.toPartialEquiv h V
            open_source := hV
            open_target := ?_
            continuousOn_toFun := fun x hx => (hto x hx).continuousWithinAt
            continuousOn_invFun := ?_ }, rfl, rfl, rfl⟩
  rotate_left
  · show IsOpen (h '' V)
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmap x hx ▸ image_mem_map (hV.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    show Tendsto (invFunOn h V) (𝓝 (h x)) (𝓝 (invFunOn h V (h x)))
    rw [hinj.leftInvOn_invFunOn hx, ← hmap x hx, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hV.mem_nhds hx] with v hv
    exact (hinj.leftInvOn_invFunOn hv).symm

variable {g n : ℕ} {α : Type*} {C : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {l : Filter α}
  {D : α → StableNodalCurve g n} {h : ∀ a, C.carrier → (D a).carrier}

/-- The curves `D a` **approximate** `C` by `h a` in the coordinates `z`: they are nearly within it
by `h a` up to bounds tending to zero outside discs shrinking to the special points. -/
structure IsApproximation (C : StableNodalCurve g n)
    (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ) (l : Filter α)
    (D : α → StableNodalCurve g n) (h : ∀ a, C.carrier → (D a).carrier) : Prop where
  /-- The coordinates. -/
  coordinates : IsCoordinateSystem (specialPoint C) z
  /-- The bounds. -/
  exists_bounds : ∃ r ε : α → ℝ, Tendsto r l (𝓝[>] 0) ∧ Tendsto ε l (𝓝 0) ∧
    ∀ᶠ a in l, IsNearlyWithinBy z (r a) (ε a) (D a) (h a)

namespace IsApproximation

/-- Eventually the curves are nearly within outside discs of a fixed radius. -/
theorem eventually_isNearlyWithinBy (H : IsApproximation C z l D h) {ρ ε₀ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hε₀ : 0 < ε₀) :
    ∀ᶠ a in l, IsNearlyWithinBy z ρ ε₀ (D a) (h a) := by
  obtain ⟨r, ε, hr, hε, hD⟩ := H.exists_bounds
  filter_upwards [hD, hr.eventually self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin hr).eventually (gt_mem_nhds hρ),
    hε.eventually (gt_mem_nhds hε₀)] with a ha hra hraρ hεa
  exact (ha.of_le H.coordinates hra hraρ.le hρ1).mono hεa.le

/-- Eventually there are systems of pieces at a fixed radius. -/
theorem eventually_exists_isPieceSystem (H : IsApproximation C z l D h) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) : ∀ᶠ a in l, ∃ piece, IsPieceSystem C (D a) z ρ (h a) piece :=
  (H.eventually_isNearlyWithinBy hρ hρ1.le one_pos).mono fun _ ha =>
    ha.exists_isPieceSystem H.coordinates hρ hρ1

/-- Eventually the maps are almost conformal open embeddings of a fixed open core. -/
theorem eventually_openCore (H : IsApproximation C z l D h) {ρ ε₀ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hε₀ : 0 < ε₀) :
    ∀ᶠ a in l, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h a) (openCore z ρ) ∧
      InjOn (h a) (openCore z ρ) ∧ HasDilatationLE (h a) (openCore z ρ) ε₀ ∧
      (∀ x ∈ openCore z ρ, Filter.map (h a) (𝓝 x) = 𝓝 (h a x)) ∧
      Disjoint (h a '' openCore z ρ) ((D a).branchSet ∪ range (D a).mark) := by
  filter_upwards [H.eventually_isNearlyWithinBy hρ hρ1 hε₀] with a ha
  obtain ⟨U, -, -, hU, hKU, hh, hinj, hdil, hfree, -⟩ := ha
  have hsub := openCore_subset_core z ρ
  exact ⟨hh.mono (hsub.trans hKU), hinj.mono (hsub.trans hKU), hdil.mono hsub le_rfl,
    fun x hx => hdil.map_nhds hU hKU hh x (hsub hx), hfree.mono_left (image_mono hsub)⟩

/-- The coordinates may be scaled down to make room for a coordinate disc at a point off the
special points. -/
theorem exists_scale (H : IsApproximation C z l D h) {x : C.carrier}
    (hx : x ∉ range (specialPoint C)) :
    ∃ (z₁ : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ)
      (e : OpenPartialHomeomorph C.carrier ℂ), IsApproximation C z₁ l D h ∧
      IsCoordinateSystem (Sum.elim (specialPoint C) fun _ : Unit => x)
        (Sum.elim z₁ fun _ : Unit => e) := by
  have := C.compactSpace
  obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := H.coordinates.exists_subset_openCore isCompact_singleton
    (disjoint_singleton_left.2 hx)
  obtain ⟨e₀, R, hR, he₀, he₀T, hxe, he₀U, -⟩ := exists_disc_off (finite_range (specialPoint C))
    hx ((H.coordinates.isOpen_openCore ht1.le).mem_nhds (hxt rfl))
  have ht : ((t : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne')
  set z₁ := fun s => (z s).transHomeomorph (affineHomeomorph 0 ht)
  set c := e₀ x
  have hR2 : ((R / 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (half_pos hR).ne')
  set A := affineHomeomorph (-c / (R / 2 : ℝ)) hR2
  set e := e₀.transHomeomorph A
  have hscale : ∀ (S : Set ℂ) s, (z₁ s).symm '' S = (z s).symm '' ((fun u => (t : ℂ) * u) '' S) :=
    fun S s => by
    rw [image_image]
    refine image_congr' fun u => congrArg (z s).symm ?_
    show (t : ℂ)⁻¹⁻¹ * (-0 + u) = t * u
    rw [inv_inv, neg_zero, zero_add]
  have hmul : ∀ (r : ℝ), (fun u => (t : ℂ) * u) '' ball 0 r = ball 0 (t * r) ∧
      (fun u => (t : ℂ) * u) '' closedBall 0 r = closedBall 0 (t * r) ∧
      (fun u => (t : ℂ) * u) '' sphere 0 r = sphere 0 (t * r) := fun r => by
    have hinv : ∀ u : ℂ, (t : ℂ) * ((t : ℂ)⁻¹ * u) = u := fun u =>
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ht0.ne') u
    have hn : ∀ u : ℂ, ‖(t : ℂ)⁻¹ * u‖ * t = ‖u‖ := fun u => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      field_simp
    have hn' : ∀ u : ℂ, ‖(t : ℂ) * u‖ = t * ‖u‖ := fun u => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩ <;>
      intro v hv <;> simp only [mem_image, mem_ball_zero_iff, mem_closedBall_zero_iff,
        mem_sphere_zero_iff_norm] at hv ⊢
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [hn']
      exact mul_lt_mul_of_pos_left hu ht0
    · exact ⟨(t : ℂ)⁻¹ * v, by nlinarith [hn v], hinv v⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [hn']
      exact mul_le_mul_of_nonneg_left hu ht0.le
    · exact ⟨(t : ℂ)⁻¹ * v, by nlinarith [hn v], hinv v⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [hn', hu]
    · exact ⟨(t : ℂ)⁻¹ * v, by nlinarith [hn v], hinv v⟩
  have hcore : ∀ r, core z₁ r = core z (t * r) := fun r => by
    simp only [core, hscale, (hmul r).1]
  have hrim : ∀ r s, rim (z₁ s) r = rim (z s) (t * r) := fun r s => by
    rw [rim, rim, hscale, (hmul r).2.2]
  have hone : ∀ s, (z₁ s).symm '' closedBall 0 1 = (z s).symm '' closedBall 0 t := fun s => by
    rw [hscale, (hmul 1).2.1, mul_one]
  have hz₁ : IsCoordinateSystem (specialPoint C) z₁ := by
    refine ⟨fun s => ⟨transHomeomorph_affine_mem_maximalAtlas (H.coordinates.1 s).1 _ ht,
      (H.coordinates.1 s).2.1, ?_, ?_⟩, fun s s' hne => ?_⟩
    · show 0 + (t : ℂ)⁻¹ * z s (specialPoint C s) = 0
      rw [(H.coordinates.1 s).2.2.1, mul_zero, add_zero]
    · intro u hu
      show (affineHomeomorph 0 ht).symm u ∈ (z s).target
      have h2 : (affineHomeomorph 0 ht).symm u = t * u := by
        show (t : ℂ)⁻¹⁻¹ * (-0 + u) = t * u
        rw [inv_inv, neg_zero, zero_add]
      rw [h2]
      refine (H.coordinates.1 s).2.2.2 (closedBall_subset_closedBall ht1.le ?_)
      simpa using (hmul 1).2.1.subset (mem_image_of_mem _ hu)
    · show Disjoint ((z₁ s).symm '' closedBall 0 1) ((z₁ s').symm '' closedBall 0 1)
      rw [hone, hone]
      exact (H.coordinates.2 hne).mono (image_mono (closedBall_subset_closedBall ht1.le))
        (image_mono (closedBall_subset_closedBall ht1.le))
  have hA : ∀ u, A.symm u = c + (R / 2 : ℝ) * u := fun u => by
    show ((R / 2 : ℝ) : ℂ)⁻¹⁻¹ * (-(-c / (R / 2 : ℝ)) + u) = c + (R / 2 : ℝ) * u
    rw [inv_inv, mul_add, neg_div, neg_neg, mul_div_cancel₀ c
      (Complex.ofReal_ne_zero.2 (half_pos hR).ne')]
  have heball : e.symm '' closedBall 0 1 ⊆ e₀.source := by
    rintro _ ⟨u, hu, rfl⟩
    refine e₀.map_target ?_
    show A.symm u ∈ e₀.target
    rw [hA, he₀T, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hR).le]
    nlinarith [mem_closedBall_zero_iff.1 hu]
  refine ⟨z₁, e, ⟨hz₁, ?_⟩, ?_⟩
  · obtain ⟨r, ε, hr, hε, hD⟩ := H.exists_bounds
    refine ⟨fun a => r a / t, ε, ?_, hε, ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).div_const t
      · exact (hr.eventually self_mem_nhdsWithin).mono fun a ha => div_pos ha ht0
    · filter_upwards [hD] with a ha
      have e' : t * (r a / t) = r a := mul_div_cancel₀ _ ht0.ne'
      unfold IsNearlyWithinBy at ha ⊢
      simp only [hcore, hrim, e']
      exact ha
  · refine ⟨fun s => ?_, ?_⟩
    · obtain s | u := s
      · exact hz₁.1 s
      · refine ⟨transHomeomorph_affine_mem_maximalAtlas he₀ _ hR2, hxe, ?_, fun u hu => ?_⟩
        · show -c / (R / 2 : ℝ) + ((R / 2 : ℝ) : ℂ)⁻¹ * c = 0
          rw [neg_div, div_eq_inv_mul, neg_add_cancel]
        · show A.symm u ∈ e₀.target
          have := heball ⟨u, hu, rfl⟩
          rw [hA, he₀T, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hR).le]
          nlinarith [mem_closedBall_zero_iff.1 hu]
    · have key : ∀ s, Disjoint ((z₁ s).symm '' closedBall 0 1) (e.symm '' closedBall 0 1) :=
        fun s => disjoint_left.2 fun y hy hye => he₀U (heball hye) s ((hone s).subset hy)
      rintro (s | u) (s' | u') hne
      exacts [hz₁.2 fun e' => hne (congrArg Sum.inl e'), key s, (key s').symm, absurd rfl hne]

end IsApproximation

end StableMappingClass.Moduli
