/-
Arcs of surfaces lie in embedded planes.
-/
import Canon.Lemmas.Jordan.ArcIsotopy
import Canon.Lemmas.Jordan.CutHomeomorph
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.UnitInterval

/-!
# Arcs of surfaces in embedded planes

An arc of a space with plane charts lies in an embedded copy of the plane inside any given open
set about it, and there it may be taken to be the unit interval.  The arc is followed chart by
chart: a homeomorphism supported near the part already covered pushes that part into the next
chart.

## Main results

* `Surface.exists_homeomorph_extend_plane`: a compactly supported homeomorphism of an embedded
  plane extends by the identity.
* `Surface.exists_segmentChart`: the straightened plane about an arc.
-/

open Set Metric Topology Function

namespace Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A homeomorphism of the plane that rests outside a compact set extends along an open
embedding of the plane by the identity. -/
theorem exists_homeomorph_extend_plane {f : ℂ → X} (hf : IsOpenEmbedding f) (Φ : ℂ ≃ₜ ℂ)
    {C : Set ℂ} (hC : IsCompact C) (hΦ : ∀ z ∉ C, Φ z = z) :
    ∃ Ψ : X ≃ₜ X, (∀ z, Ψ (f z) = f (Φ z)) ∧ ∀ x ∉ f '' C, Ψ x = x := by
  classical
  have hin : ∀ (φ : ℂ ≃ₜ ℂ) z, extend f (f ∘ φ) id (f z) = f (φ z) := fun φ z =>
    hf.injective.extend_apply _ _ z
  have hout : ∀ φ : ℂ ≃ₜ ℂ, (∀ z ∉ C, φ z = z) → ∀ x ∉ f '' C, extend f (f ∘ φ) id x = x := by
    intro φ hφ x hx
    by_cases h : ∃ z, f z = x
    · obtain ⟨z, rfl⟩ := h
      rw [hin, hφ z fun hz => hx (mem_image_of_mem f hz)]
    · exact extend_apply' _ _ _ h
  have hcont : ∀ φ : ℂ ≃ₜ ℂ, (∀ z ∉ C, φ z = z) → Continuous (extend f (f ∘ φ) id) := by
    refine fun φ hφ => continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x ∈ f '' C
    · obtain ⟨z, -, rfl⟩ := h
      rw [← hf.continuousAt_iff, show extend f (f ∘ φ) id ∘ f = f ∘ φ from funext (hin φ)]
      exact (hf.continuous.comp φ.continuous).continuousAt
    · exact continuousAt_id.congr (Filter.eventually_of_mem
        ((hC.image hf.continuous).isClosed.isOpen_compl.mem_nhds h) fun y hy =>
          (hout φ hφ y hy).symm)
  have hΦ' : ∀ z ∉ C, Φ.symm z = z := fun z hz => Φ.symm_apply_eq.2 (hΦ z hz).symm
  have hcomp : ∀ φ : ℂ ≃ₜ ℂ, (∀ z ∉ C, φ z = z) → (∀ z ∉ C, φ.symm z = z) → ∀ x,
      extend f (f ∘ φ.symm) id (extend f (f ∘ φ) id x) = x := by
    intro φ h1 h2 x
    by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      rw [hin φ, hin φ.symm, φ.symm_apply_apply]
    · have hx : x ∉ f '' C := fun h' => h (image_subset_range f C h')
      rw [hout φ h1 x hx, hout φ.symm h2 x hx]
  exact ⟨{
    toFun := extend f (f ∘ Φ) id
    invFun := extend f (f ∘ Φ.symm) id
    left_inv := hcomp Φ hΦ hΦ'
    right_inv := hcomp Φ.symm hΦ' hΦ
    continuous_toFun := hcont Φ hΦ
    continuous_invFun := hcont Φ.symm hΦ' }, hin Φ, hout Φ hΦ⟩

/-- The open unit interval onto which the line is squeezed. -/
private noncomputable def squash (u : ℝ) : ℝ :=
  u / (1 + |u|)

private theorem squash_continuous : Continuous squash :=
  continuous_id.div (continuous_const.add continuous_abs) fun u => by positivity

private theorem abs_squash_lt (u : ℝ) : |squash u| < 1 := by
  rw [squash, abs_div, abs_of_pos (show (0 : ℝ) < 1 + |u| by positivity), div_lt_one (by positivity)]
  linarith

private theorem squash_strictMono : StrictMono squash := by
  intro u v huv
  rw [squash, squash, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; nlinarith
  · linarith
  · rw [abs_of_nonpos hu, abs_of_nonneg hv]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hv]
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]; nlinarith

/-- An arc of the plane inside an open set is the unit interval in a plane inside the set. -/
private theorem exists_segmentChart_plane {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) {V : Set ℂ} (hV : IsOpen V) (hγV : MapsTo γ (Icc 0 1) V) :
    ∃ f : ℂ → ℂ, IsOpenEmbedding f ∧ range f ⊆ V ∧ f 0 = γ 0 ∧ f 1 = γ 1 ∧
      f '' (Complex.ofReal '' Icc 0 1) = γ '' Icc 0 1 := by
  obtain ⟨R, hR, hsub⟩ : ∃ R : ℝ, 0 < R ∧ γ '' Icc 0 1 ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  set k : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (R : ℂ) (by exact_mod_cast hR.ne') with hk
  have harc : Jordan.IsArc (k.symm '' (γ '' Icc 0 1)) (k.symm (γ 0)) (k.symm (γ 1)) :=
    ⟨k.symm ∘ γ, k.symm.continuous.comp_continuousOn hc, k.symm.injective.comp_injOn hi,
      image_comp _ _ _, rfl, rfl⟩
  obtain ⟨g, s, t, -, hst, -, -, hgs, hgt, hg⟩ := harc.exists_homeomorph_eq_segment (by
    rintro _ ⟨z, hz, rfl⟩
    have := mem_ball_zero_iff.1 (hsub hz)
    simp only [hk, Homeomorph.mulLeft₀_symm_apply, mem_ball_zero_iff, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    rwa [inv_mul_lt_iff₀ hR, mul_one])
  set e : ℂ ≃ₜ ℂ := ((Homeomorph.mulLeft₀ ((t - s : ℝ) : ℂ)
    (by exact_mod_cast (sub_ne_zero.2 hst.ne'))).trans (Homeomorph.addLeft (s : ℂ))).trans
      (g.symm.trans k) with he
  have hea : ∀ z, e z = k (g.symm ((s : ℂ) + ((t - s : ℝ) : ℂ) * z)) := fun z => rfl
  have he0 : e 0 = γ 0 := by
    rw [hea, mul_zero, add_zero, ← hgs, g.symm_apply_apply, k.apply_symm_apply]
  have he1 : e 1 = γ 1 := by
    rw [hea, mul_one, show (s : ℂ) + ((t - s : ℝ) : ℂ) = (t : ℂ) by push_cast; ring, ← hgt,
      g.symm_apply_apply, k.apply_symm_apply]
  have hseg : e '' (Complex.ofReal '' Icc 0 1) = γ '' Icc 0 1 := by
    have h1 : (fun z : ℂ => (s : ℂ) + ((t - s : ℝ) : ℂ) * z) '' (Complex.ofReal '' Icc 0 1) =
        (fun u : ℝ => (u : ℂ)) '' Icc s t := by
      have h2 := image_affine_Icc' (sub_pos.2 hst) s 0 1
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h2
      rw [← h2, image_image, image_image]
      refine image_congr fun u _ => ?_
      push_cast
      ring
    calc e '' (Complex.ofReal '' Icc 0 1)
        = k '' (g.symm '' ((fun z : ℂ => (s : ℂ) + ((t - s : ℝ) : ℂ) * z) ''
            (Complex.ofReal '' Icc 0 1))) := by simp only [image_image, hea]
      _ = k '' (g.symm '' (g '' (k.symm '' (γ '' Icc 0 1)))) := by rw [h1, hg]
      _ = γ '' Icc 0 1 := by simp [image_image]
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
    (hV.preimage e.continuous) fun z hz => by
      obtain ⟨u, hu, hu'⟩ : e z ∈ γ '' Icc 0 1 := hseg ▸ mem_image_of_mem e hz
      exact mem_preimage.2 (hu' ▸ hγV hu)
  set η := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  set cl : ℝ → ℝ := fun x => max 0 (min x 1) with hcl
  set φ : ℝ → ℝ := fun x => cl x + η * squash (x - cl x) with hφ
  have hcl01 : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hφid : ∀ x ∈ Icc (0 : ℝ) 1, φ x = x := fun x hx => by
    simp [hφ, hcl, squash, min_eq_left hx.2, max_eq_right hx.1]
  have hφm : StrictMono φ := by
    intro x y hxy
    have hm : cl x ≤ cl y := max_le_max le_rfl (min_le_min hxy.le le_rfl)
    have hd : x - cl x ≤ y - cl y := by
      simp only [hcl]
      rcases le_total x 1 with h1 | h1 <;> rcases le_total y 1 with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2] <;>
        rcases le_total x 0 with h3 | h3 <;> rcases le_total y 0 with h4 | h4 <;>
        simp only [max_eq_left, max_eq_right, h3, h4, zero_le_one] <;> linarith
    rcases hd.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left (squash_strictMono h) hη0
      simp only [hφ]
      linarith
    · have : cl x < cl y := by linarith
      simp only [hφ, h]
      linarith
  set E : ℂ → ℂ := fun z => (φ z.re : ℂ) + ((η * squash z.im : ℝ) : ℂ) * Complex.I with hE
  have hEc : Continuous E := by
    have := squash_continuous
    simp only [hE, hφ, hcl]
    fun_prop
  have hEi : Injective E := fun a b h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [hE] at h1 h2
    exact Complex.ext (hφm.injective h1)
      (squash_strictMono.injective (h2.resolve_right hη0.ne'))
  have hEseg : ∀ x ∈ Icc (0 : ℝ) 1, E x = x := fun x hx => by simp [hE, hφid x hx, squash]
  have hEV : ∀ z, e (E z) ∈ V := fun z => hδV (mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (hcl01 z.re), by
      rw [dist_eq_norm, show E z - (cl z.re : ℂ) =
        ((η * squash (z.re - cl z.re) : ℝ) : ℂ) + ((η * squash z.im : ℝ) : ℂ) * Complex.I by
          simp only [hE, hφ]; push_cast; ring]
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos hη0]
      have h1 := abs_squash_lt (z.re - cl z.re)
      have h2 := abs_squash_lt z.im
      nlinarith⟩)
  refine ⟨e ∘ E, e.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap hEc hEi fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hEc.continuousOn hEi.injOn), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hEV z
  · have h := hEseg 0 (left_mem_Icc.2 zero_le_one)
    rw [Complex.ofReal_zero] at h
    simp [h, he0]
  · have h := hEseg 1 (right_mem_Icc.2 zero_le_one)
    rw [Complex.ofReal_one] at h
    simp [h, he1]
  · rw [image_comp, (show EqOn E id (Complex.ofReal '' Icc 0 1) from fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact hEseg x hx).image_eq, image_id, hseg]

omit [T2Space X] in
/-- An arc in an embedded plane is the unit interval of a plane inside it. -/
private theorem exists_segmentChart_of_mapsTo {f₀ : ℂ → X} (hf₀ : IsOpenEmbedding f₀) {γ : ℝ → X}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hγ : MapsTo γ (Icc 0 1) (range f₀)) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ range f ⊆ range f₀ ∧ f 0 = γ 0 ∧ f 1 = γ 1 ∧
      f '' (Complex.ofReal '' Icc 0 1) = γ '' Icc 0 1 := by
  set p := hf₀.toOpenPartialHomeomorph f₀
  have hp : ∀ x ∈ range f₀, f₀ (p.symm x) = x := fun x hx =>
    p.right_inv (by simpa [p] using hx)
  obtain ⟨f, hf, -, h0, h1, hseg⟩ := exists_segmentChart_plane (γ := p.symm ∘ γ)
    (p.continuousOn_symm.comp hc fun t ht => by simpa [p] using hγ ht)
    (fun a ha b hb h => hi ha hb (by rw [← hp _ (hγ ha), ← hp _ (hγ hb)]; exact congrArg f₀ h))
    isOpen_univ (mapsTo_univ _ _)
  refine ⟨f₀ ∘ f, hf₀.comp hf, range_comp_subset_range _ _, ?_, ?_, ?_⟩
  · rw [comp_apply, h0, comp_apply, hp _ (hγ (left_mem_Icc.2 zero_le_one))]
  · rw [comp_apply, h1, comp_apply, hp _ (hγ (right_mem_Icc.2 zero_le_one))]
  · rw [image_comp, hseg, image_image]
    exact image_congr fun t ht => hp _ (hγ ht)

/-- The part of an arc in a plane and the next piece in a second plane are in one plane. -/
private theorem exists_plane_append {γ : ℝ → X} (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) {W : Set X}
    {f₁ f₂ : ℂ → X} (hf₁ : IsOpenEmbedding f₁) (hf₁W : range f₁ ⊆ W)
    (h₁ : MapsTo γ (Icc 0 u) (range f₁)) (hf₂ : IsOpenEmbedding f₂) (hf₂W : range f₂ ⊆ W)
    (h₂ : MapsTo γ (Icc u v) (range f₂)) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ range f ⊆ W ∧ MapsTo γ (Icc 0 v) (range f) := by
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, u * t ∈ Icc (0 : ℝ) u := fun t ht =>
    ⟨mul_nonneg hu.le ht.1, mul_le_of_le_one_right hu.le ht.2⟩
  have hu1 : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (huv.trans hv)
  obtain ⟨f, hf, hfW, -, hf1, hseg⟩ := exists_segmentChart_of_mapsTo hf₁
    (γ := fun t => γ (u * t)) (hc.comp (by fun_prop) fun t ht => hu1 (hsub t ht))
    (fun a ha b hb h => mul_left_cancel₀ hu.ne' (hi (hu1 (hsub a ha)) (hu1 (hsub b hb)) h))
    fun t ht => h₁ (hsub t ht)
  rw [mul_one] at hf1
  obtain ⟨δ', hδ', hball⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ball (1 : ℂ) δ' ⊆ f ⁻¹' range f₂ :=
    Metric.isOpen_iff.1 (hf₂.isOpen_range.preimage hf.continuous) 1 (by
      rw [mem_preimage, hf1]; exact h₂ (left_mem_Icc.2 huv))
  set δ := min (δ' / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hball' : ∀ z : ℂ, dist z 1 < 2 * δ → f z ∈ range f₂ := fun z hz =>
    hball (mem_ball.2 (by linarith [min_le_left (δ' / 2) (1 / 2 : ℝ)]))
  set A := γ '' Icc u v with hA
  have hAc : IsCompact A :=
    isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hu.le hv))
  have hA1 : ∀ x ∈ Icc (0 : ℝ) 1, f (x : ℂ) ∈ A → x = 1 := by
    rintro x hx ⟨t, ht, htx⟩
    obtain ⟨s, hs, hsx⟩ : f (x : ℂ) ∈ (fun t => γ (u * t)) '' Icc 0 1 :=
      hseg ▸ mem_image_of_mem f (mem_image_of_mem _ hx)
    have he := hi ⟨hu.le.trans ht.1, ht.2.trans hv⟩ (hu1 (hsub s hs)) (htx.trans hsx.symm)
    have htu : t = u := le_antisymm (he ▸ (hsub s hs).2) ht.1
    have h := hf.injective (((htu ▸ htx.symm : f (x : ℂ) = γ u)).trans hf1.symm)
    exact_mod_cast h
  set C := (closedBall (0 : ℂ) 3 ∩ f ⁻¹' A) \ ball 1 (δ / 2)
  have hCc : IsCompact C :=
    ((isCompact_closedBall _ _).inter_right (hAc.isClosed.preimage hf.continuous)).diff isOpen_ball
  obtain ⟨ε, hε, hεd⟩ := (show Disjoint (Complex.ofReal '' Icc 0 1) C by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨⟨-, hxA⟩, hxb⟩
    exact hxb (by rw [hA1 x hx hxA]; simpa using hδ)).exists_thickenings
      (isCompact_Icc.image Complex.continuous_ofReal) hCc.isClosed
  set η := min (ε / 3) (min (δ / 5) (1 / 2)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hηε : η ≤ ε / 3 := min_le_left _ _
  have hηδ : η ≤ δ / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the push along the segment
  set d : ℝ → ℝ := fun x => (1 - δ) * max 0 (min (1 + x / η) (1 - x / (1 + η))) with hd
  set w : ℝ → ℝ := fun y => max (1 - |y| / η) 0 with hw
  have hw0 : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le (by linarith [div_nonneg (abs_nonneg y) hη.le]) zero_le_one⟩
  have hd0 : ∀ x, 0 ≤ d x := fun x => mul_nonneg (by linarith) (le_max_left _ _)
  have hdd : ∀ x y, x < y → d x - d y ≤ (1 - δ) * ((y - x) / (1 + η)) := by
    intro x y hxy
    have hnn : 0 ≤ (y - x) / (1 + η) := div_nonneg (by linarith) (by linarith)
    simp only [hd, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h1 : min (1 + x / η) (1 - x / (1 + η)) ≤
        min (1 + y / η) (1 - y / (1 + η)) + (y - x) / (1 + η) := by
      have ha : 1 + x / η ≤ 1 + y / η + (y - x) / (1 + η) := by
        have := (div_le_div_iff_of_pos_right hη).2 hxy.le
        linarith
      have hb : 1 - x / (1 + η) = 1 - y / (1 + η) + (y - x) / (1 + η) := by
        rw [sub_div]; ring
      rw [← min_add_add_right, ← hb]
      exact min_le_min ha le_rfl
    have h2 : max 0 (min (1 + x / η) (1 - x / (1 + η))) ≤
        max 0 (min (1 + y / η) (1 - y / (1 + η))) + (y - x) / (1 + η) :=
      max_le (by linarith [le_max_left (0 : ℝ) (min (1 + y / η) (1 - y / (1 + η)))])
        (h1.trans (by linarith [le_max_right (0 : ℝ) (min (1 + y / η) (1 - y / (1 + η)))]))
    linarith
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun x => x + c * d x := by
    intro c hc' x y hxy
    show x + c * d x < y + c * d y
    have h1 : c * (d x - d y) ≤ c * ((1 - δ) * ((y - x) / (1 + η))) :=
      mul_le_mul_of_nonneg_left (hdd x y hxy) hc'.1
    have h2 : (1 - δ) * ((y - x) / (1 + η)) < y - x := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    have h3 : c * ((1 - δ) * ((y - x) / (1 + η))) ≤ 1 * ((1 - δ) * ((y - x) / (1 + η))) :=
      mul_le_mul_of_nonneg_right hc'.2
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
    nlinarith
  set P : ℂ → ℂ := fun z => ((z.re + w z.im * d z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I with hP
  have hPre : ∀ z, (P z).re = z.re + w z.im * d z.re ∧ (P z).im = z.im := fun z => by
    simp [hP]
  have hdz : ∀ x, x ∉ Icc (-η) (1 + η) → d x = 0 := fun x hx => by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : x / η < -1 := by rw [div_lt_iff₀ hη]; linarith
      have hmin : min (1 + x / η) (1 - x / (1 + η)) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      simp only [hd, max_eq_left hmin, mul_zero]
    · have : 1 < x / (1 + η) := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hmin : min (1 + x / η) (1 - x / (1 + η)) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      simp only [hd, max_eq_left hmin, mul_zero]
  set B : Set ℂ := {z | z.re ∈ Icc (-η) (1 + η) ∧ |z.im| ≤ η}
  have hPfix : ∀ z ∉ B, P z = z := fun z hz => by
    refine Complex.ext ?_ (hPre z).2
    rw [(hPre z).1]
    rcases not_and_or.1 hz with h | h
    · rw [hdz _ h]; ring
    · have : w z.im = 0 := max_eq_right (by
        have := (lt_div_iff₀ hη).2 (show 1 * η < |z.im| by linarith [not_le.1 h])
        linarith)
      rw [this]; ring
  have hPi : Injective P := fun a b h => by
    have h2 : a.im = b.im := by rw [← (hPre a).2, h, (hPre b).2]
    refine Complex.ext ((hmono _ (hw0 a.im)).injective ?_) h2
    show a.re + w a.im * d a.re = b.re + w a.im * d b.re
    rw [← (hPre a).1, h, (hPre b).1, h2]
  have hPs : Surjective P := fun z => by
    obtain ⟨x, hx⟩ : ∃ x, x + w z.im * d x = z.re := by
      have hdc : Continuous d := by simp only [hd]; fun_prop
      have hbd : ∀ x, d x ≤ 1 := fun x => by
        refine mul_le_one₀ (by linarith) (le_max_left _ _) (max_le zero_le_one ?_)
        rcases le_total x 0 with h | h
        · exact (min_le_left _ _).trans (by linarith [div_nonpos_of_nonpos_of_nonneg h hη.le])
        · exact (min_le_right _ _).trans
            (by linarith [div_nonneg h (show (0 : ℝ) ≤ 1 + η by linarith)])
      have hlo : z.re - 1 + w z.im * d (z.re - 1) ≤ z.re := by
        have := mul_le_one₀ (hw0 z.im).2 (hd0 _) (hbd (z.re - 1))
        linarith
      have hhi : z.re ≤ z.re + w z.im * d z.re := by
        linarith [mul_nonneg (hw0 z.im).1 (hd0 z.re)]
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc
        (f := fun x => x + w z.im * d x) (show z.re - 1 ≤ z.re by linarith)
        (by fun_prop) ⟨hlo, hhi⟩
      exact ⟨x, hx⟩
    exact ⟨⟨x, z.im⟩, Complex.ext ((hPre _).1.trans hx) (hPre _).2⟩
  obtain ⟨Φ, hΦ⟩ := Jordan.exists_homeomorph_of_bijective
    (show Continuous P by simp only [hP, hd, hw]; fun_prop) ⟨hPi, hPs⟩
  have hBc : IsCompact B := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      ((isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)) fun z hz => ?_
    refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans ?_)
    have := abs_le.2 (show -(3 / 2) ≤ z.re ∧ z.re ≤ 3 / 2 from
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
    linarith [hz.2]
  -- the arc is pushed into the second plane
  have hdist : ∀ z : ℂ, 1 - δ ≤ (P z).re → (P z).re ≤ 1 + η → |z.im| ≤ η →
      f (P z) ∈ range f₂ := fun z h1 h2 h3 => by
    refine hball' _ ?_
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, (hPre z).2]
    have := abs_le.2 (show -δ ≤ (P z).re - 1 ∧ (P z).re - 1 ≤ δ from ⟨by linarith, by linarith⟩)
    linarith
  obtain ⟨Ψ, hΨf, hΨfix⟩ := exists_homeomorph_extend_plane hf Φ hBc fun z hz => by
    rw [hΦ, hPfix z hz]
  have hup : ∀ z : ℂ, z.re ≤ 1 + η → (P z).re ≤ 1 + η := fun z hz => by
    have hd1 : d (1 + η) = 0 := by
      simp [hd, div_self (show 1 + η ≠ 0 by linarith)]
    have h := (hmono _ (hw0 z.im)).monotone hz
    simp only [hd1, mul_zero, add_zero] at h
    rw [(hPre z).1]
    exact h
  have hkey : ∀ t ∈ Icc (0 : ℝ) v, Ψ (γ t) ∈ range f₂ := by
    intro t ht
    rcases le_total t u with h | h
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxt⟩ : γ t ∈ f '' (Complex.ofReal '' Icc 0 1) := by
        rw [hseg]
        refine ⟨t / u, ⟨div_nonneg ht.1 hu.le, (div_le_one hu).2 h⟩, ?_⟩
        show γ (u * (t / u)) = γ t
        rw [mul_div_cancel₀ _ hu.ne']
      rw [← hxt, hΨf, hΦ]
      refine hdist _ ?_ (hup _ (by rw [Complex.ofReal_re]; linarith [hx.2])) (by simp [hη.le])
      have hxd : x + d x = (P (x : ℂ)).re := by simp [(hPre _).1, hw]
      rw [← hxd]
      have h1 : d x = (1 - δ) * (1 - x / (1 + η)) := by
        have hx' : x / (1 + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx.2])
        rw [hd]
        simp only
        rw [min_eq_right, max_eq_right (by linarith)]
        linarith [div_nonneg hx.1 (show (0 : ℝ) ≤ 1 + η by linarith), div_nonneg hx.1 hη.le]
      have h2 : x / (1 + η) ≤ x := div_le_self hx.1 (by linarith)
      rw [h1]
      nlinarith [hx.1, hx.2]
    · have hγt : γ t ∈ A := mem_image_of_mem γ ⟨h, ht.2⟩
      by_cases hmem : γ t ∈ f '' B
      · obtain ⟨z, hz, hzt⟩ := hmem
        rw [← hzt, hΨf, hΦ]
        have hzb : z ∈ ball (1 : ℂ) (δ / 2) := by
          by_contra hzb
          refine disjoint_left.1 hεd (mem_thickening_iff.2 ⟨((max 0 (min z.re 1) : ℝ) : ℂ),
            mem_image_of_mem _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩)
            (self_subset_thickening hε C ⟨⟨?_, by rw [mem_preimage, hzt]; exact hγt⟩, hzb⟩)
          · rw [Complex.dist_eq]
            refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
            simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              sub_zero]
            have h1 : |z.re - max 0 (min z.re 1)| ≤ η := by
              rw [abs_le]
              have := hz.1.1
              have := hz.1.2
              rcases le_total z.re 1 with h1 | h1 <;> rcases le_total 0 z.re with h2 | h2 <;>
                simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2,
                  zero_le_one] <;> constructor <;> linarith
            linarith [hz.2]
          · refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans ?_)
            have := abs_le.2 (show -(3 / 2) ≤ z.re ∧ z.re ≤ 3 / 2 from
              ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
            linarith [hz.2]
        refine hdist _ ?_ (hup _ hz.1.2) hz.2
        have h1 := (Complex.abs_re_le_norm (z - 1)).trans_lt
          ((Complex.dist_eq z 1).symm.trans_lt (mem_ball.1 hzb))
        rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
        rw [(hPre z).1]
        linarith [mul_nonneg (hw0 z.im).1 (hd0 z.re)]
      · rw [hΨfix _ hmem]
        exact h₂ ⟨h, ht.2⟩
  refine ⟨Ψ.symm ∘ f₂, Ψ.symm.isOpenEmbedding.comp hf₂, ?_, fun t ht => ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases hmem : Ψ.symm (f₂ z) ∈ f '' B
    · exact hf₁W (hfW (image_subset_range f B hmem))
    · have := hΨfix _ hmem
      rw [Ψ.apply_symm_apply] at this
      rw [comp_apply, ← this]
      exact hf₂W (mem_range_self z)
  · obtain ⟨z, hz⟩ := hkey t ht
    exact ⟨z, by rw [comp_apply, hz, Ψ.symm_apply_apply]⟩

/-- **An arc of a surface is a segment of an embedded plane**, inside any open set about it. -/
theorem exists_segmentChart (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
    {γ : ℝ → X} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {W : Set X}
    (hW : IsOpen W) (hγW : MapsTo γ (Icc 0 1) W) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ range f ⊆ W ∧ f 0 = γ 0 ∧ f 1 = γ 1 ∧
      f '' (Complex.ofReal '' Icc 0 1) = γ '' Icc 0 1 := by
  choose e he using hX
  -- a plane about each point inside the set
  have hpl : ∀ x : W, ∃ f : ℂ → X, IsOpenEmbedding f ∧ range f ⊆ W ∧ (x : X) ∈ range f := by
    intro x
    have hO : IsOpen ((e x).target ∩ (e x).symm ⁻¹' W) :=
      (e x).continuousOn_symm.isOpen_inter_preimage (e x).open_target hW
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO (e x x)
      ⟨(e x).map_source (he x), by rw [mem_preimage, (e x).left_inv (he x)]; exact x.2⟩
    let b := OpenPartialHomeomorph.univBall (e x x : ℂ) ρ
    have hbt : b.target = ball (e x x) ρ := OpenPartialHomeomorph.univBall_target _ hρ
    have hbs : ∀ z, b z ∈ (e x).target ∩ (e x).symm ⁻¹' W := fun z =>
      hball (hbt ▸ b.map_source (by simp [b]))
    refine ⟨(b.trans (e x).symm : ℂ → X), ?_, ?_, ⟨0, ?_⟩⟩
    · refine (b.trans (e x).symm).isOpenEmbedding ?_
      ext z
      simp only [mem_univ, iff_true, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source]
      exact ⟨by simp [b], (hbs z).1⟩
    · rintro _ ⟨z, rfl⟩
      exact (hbs z).2
    · show (e x).symm (b 0) = x
      rw [OpenPartialHomeomorph.univBall_apply_zero, (e x).left_inv (he x)]
  choose F hF hFW hFmem using hpl
  have hrestr : Continuous ((Icc (0 : ℝ) 1).domRestrict γ) :=
    continuousOn_iff_continuous_domRestrict.1 hc
  obtain ⟨t, ht0, htm, ⟨m, htm'⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one : (0 : ℝ) ≤ 1) (c := fun x : W => (Icc (0 : ℝ) 1).domRestrict γ ⁻¹' range (F x))
    (fun x => (hF x).isOpen_range.preimage hrestr)
    fun s _ => mem_iUnion.2 ⟨⟨γ s, hγW s.2⟩, hFmem ⟨γ s, hγW s.2⟩⟩
  have key : ∀ n, ∃ f : ℂ → X, IsOpenEmbedding f ∧ range f ⊆ W ∧
      MapsTo γ (Icc 0 (t n : ℝ)) (range f) := by
    intro n
    induction n with
    | zero =>
      refine ⟨F ⟨γ 0, hγW (left_mem_Icc.2 zero_le_one)⟩, hF _, hFW _, fun s hs => ?_⟩
      rw [ht0] at hs
      rw [le_antisymm hs.2 hs.1]
      exact hFmem _
    | succ n ih =>
      obtain ⟨f, hf, hfW, hfγ⟩ := ih
      obtain ⟨x, hx⟩ := htc n
      have h2 : MapsTo γ (Icc (t n : ℝ) (t (n + 1))) (range (F x)) := fun s hs =>
        hx (show (⟨s, (t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩ : Icc (0 : ℝ) 1) ∈
          Icc (t n) (t (n + 1)) from ⟨hs.1, hs.2⟩)
      rcases (t n).2.1.eq_or_lt with h | h
      · exact ⟨F x, hF x, hFW x, fun s hs => h2 ⟨h.symm.le.trans hs.1, hs.2⟩⟩
      · exact exists_plane_append hc hi h (htm (Nat.le_succ n)) (t (n + 1)).2.2 hf hfW hfγ
          (hF x) (hFW x) h2
  obtain ⟨f, hf, hfW, hfγ⟩ := key m
  rw [htm' m le_rfl] at hfγ
  obtain ⟨f', hf', hf'W, h0, h1, hseg⟩ := exists_segmentChart_of_mapsTo hf hc hi hfγ
  exact ⟨f', hf', hf'W.trans hfW, h0, h1, hseg⟩

end Surface
