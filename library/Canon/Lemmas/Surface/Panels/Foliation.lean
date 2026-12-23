/-
The measured foliations of a gluing of panels, and maps which stretch them.
-/
import Canon.Lemmas.Surface.Panels.Chart
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Foliations of glued panels

The coordinates of the panels are natural coordinates of a transverse pair of measured
foliations, with finitely many singular points, all of them boundary points; a homeomorphism
which is affine on the panels with one diagonal matrix stretches the foliations.

* `Surface.Panels.IsNatural`: the points with a natural coordinate.
* `Surface.Panels.exists_foliations`: the foliations, with the stretched maps.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Surface

namespace Panels

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D] (P : Panels D)

/-- The diagonal matrix of `c` and `c⁻¹`. -/
def stretchMap (c : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨c * z.re, c⁻¹ * z.im⟩
  map_add' _ _ := Complex.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' a z := by apply Complex.ext <;> simp <;> ring

/-- A point with a coordinate which is, up to sign and translation, that of the panels. -/
def IsNatural (x : P.Space) : Prop :=
  ∃ e : OpenPartialHomeomorph P.Space ℂ, x ∈ e.source ∧
    ∀ y ∈ e.source, P.AffineAt e y LinearMap.id

omit [Finite D] in
theorem isOpen_setOfPred_isInner (d : D) : IsOpen {p : D × ℂ | p.1 = d ∧ P.IsInner p} := by
  have : {p : D × ℂ | p.1 = d ∧ P.IsInner p} =
      {d} ×ˢ (Ioo 0 (P.len d) ×ℂ Ioo (-P.wid d) 0) := by
    ext ⟨d', z⟩
    simp only [PanelShape.IsInner, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_reProdIm]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [this]
  exact (isOpen_discrete _).prod (isOpen_Ioo.reProdIm isOpen_Ioo)

theorem isNatural_of_isInner {p : P.Point} (hp : P.IsInner p.1) : P.IsNatural (P.pt p) := by
  classical
  set d := p.1.1
  set O : Set P.Point := Subtype.val ⁻¹' {q : D × ℂ | q.1 = d ∧ P.IsInner q}
  have hO : IsOpen O := (P.isOpen_setOfPred_isInner d).preimage continuous_subtype_val
  set f : P.Space → ℂ := fun y => if h : ∃ q ∈ O, P.pt q = y then h.choose.1.2 else 0
  have hf : ∀ q ∈ O, f (P.pt q) = q.1.2 := by
    intro q hq
    have h : ∃ q' ∈ O, P.pt q' = P.pt q := ⟨q, hq, rfl⟩
    simp only [f, dif_pos h]
    rcases P.inner_rel q _ hq.2 (P.pt_eq_pt.1 h.choose_spec.2.symm) with e | e
    · rw [e]
    · have h1 := h.choose_spec.1.1
      rw [e] at h1
      exact absurd (h1.trans hq.1.symm) (P.τ_ne _)
  have hU : IsOpen (P.pt '' O) := by
    rw [← P.isQuotientMap_pt.isOpen_preimage]
    have : P.pt ⁻¹' (P.pt '' O) = O ∪ P.turn ⁻¹' O := by
      ext q
      refine ⟨fun ⟨q', hq', he⟩ => ?_, ?_⟩
      · rcases P.inner_rel q' q hq'.2 (P.pt_eq_pt.1 he) with rfl | rfl
        · exact Or.inl hq'
        · exact Or.inr (by rwa [mem_preimage, P.turn_turn])
      · rintro (hq | hq)
        · exact ⟨q, hq, rfl⟩
        · exact ⟨_, hq, P.pt_turn q⟩
    rw [this]
    exact hO.union (hO.preimage P.continuous_turn)
  have haff : ∀ q, P.pt q ∈ P.pt '' O → ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ q' in 𝓝 q,
      f (P.pt q') = ((σ : ℤ) : ℂ) * (q'.1.2) + c := by
    rintro q ⟨q₀, hq₀, he⟩
    rcases P.inner_rel q₀ q hq₀.2 (P.pt_eq_pt.1 he) with rfl | rfl
    · refine ⟨1, 0, ?_⟩
      filter_upwards [hO.mem_nhds hq₀] with q' h'
      simp [hf q' h']
    · have hmem : P.turn (P.turn q₀) ∈ O := by rwa [P.turn_turn]
      refine ⟨-1, P.corner (P.turn q₀).1.1, ?_⟩
      filter_upwards [(P.continuous_turn.tendsto _).eventually (hO.mem_nhds hmem),
        (isOpen_discrete {(P.turn q₀).1.1}).preimage
          (continuous_fst.comp continuous_subtype_val) |>.mem_nhds (mem_singleton _)]
        with q' h' hd
      rw [← P.pt_turn q', hf _ h']
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff] at hd
      simp [PanelShape.turn, PanelShape.turnFun] at hd ⊢
      rw [hd]
      ring
  have hinj : InjOn f (P.pt '' O) := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ he
    rw [hf q hq, hf q' hq'] at he
    rw [show q = q' from Subtype.ext (Prod.ext (hq.1.trans hq'.1.symm) he)]
  have hcont : ContinuousOn f (P.pt '' O) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_def]
    intro V hV
    refine P.eventually_of_preimages fun q hq => ?_
    subst hq
    obtain ⟨σ, c, hev⟩ := haff q hy
    rw [hev.self_of_nhds] at hV
    have hc : ContinuousAt (fun q' : P.Point => ((σ : ℤ) : ℂ) * q'.1.2 + c) q := by fun_prop
    filter_upwards [hev, hc.preimage_mem_nhds hV] with q' h1 h2
    exact h1 ▸ h2
  have : Nonempty P.Space := ⟨P.pt p⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) hcont ?_ hU,
    ⟨p, ⟨rfl, hp⟩, rfl⟩, fun y hy q hq => haff q (hq ▸ hy)⟩
  intro W hW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
  obtain ⟨W', hW', hW''⟩ := isOpen_induced_iff.1 (hO.inter (hV.preimage P.continuous_pt))
  have key : IsOpen {z : ℂ | (d, z) ∈ W' ∧ P.IsInner (d, z)} := by
    have hc : Continuous fun z : ℂ => (d, z) := Continuous.prodMk continuous_const continuous_id
    have h2 := (P.isOpen_setOfPred_isInner d).preimage hc
    simp only [preimage_ofPred_eq, true_and] at h2
    exact (hW'.preimage hc).inter h2
  convert key using 1
  ext z
  simp only [mem_image, mem_preimage, Subtype.exists, Set.domRestrict, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hV', rfl⟩
    have he : (d, f (P.pt q)) = q.1 := by
      rw [hf q hq]
      exact Prod.ext hq.1.symm rfl
    change (d, f (P.pt q)) ∈ W' ∧ P.IsInner (d, f (P.pt q))
    rw [he]
    exact ⟨(Set.ext_iff.1 hW'' q).2 ⟨hq, hV'⟩, hq.2⟩
  · rintro ⟨hz, hi⟩
    have hin : P.InPanel (d, z) :=
      ⟨Ioo_subset_Icc_self hi.1, Ioo_subset_Icc_self hi.2⟩
    obtain ⟨hq, hV'⟩ := (Set.ext_iff.1 hW'' ⟨_, hin⟩).1 hz
    exact ⟨_, ⟨⟨_, hin⟩, hq, rfl⟩, hV', hf _ hq⟩

variable {P} {u₀ : P.Spot} {η : ℝ}

/-- Near a preimage the power of the star coordinate is the square of a translated coordinate. -/
theorem IsRadius.exists_sq (h : P.IsRadius u₀ η) {q : P.Point} (hq : q ∈ P.nearSet u₀ η) :
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ q' in 𝓝 q,
      P.starFun u₀ η (P.pt q') ^ P.prongs u₀ = (((σ : ℤ) : ℂ) * q'.1.2 + b) ^ 2 := by
  obtain ⟨k, hk | hk⟩ := hq
  · refine ⟨1, -P.edge (P.seq u₀ k), ?_⟩
    filter_upwards [(isOpen_piece η k).mem_nhds hk] with q' h'
    rw [h.starFun_eq h', P.value_pow]
    simp [sub_eq_add_neg]
  · refine ⟨-1, P.corner q.1.1 - P.edge (P.seq u₀ k), ?_⟩
    filter_upwards [((isOpen_piece η k).preimage P.continuous_turn).mem_nhds hk,
      (isOpen_discrete {q.1.1}).preimage (continuous_fst.comp continuous_subtype_val)
        |>.mem_nhds (mem_singleton _)] with q' h' hd
    rw [← P.pt_turn q', h.starFun_eq h', P.value_pow]
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff] at hd
    simp only [PanelShape.turn, PanelShape.turnFun, hd]
    push_cast
    ring

/-- A natural coordinate is, up to a constant, a square root of the power of the star
coordinate. -/
theorem IsRadius.exists_const (h : P.IsRadius u₀ η) {e : P.Space → ℂ} {y : P.Space}
    (hy : y ∈ P.star u₀ η) (he : P.AffineAt e y LinearMap.id) :
    ∃ a, ∀ᶠ w in 𝓝 y, (e w - a) ^ 2 = P.starFun u₀ η w ^ P.prongs u₀ := by
  refine exists_eventually_of_rays (fun q hq => ?_) fun u hu a a' hev => ?_
  · obtain ⟨σ, c, hc⟩ := he q hq
    obtain ⟨τ, b, hb⟩ := h.exists_sq (u₀ := u₀) (by
      rw [← h.preimage_star, mem_preimage, hq]
      exact hy)
    refine ⟨c - ((σ * τ : ℤˣ) : ℤ) * b, ?_⟩
    filter_upwards [hc, hb] with q' e1 e2
    rw [e2, e1, LinearMap.id_apply]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or τ with rfl | rfl <;> push_cast <;> ring
  · obtain ⟨ρ, c, hfa⟩ := he _ hu
    rw [nhds_subtype_eq_comap, eventually_comap] at hfa
    have htr : Tendsto (fun t => P.ray u (P.dir u) t) (𝓝[>] (0 : ℝ))
        (𝓝 (P.spotPoint u).1) := tendsto_nhdsWithin_of_tendsto_nhds
      ((P.continuous_ray u _).tendsto' _ _ (by simp [PanelShape.ray, PanelShape.spotPoint]))
    set F : ℝ → ℂ := fun t => ((ρ : ℤ) : ℂ) * (P.edge u + t * P.dir u) + c
    have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (F t - a) ^ 2 = (F t - a') ^ 2 := by
      filter_upwards [hev, htr.eventually hfa] with t ⟨q, hq, g1, g2⟩ e2
      have f1 := e2 q hq
      rw [f1, LinearMap.id_apply, hq] at g1 g2
      exact g1.trans g2.symm
    obtain ⟨t₁, h1, ht₁⟩ := (hev'.and self_mem_nhdsWithin).exists
    obtain ⟨t₂, h2, ht₂⟩ := (hev'.and (Ioo_mem_nhdsGT (mem_Ioi.1 ht₁))).exists
    have hne : F t₁ - F t₂ ≠ 0 := by
      rw [sub_ne_zero]
      refine fun hh => ht₂.2.ne' ?_
      simpa [F, P.dir_ne_zero u] using hh
    have h3 : (a' - a) * (F t₁ - F t₂) = 0 := by linear_combination (h1 - h2) / 2
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hne)).symm

/-- Off the centre the points of a star are natural. -/
theorem IsRadius.isNatural_of_ne (h : P.IsRadius u₀ η) {y : P.Space}
    (hy : y ∈ P.star u₀ η) (hne : y ≠ P.pt (P.spotPoint u₀)) : P.IsNatural y := by
  set f := P.starFun u₀ η with hfdef
  obtain ⟨k, p, hk, hpy⟩ := mem_star_iff.1 hy
  set η' := (dist p.1.2 (P.edge (P.seq u₀ k)) + η) / 2
  have h0 : 0 < η' := by
    have := h.pos
    positivity
  have hlt : η' < η := by
    have := hk.2
    simp only [η']
    linarith
  obtain ⟨ef, hef, hsrc⟩ := P.exists_chart h h0 hlt
  have hyef : y ∈ ef.source := hsrc ▸ mem_star_iff.2 ⟨k, p, ⟨hk.1, by
    have := hk.2
    simp only [η']
    linarith⟩, hpy⟩
  have hζ : f y ≠ 0 := fun e => hne (h.injOn_starFun hy h.mem_star
    (e.trans ((h.starFun_eq (spotPoint_seq_mem_piece h.pos 0)).trans (P.value_edge u₀ 0)).symm))
  have hp := P.prongs_pos u₀
  set ζ₀ := f y
  set L : ℂ := (P.prongs u₀ : ℂ) / 2
  have hL : L ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hp.ne') two_ne_zero
  set g : OpenPartialHomeomorph ℂ ℂ :=
    (((Homeomorph.mulRight₀ ζ₀⁻¹ (inv_ne_zero hζ)).toOpenPartialHomeomorph.trans
      Complex.expOpenPartialHomeomorph.symm).trans
      (Homeomorph.mulLeft₀ L hL).toOpenPartialHomeomorph).trans
      (Complex.expOpenPartialHomeomorph.trans
        (Homeomorph.mulLeft₀ (exp (L * log ζ₀)) (exp_ne_zero _)).toOpenPartialHomeomorph)
  have hgapp : ∀ z, g z = exp (L * log ζ₀) * exp (L * log (z * ζ₀⁻¹)) := fun z => rfl
  have hgsrc : ∀ z ∈ g.source, z ≠ 0 := by
    intro z hz
    have h1 : z * ζ₀⁻¹ ∈ slitPlane := hz.1.1.2
    exact fun e => slitPlane_ne_zero h1 (by rw [e, zero_mul])
  have hgy : ζ₀ ∈ g.source := by
    simp [g, hζ, Complex.expOpenPartialHomeomorph, Real.pi_pos]
  have hgsq : ∀ z ∈ g.source, g z ^ 2 = z ^ P.prongs u₀ := by
    intro z hz
    have hz0 := hgsrc z hz
    rw [hgapp, mul_pow, ← exp_nat_mul, ← exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (L * log ζ₀) = (P.prongs u₀ : ℕ) * log ζ₀ by
        simp only [L]
        push_cast
        ring,
      show ((2 : ℕ) : ℂ) * (L * log (z * ζ₀⁻¹)) = (P.prongs u₀ : ℕ) * log (z * ζ₀⁻¹) by
        simp only [L]
        push_cast
        ring,
      exp_nat_mul, exp_nat_mul, exp_log hζ, exp_log (mul_ne_zero hz0 (inv_ne_zero hζ)),
      ← mul_pow]
    field_simp
  refine ⟨ef.trans g, ⟨hyef, by simpa [hef] using hgy⟩, ?_⟩
  intro w hw q hq
  have hwef : w ∈ ef.source := hw.1
  have hwη : w ∈ P.star u₀ η := by
    obtain ⟨l, r, hr, hrw⟩ := mem_star_iff.1 (hsrc ▸ hwef : w ∈ P.star u₀ η')
    exact mem_star_iff.2 ⟨l, r, piece_mono hlt.le l hr, hrw⟩
  obtain ⟨σ, b, hb⟩ := h.exists_sq (u₀ := u₀) (q := q) (by
    rw [← h.preimage_star, mem_preimage, hq]
    exact hwη)
  subst hq
  have hsrcev : ∀ᶠ q' in 𝓝 q, P.pt q' ∈ (ef.trans g).source :=
    P.continuous_pt.continuousAt.preimage_mem_nhds ((ef.trans g).open_source.mem_nhds hw)
  set G : P.Point → ℂ := fun q' => (ef.trans g) (P.pt q')
  set B : P.Point → ℂ := fun q' => ((σ : ℤ) : ℂ) * q'.1.2 + b
  have hGB : ∀ᶠ q' in 𝓝 q, G q' ^ 2 = B q' ^ 2 := by
    filter_upwards [hsrcev, hb] with q' h1 h2
    have h3 : g.source (ef (P.pt q')) := h1.2
    simp only [G, B, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [hgsq _ h3, hef, ← h2]
  have hGc : ContinuousAt G q :=
    ((ef.trans g).continuousAt hw).comp P.continuous_pt.continuousAt
  have hBc : ContinuousAt B q := by fun_prop
  have hB0 : B q ≠ 0 := by
    intro e
    have h1 := hb.self_of_nhds
    simp only [B] at e
    rw [e, zero_pow two_ne_zero, pow_eq_zero_iff hp.ne', ← hef] at h1
    exact hgsrc _ hw.2 h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hGB.self_of_nhds with e | e
  · refine ⟨σ, b, ?_⟩
    have hev : ∀ᶠ q' in 𝓝 q, G q' + B q' ≠ 0 := (hGc.add hBc).eventually_ne (by
      simp [e, hB0])
    filter_upwards [hGB, hev] with q' h1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e' | e'
    · exact e'
    · exact absurd (by rw [e', neg_add_cancel]) h2
  · refine ⟨-σ, -b, ?_⟩
    have hev : ∀ᶠ q' in 𝓝 q, G q' - B q' ≠ 0 := (hGc.sub hBc).eventually_ne (by
      simp [e, neg_sub_left, hB0])
    filter_upwards [hGB, hev] with q' h1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e' | e'
    · exact absurd (by rw [e', sub_self]) h2
    · change G q' = _
      rw [e']
      simp only [B]
      push_cast
      simp
      ring

/-- A centre with two prongs is natural. -/
theorem IsRadius.isNatural_center (h : P.IsRadius u₀ η) (h2 : P.prongs u₀ = 2) :
    P.IsNatural (P.pt (P.spotPoint u₀)) := by
  obtain ⟨e, he, hsrc⟩ := P.exists_chart h (half_pos h.pos) (half_lt_self h.pos)
  refine ⟨e, hsrc ▸ (h.mono (half_pos h.pos) (by linarith [h.pos])).mem_star, ?_⟩
  intro y hy q hq
  have hlin : ∀ k, ∃ K : ℤˣ, ∀ z,
      P.value u₀ k z = ((K : ℤ) : ℂ) * (z - P.edge (P.seq u₀ k)) := by
    intro k
    set K : ℂ := exp (P.power u₀ * (arg (P.dir u₀) + π / 2 - P.turns u₀ k * (π / 2)) * I) *
      -I / P.dir (P.seq u₀ k) with hKdef
    have hK : ∀ z, P.value u₀ k z = K * (z - P.edge (P.seq u₀ k)) := by
      intro z
      have h1 : P.power u₀ = 1 := by
        rw [power, h2]
        norm_num
      rw [value, hKdef, h1, PanelShape.coord]
      push_cast
      rw [cpow_one]
      ring
    have hsq := P.value_pow u₀ k (P.edge (P.seq u₀ k) + 1)
    rw [hK, h2] at hsq
    simp at hsq
    rcases hsq with e | e
    · exact ⟨1, fun z => by rw [hK, e]; simp⟩
    · exact ⟨-1, fun z => by rw [hK, e]; simp⟩
  have hyη : q ∈ P.nearSet u₀ η := by
    rw [← h.preimage_star, mem_preimage, hq]
    obtain ⟨l, r, hr, hrw⟩ := mem_star_iff.1 (hsrc ▸ hy : y ∈ P.star u₀ (η / 2))
    exact mem_star_iff.2 ⟨l, r, piece_mono (by linarith [h.pos]) l hr, hrw⟩
  obtain ⟨k, hk | hk⟩ := hyη
  · obtain ⟨K, hK⟩ := hlin k
    refine ⟨K, -(((K : ℤ) : ℂ) * P.edge (P.seq u₀ k)), ?_⟩
    filter_upwards [(isOpen_piece η k).mem_nhds hk] with q' h'
    rw [he, h.starFun_eq h', hK, LinearMap.id_apply]
    ring
  · obtain ⟨K, hK⟩ := hlin k
    refine ⟨-K, ((K : ℤ) : ℂ) * (P.corner q.1.1 - P.edge (P.seq u₀ k)), ?_⟩
    filter_upwards [((isOpen_piece η k).preimage P.continuous_turn).mem_nhds hk,
      (isOpen_discrete {q.1.1}).preimage (continuous_fst.comp continuous_subtype_val)
        |>.mem_nhds (mem_singleton _)] with q' h' hd
    rw [he, ← P.pt_turn q', h.starFun_eq h', hK, LinearMap.id_apply]
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff] at hd
    simp only [PanelShape.turn, PanelShape.turnFun, hd]
    push_cast
    ring

variable (P)

/-- A point without a natural coordinate is a boundary point. -/
theorem exists_spot_of_not_isNatural {x : P.Space} (hx : ¬ P.IsNatural x) :
    ∃ u, P.pt (P.spotPoint u) = x := by
  obtain ⟨p, rfl⟩ := P.surjective_pt x
  rcases P.preimage_cases p with hi | ⟨u, rfl | rfl⟩
  · exact absurd (P.isNatural_of_isInner hi) hx
  · exact ⟨u, rfl⟩
  · exact ⟨u, (P.pt_turn _).symm⟩

/-- All but finitely many points are natural. -/
theorem finite_not_isNatural : {x : P.Space | ¬ P.IsNatural x}.Finite := by
  have hnb : ∀ x : P.Space, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ≠ x → P.IsNatural y := by
    intro x
    by_cases hx : P.IsNatural x
    · obtain ⟨e, hxe, he⟩ := hx
      exact ⟨e.source, e.open_source.mem_nhds hxe, fun y hy _ => ⟨e, hy, he⟩⟩
    · obtain ⟨u, rfl⟩ := P.exists_spot_of_not_isNatural hx
      obtain ⟨η, hη⟩ := P.exists_isRadius u
      exact ⟨P.star u η, hη.isOpen_star.mem_nhds hη.mem_star,
        fun y hy hne => hη.isNatural_of_ne hy hne⟩
  choose U hU hnat using hnb
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
  by_contra hne
  exact hy (hnat x y hyx fun e => hne (e ▸ hx))

/-- At the point of a spot a coordinate centred there, whose power of the number of prongs is
the square of the natural coordinates. -/
theorem exists_prongChart (u : P.Spot) : ∃ k : OpenPartialHomeomorph P.Space ℂ,
    P.pt (P.spotPoint u) ∈ k.source ∧ k (P.pt (P.spotPoint u)) = 0 ∧
      ∀ (e : P.Space → ℂ) (w : P.Space), w ∈ k.source → P.AffineAt e w LinearMap.id →
        ∃ a, ∀ᶠ w' in 𝓝 w, (e w' - a) ^ 2 = k w' ^ P.prongs u := by
  obtain ⟨η, hη⟩ := P.exists_isRadius u
  obtain ⟨k, hk, hsrc⟩ := P.exists_chart hη (half_pos hη.pos) (half_lt_self hη.pos)
  refine ⟨k, ?_, ?_, fun e w hw he => ?_⟩
  · rw [hsrc]
    exact (hη.mono (half_pos hη.pos) (by linarith [hη.pos])).mem_star
  · rw [hk]
    exact (hη.starFun_eq (spotPoint_seq_mem_piece hη.pos 0)).trans (P.value_edge u 0)
  · obtain ⟨l, r, hr, hrw⟩ := mem_star_iff.1 (hsrc ▸ hw : w ∈ P.star u (η / 2))
    rw [hk]
    exact hη.exists_const (mem_star_iff.2
      ⟨l, r, piece_mono (by linarith [hη.pos]) l hr, hrw⟩) he

variable {P}

/-- **The foliations of glued panels.**  Let the finite set of punctures contain every boundary
point with less than two prongs.  The panels give a transverse pair of measured foliations, and a
map of the space which keeps the punctures and is affine on the panels with the diagonal matrix
of `c` stretches it.  At the point of a spot, puncture or not, the pair has as many prongs as the
spots round the point make. -/
theorem exists_foliations {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    [Nonempty S] {j : S → P.Space} (hj : Topology.IsOpenEmbedding j)
    (hfin : (range j)ᶜ.Finite)
    (hne : ∀ u, P.pt (P.spotPoint u) ∈ range j → 2 ≤ P.prongs u)
    (H : P.Space ≃ₜ Sbar) :
    ∃ F : TransverseMeasuredFoliations (H ∘ j),
      (∀ u, ∃ h : OpenPartialHomeomorph Sbar ℂ, H (P.pt (P.spotPoint u)) ∈ h.source ∧
        h (H (P.pt (P.spotPoint u))) = 0 ∧ ∀ e ∈ F.charts, ∀ x ∈ e.source, H (j x) ∈ h.source →
          ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (H (j w)) ^ P.prongs u) ∧
      ∀ (φ : S ≃ₜ S) (Φ : P.Space ≃ₜ P.Space) (c : ℝ), 0 < c →
        (∀ s, j (φ s) = Φ (j s)) →
        (∀ (e : P.Space → ℂ) (x : P.Space), P.AffineAt e (Φ x) LinearMap.id →
          P.AffineAt (e ∘ Φ) x (stretchMap c)) →
        F.IsStretchedBy φ c := by
  have : T2Space Sbar := H.t2Space
  set jh := hj.toOpenPartialHomeomorph
  set singular : Set S := {s | ¬ P.IsNatural (j s)}
  have hsing : singular.Finite :=
    (P.finite_not_isNatural.preimage hj.injective.injOn)
  set charts : Set (OpenPartialHomeomorph S ℂ) := {e' | ∃ e : OpenPartialHomeomorph P.Space ℂ,
    (∀ y ∈ e.source, P.AffineAt e y LinearMap.id) ∧ e' = jh.trans e}
  refine ⟨{
    t2Space := H.t2Space
    isOpenEmbedding := H.isOpenEmbedding.comp hj
    finite_punctures := by
      rw [range_comp, ← image_compl_eq H.bijective]
      exact hfin.image H
    singular := singular
    charts := charts
    finite_singular := hsing
    disjoint_singular := ?_
    exists_chart := ?_
    compatible := ?_
    prongs := ?_ }, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    rw [disjoint_left]
    intro s hs hsing'
    exact hsing' ⟨e, hs.2, he⟩
  · intro s hs
    simp only [singular, mem_ofPred_eq, not_not] at hs
    obtain ⟨e, hse, he⟩ := hs
    exact ⟨jh.trans e, ⟨e, he, rfl⟩, by simp [jh, hse]⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ s ⟨hs, hs'⟩
    obtain ⟨σ, c, hev⟩ := AffineAt.exists_eventually_eq (A := LinearMap.id)
      Function.injective_id (he _ hs.2) (he' _ hs'.2)
    exact ⟨σ, c, hj.continuous.continuousAt.eventually hev⟩
  · intro q hq
    set x := H.symm q with hxdef
    have hq' : ¬ P.IsNatural x ∨ x ∉ range j := by
      rcases hq with ⟨s, hs, rfl⟩ | hq
      · exact Or.inl (by simpa [x, singular] using hs)
      · refine Or.inr fun ⟨s, hs⟩ => hq ⟨s, ?_⟩
        simp [hs, x]
    have hsingq : q ∈ (H ∘ j) '' singular → ¬ P.IsNatural x ∧ x ∈ range j := by
      rintro ⟨s, hs, rfl⟩
      simpa [x, singular] using hs
    obtain ⟨p, k, hp1, hp3, hxk, hk0, hk⟩ : ∃ (p : ℕ) (k : OpenPartialHomeomorph P.Space ℂ),
        1 ≤ p ∧ (¬ P.IsNatural x → x ∈ range j → 3 ≤ p) ∧ x ∈ k.source ∧ k x = 0 ∧
          ∀ (e : P.Space → ℂ) (w : P.Space), w ∈ k.source → P.AffineAt e w LinearMap.id →
            ∃ a, ∀ᶠ w' in 𝓝 w, (e w' - a) ^ 2 = k w' ^ p := by
      by_cases hn : P.IsNatural x
      · obtain ⟨e, hxe, he⟩ := hn
        refine ⟨2, e.trans (Homeomorph.addRight (-e x)).toOpenPartialHomeomorph, by norm_num,
          fun hn' => absurd ⟨e, hxe, he⟩ hn', ⟨hxe, mem_univ _⟩,
          by simp [← sub_eq_add_neg], ?_⟩
        intro e' w hw he'
        obtain ⟨σ, c, hev⟩ := AffineAt.exists_eventually_eq (A := LinearMap.id)
          Function.injective_id (he w hw.1) he'
        refine ⟨c + ((σ : ℤ) : ℂ) * e x, ?_⟩
        filter_upwards [hev] with w' hw'
        rw [hw', LinearMap.id_apply]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> ring
      · obtain ⟨u, hu⟩ := P.exists_spot_of_not_isNatural hn
        obtain ⟨k, hk1, hk0, hk⟩ := P.exists_prongChart u
        rw [← hu]
        refine ⟨P.prongs u, k, P.prongs_pos u, fun hn' hxj => ?_, hk1, hk0, hk⟩
        have h1 := hne u hxj
        by_contra h2
        obtain ⟨η, hη⟩ := P.exists_isRadius u
        exact hn' (hη.isNatural_center (by omega))
    refine ⟨p, H.symm.toOpenPartialHomeomorph.trans k, hp1, fun h => ?_, ?_, ?_, ?_⟩
    · exact hp3 (hsingq h).1 (hsingq h).2
    · exact ⟨mem_univ _, hxk⟩
    · exact hk0
    · rintro _ ⟨e, he, rfl⟩ s hs hs'
      have hjs : j s ∈ k.source := by simpa [x] using hs'.2
      obtain ⟨a, ha⟩ := hk e (j s) hjs (he _ hs.2)
      refine ⟨a, ?_⟩
      filter_upwards [hj.continuous.continuousAt.eventually ha] with s' h'
      simpa [jh] using h'
  · intro u
    obtain ⟨k, hk1, hk0, hk⟩ := P.exists_prongChart u
    refine ⟨H.symm.toOpenPartialHomeomorph.trans k, by simp [hk1], by simp [hk0], ?_⟩
    rintro _ ⟨e, he, rfl⟩ s hs hs'
    obtain ⟨a, ha⟩ := hk e (j s) (by simpa using hs') (he _ hs.2)
    refine ⟨a, ?_⟩
    filter_upwards [hj.continuous.continuousAt.eventually ha] with s' h'
    simpa [jh] using h'
  · intro φ Φ c hc hjφ hA
    have hinj : Function.Injective (stretchMap c) := fun z w h => by
      have h1 := congrArg re h
      have h2 := congrArg im h
      simp [stretchMap, hc.ne'] at h1 h2
      exact Complex.ext h1 h2
    set T : ℂ ≃ₜ ℂ :=
      { toFun := stretchMap c
        invFun := stretchMap c⁻¹
        left_inv := fun z => by apply Complex.ext <;> simp [stretchMap, hc.ne']
        right_inv := fun z => by apply Complex.ext <;> simp [stretchMap, hc.ne']
        continuous_toFun := LinearMap.continuous_of_finiteDimensional _
        continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
    have hback : ∀ x, P.IsNatural (Φ x) → P.IsNatural x := by
      rintro x ⟨e, hxe, he⟩
      refine ⟨(Φ.toOpenPartialHomeomorph.trans e).trans T.symm.toOpenPartialHomeomorph,
        ⟨⟨mem_univ _, hxe⟩, mem_univ _⟩, fun y hy q hq => ?_⟩
      obtain ⟨σ, b, hb⟩ := hA e y (he _ hy.1.2) q hq
      refine ⟨σ, stretchMap c⁻¹ b, ?_⟩
      filter_upwards [hb] with q' h'
      change stretchMap c⁻¹ (e (Φ (P.pt q'))) = _
      rw [show e (Φ (P.pt q')) = _ from h', map_add, LinearMap.id_apply]
      congr 1
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        apply Complex.ext <;> simp [stretchMap, hc.ne']
    have hZ : Φ '' {x | ¬ P.IsNatural x} = {x | ¬ P.IsNatural x} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ P.finite_not_isNatural
      · rintro _ ⟨x, hx, rfl⟩
        exact fun h => hx (hback x h)
      · rw [Set.ncard_image_of_injective _ Φ.injective]
    refine ⟨?_, ?_⟩
    · ext s
      simp only [singular, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨s', hs', rfl⟩
        rw [hjφ]
        exact fun h => hs' (hback _ h)
      · intro hs
        have h1 : j s ∈ Φ '' {x | ¬ P.IsNatural x} := hZ.symm ▸ hs
        obtain ⟨x, hx, hxs⟩ := h1
        refine ⟨φ.symm s, ?_, φ.apply_symm_apply s⟩
        have h2 : Φ (j (φ.symm s)) = j s := by rw [← hjφ, φ.apply_symm_apply]
        rw [← hxs] at h2
        rw [Φ.injective h2]
        exact hx
    · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ s hs hs'
      have hs2 : Φ (j s) ∈ e'.source := by simpa [jh, hjφ] using hs'.2
      obtain ⟨σ, b, hev⟩ := AffineAt.exists_eventually_eq hinj (he _ hs.2)
        (hA e' (j s) (he' _ hs2))
      refine ⟨σ, σ, b.re, b.im, ?_⟩
      filter_upwards [hj.continuous.continuousAt.eventually hev] with s' h'
      have h3 : (jh.trans e') (φ s') = e' (Φ (j s')) := by simp [jh, hjφ]
      rw [h3, show e' (Φ (j s')) = _ from h']
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [stretchMap, jh]

end Panels

end Surface

end
