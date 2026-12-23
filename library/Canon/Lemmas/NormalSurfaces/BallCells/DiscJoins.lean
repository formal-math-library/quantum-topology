/-
Discs joined along arcs.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ComplementaryArc
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Discs joined along arcs

Two discs that meet in an arc of both rims form a disc whose rim is the rims without the inside
of the arc.  A disc is a `BallCut.IsBallPair` with model `ℂ`, an arc one with model `ℝ`.

## Main results

* `NormalSurfaces.isBallPair_union_of_arc`: the join.
-/

open Set Metric Topology WithLp

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The coordinate of a point of the model as a point of the interval. -/
private noncomputable def coord (p : (WithLp 1 (ℝ × ℝ))) : (closedBall (0 : ℝ) 1) :=
  if h : ‖p.fst‖ ≤ 1 then ⟨p.fst, mem_closedBall_zero_iff.2 h⟩
  else ⟨0, mem_closedBall_self zero_le_one⟩

/-- On the ball of the model the coordinate is the first component. -/
private theorem coe_coord {p : (WithLp 1 (ℝ × ℝ))} (h : p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1)) :
    (coord p : ℝ) = p.fst := by
  have : ‖p.fst‖ ≤ 1 := by
    have := mem_closedBall_zero_iff.1 h
    rw [prod_norm_eq_add (by norm_num)] at this
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at this
    linarith [norm_nonneg p.snd]
  rw [coord, dif_pos this]

/-- The norm of the model of the discs. -/
private theorem norm_eq_add (p : (WithLp 1 (ℝ × ℝ))) : ‖p‖ = |p.fst| + |p.snd| := by
  rw [prod_norm_eq_add (by norm_num)]
  simp

/-- On the roof of a half of the model the second coordinate is that of the first. -/
private theorem roof_snd {σ : ℝ} (hσ : |σ| = 1) {p : (WithLp 1 (ℝ × ℝ))}
    (hp : p ∈ {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}) :
    σ * p.snd = 1 - |p.fst| := by
  have h1 : |p.fst| + |p.snd| = 1 := (norm_eq_add p).symm.trans (mem_sphere_zero_iff_norm.1 hp.1)
  have h2 : |σ * p.snd| = σ * p.snd := abs_of_nonneg hp.2
  rw [abs_mul, hσ, one_mul] at h2
  linarith

/-- Every point of the interval is the coordinate of a point of the roof. -/
private theorem coord_image_roof {σ : ℝ} (hσ : |σ| = 1) :
    coord '' {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd} = univ := by
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, mul_one]
  refine eq_univ_of_forall fun t => ?_
  have ht := mem_closedBall_zero_iff.1 t.2
  rw [Real.norm_eq_abs] at ht
  have hmem : toLp 1 ((t : ℝ), σ * (1 - |(t : ℝ)|)) ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_eq_add]
    show |(t : ℝ)| + |σ * (1 - |(t : ℝ)|)| = 1
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.2 ht)]
    ring
  refine ⟨toLp 1 ((t : ℝ), σ * (1 - |(t : ℝ)|)), ⟨hmem, ?_⟩,
    Subtype.ext (coe_coord (sphere_subset_closedBall hmem))⟩
  show 0 ≤ σ * (σ * (1 - |(t : ℝ)|))
  rw [← mul_assoc, hσσ, one_mul]
  exact sub_nonneg.2 ht

/-- Two arcs that meet at their ends make a map of the rim of a half of the model, one on the
middle segment and one on the roof, that separates points. -/
private theorem injOn_rimMap {f g : (closedBall (0 : ℝ) 1) → X} (hf : IsEmbedding f)
    (hg : IsEmbedding g)
    (hge : ∀ t : (closedBall (0 : ℝ) 1), ‖(t : ℝ)‖ = 1 → g t = f t)
    (hfg : range f ∩ range g ⊆ f '' {t | ‖(t : ℝ)‖ = 1}) {σ : ℝ} (hσ : |σ| = 1)
    {θ : (WithLp 1 (ℝ × ℝ)) → X} (hθf : ∀ p, p.snd = 0 → θ p = f (coord p))
    (hroof' : ∀ p ∈ {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}, θ p = g (coord p)) :
    InjOn θ ({p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd = 0} ∪
      {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}) := by
  set seg : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd = 0}
  set roof : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}
  have hsK : sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 ⊆ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) :=
    sphere_subset_closedBall
  have hrim : ∀ p ∈ roof, σ * p.snd = 1 - |p.fst| := fun p hp => roof_snd hσ hp
  have hval : ∀ p ∈ seg ∪ roof, p.snd = 0 ∨ p ∈ roof := fun p hp => hp.imp_left And.right
  have hmix : ∀ p ∈ roof, ∀ q : (WithLp 1 (ℝ × ℝ)), θ p = f (coord q) → p.snd = 0 := by
    intro p hp q h
    rw [hroof' p hp] at h
    obtain ⟨r, hr, hrx⟩ := hfg ⟨h ▸ mem_range_self _, mem_range_self (coord p)⟩
    have : r = coord p := hg.injective ((hge r hr).trans hrx)
    rw [this] at hr
    have h1 : |p.fst| = 1 := coe_coord (hsK hp.1) ▸ hr
    have := hrim p hp
    rw [h1, sub_self, mul_eq_zero] at this
    exact this.resolve_left fun h0 => by simp [h0] at hσ
  intro p hp q hq h
  have hc : coord p = coord q ∧ p.snd = q.snd := by
    rcases hval p hp with hp0 | hp' <;> rcases hval q hq with hq0 | hq'
    · refine ⟨hf.injective ?_, hp0.trans hq0.symm⟩
      rwa [hθf p hp0, hθf q hq0] at h
    · have := hmix q hq' p (h.symm.trans (hθf p hp0))
      refine ⟨hf.injective ?_, hp0.trans this.symm⟩
      rwa [hθf p hp0, hθf q this] at h
    · have := hmix p hp' q (h.trans (hθf q hq0))
      refine ⟨hf.injective ?_, this.trans hq0.symm⟩
      rwa [hθf p this, hθf q hq0] at h
    · rw [hroof' p hp', hroof' q hq'] at h
      have hpq := hg.injective h
      have h1 : p.fst = q.fst := by
        rw [← coe_coord (hsK hp'.1), ← coe_coord (hsK hq'.1), hpq]
      refine ⟨hpq, mul_left_cancel₀ (a := σ) (fun h0 => by simp [h0] at hσ) ?_⟩
      rw [hrim p hp', hrim q hq', h1]
  have hK : seg ∪ roof ⊆ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) :=
      union_subset (fun p hp => hp.1) fun p hp => hsK hp.1
  refine ofLp_injective 1 (Prod.ext ?_ hc.2)
  show p.fst = q.fst
  rw [← coe_coord (hK hp), ← coe_coord (hK hq), hc.1]

/-- The halves of the model are discs with the segment and the roof as rims. -/
private theorem isBallPair_half {σ : ℝ} (hσ : |σ| = 1) :
    BallCut.IsBallPair ℂ {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ σ * p.snd}
      ({p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd = 0} ∪
        {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}) := by
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, mul_one]
  set seg : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd = 0}
  set roof : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}
  let s : (WithLp 1 (ℝ × ℝ)) →ᵃ[ℝ] ℝ :=
    (σ • (LinearMap.snd ℝ ℝ ℝ).comp (WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).toLinearMap).toAffineMap
  have hex : ∀ c : ℝ, |c| ≤ 1 → ∃ x ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1), s x = σ * c :=
      fun c hc =>
    ⟨toLp 1 (0, c), by rw [mem_closedBall_zero_iff, norm_eq_add]; simpa using hc, rfl⟩
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (WithLp 1 (ℝ × ℝ)) := by
    rw [(WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).finrank_eq, Complex.finrank_real_complex]
    simp
  have hfr : frontier (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) = sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 :=
      frontier_closedBall _ one_ne_zero
  obtain ⟨hpair, -, -⟩ := BallCut.hyperplane_side (f := s) (E := ℂ)
    (A := {x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ s x})
        (D := {x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | s x = 0})
        (S := (↑) ⁻¹' frontier (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1)) hdim
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
    ((hex (-σ) (by rw [abs_neg, hσ])).imp fun x h => ⟨h.1, by rw [h.2, mul_neg, hσσ]; norm_num⟩)
    ((hex σ hσ.le).imp fun x h => ⟨h.1, by rw [h.2, hσσ]; norm_num⟩) rfl rfl rfl
  obtain ⟨c, hc⟩ := isBallPair_image_of_isEmbedding
      (e := ((↑) : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) → (WithLp 1 (ℝ × ℝ)))) .subtypeVal hpair
  have hs : ∀ p, s p = σ * p.snd := fun p => rfl
  set H : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ σ * p.snd}
  have hHeq : ((↑) : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) → (WithLp 1 (ℝ × ℝ)))
      '' {x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ s x} = H := by
    ext p
    exact ⟨fun ⟨x, hx, hxp⟩ => hxp ▸ ⟨x.2, hx⟩, fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩
  refine ⟨(Homeomorph.setCongr hHeq.symm).trans c, fun x => Iff.trans ?_ (hc _)⟩
  show (x : (WithLp 1 (ℝ × ℝ))) ∈ seg ∪ roof ↔ (x : (WithLp 1 (ℝ × ℝ))) ∈ _
  constructor
  · rintro (hx | hx)
    · exact ⟨⟨x, x.2.1⟩, .inr (by show s _ = 0; rw [hs, hx.2, mul_zero]), rfl⟩
    · exact ⟨⟨x, x.2.1⟩,
        .inl (by show (x : (WithLp 1 (ℝ × ℝ))) ∈ frontier _; rw [hfr]; exact hx.1), rfl⟩
  · rintro ⟨z, hz | hz, hzx⟩ <;> rw [← hzx]
    · exact .inr ⟨hfr ▸ hz, hzx.symm ▸ x.2.2⟩
    · have hz' : σ * (z : (WithLp 1 (ℝ × ℝ))).snd = 0 := hz
      exact .inl ⟨z.2, (mul_eq_zero.1 hz').resolve_left fun h0 => by simp [h0] at hσ⟩

/-- A disc with an arc in its rim is one of the halves of the model, the arc the middle segment. -/
private theorem exists_half [T2Space X] {D R : Set X} (hD : BallCut.IsBallPair ℂ D R)
    {f : (closedBall (0 : ℝ) 1) → X} (hf : IsEmbedding f) (hfD : range f ⊆ D ∩ R)
        {σ : ℝ} (hσ : |σ| = 1) :
    ∃ k : (WithLp 1 (ℝ × ℝ)) → X,
        ContinuousOn k {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ σ * p.snd} ∧
      BijOn k {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ σ * p.snd} D ∧
          (∀ p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1), p.snd = 0 → k p = f (coord p)) ∧
      k '' {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd} =
        (D ∩ R) \ (range f \ f '' {t | ‖(t : ℝ)‖ = 1}) := by
  classical
  obtain ⟨g, hg, hge, hfg, hun⟩ := exists_complementary_arc hD hf hfD
  set seg : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd = 0}
  set roof : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ σ * p.snd}
  have hsndc : Continuous fun p : (WithLp 1 (ℝ × ℝ)) => p.snd := continuous_snd.comp
      (prod_continuous_ofLp 1 ℝ ℝ)
  have hseg : IsClosed seg := isClosed_closedBall.inter (isClosed_eq hsndc continuous_const)
  have hroof : IsClosed roof :=
    isClosed_sphere.inter (isClosed_le continuous_const (continuous_const.mul hsndc))
  have hsK : sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 ⊆ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) :=
      sphere_subset_closedBall
  have hcc : ContinuousOn coord (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    exact (continuous_fst.comp (prod_continuous_ofLp 1 ℝ ℝ)).continuousOn.congr
      fun p hp => coe_coord hp
  let θ : (WithLp 1 (ℝ × ℝ)) → X := fun p => if p.snd = 0 then f (coord p) else g (coord p)
  have hroof' : ∀ p ∈ roof, θ p = g (coord p) := fun p hp => by
    by_cases h : p.snd = 0
    · simp only [θ, h, if_true]
      refine (hge _ ?_).symm
      rw [coe_coord (hsK hp.1), Real.norm_eq_abs]
      simpa [h, mem_sphere_zero_iff_norm, norm_eq_add] using hp.1
    · simp [θ, h]
  have hθc : ContinuousOn θ (seg ∪ roof) :=
    ((hf.continuous.comp_continuousOn (hcc.mono fun p hp => hp.1)).congr
      fun p hp => show θ p = f (coord p) by simp [θ, hp.2]).union_of_isClosed
      ((hg.continuous.comp_continuousOn (hcc.mono fun p hp => hsK hp.1)).congr hroof') hseg hroof
  have hroofim : g ∘ coord '' roof = range g := by
    rw [image_comp, coord_image_roof hσ, image_univ]
  have hsegim : θ '' seg = range f := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      simp [θ, hp.2]
    · rintro _ ⟨t, rfl⟩
      have hmem : toLp 1 ((t : ℝ), 0) ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := by
        rw [mem_closedBall_zero_iff, norm_eq_add]
        simpa using mem_closedBall_zero_iff.1 t.2
      refine ⟨_, ⟨hmem, rfl⟩, ?_⟩
      simp only [θ, show (toLp 1 ((t : ℝ), (0 : ℝ))).snd = 0 from rfl, if_true]
      exact congrArg f (Subtype.ext (coe_coord hmem))
  have hθb : BijOn θ (seg ∪ roof) (D ∩ R) := by
    refine BijOn.mk (mapsTo_iff_image_subset.2 ?_) ?_ ?_
    · rw [image_union, hsegim, image_congr hroof', ← hun]
      exact union_subset_union_right _ hroofim.subset
    · exact injOn_rimMap hf hg hge hfg hσ (fun p hp => if_pos hp) hroof'
    · rw [SurjOn, image_union, hsegim, image_congr hroof', ← hun]
      exact union_subset_union_right _ hroofim.superset
  set H : Set (WithLp 1 (ℝ × ℝ)) := {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ σ * p.snd}
  have hH : BallCut.IsBallPair ℂ H (seg ∪ roof) := isBallPair_half hσ
  have hsub : seg ∪ roof ⊆ H := union_subset
    (fun p hp => ⟨hp.1, by rw [hp.2, mul_zero]⟩) fun p hp => ⟨hsK hp.1, hp.2⟩
  obtain ⟨k, hkc, hkb, hke⟩ := exists_extend_ball hH hD
    (by rwa [inter_eq_right.2 hsub]) (by rwa [inter_eq_right.2 hsub])
  rw [inter_eq_right.2 hsub] at hke
  refine ⟨k, hkc, hkb, fun p hp h => ?_, ?_⟩
  · rw [hke (.inl ⟨hp, h⟩)]
    simp [θ, h]
  · rw [image_congr fun p hp => (hke (.inr hp)).trans (hroof' p hp), ← hun]
    refine hroofim.trans ?_
    ext x
    constructor
    · exact fun hx => ⟨.inr hx, fun h => h.2 (hfg ⟨h.1, hx⟩)⟩
    · rintro ⟨hx | hx, hn⟩
      · obtain ⟨t, ht, rfl⟩ := not_not.1 fun h => hn ⟨hx, h⟩
        exact ⟨t, hge t ht⟩
      · exact hx

omit [TopologicalSpace X] in
/-- Two halves of the model mapped to two discs that meet in the arc of the middle segment only
agree at points of that segment only. -/
private theorem eq_of_halves {D D' A : Set X} {f : (closedBall (0 : ℝ) 1) → X} (hfA : range f = A)
    (hint : D ∩ D' = A) {k l : (WithLp 1 (ℝ × ℝ)) → X}
    (hkb : BijOn k {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd} D)
    (hlb : BijOn l {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0} D')
    (hk0 : ∀ p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1), p.snd = 0 → k p = f (coord p))
    (hl0 : ∀ p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1), p.snd = 0 → l p = f (coord p))
    {p q : (WithLp 1 (ℝ × ℝ))} (hp : p ∈ {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd})
    (hq : q ∈ {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0}) (h : k p = l q) : p = q := by
  obtain ⟨t, ht⟩ := hfA.superset (hint.subset ⟨hkb.mapsTo hp, h ▸ hlb.mapsTo hq⟩)
  have hmem : toLp 1 ((t : ℝ), 0) ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := by
    rw [mem_closedBall_zero_iff, norm_eq_add]
    simpa using mem_closedBall_zero_iff.1 t.2
  have hcoord : f (coord (toLp 1 ((t : ℝ), 0))) = f t :=
    congrArg f (Subtype.ext (coe_coord hmem))
  rw [hkb.injOn hp ⟨hmem, le_rfl⟩ (by rw [hk0 _ hmem rfl, hcoord, ht]),
    hlb.injOn hq ⟨hmem, le_rfl⟩ (by rw [hl0 _ hmem rfl, hcoord, ht, h])]

/-- Two discs that meet just in an arc of both rims form a disc; its rim consists of the two rims
without the inside of the arc. -/
theorem isBallPair_union_of_arc [T2Space X] {D D' A R R' E : Set X}
    (hD : BallCut.IsBallPair ℂ D R) (hD' : BallCut.IsBallPair ℂ D' R')
    (hA : BallCut.IsBallPair ℝ A E) (hint : D ∩ D' = A) (hAR : A ⊆ R) (hAR' : A ⊆ R') :
    BallCut.IsBallPair ℂ (D ∪ D') ((D ∩ R ∪ D' ∩ R') \ (A \ E)) := by
  classical
  obtain ⟨a, ha⟩ := hA
  let f : (closedBall (0 : ℝ) 1) → X := fun t => a.symm t
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp a.symm.isEmbedding
  have hfA : range f = A := by
    ext x
    exact ⟨fun ⟨t, h⟩ => h ▸ (a.symm t).2, fun hx => ⟨a ⟨x, hx⟩, by simp [f]⟩⟩
  have hfE : A \ f '' {t | ‖(t : ℝ)‖ = 1} = A \ E := by
    ext x
    refine and_congr_right fun hx => not_congr ⟨?_, fun hxE => ⟨a ⟨x, hx⟩, (ha _).1 hxE,
      by simp [f]⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact (ha _).2 (by rw [a.apply_symm_apply]; exact ht)
  obtain ⟨k, hkc, hkb, hk0, hkr⟩ := exists_half hD hf
    (hfA ▸ subset_inter (hint ▸ inter_subset_left) hAR) (σ := 1) abs_one
  obtain ⟨l, hlc, hlb, hl0, hlr⟩ := exists_half hD' hf
    (hfA ▸ subset_inter (hint ▸ inter_subset_right) hAR') (σ := -1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_nonneg] at hkc hkb hkr hlc hlb hlr
  let K : (WithLp 1 (ℝ × ℝ)) → X := fun p => if 0 ≤ p.snd then k p else l p
  have hKl : ∀ p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1), p.snd ≤ 0 → K p = l p := fun p hp h => by
    by_cases h' : 0 ≤ p.snd
    · simp only [K, h', if_true]
      rw [hk0 p hp (le_antisymm h h'), hl0 p hp (le_antisymm h h')]
    · simp [K, h']
  have hsndc : Continuous fun p : (WithLp 1 (ℝ × ℝ)) => p.snd := continuous_snd.comp
      (prod_continuous_ofLp 1 ℝ ℝ)
  have hcov : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1)
      = {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd} ∪
      {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0} :=
    Subset.antisymm (fun p hp => (le_total 0 p.snd).imp (⟨hp, ·⟩) (⟨hp, ·⟩))
      (union_subset (fun p hp => hp.1) fun p hp => hp.1)
  have hKc : ContinuousOn K (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := by
    rw [hcov]
    exact (hkc.congr fun p hp => show K p = k p from if_pos hp.2).union_of_isClosed
      (hlc.congr fun p hp => hKl p hp.1 hp.2)
      (isClosed_closedBall.inter (isClosed_le continuous_const hsndc))
      (isClosed_closedBall.inter (isClosed_le hsndc continuous_const))
  have hKk : EqOn K k {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd} := fun p hp =>
      if_pos hp.2
  have hKl' : EqOn K l {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0} := fun p hp =>
      hKl p hp.1 hp.2
  have hKi : InjOn K (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := by
    have hmix : ∀ p ∈ {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd},
        ∀ q ∈ {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0}, k p = l q → p = q :=
      fun p hp q hq h => eq_of_halves hfA hint hkb hlb hk0 hl0 hp hq h
    intro p hp q hq h
    rcases le_total 0 p.snd with hp' | hp' <;> rcases le_total 0 q.snd with hq' | hq'
    · exact hkb.injOn ⟨hp, hp'⟩ ⟨hq, hq'⟩ (by rwa [hKk ⟨hp, hp'⟩, hKk ⟨hq, hq'⟩] at h)
    · exact hmix p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ (by rwa [hKk ⟨hp, hp'⟩, hKl' ⟨hq, hq'⟩] at h)
    · exact (hmix q ⟨hq, hq'⟩ p ⟨hp, hp'⟩ (by
        rw [hKl' ⟨hp, hp'⟩, hKk ⟨hq, hq'⟩] at h; exact h.symm)).symm
    · exact hlb.injOn ⟨hp, hp'⟩ ⟨hq, hq'⟩ (by rwa [hKl' ⟨hp, hp'⟩, hKl' ⟨hq, hq'⟩] at h)
  have hKim : K '' (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) = D ∪ D' := by
    rw [hcov, image_union, hKk.image_eq, hKl'.image_eq, hkb.image_eq, hlb.image_eq]
  have hKS : K '' sphere 0 1 = (D ∩ R ∪ D' ∩ R') \ (A \ E) := by
    have hS : sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 =
        {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ p.snd} ∪
            {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | p.snd ≤ 0} :=
      Subset.antisymm (fun p hp => (le_total 0 p.snd).imp (⟨hp, ·⟩) (⟨hp, ·⟩))
        (union_subset (fun p hp => hp.1) fun p hp => hp.1)
    have h1 : {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | 0 ≤ p.snd} ⊆
        {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | 0 ≤ p.snd} :=
      fun p hp => ⟨sphere_subset_closedBall hp.1, hp.2⟩
    have h2 : {p ∈ sphere (0 : (WithLp 1 (ℝ × ℝ))) 1 | p.snd ≤ 0} ⊆
        {p ∈ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) | p.snd ≤ 0} :=
      fun p hp => ⟨sphere_subset_closedBall hp.1, hp.2⟩
    rw [hS, image_union, (hKk.mono h1).image_eq, (hKl'.mono h2).image_eq, hkr, hlr, hfA, hfE,
      union_sdiff_distrib]
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (WithLp 1 (ℝ × ℝ)) := by
    rw [(WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).finrank_eq, Complex.finrank_real_complex]
    simp
  have hmodel := BallCut.isBallPair_convex (E := ℂ) (K := (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1))
      (T := sphere (0 : (WithLp 1 (ℝ × ℝ))) 1) hdim
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ Subset.rfl
    (fun x _ => by rw [frontier_closedBall _ one_ne_zero])
  have : CompactSpace (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) := isCompact_iff_compactSpace.1
      (isCompact_closedBall 0 1)
  have hemb : IsEmbedding fun x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) => K x :=
    ((hKc.comp_continuous continuous_subtype_val fun x => x.2).isClosedEmbedding
      fun x y h => Subtype.ext (hKi x.2 y.2 h)).isEmbedding
  have h := isBallPair_image_of_isEmbedding hemb hmodel
  have himg : ∀ T ⊆ (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1),
      (fun x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) => K x) '' ((↑) ⁻¹' T) = K '' T := fun T hT =>
      by
    rw [show (fun x : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) => K x)
        = K ∘ ((↑) : (closedBall (0 : WithLp 1 (ℝ × ℝ)) 1) → (WithLp 1 (ℝ × ℝ))) from rfl,
        image_comp,
      image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hT]
  rwa [himg _ Subset.rfl, himg _ sphere_subset_closedBall, hKim, hKS] at h

end NormalSurfaces
