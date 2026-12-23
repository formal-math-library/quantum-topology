import Canon.Other.Proofs.Lemmas.Knot.Satellite.PatternLink

/-!
# Contractible patterns in coordinates about a knot

A loop pattern is a regular closed curve in `ℝ × ℂ` that meets no translate of itself by an
integer along `ℝ`. Unlike the patterns of `Canon.IsSeparatedPattern` it need not be monotone along
the axis, and it goes round the axis no times, as the Whitehead pattern. In coordinates that are an
embedding of the cylinder near the curve it is a knot; so in every frame map its thin copies are
knots, isotopic along families of frame maps and of patterns.

## Main definitions

* `Canon.IsLoopPattern`: the curves.
* `Canon.thinLoop`: a pattern shrunk towards the axis.
* `Canon.IsLoopLink`: the knot of a pattern in coordinates.
* `Canon.IsLoopModel`: the knot type of thin copies of a pattern in coordinates.

## Main results

* `Canon.isIsotopic_loopLink_of_family`: families of embedded patterns give isotopic knots.
* `Canon.eventually_isEmbeddedNear`: frame maps are embeddings near the axis, along families too.
* `Canon.IsLoopModel.of_family`: families of frame maps and patterns have the same models.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A regular closed curve in `ℝ × ℂ` that meets none of its translates along `ℝ` by integers and
passes through each point once in a period. -/
structure IsLoopPattern (P : ℝ → ℝ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ P
  periodic : Periodic P 1
  injective : ∀ t t' (k : ℤ), P t' = P t + ((k : ℝ), 0) → ∃ m : ℤ, t' = t + m
  deriv_ne_zero : ∀ t, deriv P t ≠ 0

/-- A pattern shrunk towards the axis. -/
def thinLoop (ε : ℝ) (P : ℝ → ℝ × ℂ) (t : ℝ) : ℝ × ℂ := ((P t).1, ε • (P t).2)

/-- A link of one component that runs along the pattern `P` in the coordinates `G`. -/
def IsLoopLink (G : ℝ → ℂ → E) (P : ℝ → ℝ × ℂ) (L : Link) : Prop :=
  ∃ e : Fin 1 ≃ Fin L.numComponents, L.curve (e 0) = fun t => G (P t).1 (P t).2

/-- Thin copies of the pattern `P` in the coordinates `G` are links isotopic to `M`. -/
def IsLoopModel (G : ℝ → ℂ → E) (P : ℝ → ℝ × ℂ) (M : Link) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ L, IsLoopLink G (thinLoop ε P) L → L.IsIsotopic M

/-- On the set `V` of `ℝ × ℂ` the coordinates `G` are injective up to periods and immersed. -/
def IsEmbeddedNear (G : ℝ → ℂ → E) (V : Set (ℝ × ℂ)) : Prop :=
  (∀ p ∈ V, ∀ p' ∈ V, G p.1 p.2 = G p'.1 p'.2 → ∃ k : ℤ, p' = p + ((k : ℝ), 0)) ∧
    ∀ p ∈ V, Injective (fderiv ℝ (uncurry G) p)

lemma IsEmbeddedNear.mono {G : ℝ → ℂ → E} {V W : Set (ℝ × ℂ)} (h : IsEmbeddedNear G V)
    (hW : W ⊆ V) : IsEmbeddedNear G W :=
  ⟨fun p hp p' hp' => h.1 p (hW hp) p' (hW hp'), fun p hp => h.2 p (hW hp)⟩

/-- A pattern shrunk by a non-zero factor is a pattern. -/
theorem IsLoopPattern.thinLoop {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) {ε : ℝ} (hε : ε ≠ 0) :
    IsLoopPattern (thinLoop ε P) := by
  have hd : ∀ t, HasDerivAt (Canon.thinLoop ε P) ((deriv P t).1, ε • (deriv P t).2) t := fun t => by
    have h := (hP.contDiff.differentiable (by simp) t).hasDerivAt
    exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h).const_smul ε)
  refine ⟨hP.contDiff.fst.prodMk (hP.contDiff.snd.const_smul ε),
    fun t => by simp [Canon.thinLoop, hP.periodic t], fun t t' k e => hP.injective t t' k ?_,
    fun t e => hP.deriv_ne_zero t ?_⟩
  · simp only [Canon.thinLoop, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e ⊢
    exact ⟨e.1, smul_right_injective ℂ hε e.2⟩
  · rw [(hd t).deriv, Prod.ext_iff] at e
    exact Prod.ext e.1 ((smul_eq_zero.1 e.2).resolve_left hε)

variable {G : ℝ → ℂ → E}

/-- A pattern in coordinates that are embedded near it is a knot. -/
theorem exists_isLoopLink (hG : ContDiff ℝ ∞ (uncurry G))
    {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) {V : Set (ℝ × ℂ)} (hV : ∀ t, P t ∈ V)
    (h : IsEmbeddedNear G V) : ∃ L, IsLoopLink G P L := by
  refine ⟨⟨1, fun _ t => G (P t).1 (P t).2, fun _ => hG.comp hP.contDiff,
    fun _ t => by simp [hP.periodic t], fun _ t e => ?_, fun i j s t e => ?_⟩, Equiv.refl _, rfl⟩
  · have hd : HasDerivAt (fun t => G (P t).1 (P t).2)
        (fderiv ℝ (uncurry G) (P t) (deriv P t)) t :=
      ((hG.differentiable (by simp)) (P t)).hasFDerivAt.comp_hasDerivAt t
        (hP.contDiff.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv] at e
    exact hP.deriv_ne_zero t (h.2 _ (hV t) (e.trans (map_zero _).symm))
  · obtain ⟨k, hk⟩ := h.1 _ (hV s) _ (hV t) e
    exact ⟨Subsingleton.elim i j, hP.injective s t k hk⟩

/-- The two ends of a family of embedded patterns are isotopic. -/
theorem isIsotopic_loopLink_of_family {G : ℝ → ℝ → ℂ → E} {P : ℝ → ℝ → ℝ × ℂ}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hP : ContDiff ℝ ∞ (uncurry P)) (hPf : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopPattern (P u))
    {V : ℝ → Set (ℝ × ℂ)} (hV : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P u t ∈ V u)
    (hE : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedNear (G u) (V u)) {L L' : Link}
    (hL : IsLoopLink (G 0) (P 0) L) (hL' : IsLoopLink (G 1) (P 1) L') : L.IsIsotopic L' := by
  obtain ⟨e, he⟩ := hL
  obtain ⟨e', he'⟩ := hL'
  refine Link.isIsotopic_of_family (H := fun _ u t => G u (P u t).1 (P u t).2) (fun _ => ?_)
    (a := 0) (b := 1) (fun u hu => ?_) e (fun i => ?_) e' (fun i => ?_)
  · exact hG.comp (contDiff_fst.prodMk hP)
  · rw [uIcc_of_le zero_le_one] at hu
    obtain ⟨M, f, hf⟩ := exists_isLoopLink (G := G u) (hG.comp (contDiff_prodMk_right u))
      (hPf u hu) (hV u hu) (hE u hu)
    exact ⟨M, f, fun i => by rw [Subsingleton.elim i 0]; exact hf⟩
  · rw [Subsingleton.elim i 0]; exact he
  · rw [Subsingleton.elim i 0]; exact he'

/-- Near the axis all members of a family of frame maps are embedded up to periods. -/
theorem eventually_isEmbeddedNear {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hGf : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedNear (G u) {p | ‖p.2‖ ≤ δ} := by
  have hGc := hG.continuous
  have key : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      y.1 ∈ Icc (0 : ℝ) 1 → (G y.1 y.2.1 z.1 = G y.1 y.2.2 z.2 →
        ∃ k : ℤ, y.2.2 = y.2.1 + k ∧ z.2 = z.1) ∧
        Injective (fderiv ℝ (uncurry (G y.1)) (y.2.1, z.1)) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun ⟨u, x, x'⟩ ⟨hu, _⟩ => ?_
    have hc : Continuous fun w : (ℂ × ℂ) × ℝ × ℝ × ℝ => (w.2.1, w.2.2.1, w.1.1) := by fun_prop
    have hc' : Continuous fun w : (ℂ × ℂ) × ℝ × ℝ × ℝ => (w.2.1, w.2.2.2, w.1.2) := by fun_prop
    have himm : ∀ᶠ w in 𝓝 ((0 : ℂ × ℂ), u, x, x'), w.2.1 ∈ Icc (0 : ℝ) 1 →
        Injective (fderiv ℝ (uncurry (G w.2.1)) (w.2.2.1, w.1.1)) := by
      let T : ℝ × ℝ × ℂ → ℝ := fun y =>
        GaussIntegral.triple (fderiv ℝ (uncurry (G y.1)) y.2 (1, 0))
          (fderiv ℝ (uncurry (G y.1)) y.2 (0, 1)) (fderiv ℝ (uncurry (G y.1)) y.2 (0, Complex.I))
      have hT : Continuous T := by
        have hF := hG.continuous_fderiv (by simp)
        simp only [T, fderiv_slice hG, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, GaussIntegral.triple_def]
        fun_prop
      filter_upwards [((hT.comp hc).continuousAt (x := ((0 : ℂ × ℂ), u, x, x'))).eventually_ne
        (show T (u, x, 0) ≠ 0 from ((hGf u hu).triple_pos x).ne')] with w hw _
      exact injective_of_triple_ne_zero _ hw
    by_cases hax : G u x 0 = G u x' 0
    · obtain ⟨m, hm⟩ := (hGf u hu).injective_axis _ _ hax
      obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds hG hGf hu x
      have ha : Tendsto (fun w : (ℂ × ℂ) × ℝ × ℝ × ℝ => (w.2.1, w.2.2.1, w.1.1))
          (𝓝 ((0 : ℂ × ℂ), u, x, x')) (𝓝 (u, x, 0)) := hc.tendsto' _ _ rfl
      have hb : Tendsto (fun w : (ℂ × ℂ) × ℝ × ℝ × ℝ => (w.2.1, w.2.2.2 - m, w.1.2))
          (𝓝 ((0 : ℂ × ℂ), u, x, x')) (𝓝 (u, x, 0)) :=
        (continuous_snd.fst.prodMk ((continuous_snd.snd.snd.sub continuous_const).prodMk
          continuous_fst.snd)).tendsto' _ _ (by simp [hm])
      filter_upwards [himm, ha.eventually hU, hb.eventually hU] with ⟨⟨ζ, ζ'⟩, v, a, b⟩ h₀ h₁ h₂ hv
      refine ⟨fun heq => ?_, h₀ hv⟩
      have hper : G v (b - m) ζ' = G v b ζ' := by
        have := Function.Periodic.int_mul (f := fun x => G v x ζ')
          (fun x => (hGf v hv).periodic x _) m (b - m)
        simpa using this.symm
      obtain ⟨-, hx, hwe⟩ : v = v ∧ a = b - m ∧ ζ = ζ' := by
        simpa [Prod.ext_iff] using hinj h₁ h₂ (Prod.ext rfl (heq.trans hper.symm))
      exact ⟨m, by linarith, hwe.symm⟩
    · have hne : G u x ((0 : ℂ × ℂ)).1 ≠ G u x' ((0 : ℂ × ℂ)).2 := hax
      filter_upwards [himm, (isOpen_ne_fun (hGc.comp hc) (hGc.comp hc')).mem_nhds
        (x := ((0 : ℂ × ℂ), u, x, x')) hne] with w h₀ hw hv
      exact ⟨fun heq => absurd heq hw, h₀ hv⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [eventually_lt_nhds hr] with δ hδ u hu
  have hmem : ∀ ζ ζ' : ℂ, ‖ζ‖ ≤ δ → ‖ζ'‖ ≤ δ → dist (ζ, ζ') 0 < r := fun ζ ζ' h h' => by
    rw [dist_zero_right, Prod.norm_def]
    exact lt_of_le_of_lt (max_le h h') hδ
  have hfr : ∀ (z : ℂ) (x : ℝ), G u (Int.fract x) z = G u x z := fun z x => by
    have h : Function.Periodic (fun y => G u y z) 1 := fun y => (hGf u hu).periodic y z
    show G u (x - ⌊x⌋) z = G u x z
    simpa using h.sub_int_mul_eq (x := x) ⌊x⌋
  have hI : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨fun p hp p' hp' e => ?_, fun p hp => ?_⟩
  · obtain ⟨k, hk, hz⟩ := (hball (hmem _ _ hp hp') (u, Int.fract p.1, Int.fract p'.1)
      ⟨hu, hI _, hI _⟩ hu).1 (by simpa only [hfr] using e)
    refine ⟨k + ⌊p'.1⌋ - ⌊p.1⌋, Prod.ext ?_ (by simpa using hz)⟩
    simp only [Int.fract] at hk
    push_cast
    simp only [Prod.fst_add]
    linarith
  · have h := (hball (hmem p.2 p.2 hp hp) (u, Int.fract p.1, Int.fract p.1)
      ⟨hu, hI _, hI _⟩ hu).2
    have e : uncurry (G u) = fun y => uncurry (G u) (y + (((-⌊p.1⌋ : ℤ) : ℝ), (0 : ℂ))) :=
      funext fun y => by
        have hp : Function.Periodic (fun x => G u x y.2) 1 := fun x => (hGf u hu).periodic x y.2
        simpa [uncurry, sub_eq_add_neg] using (hp.sub_int_mul_eq (x := y.1) ⌊p.1⌋).symm
    rw [e, fderiv_comp_add_right]
    simpa [Int.fract, sub_eq_add_neg, Prod.add_def] using h

section family

variable {G : ℝ → ℝ → ℂ → E} {P : ℝ → ℝ → ℝ × ℂ}
  (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
  (hP : ContDiff ℝ ∞ (uncurry P))
  (hGf : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u))
  (hPf : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopPattern (P u))

include hP hPf in
/-- A family of patterns shrunk enough lies near the axis. -/
lemma eventually_thinLoop_mem {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 (0 : ℝ),
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, thinLoop ε (P u) t ∈ {p : ℝ × ℂ | ‖p.2‖ ≤ δ} := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hP.continuous.snd.continuousOn
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ / (|C| + 1) by positivity)]
    with ε hε u hu t
  obtain ⟨s, hs, e⟩ := (hPf u hu).periodic.exists_mem_Ico₀ one_pos t
  show ‖ε • (P u t).2‖ ≤ δ
  rw [e, norm_smul]
  have hb : ‖(P u s).2‖ ≤ |C| + 1 :=
    (hC (u, s) ⟨hu, Ico_subset_Icc_self hs⟩).trans (by linarith [le_abs_self C])
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hε
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg ε)).trans hε.le

include hG hP hGf hPf in
/-- Thin patterns of a family are knots, and those at the two ends are isotopic. -/
theorem eventually_loopLink : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ L, IsLoopLink (G u) (thinLoop ε (P u)) L) ∧
      ∀ L L', IsLoopLink (G 0) (thinLoop ε (P 0)) L → IsLoopLink (G 1) (thinLoop ε (P 1)) L' →
        L.IsIsotopic L' := by
  obtain ⟨δ, hE, hδ⟩ := (((eventually_isEmbeddedNear hG hGf).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  filter_upwards [(eventually_thinLoop_mem hP hPf hδ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  exact ⟨fun u hu => exists_isLoopLink (G := G u) (hG.comp (contDiff_prodMk_right u))
      ((hPf u hu).thinLoop hpos.ne') (hε u hu) (hE u hu),
    fun L L' => isIsotopic_loopLink_of_family hG
      (hP.fst.prodMk (hP.snd.const_smul ε)) (fun u hu => (hPf u hu).thinLoop hpos.ne') hε hE⟩

include hG hP hGf hPf in
/-- What thin patterns at the end of a family are isotopic to, they are at its beginning. -/
theorem IsLoopModel.of_family {M : Link} (h : IsLoopModel (G 1) (P 1) M) :
    IsLoopModel (G 0) (P 0) M := by
  filter_upwards [h, eventually_loopLink hG hP hGf hPf] with ε h₁ h₂ L hL
  obtain ⟨L', hL'⟩ := h₂.1 1 (by simp)
  exact (h₂.2 L L' hL hL').trans (h₁ L' hL')

end family

/-- Models are carried both ways along a family of coordinates. -/
theorem isLoopModel_iff_of_family {G : ℝ → ℝ → ℂ → E} {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P)
    {M : Link} (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hGf : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u)) :
    IsLoopModel (G 0) P M ↔ IsLoopModel (G 1) P M := by
  constructor <;> intro h
  · simpa using IsLoopModel.of_family (G := fun u => G (1 - u)) (P := fun _ => P)
      (hG.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
      (hP.contDiff.comp contDiff_snd)
      (fun u hu => hGf _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (fun _ _ => hP)
      (by simpa using h)
  · exact IsLoopModel.of_family (P := fun _ => P) hG (hP.contDiff.comp contDiff_snd) hGf
      (fun _ _ => hP) h

end Canon
