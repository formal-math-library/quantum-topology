import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteMove
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteShear

/-!
# The blackboard framing with a crossing site kept

A braided framed link with a crossing site is twisted to the blackboard framing by isotopies that
do not move the box of the site: on each component the free arc that is raised and curled is taken
off the square of the site, and it stays off the box as it is curled above height `3`.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.exists_blackboard`
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Function

namespace Canon

open GaussIntegral

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace IsShadowImmersed

variable {γ : ℝ → E} (hγ : IsShadowImmersed γ)
include hγ

private lemma deriv_comp_reparam (H : CircleReparam) (t : ℝ) :
    deriv (fun t => γ (H.toFun t)) t = deriv H.toFun t • deriv γ (H.toFun t) :=
  ((hγ.smooth.differentiable (by simp) _).hasDerivAt.scomp t
    (H.differentiable t).hasDerivAt).deriv

/-- A change of parameter keeps the shadow immersed. -/
lemma comp_reparam (H : CircleReparam) : IsShadowImmersed fun t => γ (H.toFun t) where
  smooth := hγ.smooth.comp H.smooth
  periodic t := by simp only [H.map_add_one, hγ.periodic (H.toFun t)]
  sq_pos t := by
    rw [hγ.deriv_comp_reparam]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    exact mul_pos (pow_pos (H.deriv_pos t) 2) (hγ.sq_pos _)

/-- The blackboard field in new parameters is a deformation of the old one. -/
lemma areFramingsHomotopic_blackboard_reparam (H : CircleReparam) :
    AreFramingsHomotopic (fun t => γ (H.toFun t)) (blackboardField fun t => γ (H.toFun t))
      fun t => blackboardField γ (H.toFun t) := by
  refine areFramingsHomotopic_of_triple_pos (B := fun _ => !₂[0, 0, 1])
    (contDiff_blackboardField (hγ.comp_reparam H))
    (periodic_blackboardField (hγ.comp_reparam H))
    ((contDiff_blackboardField hγ).comp H.smooth)
    (fun t => by simp only [H.map_add_one, periodic_blackboardField hγ (H.toFun t)])
    (fun t => ?_) fun t => ?_
  · rw [triple_blackboard]
    exact (hγ.comp_reparam H).sq_pos t
  · rw [hγ.deriv_comp_reparam]
    have h : 0 < deriv H.toFun t *
        triple (deriv γ (H.toFun t)) (blackboardField γ (H.toFun t)) !₂[0, 0, 1] :=
      mul_pos (H.deriv_pos t) (by rw [triple_blackboard]; exact hγ.sq_pos _)
    refine h.trans_le (le_of_eq ?_)
    simp [triple_def, blackboardField]
    ring

/-- The blackboard field turned by half a turn is a deformation of it. -/
lemma areFramingsHomotopic_neg_blackboard :
    AreFramingsHomotopic γ (blackboardField γ) fun t => -blackboardField γ t := by
  have h := hγ.areFramingsHomotopic_turnedField (r := fun _ => 0) (φ := fun _ => 0)
    (θ := fun _ => Real.pi) (k := 0) contDiff_const (fun _ => rfl) contDiff_const contDiff_const
    (fun _ => by simp) fun _ => by simp
  rw [show normalField γ (fun _ => Real.exp 0 * Real.cos 0) (fun _ => Real.exp 0 * Real.sin 0) =
      blackboardField γ from funext fun t => by simp [normalField],
    show turnedField γ (fun _ => Real.pi) = fun t => -blackboardField γ t from
      funext fun t => by simp [turnedField, normalField]] at h
  exact h

end IsShadowImmersed

/-- The blackboard field of a curve that runs straight with velocity `v` near `t`. -/
private lemma blackboardField_of_line {γ : ℝ → E} {t : ℝ} {P v : E}
    (h : ∀ᶠ u in 𝓝 t, γ u = P + u • v) : blackboardField γ t = !₂[-v 1, v 0, 0] := by
  have hd : HasDerivAt γ v t := by
    have h1 : HasDerivAt (fun u : ℝ => P + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add P
    exact h1.congr_of_eventuallyEq h
  rw [blackboardField, hd.deriv]

namespace SpatialFramedLink

variable {F : SpatialFramedLink}

/-- An isotopy that carries one framed link to an isotopic one, parameter by parameter and
component by component, carries the framings to deformations of the framings. -/
lemma areFramingsHomotopic_pushforward {G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (hFG : F.IsIsotopicVia G e)
    (ψ : AmbientIsotopy) (hψ : ∀ k t, ψ.toFun 1 (F.curve k t) = G.curve (e k) t)
    (k : Fin F.numComponents) :
    AreFramingsHomotopic (G.curve (e k))
      (fun t => fderiv ℝ (ψ.toFun 1) (F.curve k t) (F.framing k t)) (G.framing (e k)) := by
  set v : Fin G.numComponents → ℝ → E := fun m t =>
    fderiv ℝ (ψ.toFun 1) (F.curve (e.symm m) t) (F.framing (e.symm m) t) with hvdef
  have hv : ∀ m, IsFraming (G.curve m) (v m) := fun m => by
    have h : IsFraming (fun t => ψ.toFun 1 (F.curve (e.symm m) t)) (v m) :=
      (F.move ψ).isFraming (e.symm m)
    rwa [show (fun t => ψ.toFun 1 (F.curve (e.symm m) t)) = G.curve m from
      funext fun t => by rw [hψ, e.apply_symm_apply]] at h
  obtain ⟨φ, h, hφ, hK⟩ := hFG
  have h1 := framingNumber_eq_of_isotopy (F := F) (G := ⟨G.toLink, v, hv⟩) e ψ (fun _ => .id)
    (fun i t => hψ i t) (fun i => by
      have := (hv (e i)).homotopic_refl
      simpa [hvdef, CircleReparam.id] using this) k
  have h2 := framingNumber_eq_of_isotopy e φ h hφ hK k
  have h3 := areFramingsHomotopic_of_framingNumber_eq (L := G.toLink) hv G.isFraming (e k)
    (h1.trans h2.symm)
  simpa [hvdef] using h3

/-- A curve that fits after another component was changed fits in the link itself, also in new
parameters. -/
private lemma FitsAt.comp_of_replace {i : Fin F.numComponents} {c₀ w₀ c w : ℝ → E}
    {h₀ : FitsAt F i c₀ w₀} (h : FitsAt (replace h₀) i c w) (g : CircleReparam) :
    FitsAt F i (fun t => c (g.toFun t)) fun t => w (g.toFun t) where
  smooth := h.smooth.comp g.smooth
  periodic t := by simp only [g.map_add_one, h.periodic (g.toFun t)]
  deriv_ne_zero t := by
    rw [show (fun t => c (g.toFun t)) = c ∘ g.toFun from rfl,
      ((h.smooth.differentiable (by simp) _).hasDerivAt.scomp t
        (g.differentiable t).hasDerivAt).deriv]
    exact smul_ne_zero (g.deriv_pos t).ne' (h.deriv_ne_zero _)
  eq_imp s t e := by
    obtain ⟨m, hm⟩ := h.eq_imp _ _ e
    exact ⟨m, g.strictMono.injective (by rw [hm, g.map_add_int])⟩
  ne_curve j hj s t := by
    have := h.ne_curve j hj (g.toFun s) t
    rwa [replace_curve_of_ne h₀ hj] at this
  isFraming := h.isFraming.comp g.smooth (fun t => ⟨1, by simp [g.map_add_one]⟩) h.smooth

namespace CrossingSite

variable {i j : Fin F.numComponents} {p : ℝ × ℝ} {r : ℝ}

/-- A site is a site of every smaller positive radius. -/
def shrink (hs : F.CrossingSite i j p r) {ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ r) :
    F.CrossingSite i j p ρ where
  upper := hs.upper
  lower := hs.lower
  ne := hs.ne
  pos := hρ
  upper_eq s h := hs.upper_eq s (h.trans hle)
  lower_eq s h := hs.lower_eq s (h.trans hle)
  clear k t hk hz := by
    obtain ⟨s, hsr, m, hkt⟩ := hs.clear k t (hk.trans hle) hz
    refine ⟨s, ?_, m, hkt⟩
    rcases hkt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [F.shadow_add_int] at hk
      simpa [Link.shadow, (hs.upper_eq s hsr).1, Prod.norm_def] using hk
    · rw [F.shadow_add_int] at hk
      simpa [Link.shadow, (hs.lower_eq s hsr).1, Prod.norm_def] using hk

/-- Every component of a braided link leaves all small squares about a point. -/
private lemma exists_radius (hb : F.toLink.IsBraided) (hr : 0 < r) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ k, ∃ t, ρ < ‖F.toLink.shadow k t - p‖ := by
  have hk : ∀ k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ t, ρ < ‖F.toLink.shadow k t - p‖ := fun k => by
    obtain ⟨t, ht⟩ : ∃ t, F.toLink.shadow k t ≠ p := by
      by_contra hc
      push Not at hc
      have h := hb k 0
      rw [show F.toLink.shadow k = fun _ => p from funext hc] at h
      simp [Link.planeCross] at h
    exact nhdsWithin_le_nhds ((eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 ht))).mono
      fun ρ h => ⟨t, h⟩)
  obtain ⟨ρ, ⟨hρ, hρr⟩, hall⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hr)).and
    (eventually_all.2 hk)).exists
  exact ⟨ρ, hρ, hρr, hall⟩

/-- One component is twisted to the blackboard framing, the box of the site fixed. -/
theorem exists_twist (hs : F.CrossingSite i j p r) (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric) (k : Fin F.numComponents) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (r' : ℝ),
      M.toLink.IsBraided ∧ Nonempty (M.CrossingSite (e i) (e j) p r') ∧ F.IsSiteMove M e p p ∧
      BraidTwist.IsBlackboardAt M (e k) ∧
      ∀ l, BraidTwist.IsBlackboardAt F l → BraidTwist.IsBlackboardAt M (e l) := by
  obtain ⟨ρ, hρ, hρr, hout⟩ := exists_radius (p := p) hb hs.pos
  -- the free arc off the square
  obtain ⟨H, hfit, hiso, hb', harc, havoid⟩ := BraidTwist.exists_hasFreeArc hb hg k
    (Metric.isClosed_closedBall (x := p) (ε := ρ))
    (by simpa [dist_eq_norm] using hout k)
  obtain ⟨C, hc, hiso', hb'', hC, hC0, hCfit, hmove⟩ :=
    BraidTwist.exists_blackboard_of_hasFreeArc (F := replace hfit) hb' harc 3
  simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at havoid
  have hGk : ∀ t, (replace hfit).curve k t = F.curve k (H.toFun t) :=
    fun t => by rw [replace_curve_self]
  set g := H.symm
  have hHg : ∀ t, H.toFun (g.toFun t) = t := H.toFun_symm
  have hgH : ∀ t, g.toFun (H.toFun t) = t := H.toOrderIso.symm_apply_apply
  set D : ℝ → ℝ → E := fun u t => C u (g.toFun t) with hDdef
  have hD : ContDiff ℝ ∞ (uncurry D) :=
    hC.comp (contDiff_fst.prodMk (g.smooth.comp contDiff_snd))
  have hD0 : ∀ t, D 0 t = F.curve k t := fun t => by simp only [hDdef, hC0, hGk, hHg]
  have hDfit : ∀ u, ∃ w, FitsAt F k (D u) w := fun u =>
    let ⟨_, hw⟩ := hCfit u
    ⟨_, FitsAt.comp_of_replace hw g⟩
  set U : Set E := {q | ‖(q 0, q 1) - p‖ < ρ ∧ |q 2| < 3} with hU
  -- points in the box do not move
  have hstat : ∀ u t, D u t ∈ U → ∀ v, D v t = F.curve k t := by
    intro u t hu
    by_cases hw : |g.toFun t - round (g.toFun t)| ≤ 2 / 5
    · exfalso
      have hfar := havoid _ _ hw
      rw [hHg] at hfar
      obtain ⟨hu1, hu2⟩ := hu
      change ‖(C u (g.toFun t) 0, C u (g.toFun t) 1) - p‖ < ρ at hu1
      rcases hmove u (g.toFun t) with h | ⟨-, h | h⟩
      · rw [h, hGk, hHg] at hu1
        exact lt_asymm hfar hu1
      · rw [h, show (replace hfit).toLink.shadow k (g.toFun t) = F.toLink.shadow k t by
          simp only [Link.shadow, hGk, hHg]] at hu1
        exact lt_asymm hfar hu1
      · exact absurd (abs_lt.1 hu2).2 (not_lt.2 h.le)
    · intro v
      rcases hmove v (g.toFun t) with h | ⟨h, -⟩
      · show C v (g.toFun t) = _
        rw [h, hGk, hHg]
      · exact absurd h hw
  -- the new framing
  have himC : IsShadowImmersed (C 1) := by
    have h := Link.isShadowImmersed (L := (replace hc).toLink) (fun a t h0 => by
      have h : 0 < Link.planeCross _ (deriv ((replace hc).toLink.shadow a) t) := hb'' a t
      simp [h0, Link.planeCross] at h) k
    rwa [show (replace hc).curve k = C 1 from replace_curve_self hc] at h
  have himD : IsShadowImmersed (D 1) := himC.comp_reparam g
  set w : ℝ → E := if k = i then fun t => -blackboardField (D 1) t else blackboardField (D 1)
    with hwdef
  have hhom : AreFramingsHomotopic (D 1) (blackboardField (D 1)) w := by
    rw [hwdef]
    split_ifs
    · exact himD.areFramingsHomotopic_neg_blackboard
    · obtain ⟨W, -, hW, -, hW1⟩ := himD.areFramingsHomotopic_neg_blackboard.symm
      exact (hW1 ▸ hW 1).homotopic_refl
  have hM : FitsAt F k (D 1) w :=
    { FitsAt.comp_of_replace hc g with
      isFraming := by
        obtain ⟨W, -, hW, -, hW1⟩ := hhom
        exact hW1 ▸ hW 1 }
  have hcurve : ∀ l, l ≠ k → (replace hM).curve l = F.curve l :=
    fun l hl => replace_curve_of_ne hM hl
  have hself : (replace hM).curve k = D 1 := replace_curve_self hM
  -- the isotopy of framed links
  have hiso3 : (replace hc).IsIsotopicVia (replace hM) (Equiv.refl _) := by
    refine ⟨.refl, fun l : Fin F.numComponents => if l = k then H else .id, fun l t => ?_,
      fun l => ?_⟩
    · change Fin F.numComponents at l
      show (replace hc).curve l t =
        update F.curve k (D 1) l ((if l = k then H else .id).toFun t)
      rcases eq_or_ne l k with rfl | hl
      · simp [replace, hDdef, hgH]
      · simp [replace, CircleReparam.id, hl]
    · change Fin F.numComponents at l
      show AreFramingsHomotopic (fun t => update F.curve k (D 1) l
          ((if l = k then H else .id).toFun t))
        (fun t => fderiv ℝ (fun x => x) ((replace hc).curve l t) ((replace hc).framing l t))
        fun t => update F.framing k w l ((if l = k then H else .id).toFun t)
      rcases eq_or_ne l k with rfl | hl
      · have h1 := (himD.areFramingsHomotopic_blackboard_reparam H).trans
          (hhom.comp H.smooth (fun t => ⟨1, by simp [H.map_add_one]⟩) himD.smooth)
        rw [show (fun t => D 1 (H.toFun t)) = C 1 from funext fun t => by simp [hDdef, hgH]] at h1
        simpa [replace, hDdef, hgH] using h1
      · simpa [replace, CircleReparam.id, hl] using
          (F.isFraming l).homotopic_refl
  have hvia : F.IsIsotopicVia (replace hM) (Equiv.refl _) := (hiso.trans hiso').trans hiso3
  -- the ambient isotopy
  set Φ : Fin F.numComponents → ℝ → ℝ → E := fun l u => update F.curve k (D u) l with hΦ
  have hco : ∀ l : Fin 3, Continuous fun q : E => q l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  have hnorm : Continuous fun q : E => ‖(q 0, q 1) - p‖ :=
    (((hco 0).prodMk (hco 1)).sub continuous_const).norm
  obtain ⟨ψ, hψ, hψbox⟩ := Link.exists_ambientIsotopy_of_family_fixing (H := Φ) (a := 0) (b := 1)
    (fun l => by
      rcases eq_or_ne l k with rfl | hl
      · simpa [hΦ] using hD
      · simp only [hΦ, update_of_ne hl]; exact (F.smooth l).comp contDiff_snd)
    (fun u _ => by
      obtain ⟨_, hu⟩ := hDfit u
      exact ⟨(replace hu).toLink, Equiv.refl _, fun l => rfl⟩)
    (F := {q | ‖(q 0, q 1) - p‖ ≤ ρ / 2 ∧ |q 2| ≤ 2}) (U := U)
    ((isClosed_le hnorm continuous_const).inter (isClosed_le (hco 2).abs continuous_const))
    ((isOpen_lt hnorm continuous_const).inter (isOpen_lt (hco 2).abs continuous_const))
    (fun q hq => ⟨lt_of_le_of_lt hq.1 (by linarith), lt_of_le_of_lt hq.2 (by norm_num)⟩)
    (fun l u _ t ht v => by
      rcases eq_or_ne l k with rfl | hl
      · simp only [hΦ, update_self] at ht ⊢
        rw [hstat u t ht v, hstat u t ht u]
      · simp [hΦ, hl])
  have hψM : ∀ l t, ψ.toFun 1 (F.curve l t) = (replace hM).curve l t := fun l t => by
    have h := hψ l t
    rcases eq_or_ne l k with rfl | hl
    · simpa [hΦ, hD0, hself] using h
    · simpa [hΦ, hl, hcurve l hl] using h
  have hmoveF : F.IsSiteMove (replace hM) (Equiv.refl _) p p :=
    ⟨ψ, ρ / 2, by positivity, hψM, fun l => areFramingsHomotopic_pushforward hvia ψ hψM l,
      fun q hq hz => by
        rw [hψbox q ⟨hq, hz⟩]
        ext l; fin_cases l <;> simp⟩
  -- near the site the component is where it was
  have hkeep : ∀ t, F.curve k t ∈ U → D 1 t = F.curve k t := fun t ht =>
    hstat 0 t (by rwa [hD0]) 1
  have hline : ∀ (a : ℝ) (P v : E),
      (∀ s, |s| ≤ ρ → F.curve k (a + s) = P + s • v) →
      (∀ s, |s| < ρ → P + s • v ∈ U) → ∀ s, |s| ≤ ρ / 2 →
        D 1 (a + s) = F.curve k (a + s) ∧ blackboardField (D 1) (a + s) = !₂[-v 1, v 0, 0] := by
    intro a P v hl hU' s hs
    have hD1 : ∀ σ, |σ| < ρ → D 1 (a + σ) = P + σ • v := fun σ hσ => by
      rw [hkeep _ (hl σ hσ.le ▸ hU' σ hσ), hl σ hσ.le]
    refine ⟨by rw [hD1 s (by linarith), hl s (by linarith)],
      blackboardField_of_line (P := P - a • v) ?_⟩
    filter_upwards [Metric.ball_mem_nhds (a + s) (show 0 < ρ / 2 by linarith)] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have := hD1 (u - a) (by linarith [abs_sub_abs_le_abs_sub (u - a) s,
      (sub_sub u a s ▸ hu : |u - a - s| < ρ / 2)])
    rw [show a + (u - a) = u by ring] at this
    rw [this, sub_smul]
    abel
  have hsite : (replace hM).CrossingSite i j p (ρ / 2) := by
    refine ⟨hs.upper, hs.lower, hs.ne, by positivity, fun s h => ?_, fun s h => ?_,
      fun l t hl hz => ?_⟩
    · obtain ⟨e1, e2⟩ := hs.upper_eq s (by linarith)
      rcases eq_or_ne i k with rfl | hik
      · obtain ⟨d1, d2⟩ := hline hs.upper !₂[p.1, p.2, 1] !₂[1, 1, 0] (fun σ hσ => by
            rw [(hs.upper_eq σ (hσ.trans hρr)).1]; ext l; fin_cases l <;> simp)
          (fun σ hσ => ⟨by simpa [Prod.norm_def] using hσ, by simp⟩) s h
        rw [replace_curve_self, replace_framing_self, d1, e1, hwdef]
        refine ⟨rfl, ?_⟩
        rw [if_pos rfl]
        simp only [d2]
        ext l; fin_cases l <;> simp
      · rw [hcurve i hik, replace_framing_of_ne hM hik]
        exact ⟨e1, e2⟩
    · obtain ⟨e1, e2⟩ := hs.lower_eq s (by linarith)
      rcases eq_or_ne j k with rfl | hjk
      · obtain ⟨d1, d2⟩ := hline hs.lower !₂[p.1, p.2, -1] !₂[-1, 1, 0] (fun σ hσ => by
            rw [(hs.lower_eq σ (hσ.trans hρr)).1]; ext l; fin_cases l <;> simp [sub_eq_add_neg])
          (fun σ hσ => ⟨by simpa [Prod.norm_def] using hσ, by simp⟩) s h
        rw [replace_curve_self, replace_framing_self, d1, e1, hwdef]
        refine ⟨rfl, ?_⟩
        rw [if_neg hs.ne.symm, d2]
        ext l; fin_cases l <;> simp
      · rw [hcurve j hjk, replace_framing_of_ne hM hjk]
        exact ⟨e1, e2⟩
    · change Fin F.numComponents at l
      refine (hs.shrink (half_pos hρ) (by linarith)).clear l t ?_ ?_ <;>
        simp only [Link.shadow] at hl ⊢
      all_goals
        have e : (replace hM).curve l t = F.curve l t := by
          rcases eq_or_ne l k with rfl | hlk
          · rw [hself] at hl hz ⊢
            exact hstat 1 t ⟨lt_of_le_of_lt hl (by linarith),
              lt_of_le_of_lt hz (by norm_num)⟩ 1
          · rw [hcurve l hlk]
        rw [e] at hl hz
      · exact hl
      · exact hz
  refine ⟨replace hM, Equiv.refl _, ρ / 2, fun l t => ?_, ⟨hsite⟩, hmoveF, ?_, fun l hl => ?_⟩
  · change Fin F.numComponents at l
    rcases eq_or_ne l k with rfl | hl
    · erw [(replace hM).toLink.deriv_shadow l t]
      simp only [Link.shadow]
      erw [hself]
      have h := hb'' l (g.toFun t)
      erw [(replace hc).toLink.deriv_shadow l (g.toFun t)] at h
      simp only [Link.shadow] at h
      erw [replace_curve_self hc] at h
      have hd : deriv (D 1) t = deriv g.toFun t • deriv (C 1) (g.toFun t) :=
        ((himC.smooth.differentiable (by simp) _).hasDerivAt.scomp t
          (g.differentiable t).hasDerivAt).deriv
      simp only [Link.planeCross] at h ⊢
      rw [hd]
      simp only [hDdef, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos (g.deriv_pos t) h]
    · have h := hb l t
      rw [F.toLink.deriv_shadow] at h
      erw [(replace hM).toLink.deriv_shadow l t]
      simp only [Link.shadow] at h ⊢
      erw [hcurve l hl]
      exact h
  · show AreFramingsHomotopic ((replace hM).curve k) ((replace hM).framing k)
      (blackboardField ((replace hM).curve k))
    rw [hself, replace_framing_self]
    exact hhom.symm
  · rcases eq_or_ne l k with rfl | hlk
    · show AreFramingsHomotopic ((replace hM).curve l) ((replace hM).framing l)
        (blackboardField ((replace hM).curve l))
      rw [hself, replace_framing_self]
      exact hhom.symm
    · exact hl.replace hM hlk

/-- **A braided link with a crossing site is twisted to the blackboard framing**, the site moved
along and the link in general position again. -/
theorem exists_blackboard (hs : F.CrossingSite i j p r) (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ)
      (r' : ℝ), M.toLink.IsBraided ∧ M.toLink.IsGeneric ∧
      (∀ k, AreFramingsHomotopic (M.curve k) (M.framing k) (blackboardField (M.curve k))) ∧
      Nonempty (M.CrossingSite (e i) (e j) p' r') ∧ F.IsSiteMove M e p p' := by
  classical
  suffices key : ∀ (n : ℕ) (F : SpatialFramedLink) (i j : Fin F.numComponents) (p : ℝ × ℝ)
      (r : ℝ), F.CrossingSite i j p r → F.toLink.IsBraided → F.toLink.IsGeneric →
      Nat.card {k // ¬ BraidTwist.IsBlackboardAt F k} ≤ n →
      ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ)
        (r' : ℝ), M.toLink.IsBraided ∧ M.toLink.IsGeneric ∧
        (∀ k, BraidTwist.IsBlackboardAt M k) ∧
        Nonempty (M.CrossingSite (e i) (e j) p' r') ∧ F.IsSiteMove M e p p' from
    key _ F i j p r hs hb hg le_rfl
  intro n
  induction n with
  | zero =>
    intro F i j p r hs hb hg hcard
    refine ⟨F, Equiv.refl _, p, r, hb, hg, fun k => ?_, ⟨hs⟩, .refl, r, hs.pos, fun _ _ => rfl,
      fun k => ?_, fun q _ _ => by ext l; fin_cases l <;> simp [AmbientIsotopy.refl]⟩
    · by_contra h
      have : Nonempty {k // ¬ BraidTwist.IsBlackboardAt F k} := ⟨⟨k, h⟩⟩
      have := Nat.card_pos (α := {k // ¬ BraidTwist.IsBlackboardAt F k})
      omega
    · simpa [AmbientIsotopy.refl] using (F.isFraming k).homotopic_refl
  | succ n ih =>
    intro F i j p r hs hb hg hcard
    by_cases hex : ∃ k, ¬ BraidTwist.IsBlackboardAt F k
    swap
    · push Not at hex
      have : IsEmpty {k // ¬ BraidTwist.IsBlackboardAt F k} := ⟨fun k => k.2 (hex k.1)⟩
      exact ih F i j p r hs hb hg (by simp)
    obtain ⟨k, hk⟩ := hex
    obtain ⟨T, e₁, r₁, hTb, ⟨hT⟩, hFT, hTk, hTl⟩ := hs.exists_twist hb hg k
    obtain ⟨G, e₂, p₂, r₂, hGg, ⟨hG⟩, hTG, -, hkeep⟩ := hT.exists_isGeneric one_pos
    obtain ⟨hGb, hGbb⟩ := hkeep hTb
    have hgood : ∀ l, l = k ∨ BraidTwist.IsBlackboardAt F l →
        BraidTwist.IsBlackboardAt G ((e₁.trans e₂) l) := fun l hl => hGbb (e₁ l) <| by
      rcases eq_or_ne l k with rfl | hne
      · exact hTk
      · exact hTl l (hl.resolve_left hne)
    obtain ⟨M, e₃, p₃, r₃, hMb, hMg, hMbb, ⟨hM⟩, hGM⟩ := ih G _ _ p₂ r₂ hG hGb hGg <| by
      have hlt : Nat.card {l // ¬ BraidTwist.IsBlackboardAt G l} <
          Nat.card {l // ¬ BraidTwist.IsBlackboardAt F l} := by
        let φ : {l // ¬ BraidTwist.IsBlackboardAt G l} → {l // ¬ BraidTwist.IsBlackboardAt F l} :=
          fun l => ⟨(e₁.trans e₂).symm l.1, fun h => l.2 (by simpa using hgood _ (.inr h))⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_of_notMem φ (fun a b h =>
          Subtype.ext ((e₁.trans e₂).symm.injective (congrArg Subtype.val h))) (b := ⟨k, hk⟩) ?_
        rintro ⟨l, hl⟩
        have hv : (e₁.trans e₂).symm l.1 = k := congrArg Subtype.val hl
        refine l.2 ?_
        rw [← (e₁.trans e₂).apply_symm_apply l.1, hv]
        exact hgood k (.inl rfl)
      omega
    exact ⟨M, (e₁.trans e₂).trans e₃, p₃, r₃, hMb, hMg, hMbb, ⟨hM⟩, (hFT.trans hTG).trans hGM⟩

end CrossingSite

end SpatialFramedLink

end Canon

end
