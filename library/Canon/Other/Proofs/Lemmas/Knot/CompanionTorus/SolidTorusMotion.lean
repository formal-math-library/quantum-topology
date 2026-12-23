import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# Motions of the solid torus

Three isotopies of the solid torus to the identity: a translation in each disc, which carries the
core to the graph of any map of the circle into the open disc; a shrink along the radii, which
halves a given smaller solid torus; and an isotopy of the torus spread over a collar of the
boundary.

## Main results

* `Canon.areAmbientIsotopic_core_graph`
* `Canon.exists_areIsotopic_halve`
* `Canon.exists_areIsotopic_collarMotion`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

open Manifold.CollaredDisc (direction coe_direction)

/-- A continuous family of bijections of a compact Hausdorff space that starts at the identity
ends at a homeomorphism isotopic to the identity. -/
theorem exists_areIsotopic_of_bijective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {G : I × X → X} (hG : Continuous G) (hb : ∀ t, Bijective fun x => G (t, x))
    (h0 : ∀ x, G (0, x) = x) :
    ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ ∀ x, h x = G (1, x) := by
  let m : I × X → I × X := fun p => (p.1, G p)
  have hm : Bijective m := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨t, x⟩ := p
      obtain ⟨t', y⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      rw [(hb t).1 h2]
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  let F : I × X ≃ₜ I × X :=
    (continuous_fst.prodMk hG).homeoOfEquivCompactToT2 (f := Equiv.ofBijective m hm)
  let h : X ≃ₜ X := (hG.comp (Continuous.prodMk_right (1 : I))).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hb 1))
  exact ⟨h, ⟨F, fun p => rfl, fun x => Prod.ext rfl (h0 x), fun x => rfl⟩, fun x => rfl⟩

namespace SolidTorus

/-- The torus of radius `r` in the solid torus. -/
def torusAt (r : I) (x : Torus) : SolidTorus :=
  (x.1, ⟨(r : ℝ) • (x.2 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg r.2.1]
    exact r.2.2)⟩)

theorem norm_torusAt (r : I) (x : Torus) : ‖((torusAt r x).2 : ℂ)‖ = r := by
  show ‖(r : ℝ) • (x.2 : ℂ)‖ = r
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg r.2.1]

/-- The polar radius of a point of the solid torus. -/
def radius (p : SolidTorus) : I :=
  ⟨‖(p.2 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 p.2.2⟩

theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

theorem torusAt_radius (p : SolidTorus) : torusAt (radius p) (p.1, direction p.2) = p :=
  Prod.ext rfl (Subtype.ext (norm_smul_direction _))

theorem radius_torusAt (r : I) (x : Torus) : radius (torusAt r x) = r :=
  Subtype.ext (norm_torusAt r x)

theorem direction_torusAt {r : I} (hr : (r : ℝ) ≠ 0) (x : Torus) :
    direction ((torusAt r x).2 : ℂ) = x.2 := by
  refine Circle.ext ?_
  have hne : ((torusAt r x).2 : ℂ) ≠ 0 := fun h => hr (by rw [← norm_torusAt r x, h, norm_zero])
  rw [coe_direction hne, norm_torusAt]
  exact inv_smul_smul₀ hr _

theorem continuous_torusAt : Continuous fun q : I × Torus => torusAt q.1 q.2 := by
  unfold torusAt; fun_prop

theorem continuousOn_polar :
    ContinuousOn (fun p : SolidTorus => ((p.1, direction p.2) : Torus)) {p | (p.2 : ℂ) ≠ 0} :=
  fun p hp => (continuous_fst.continuousAt.prodMk (((continuousOn_direction.continuousAt
    (isOpen_ne.mem_nhds hp))).comp
    (f := fun q : SolidTorus => (q.2 : ℂ)) (by fun_prop))).continuousWithinAt

end SolidTorus

open SolidTorus

/-- A translation in each disc carries the core to the graph of any map of the circle into the
open disc. -/
theorem areAmbientIsotopic_core_graph {v : Circle → ClosedDisc} (hv : Continuous v)
    (hv1 : ∀ z, ‖(v z : ℂ)‖ < 1) :
    AreAmbientIsotopic (range SolidTorus.core) (range fun z => (z, v z)) := by
  let G : I × SolidTorus → SolidTorus := fun q => (q.2.1,
    ⟨(q.2.2 : ℂ) + ((q.1 : ℝ) * (1 - ‖(q.2.2 : ℂ)‖)) • (v q.2.1 : ℂ), by
      have h1 := mem_closedBall_zero_iff.1 q.2.2.2
      have h2 := mul_nonneg q.1.2.1 (sub_nonneg.2 h1)
      refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg h2]
      nlinarith [hv1 q.2.1, q.1.2.2, norm_nonneg (v q.2.1 : ℂ)]⟩)
  have hG : Continuous G := by fun_prop
  have hb : ∀ t, Bijective fun p => G (t, p) := by
    intro t
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      have h2' := congrArg Subtype.val h2
      simp only at h2'
      have heq : (w : ℂ) - w' = ((t : ℝ) * (‖(w : ℂ)‖ - ‖(w' : ℂ)‖)) • (v z : ℂ) := by
        linear_combination (norm := module) h2'
      have hn := congrArg norm heq
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.2.1] at hn
      refine Prod.ext rfl (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_)))
      have h3 : (t : ℝ) * ‖(v z : ℂ)‖ ≤ ‖(v z : ℂ)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) t.2.2
      nlinarith [abs_norm_sub_norm_le (w : ℂ) w', norm_nonneg ((w : ℂ) - w'),
        abs_nonneg (‖(w : ℂ)‖ - ‖(w' : ℂ)‖), hv1 z, norm_nonneg (v z : ℂ), t.2.1]
    · obtain ⟨z, y⟩ := q
      have hy := mem_closedBall_zero_iff.1 y.2
      let g : ℝ → ℝ := fun r => r - ‖(y : ℂ) - ((t : ℝ) * (1 - r)) • (v z : ℂ)‖
      obtain ⟨r, hr, hgr⟩ : (0 : ℝ) ∈ g '' Icc 0 1 := by
        refine intermediate_value_Icc zero_le_one (Continuous.continuousOn (by fun_prop)) ⟨?_, ?_⟩
        · simp [g]
        · simp [g, hy]
      have hw : ‖(y : ℂ) - ((t : ℝ) * (1 - r)) • (v z : ℂ)‖ = r := (sub_eq_zero.1 hgr).symm
      refine ⟨(z, ⟨_, mem_closedBall_zero_iff.2 (hw.trans_le hr.2)⟩), Prod.ext rfl
        (Subtype.ext ?_)⟩
      simp only [G, hw, sub_add_cancel]
  obtain ⟨h, hh, hh1⟩ := exists_areIsotopic_of_bijective hG hb
    fun p => Prod.ext rfl (Subtype.ext (by simp [G]))
  refine ⟨h, hh, ?_⟩
  rw [← range_comp]
  exact congrArg range (funext fun z => (hh1 _).trans (Prod.ext rfl (Subtype.ext
    (by simp [G, SolidTorus.core]))))

/-- A shrink along the radii halves the solid torus of radius `ρ`. -/
theorem exists_areIsotopic_halve {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ h : SolidTorus ≃ₜ SolidTorus, AreIsotopic (Homeomorph.refl SolidTorus) h ∧
      ∀ p : SolidTorus, ‖(p.2 : ℂ)‖ ≤ ρ →
        (h p).1 = p.1 ∧ ((h p).2 : ℂ) = (1 / 2 : ℝ) • (p.2 : ℂ) := by
  let c : ℝ → ℝ := fun t => 1 - t / 2
  let K : ℝ → ℝ := fun t => (1 - c t * ρ) / (1 - ρ)
  let k : ℝ → ℝ → ℝ := fun t r => max (c t) ((1 + K t * (r - 1)) / max r ρ)
  -- the profile in the radius
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ c t ∧ c t ≤ 1 := fun t ht =>
    ⟨by simp only [c]; linarith [ht.2], by simp only [c]; linarith [ht.1]⟩
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ K t := fun t ht => by
    rw [le_div_iff₀ (by linarith)]; nlinarith [hc t ht]
  have hKρ : ∀ t, 1 + K t * (ρ - 1) = c t * ρ := fun t => by
    simp only [K]; field_simp [show 1 - ρ ≠ 0 by linarith]; ring
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ≤ ρ, 1 + K t * (r - 1) ≤ c t * r := fun t ht r hr => by
    nlinarith [hKρ t, mul_nonneg (sub_nonneg.2 ((hc t ht).2.trans (hK t ht))) (sub_nonneg.2 hr)]
  have hkr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, 0 ≤ r → k t r * r = max (c t * r) (1 + K t * (r - 1)) := by
    intro t ht r hr
    rcases le_or_gt r ρ with h | h
    · have h1 : (1 + K t * (r - 1)) / max r ρ ≤ c t := by
        rw [max_eq_right h, div_le_iff₀ hρ]
        nlinarith [hlow t ht r h, hc t ht]
      simp only [k, max_eq_left h1, max_eq_left (hlow t ht r h)]
    · simp only [k, max_mul_of_nonneg _ _ hr, max_eq_left h.le]
      rw [div_mul_cancel₀ _ (by linarith : r ≠ 0)]
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun r => max (c t * r) (1 + K t * (r - 1)) :=
    fun t ht r r' h => max_lt_max
      (mul_lt_mul_of_pos_left h (by linarith [(hc t ht).1]))
      (by nlinarith [hK t ht])
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, max (c t * 1) (1 + K t * (1 - 1)) = 1 := fun t ht => by
    simp [(hc t ht).2]
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, max (c t * 0) (1 + K t * (0 - 1)) = 0 := fun t ht =>
    by simp [hK t ht]
  have hk0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, 0 ≤ k t r := fun t ht r =>
    le_max_of_le_left (by linarith [(hc t ht).1])
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ,
      ‖k t ‖w‖ • w‖ = max (c t * ‖w‖) (1 + K t * (‖w‖ - 1)) := fun t ht w => by
    rw [norm_smul, Real.norm_of_nonneg (hk0 t ht _), hkr t ht _ (norm_nonneg w)]
  let G : I × SolidTorus → SolidTorus := fun q => (q.2.1,
    ⟨k q.1 ‖(q.2.2 : ℂ)‖ • (q.2.2 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [hnorm _ q.1.2]
      exact ((hmono _ q.1.2).monotone (mem_closedBall_zero_iff.1 q.2.2.2)).trans_eq
        (hone _ q.1.2))⟩)
  have hG : Continuous G := by
    have hk : Continuous fun q : ℝ × ℝ => k q.1 q.2 := by
      refine (by fun_prop : Continuous fun q : ℝ × ℝ => c q.1).max (Continuous.div ?_ ?_
        fun q => ne_of_gt (lt_max_of_lt_right hρ)) <;> fun_prop
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    exact (hk.comp (by fun_prop : Continuous fun q : I × SolidTorus =>
      ((q.1 : ℝ), ‖(q.2.2 : ℂ)‖))).smul (by fun_prop)
  have hb : ∀ t, Bijective fun p => G (t, p) := by
    intro t
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      have h2' : k t ‖(w : ℂ)‖ • (w : ℂ) = k t ‖(w' : ℂ)‖ • (w' : ℂ) := congrArg Subtype.val h2
      have hn := congrArg norm h2'
      rw [hnorm _ t.2, hnorm _ t.2] at hn
      rw [(hmono _ t.2).injective hn] at h2'
      refine Prod.ext rfl (Subtype.ext (smul_right_injective ℂ (ne_of_gt ?_) h2'))
      exact lt_max_of_lt_left (by linarith [(hc _ t.2).1])
    · obtain ⟨z, y⟩ := q
      have hy := mem_closedBall_zero_iff.1 y.2
      obtain ⟨r, hr, hry⟩ : ‖(y : ℂ)‖ ∈
          (fun r => max (c t * r) (1 + K t * (r - 1))) '' Icc (0 : ℝ) 1 :=
        intermediate_value_Icc zero_le_one (Continuous.continuousOn (by fun_prop))
          ⟨(hzero _ t.2).trans_le (norm_nonneg _), hy.trans_eq (hone _ t.2).symm⟩
      dsimp only at hry
      have hk' : k t r ≠ 0 := ne_of_gt (lt_max_of_lt_left (by linarith [(hc _ t.2).1]))
      have hn : ‖(k t r)⁻¹ • (y : ℂ)‖ = r := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hk0 _ t.2 r), ← hry, ← hkr _ t.2 r hr.1,
          inv_mul_cancel_left₀ hk']
      exact ⟨(z, ⟨_, mem_closedBall_zero_iff.2 (hn.trans_le hr.2)⟩), Prod.ext rfl
        (Subtype.ext (by simp only [G, hn]; exact smul_inv_smul₀ hk' _))⟩
  have hhalf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, r ≤ ρ → k t r = c t := fun t ht r hr => by
    refine max_eq_left ?_
    rw [max_eq_right hr, div_le_iff₀ hρ]
    nlinarith [hlow t ht r hr, hc t ht]
  obtain ⟨h, hh, hh1⟩ := exists_areIsotopic_of_bijective hG hb fun p => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show k 0 ‖(p.2 : ℂ)‖ • (p.2 : ℂ) = p.2
    rcases eq_or_ne (p.2 : ℂ) 0 with h | h
    · simp [h]
    · have := hkr 0 ⟨le_rfl, zero_le_one⟩ _ (norm_nonneg (p.2 : ℂ))
      simp only [c, K, zero_div, sub_zero, one_mul, div_self (show 1 - ρ ≠ 0 by linarith),
        add_sub_cancel, max_self] at this
      rw [mul_right_cancel₀ (norm_ne_zero_iff.2 h) (this.trans (one_mul _).symm), one_smul]
  refine ⟨h, hh, fun p hp => ?_⟩
  rw [hh1]
  refine ⟨rfl, ?_⟩
  show k ((1 : I) : ℝ) ‖(p.2 : ℂ)‖ • (p.2 : ℂ) = _
  rw [hhalf _ (1 : I).2 _ hp]
  norm_num [c]

/-- An isotopy of the torus from the identity, spread over a collar of the boundary of the solid
torus: the torus of radius `3/4` is moved by the end of the isotopy. -/
theorem exists_areIsotopic_collarMotion {γ : Torus ≃ₜ Torus}
    (hγ : AreIsotopic (Homeomorph.refl Torus) γ) :
    ∃ h : SolidTorus ≃ₜ SolidTorus, AreIsotopic (Homeomorph.refl SolidTorus) h ∧
      ∀ x, h (torusAt ⟨3 / 4, by norm_num, by norm_num⟩ x) =
        torusAt ⟨3 / 4, by norm_num, by norm_num⟩ (γ x) := by
  obtain ⟨F, hF, hF0, hF1⟩ := hγ
  let τ : I → ℝ → I := fun t r => projIcc 0 1 zero_le_one (t * (4 * r - 2))
  have hτ : ∀ t r, r ≤ 1 / 2 → τ t r = 0 := fun t r hr =>
    projIcc_of_le_left _ (by nlinarith [t.2.1])
  let out : I × SolidTorus → SolidTorus := fun q =>
    torusAt (radius q.2) (F (τ q.1 (radius q.2), (q.2.1, direction q.2.2))).2
  let G : I × SolidTorus → SolidTorus := fun q => if (radius q.2 : ℝ) ≤ 1 / 2 then q.2 else out q
  have hout : ∀ q : I × SolidTorus, (radius q.2 : ℝ) ≤ 1 / 2 → out q = q.2 := fun q hq => by
    simp only [out, hτ _ _ hq, hF0, Homeomorph.refl_apply, id_eq, torusAt_radius]
  have hGr : ∀ q, radius (G q) = radius q.2 := fun q => by
    simp only [G]
    split_ifs
    · rfl
    · exact radius_torusAt _ _
  have hradc : Continuous fun q : I × SolidTorus => (radius q.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_radius.comp continuous_snd)
  have hclosed : IsClosed {q : I × SolidTorus | (radius q.2 : ℝ) ≤ 1 / 2} :=
    isClosed_le hradc continuous_const
  have hcl : closure {q : I × SolidTorus | ¬ (radius q.2 : ℝ) ≤ 1 / 2} ⊆
      {q | 1 / 2 ≤ (radius q.2 : ℝ)} :=
    closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const hradc)
  have houtc : ContinuousOn out {q | 1 / 2 ≤ (radius q.2 : ℝ)} := by
    have hne : MapsTo Prod.snd {q : I × SolidTorus | 1 / 2 ≤ (radius q.2 : ℝ)}
        {p | (p.2 : ℂ) ≠ 0} := fun q hq h0 => by
      have : (1 / 2 : ℝ) ≤ ‖(q.2.2 : ℂ)‖ := hq
      simp [h0] at this
      linarith
    refine continuous_torusAt.comp_continuousOn
      ((continuous_radius.comp continuous_snd).continuousOn.prodMk
        (continuous_snd.comp_continuousOn (F.continuous.comp_continuousOn
          (ContinuousOn.prodMk ?_ (continuousOn_polar.comp continuousOn_snd hne)))))
    exact (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_const.mul hradc).sub continuous_const))).continuousOn
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    refine ContinuousOn.if (fun q hq => (hout q (hclosed.frontier_subset hq.2)).symm)
      continuousOn_snd (houtc.mono fun q hq => hcl hq.2)
  have hb : ∀ t, Bijective fun p => G (t, p) := by
    intro t
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have hr : radius p = radius q := by simpa [hGr] using congrArg radius h
      simp only [G, out] at h
      by_cases hp : (radius p : ℝ) ≤ 1 / 2
      · rwa [if_pos hp, if_pos (hr ▸ hp)] at h
      rw [if_neg hp, if_neg (hr ▸ hp), hr] at h
      have hne : (radius q : ℝ) ≠ 0 := fun h0 => hp (by rw [hr, h0]; norm_num)
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : SolidTorus => direction (p.2 : ℂ)) h
      simp only [direction_torusAt hne] at h2
      have h3 := F.injective (a₁ := (τ t (radius q), (p.1, direction p.2)))
        (a₂ := (τ t (radius q), (q.1, direction q.2)))
        (Prod.ext ((hF _).trans (hF (τ t (radius q), (q.1, direction q.2))).symm)
          (Prod.ext h1 h2))
      rw [← torusAt_radius p, ← torusAt_radius q, hr, (Prod.mk.inj h3).2]
    · by_cases hq : (radius q : ℝ) ≤ 1 / 2
      · exact ⟨q, if_pos hq⟩
      have hne : (radius q : ℝ) ≠ 0 := fun h0 => hq (by rw [h0]; norm_num)
      let x : Torus := (F.symm (τ t (radius q), (q.1, direction q.2))).2
      have hx : F (τ t (radius q), x) = (τ t (radius q), (q.1, direction q.2)) := by
        have h1 : (F.symm (τ t (radius q), (q.1, direction q.2))).1 = τ t (radius q) := by
          conv_rhs => rw [show τ t (radius q) = (F (F.symm (τ t (radius q),
            (q.1, direction q.2)))).1 by rw [F.apply_symm_apply]]
          exact (hF _).symm
        conv_lhs => rw [show (τ t (radius q), x) =
          F.symm (τ t (radius q), (q.1, direction q.2)) from
          Prod.ext h1.symm rfl, F.apply_symm_apply]
      refine ⟨torusAt (radius q) x, (if_neg (by rw [radius_torusAt]; exact hq)).trans ?_⟩
      simp only [out, radius_torusAt, direction_torusAt hne]
      show torusAt (radius q) (F (τ t (radius q), x)).2 = q
      rw [hx, torusAt_radius]
  obtain ⟨h, hh, hh1⟩ := exists_areIsotopic_of_bijective hG hb fun p => by
    simp only [G]
    split_ifs with hp
    · rfl
    · simp [out, τ, hF0, torusAt_radius]
  refine ⟨h, hh, fun x => ?_⟩
  rw [hh1]
  simp only [G, out, radius_torusAt]
  rw [if_neg (by norm_num), direction_torusAt (by norm_num)]
  show torusAt _ (F (τ 1 (3 / 4), x)).2 = _
  rw [show τ 1 (3 / 4) = 1 by simp [τ]; norm_num, hF1]

end Canon

end
