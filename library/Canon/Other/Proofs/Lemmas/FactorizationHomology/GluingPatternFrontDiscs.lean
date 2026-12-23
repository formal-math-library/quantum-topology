import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCanonicalClass
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShadowEquivalence
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.NormalForm

/-!
# The disc in the half plane and its standard families

The front disc is the round disc of radius one about `1/2 + I`. Its standard families, which halve
the first disc again and again, are round in the half plane with positive real factors and stand
there in the order of their numbers. Along a path of families of points there are round discs of
one small radius, and those of them in the half plane stay round in the positions.

## Main definitions

* `Canon.GluingPattern.frontDisc`: the disc in the half plane.

## Main results

* `Canon.GluingPattern.inHalfPlane_shadow_standard`,
  `Canon.GluingPattern.order_shadow_standard`, `Canon.GluingPattern.exists_framing_shadow_standard`:
  the shadows of the standard families.
* `Canon.GluingPattern.eventually_exists_roundLift`: round discs along a path.
-/

open CategoryTheory Set Topology Complex Metric Filter
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r s : ℕ}

theorem isDevelopingMap_develop : IsDevelopingMap P.orientation P.develop :=
  ⟨P.isLocalHomeomorph_develop, eq_univ_of_forall P.mem_manifoldInterior,
    P.isPlaneOrientationPreservingAt_develop⟩

/-- In the half plane the developed coordinate is the position. -/
theorem develop_unfold_of_im_pos {z : ℂ} (hz : 0 < z.im) : P.develop (P.unfold z) = z := by
  rw [P.develop_eq_position] <;> rw [P.position_unfold_of_im_pos hz]
  exact hz

/-- A round disc of radius at most the height of its centre in the half plane is round in the
positions. -/
theorem eq_unfold_of_isRound {e : DiscEmbeddings P.orientation r} {a : Fin r → ℂ}
    (h : P.IsRound e a) {i : Fin r} {w : ℂ} (hw : e.centres i = P.unfold w) (hpos : 0 < w.im)
    (ha : ‖a i‖ ≤ w.im) (z : PlaneDisc) :
    e.1 (i, z) = P.unfold (w + a i * z) ∧ 0 < (w + a i * z).im := by
  have him (v : PlaneDisc) : 0 < (w + a i * v).im := by
    have h₁ := (abs_im_le_norm (a i * v)).trans (norm_mul _ _).le
    have h₂ : ‖(v : ℂ)‖ < 1 := mem_ball_zero_iff.1 v.2
    have h₃ := neg_abs_le (a i * v).im
    rcases (norm_nonneg (a i)).eq_or_lt with h₀ | h₀
    · simp [norm_eq_zero.1 h₀.symm, hpos]
    · simp only [add_im]
      nlinarith
  refine ⟨?_, him z⟩
  have := eqOn_of_develop_eq P.isLocalHomeomorph_develop
    (A := PlaneDisc) (s := univ) (f := fun v => e.1 (i, v)) (g := fun v => P.unfold (w + a i * v))
    (Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected).isPreconnected_univ
    (e.1.continuous.comp (Continuous.prodMk_right i)).continuousOn
    (P.continuousOn_unfold.comp_continuous (by fun_prop)
      fun v => P.mem_range_position_of_im_pos (him v)).continuousOn
    (fun v _ => by rw [h i v, hw, P.develop_unfold_of_im_pos hpos,
      P.develop_unfold_of_im_pos (him v)])
    (mem_univ planeDiscCentre) (by simpa [planeDiscCentre, DiscEmbeddings.centres] using hw)
  exact this (mem_univ z)

theorem im_frontDisc_pos (z : PlaneDisc) : 0 < (1 / 2 + Complex.I + (z : ℂ)).im := by
  have h₁ := abs_im_le_norm (z : ℂ)
  have h₂ : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
  have h₃ := neg_abs_le (z : ℂ).im
  simp
  linarith

theorem isOpenEmbedding_frontDisc :
    IsOpenEmbedding fun p : Fin 1 × PlaneDisc =>
      P.discMap ⟨1 / 2 + Complex.I + p.2, Or.inl (im_frontDisc_pos p.2)⟩ := by
  have hd : IsOpenEmbedding fun p : Fin 1 × PlaneDisc => (1 / 2 + Complex.I + p.2 : ℂ) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop)
      (fun p q h => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (add_left_cancel h)))
      fun U hU => ?_
    rw [show (fun p : Fin 1 × PlaneDisc => (1 / 2 + Complex.I + p.2 : ℂ)) '' U =
      (fun z => 1 / 2 + Complex.I + z) '' (Subtype.val '' (Prod.snd '' U)) by simp [image_image]]
    exact (Homeomorph.addLeft _).isOpenMap _
      (isOpen_ball.isOpenMap_subtype_val _ (isOpenMap_snd _ hU))
  refine (IsLocalHomeomorph.of_comp (g := P.develop) ?_ P.isLocalHomeomorph_develop
    (by fun_prop)).isOpenEmbedding_of_injective fun p q h => ?_
  · exact hd.isLocalHomeomorph
  · exact hd.injective (congrArg P.develop h)

/-- The round disc of radius one about `1/2 + I`. -/
def frontDisc : DiscEmbeddings P.orientation 1 :=
  ⟨⟨fun p => P.discMap ⟨1 / 2 + Complex.I + p.2, Or.inl (im_frontDisc_pos p.2)⟩,
    P.isOpenEmbedding_frontDisc.continuous⟩, P.isOpenEmbedding_frontDisc, fun i z hz => by
    refine P.isDevelopingMap_develop.isPositiveAt ?_ ?_
    · exact (continuousOn_iff_continuous_domRestrict.2
        ((P.isOpenEmbedding_frontDisc.continuous.comp (Continuous.prodMk_right i)).congr
          fun w => (discToPlane_coe _ w).symm)).continuousAt (isOpen_ball.mem_nhds hz)
    · refine (isPlaneOrientationPreservingAt_affine one_ne_zero
        (1 / 2 + Complex.I) z).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with v hv
      simp [discToPlane, hv, add_comm]⟩

theorem centres_frontDisc (i : Fin 1) :
    P.frontDisc.centres i = P.unfold (1 / 2 + Complex.I) := by
  rw [P.unfold_of_mem_gluingDisc (Or.inl (show 0 < (1 / 2 + Complex.I).im by simp))]
  show P.discMap _ = P.discMap _
  exact congrArg P.discMap (Subtype.ext (by simp [planeDiscCentre]))

theorem position_centres_frontDisc (i : Fin 1) :
    P.position (P.frontDisc.centres i) = 1 / 2 + Complex.I := by
  rw [centres_frontDisc, P.position_unfold_of_im_pos (by simp)]

theorem isHalfPlaneRound_frontDisc : P.IsHalfPlaneRound P.frontDisc fun _ => 1 where
  isRound i z := by
    rw [centres_frontDisc, P.develop_unfold_of_im_pos (by simp), ofReal_one, one_mul]
    rfl
  pos _ := one_pos
  le_im i := by simp [position_centres_frontDisc]
  separated i j h := absurd (Subsingleton.elim i j) h

/-- The standard pair stands at the standard family of two points. -/
theorem position_centres_standard_two (i : Fin 2) :
    P.position ((standard P.frontDisc 2).as.centres i) = ((i : ℕ) : ℂ) + Complex.I := by
  show P.position (((DiscConfiguration.pair 0).precomp P.frontDisc).centres i) = _
  rw [P.isHalfPlaneRound_frontDisc.position_centres_precomp, position_centres_frontDisc]
  refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;>
    simp [DiscConfiguration.pair] <;> ring

/-- The discs of the standard pair have radius one half. -/
theorem isHalfPlaneRound_standard_two :
    P.IsHalfPlaneRound (standard P.frontDisc 2).as fun _ => 1 / 2 := by
  show P.IsHalfPlaneRound ((DiscConfiguration.pair 0).precomp P.frontDisc) _
  have h := P.isHalfPlaneRound_frontDisc.pair
  convert h using 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp

/-- The standard families are round in the half plane, disc after disc from the left. -/
theorem exists_isHalfPlaneRound_standard : ∀ r : ℕ, ∃ b : Fin (r + 1) → ℝ,
    P.IsHalfPlaneRound (standard P.frontDisc (r + 1)).as b ∧
      StrictMono fun i => (P.position ((standard P.frontDisc (r + 1)).as.centres i)).re
  | 0 => ⟨_, P.isHalfPlaneRound_frontDisc, fun i j h => absurd h (by omega)⟩
  | r + 1 => by
    obtain ⟨b, h, hmono⟩ := exists_isHalfPlaneRound_standard r
    refine ⟨_, h.pair, ?_⟩
    have h0 (k : Fin r) : (P.position ((standard P.frontDisc (r + 1)).as.centres 0)).re + b 0 <
        (P.position ((standard P.frontDisc (r + 1)).as.centres k.succ)).re := by
      have h₁ := hmono (Fin.succ_pos k)
      have h₂ := h.separated 0 k.succ (Fin.succ_ne_zero k).symm
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h₁)] at h₂
      linarith [h.pos k.succ]
    have hb := h.pos 0
    intro i j hij
    show (P.position (((DiscConfiguration.pair r).precomp
        (standard P.frontDisc (r + 1)).as).centres i)).re <
      (P.position (((DiscConfiguration.pair r).precomp
        (standard P.frontDisc (r + 1)).as).centres j)).re
    simp only [h.position_centres_precomp, add_re, re_ofReal_mul]
    revert hij
    refine Fin.cases ?_ (Fin.cases ?_ fun k => ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) j <;> intro hij <;>
      simp only [DiscConfiguration.pair, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply,
        zero_re, neg_re, one_re, div_ofNat_re, mul_zero, add_zero] <;>
      first
        | linarith
        | linarith [h0 l]
        | exact absurd hij (Fin.not_lt_zero _)
        | exact absurd hij (lt_irrefl _)
        | exact absurd (Fin.succ_lt_succ_iff.1 hij) (Fin.not_lt_zero _)
        | exact hmono (Fin.succ_lt_succ_iff.2
            (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 hij)))

theorem exists_framing_shadow_standard (r : ℕ) (i : Fin r) :
    ∃ t : ℝ, 0 < t ∧ (P.shadow r (standard P.frontDisc r).as).framing i = t := by
  rcases r with _ | r
  · exact i.elim0
  obtain ⟨b, h, -⟩ := P.exists_isHalfPlaneRound_standard r
  obtain ⟨t, ht, e⟩ := h.isRound.exists_shadow_framing i
  exact ⟨t * b i, mul_pos ht (h.pos i), by rw [e, ofReal_mul]⟩

/-- The shadows of the standard families are in the half plane. -/
theorem inHalfPlane_shadow_standard (r : ℕ) :
    P.InHalfPlane (P.shadow r (standard P.frontDisc r).as) := by
  rcases r with _ | r
  · exact fun i => i.elim0
  obtain ⟨b, h, -⟩ := P.exists_isHalfPlaneRound_standard r
  exact h.im_centres_pos

/-- The shadows of the standard families are in the order of their numbers. -/
theorem order_shadow_standard (r : ℕ) :
    P.order (P.shadow r (standard P.frontDisc r).as) = 1 := by
  rcases r with _ | r
  · exact Subsingleton.elim _ _
  obtain ⟨b, h, hmono⟩ := P.exists_isHalfPlaneRound_standard r
  exact P.order_eq_iff.2 fun i j hij => lexKey_lt_lexKey.2 (.inl (hmono hij))

/-- Along a path of families there are round discs of every small radius about its points. -/
theorem eventually_exists_roundLift {c c' : P.PointFamily r} (γ : Path c c') :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ E : C(I, DiscEmbeddings P.orientation r), ∀ t,
      P.IsRound (E t) (fun _ => ε) ∧ ∀ i, (E t).centres i = (γ t).point i := by
  obtain ⟨W⟩ := exists_sheets (T := I) P.isLocalHomeomorph_develop
    (c := fun t => (γ t).point) (fun i => (PointFamily.continuous_point i).comp γ.continuous)
    fun t => (γ t).2.1
  filter_upwards [Ioo_mem_nhdsGT W.radius_pos] with ε hε
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.1.ne'
  obtain ⟨E, hE⟩ := P.isDevelopingMap_develop.exists_discFamily W (ContinuousMap.id I)
    (fun _ p => (ε : ℂ) * p.2) (fun _ => by fun_prop)
    (fun _ _ z _ z' _ h => mul_left_cancel₀ hε' h) (fun _ _ => mul_zero _)
    (fun _ _ z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hε.1.le]
      nlinarith [norm_nonneg z, hε.1, hε.2])
    fun _ _ z _ => (isPlaneOrientationPreservingAt_affine hε' 0 z).congr
      (.of_forall fun w => by simp)
  refine ⟨E, fun t => ⟨fun i z => ?_, fun i => (hE t i).1⟩⟩
  rw [(hE t i).2 z, (hE t i).1]

end Canon.GluingPattern

end
