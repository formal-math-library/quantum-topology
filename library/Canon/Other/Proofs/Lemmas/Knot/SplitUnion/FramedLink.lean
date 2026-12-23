import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Framed links that lie apart

Two framed links that miss each other form one framed link. An isotopy of the one extends to the
union when the other is far enough away, and either may be moved through the complement of the
other.

## Main results

* `Canon.SpatialFramedLink.IsIsotopic.exists_join`
* `Canon.SpatialFramedLink.join_moved_isIsotopic`
* `Canon.SpatialFramedLink.isIsotopic_moved`
-/

noncomputable section

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {F F' G : SpatialFramedLink}

/-- Two framed links are apart when no curve of the one meets a curve of the other. -/
def IsApart (F G : SpatialFramedLink) : Prop := ∀ i j s t, F.curve i s ≠ G.curve j t

lemma IsApart.symm (h : F.IsApart G) : G.IsApart F := fun i j s t e => h j i t s e.symm

/-- Two framed links that are apart, as one framed link. -/
def join (F G : SpatialFramedLink) (h : F.IsApart G) : SpatialFramedLink where
  numComponents := F.numComponents + G.numComponents
  curve := Fin.append F.curve G.curve
  smooth i := by induction i using Fin.addCases <;> simp [F.smooth, G.smooth]
  periodic i := by
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [F.periodic _, G.periodic _]
  deriv_ne_zero i t := by
    induction i using Fin.addCases <;> simp [F.deriv_ne_zero, G.deriv_ne_zero]
  eq_imp i j s t := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro e
    · exact ⟨congrArg _ (F.eq_imp _ _ s t e).1, (F.eq_imp _ _ s t e).2⟩
    · exact (h _ _ _ _ e).elim
    · exact (h _ _ _ _ e.symm).elim
    · exact ⟨congrArg _ (G.eq_imp _ _ s t e).1, (G.eq_imp _ _ s t e).2⟩
  framing := Fin.append F.framing G.framing
  isFraming i := by induction i using Fin.addCases <;> simp [F.isFraming, G.isFraming]

@[simp] lemma join_curve_left (h : F.IsApart G) (i : Fin F.numComponents) :
    (F.join G h).curve (Fin.castAdd G.numComponents i) = F.curve i := Fin.append_left ..

@[simp] lemma join_curve_right (h : F.IsApart G) (i : Fin G.numComponents) :
    (F.join G h).curve (Fin.natAdd F.numComponents i) = G.curve i := Fin.append_right ..

@[simp] lemma join_framing_left (h : F.IsApart G) (i : Fin F.numComponents) :
    (F.join G h).framing (Fin.castAdd G.numComponents i) = F.framing i := Fin.append_left ..

@[simp] lemma join_framing_right (h : F.IsApart G) (i : Fin G.numComponents) :
    (F.join G h).framing (Fin.natAdd F.numComponents i) = G.framing i := Fin.append_right ..

/-- The order of the two parts does not matter. -/
theorem join_isIsotopic_comm (h : F.IsApart G) : (F.join G h).IsIsotopic (G.join F h.symm) := by
  refine ⟨finAddFlip, .refl, fun _ => .id, fun i t => ?_, fun i => ?_⟩
  · induction i using Fin.addCases <;>
      simp only [join, AmbientIsotopy.refl, CircleReparam.id, Fin.append_left, Fin.append_right]
    · erw [finAddFlip_apply_castAdd, Fin.append_right]
    · erw [finAddFlip_apply_natAdd, Fin.append_left]
  · induction i using Fin.addCases <;>
      simp only [join, AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq, Fin.append_left, Fin.append_right]
    · erw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_right]
      exact (F.isFraming _).homotopic_refl
    · erw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_left]
      exact (G.isFraming _).homotopic_refl

/-- A framed link scaled by `a` and translated by `c`, with the same framing vectors. -/
def moved (F : SpatialFramedLink) {a : ℝ} (ha : a ≠ 0) (c : E) : SpatialFramedLink where
  numComponents := F.numComponents
  curve i t := c + a • F.curve i t
  smooth i := contDiff_const.add ((F.smooth i).const_smul a)
  periodic i t := by simp [F.periodic i t]
  deriv_ne_zero i t := by
    simp [deriv_const_add, deriv_fun_const_smul _ ((F.smooth i).differentiable (by simp) t),
      ha, F.deriv_ne_zero i t]
  eq_imp i j s t e := F.eq_imp i j s t (smul_right_injective _ ha (add_left_cancel e))
  framing := F.framing
  isFraming i := ⟨(F.isFraming i).smooth, (F.isFraming i).periodic, fun t k e => by
    rw [deriv_const_add, deriv_fun_const_smul _ ((F.smooth i).differentiable (by simp) t),
      smul_smul] at e
    exact (F.isFraming i).ne_smul_deriv t _ e⟩

/-- The image of a framed link under a stage of an ambient isotopy. -/
def stage (F : SpatialFramedLink) (ψ : AmbientIsotopy) (u : ℝ) : SpatialFramedLink where
  numComponents := F.numComponents
  curve i t := ψ.toFun u (F.curve i t)
  smooth i := (ψ.smooth_at u).comp (F.smooth i)
  periodic i t := congrArg (ψ.toFun u) (F.periodic i t)
  deriv_ne_zero i t h := F.deriv_ne_zero i t <| by
    have hc := ((ψ.smooth_inv_at u).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((ψ.smooth_at u).comp (F.smooth i)).differentiable (by simp) t).hasDerivAt
    rw [show deriv (ψ.toFun u ∘ F.curve i) t = 0 from h, map_zero] at hc
    simpa [Function.comp_def, ψ.left_inv] using hc.deriv
  eq_imp i j s t h := F.eq_imp i j s t (ψ.injective_at u h)
  framing i t := fderiv ℝ (ψ.toFun u) (F.curve i t) (F.framing i t)
  isFraming i := (F.isFraming i).map (ψ.smooth_at u) (ψ.smooth_inv_at u) (ψ.left_inv u)
    (F.smooth i) (F.periodic i)

private lemma contDiff_stage_framing (F : SpatialFramedLink) (ψ : AmbientIsotopy)
    (i : Fin F.numComponents) :
    ContDiff ℝ ∞ (uncurry fun u t => (F.stage ψ u).framing i t) := by
  have he : (uncurry fun u t => (F.stage ψ u).framing i t) = fun p =>
      fderiv ℝ (uncurry ψ.toFun) (p.1, F.curve i p.2) (0, F.framing i p.2) := by
    funext p
    exact DFunLike.congr_fun ((ψ.smooth.differentiable (by simp) _).hasFDerivAt.comp
      (f := fun x => (p.1, x)) (F.curve i p.2)
      ((hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id _))).fderiv _
  rw [he]
  exact ((ψ.smooth.fderiv_right (by norm_num)).comp
    (contDiff_fst.prodMk ((F.smooth i).comp contDiff_snd))).clm_apply
    (contDiff_const.prodMk ((F.isFraming i).smooth.comp contDiff_snd))

/-- The curves swept out by an isotopy over the unit interval stay in some ball. -/
private lemma exists_bound_stage (F : SpatialFramedLink) (ψ : AmbientIsotopy) :
    ∃ R, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ‖(F.stage ψ u).curve i t‖ ≤ R := by
  have h : ∀ i, ∃ R, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖ψ.toFun p.1 (F.curve i p.2)‖ ≤ R := fun i =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (ψ.smooth.continuous.comp (continuous_fst.prodMk
        ((F.smooth i).continuous.comp continuous_snd))).continuousOn
  choose R hR using h
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  refine ⟨M, fun u hu i t => le_trans ?_ (hM ⟨i, rfl⟩)⟩
  have ht : F.curve i t = F.curve i (Int.fract t) := by
    simpa [Int.self_sub_fract, ← Int.self_sub_floor] using
      ((F.periodic i).sub_int_mul_eq ⌊t⌋ (x := t)).symm
  show ‖ψ.toFun u (F.curve i t)‖ ≤ R i
  rw [ht]
  exact hR i (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- An isotopy carried out far from another framed link is an isotopy of the union. -/
theorem IsIsotopic.exists_join (h : F.IsIsotopic F') :
    ∃ R, (∀ i t, ‖F.curve i t‖ ≤ R) ∧ (∀ i t, ‖F'.curve i t‖ ≤ R) ∧
      ∀ (c : E) (G : SpatialFramedLink), (∀ j t, R < ‖G.curve j t - c‖) →
        ∀ (h₁ : (F.moved one_ne_zero c).IsApart G) (h₂ : (F'.moved one_ne_zero c).IsApart G),
          ((F.moved one_ne_zero c).join G h₁).IsIsotopic
            ((F'.moved one_ne_zero c).join G h₂) := by
  obtain ⟨e, ψ, g, H, K⟩ := h
  obtain ⟨R, hR⟩ := exists_bound_stage F ψ
  refine ⟨R, fun i t => by simpa [stage, ψ.map_zero] using hR 0 ⟨le_rfl, zero_le_one⟩ i t,
    fun j t => ?_, fun c G hG h₁ h₂ => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    have := hR 1 ⟨zero_le_one, le_rfl⟩ i ((g i).symm.toFun t)
    simpa [stage, H, CircleReparam.symm, CircleReparam.toFun_symm] using this
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hap : ∀ u, ((F.stage ψ (σ u)).moved one_ne_zero c).IsApart G := fun u i j s t e => by
    have h1 := hR (σ u) ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ i s
    have h2 := hG j t
    simp only [moved, one_smul] at e
    rw [← e, add_sub_cancel_left] at h2
    exact absurd h1 (not_le.2 h2)
  have e0 : ψ.toFun (σ 0) = id := funext fun x => by simp [σ, ψ.map_zero]
  have hfam : ((F.moved one_ne_zero c).join G h₁).IsIsotopic
      (((F.stage ψ (σ 1)).moved one_ne_zero c).join G (hap 1)) := by
    let M : ℝ → SpatialFramedLink := fun u =>
      ((F.stage ψ (σ u)).moved one_ne_zero c).join G (hap u)
    refine isIsotopic_of_family (F := (F.moved one_ne_zero c).join G h₁) (G := M 1)
      (Equiv.refl _) (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i)
      (fun i => ?_) (fun i => ?_) (fun i u => (M u).periodic i)
      (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
      (fun i => ?_) (fun i => ?_) (fun _ => rfl) (fun _ => rfl) <;>
      induction i using Fin.addCases with
      | left k => ?_
      | right k => ?_
    · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr
        ?_
      exact contDiff_const.add ((ψ.smooth.comp
        (hσ.prodMk ((F.smooth k).comp contDiff_snd))).const_smul (1 : ℝ))
    · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr
        ?_
      exact (G.smooth k).comp contDiff_snd
    · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr
        ?_
      exact (contDiff_stage_framing F ψ k).comp (hσ.prodMk contDiff_snd)
    · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr
        ?_
      exact (G.isFraming k).smooth.comp contDiff_snd
    all_goals simp [M, join, moved, stage, e0]
  let ε : Fin (F.numComponents + G.numComponents) ≃ Fin (F'.numComponents + G.numComponents) :=
    (finSumFinEquiv.symm.trans (e.sumCongr (Equiv.refl _))).trans finSumFinEquiv
  have hl : ∀ k, ε (Fin.castAdd _ k) = Fin.castAdd _ (e k) := fun k => by simp [ε]
  have hr : ∀ k, ε (Fin.natAdd _ k) = Fin.natAdd _ k := fun k => by simp [ε]
  refine hfam.trans ⟨ε, .refl, Fin.append g fun _ => .id, fun i t => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left k =>
      simp only [join, AmbientIsotopy.refl]
      erw [Fin.append_left, hl, Fin.append_left, Fin.append_left]
      simp [moved, stage, σ]
      exact H k t
    | right k =>
      simp only [join, AmbientIsotopy.refl]
      erw [Fin.append_right, hr, Fin.append_right, Fin.append_right]
      rfl
  · induction i using Fin.addCases with
    | left k =>
      simp only [join, AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
      erw [hl, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
      obtain ⟨W, hW, hfr, hW0, hW1⟩ := K k
      refine ⟨W, hW, fun u => ⟨(hfr u).smooth, (hfr u).periodic, fun t a ha => ?_⟩, ?_, hW1⟩
      · refine (hfr u).ne_smul_deriv t a ?_
        simpa [moved, deriv_const_add] using ha
      · funext t
        simp [moved, stage, σ, hW0]
    | right k =>
      simp only [join, AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
      erw [hr, Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
      exact (G.isFraming k).homotopic_refl

/-- A smooth family of scaled translates apart from another framed link moves the one past the
other. -/
theorem join_moved_isIsotopic {A K : SpatialFramedLink} {a : ℝ → ℝ} (ha : ∀ u, a u ≠ 0)
    {c : ℝ → E} (has : ContDiff ℝ ∞ a) (hcs : ContDiff ℝ ∞ c)
    (hap : ∀ u, A.IsApart (K.moved (ha u) (c u))) :
    (A.join (K.moved (ha 0) (c 0)) (hap 0)).IsIsotopic
      (A.join (K.moved (ha 1) (c 1)) (hap 1)) := by
  let M : ℝ → SpatialFramedLink := fun u => A.join (K.moved (ha u) (c u)) (hap u)
  refine isIsotopic_of_family (F := M 0) (G := M 1)
    (Equiv.refl _) (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i)
    (fun i => ?_) (fun i => ?_) (fun i u => (M u).periodic i)
    (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) <;>
    induction i using Fin.addCases with
    | left k => ?_
    | right k => ?_
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr ?_
    exact (A.smooth k).comp contDiff_snd
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr ?_
    exact (hcs.comp contDiff_fst).add
      ((has.comp contDiff_fst).smul ((K.smooth k).comp contDiff_snd))
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr ?_
    exact (A.isFraming k).smooth.comp contDiff_snd
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr ?_
    exact (K.isFraming k).smooth.comp contDiff_snd

/-- A translate of a framed link is isotopic to it through the same numbering. -/
theorem isIsotopicVia_moved (F : SpatialFramedLink) (c : E) :
    F.IsIsotopicVia (F.moved one_ne_zero c) (Equiv.refl _) := by
  let M : ℝ → SpatialFramedLink := fun u => F.moved one_ne_zero (u • c)
  refine isIsotopicVia_of_family (F := F) (G := F.moved one_ne_zero c) (Equiv.refl _)
    (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i) (fun i => ?_)
    (fun i => (F.isFraming i).smooth.comp contDiff_snd) (fun i u => (M u).periodic i)
    (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
    (fun i => funext fun t => by simp [M, moved]) (fun _ => rfl)
    (fun i => funext fun t => by simp [M, moved]; rfl) (fun _ => rfl)
  exact (contDiff_fst.smul contDiff_const).add
    (((F.smooth i).comp contDiff_snd).const_smul (1 : ℝ))

/-- A translate of a framed link is isotopic to it. -/
theorem isIsotopic_moved (F : SpatialFramedLink) (c : E) :
    F.IsIsotopic (F.moved one_ne_zero c) :=
  ⟨_, F.isIsotopicVia_moved c⟩

end Canon.SpatialFramedLink

end
