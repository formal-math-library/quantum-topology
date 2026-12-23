/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Goldman.Diagram.Heights
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.SkeinStructure.Spanning.Framing
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PeakedFunctions

/-!
# A knot over a plane diagram which is the unknot

A closed curve of the plane is lifted to space by heights which rise steeply at the point
furthest in one direction.  The lift is joined to the flat circle by a family of embedded
curves, so its class lies in every submodule of the skein which contains the empty link.

## Main results

* `SkeinStructure.UnknotEvaluation.mk_circleBand_ofSpace`: the flat circle of the plane is `δ`
  times the empty link.
* `SkeinStructure.UnknotEvaluation.exists_heights_mk_mem`: the knot over a diagram.
-/

open Set Real Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.UnknotEvaluation

open Homfly Skein
open Spanning (windingHeight windingHeight_periodic contDiff_windingHeight
    abs_cos_two_pi_mul_lt_one)
open Skein.ComplexPlane (toSpace ofSpace spaceDiffeomorph coords3_toSpace)

variable {R : Type*} [CommRing R] {a z δ : R} {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- The inverse of the identification of the thickened plane with space is an oriented ball. -/
theorem isOrientedBall_ofSpace
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    IsOrientedBall (thickenedOrientation o) ofSpace := by
  have h : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      spaceDiffeomorph := ho
  exact ⟨ComplexPlane.contMDiff_ofSpace, h.diffeomorph_symm,
    spaceDiffeomorph.symm.injective.injOn⟩

/-- The flat circle of the plane is a band family. -/
theorem isBandFamily_circleBand_ofSpace
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (circleBand ofSpace) := by
  have e : circleBand ofSpace = fun _ : Fin 1 => fun p => ofSpace (tiltedBand 0 p) := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  rw [e]
  exact SkeinModule.isBandFamily_comp_tiltedBand (isOrientedBall_ofSpace ho) 0

/-- The flat circle of the plane is `δ` times the empty link. -/
theorem mk_circleBand_ofSpace
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    FramedSkein.mk (thickenedOrientation o) a z δ (circleBand ofSpace)
        (isBandFamily_circleBand_ofSpace ho) =
      δ • FramedSkeinAlgebra.empty o a z δ := by
  have hd : Disjoint (ofSpace '' standardBall)
      (bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ × ℝ)) :=
    Set.disjoint_left.2 fun _ _ ⟨i, _⟩ => i.elim0
  have hb' : IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (Fin.append Fin.elim0 (circleBand ofSpace)) :=
    (IsBandFamily.of_fin_zero _).append (isBandFamily_circleBand_ofSpace ho)
      (Set.disjoint_left.2 fun _ ⟨i, _⟩ _ => i.elim0)
  refine (FramedSkein.mk_congr _ a z δ (hb' := hb') (OrientedLinkClass.mk_eq_of_reindex _ hb'
    (finCongr (Nat.zero_add 1).symm) fun i => ?_)).trans
    (FramedSkein.mk_circle (IsBandFamily.of_fin_zero _) hb' (isOrientedBall_ofSpace ho) hd)
  rw [show finCongr (Nat.zero_add 1).symm i = Fin.natAdd 0 i from Fin.ext (by simp)]
  exact (Fin.append_right _ _ i).symm

/-- A point of the core of the flat circle of the plane. -/
theorem circleBand_ofSpace_apply (i : Fin 1) (s : ℝ) :
    circleBand ofSpace i (s, 0) =
      ((⟨3 / 2 * cos (2 * π * s), 3 / 2 * sin (2 * π * s)⟩ : ℂ), (0 : ℝ)) := by
  refine ComplexPlane.injective_toSpace ((spaceDiffeomorph.apply_symm_apply _).trans ?_)
  have e := coords3_toSpace ((⟨3 / 2 * cos (2 * π * s), 3 / 2 * sin (2 * π * s)⟩ : ℂ), (0 : ℝ))
  simp only [Knot.coords3_apply, Prod.mk.injEq] at e
  ext k
  fin_cases k <;> simp [flatRing, e.1, e.2.1, e.2.2]

/-- The shear of a closed plane curve with a maximum of its real part at the parameter
`t₀`: the real part less the square of the distance from the level of `t₀` has a strict
nondegenerate maximum there. -/
theorem exists_parameter_peak {γ : Fin 1 → ℝ → ℂ} (h : Goldman.IsDiagram 𝓘(ℝ, ℂ) γ) :
    ∃ t₀ : ℝ,
      let X : ℝ → ℝ := fun s => (γ 0 (s + t₀)).re - ((γ 0 (s + t₀)).im - (γ 0 t₀).im) ^ 2
      (∀ s, |s| ≤ 1 / 2 → s ≠ 0 → X s < X 0) ∧ deriv (deriv X) 0 < 0 := by
  have hγ : ContDiff ℝ ∞ (γ 0) := contMDiff_iff_contDiff.1 (h.contMDiff 0)
  have hre : Continuous fun t => (γ 0 t).re := Complex.continuous_re.comp hγ.continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hre.continuousOn
  refine ⟨t₀, ?_⟩
  intro X
  have hle : ∀ t, (γ 0 t).re ≤ (γ 0 t₀).re := fun t => by
    have := ht₀ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simp only [mem_ofPred_eq, ← Int.self_sub_floor] at this
    rwa [show γ 0 (t - ⌊t⌋) = γ 0 t by simpa using (h.periodic 0).sub_int_mul_eq (x := t) ⌊t⌋]
      at this
  set x : ℝ → ℝ := fun s => (γ 0 (s + t₀)).re with hx
  set y : ℝ → ℝ := fun s => (γ 0 (s + t₀)).im - (γ 0 t₀).im with hy
  have hγt : ContDiff ℝ ∞ fun s => γ 0 (s + t₀) := hγ.comp (contDiff_id.add contDiff_const)
  have hxs : ContDiff ℝ ∞ x := Complex.reCLM.contDiff.comp hγt
  have hys : ContDiff ℝ ∞ y := (Complex.imCLM.contDiff.comp hγt).sub contDiff_const
  have hmax : IsLocalMax x 0 := Filter.Eventually.of_forall fun s => by simpa [hx] using hle _
  have hx0 : deriv x 0 = 0 := hmax.deriv_eq_zero
  have hxx : deriv (deriv x) 0 ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have hmin := isLocalMin_of_deriv_deriv_pos hc hx0 hxs.continuous.continuousAt
    have hev : x =ᶠ[nhds 0] fun _ => x 0 := by
      filter_upwards [hmin, hmax] with s h1 h2 using le_antisymm h2 h1
    have := hev.deriv.deriv_eq
    rw [this] at hc
    simp at hc
  have hvel : ∀ t, Goldman.pathVelocity 𝓘(ℝ, ℂ) (γ 0) t = deriv (γ 0) t := fun t => by
    rw [Goldman.pathVelocity, mfderiv_eq_fderiv]
    rfl
  have hdγ : ∀ s, HasDerivAt (fun r => γ 0 (r + t₀)) (deriv (γ 0) (s + t₀)) s := fun s =>
    ((hγ.differentiable (by simp)) (s + t₀)).hasDerivAt.comp_add_const s t₀
  have hre0 : (deriv (γ 0) t₀).re = 0 := by
    have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hdγ 0)).deriv
    rw [zero_add] at this
    exact this.symm.trans hx0
  have hy0 : deriv y 0 ≠ 0 := by
    have := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hdγ 0)).sub_const (γ 0 t₀).im).deriv
    rw [zero_add] at this
    refine fun h0 => h.velocity_ne_zero 0 t₀ ((hvel t₀).trans ?_)
    exact Complex.ext hre0 (this.symm.trans h0)
  refine ⟨fun s hs hs0 => ?_, ?_⟩
  · have e0 : X 0 = (γ 0 t₀).re := by simp [X]
    rw [e0]
    refine lt_of_le_of_ne ((sub_le_self _ (sq_nonneg _)).trans (hle _)) fun he => ?_
    have h1 : ((γ 0 (s + t₀)).im - (γ 0 t₀).im) ^ 2 = 0 := by
      have := sq_nonneg ((γ 0 (s + t₀)).im - (γ 0 t₀).im)
      have := hle (s + t₀)
      linarith
    have h2 : (γ 0 (s + t₀)).re = (γ 0 t₀).re := by
      simp only [X] at he
      linarith
    have hne : ¬ Goldman.SameParam (0 : Fin 1) t₀ 0 (s + t₀) := by
      rintro ⟨-, k, hk⟩
      have hk' : s = (k : ℝ) := by linarith
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by
        exact_mod_cast (show |(k : ℝ)| < 1 by rw [← hk']; linarith))
      exact hs0 (by simpa using hk')
    have heq : γ 0 t₀ = γ 0 (s + t₀) :=
      Complex.ext h2.symm (by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1])
    have hre1 : (deriv (γ 0) (s + t₀)).re = 0 := by
      have hm : IsLocalMax x s := Filter.Eventually.of_forall fun r => by
        simpa [hx, h2] using hle _
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hdγ s)).deriv.symm.trans hm.deriv_eq_zero
    have hli := h.transverse 0 t₀ 0 (s + t₀) heq hne
    rw [hvel, hvel, LinearIndependent.pair_iff] at hli
    set v := deriv (γ 0) t₀ with hv
    set w := deriv (γ 0) (s + t₀) with hw
    have := hli w.im (-v.im) (Complex.ext (by simp [hre0, hre1]) (by simp; ring))
    refine h.velocity_ne_zero 0 (s + t₀) ((hvel _).trans (Complex.ext hre1 ?_))
    exact this.1
  · have hX : deriv X = fun s => deriv x s - 2 * y s * deriv y s := funext fun s => by
      have h1 : HasDerivAt X (deriv x s - 2 * y s * deriv y s) s := by
        have := ((hxs.differentiable (by simp) s).hasDerivAt.sub
          ((hys.differentiable (by simp) s).hasDerivAt.pow 2))
        exact this.congr_deriv (by simp [pow_one])
      exact h1.deriv
    have hx2 := (((contDiff_infty_iff_deriv.1 hxs).2.differentiable (by simp)) 0).hasDerivAt
    have hy2 := (((contDiff_infty_iff_deriv.1 hys).2.differentiable (by simp)) 0).hasDerivAt
    have hy1 := ((hys.differentiable (by simp)) 0).hasDerivAt
    have h2 := hx2.sub ((hy1.const_mul 2).mul hy2)
    rw [hX]
    erw [h2.deriv]
    have hz : y 0 = 0 := by simp [hy]
    rw [hz]
    nlinarith [mul_self_pos.2 hy0]

/-- **A knot over a closed curve of the plane which is the unknot.**  Some heights on a diagram
of one curve give a knot whose class lies in every submodule containing the empty link. -/
theorem exists_heights_mk_mem
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (ha : IsUnit a) (S : Submodule R (FramedSkeinAlgebra o a z δ))
    (hS : FramedSkeinAlgebra.empty o a z δ ∈ S) {γ : Fin 1 → ℝ → ℂ}
    (h : Goldman.IsDiagram 𝓘(ℝ, ℂ) γ) :
    ∃ (g : Fin 1 → ℝ → ℝ) (r : ℝ) (hg : Goldman.IsHeights γ g) (hr : Goldman.IsGap γ g r),
      FramedSkein.mk (thickenedOrientation o) a z δ (Goldman.liftBands γ g r)
        (Goldman.isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
  obtain ⟨t₀, hmax, h2⟩ := exists_parameter_peak h
  set y₀ := (γ 0 t₀).im with hy₀
  set y : ℝ → ℝ := fun s => (γ 0 (s + t₀)).im - y₀ with hy
  set X : ℝ → ℝ := fun s => (γ 0 (s + t₀)).re - y s ^ 2 with hX
  have hγ : ContDiff ℝ ∞ (γ 0) := contMDiff_iff_contDiff.1 (h.contMDiff 0)
  have hγt : ContDiff ℝ ∞ fun s => γ 0 (s + t₀) := hγ.comp (contDiff_id.add contDiff_const)
  have hys : ContDiff ℝ ∞ y := (Complex.imCLM.contDiff.comp hγt).sub contDiff_const
  have hXs : ContDiff ℝ ∞ X := (Complex.reCLM.contDiff.comp hγt).sub (hys.pow 2)
  have hper : ∀ s, γ 0 (s + 1 + t₀) = γ 0 (s + t₀) := fun s => by
    rw [add_right_comm]
    exact h.periodic 0 _
  have hyp : Periodic y 1 := fun s => by simp only [hy, hper]
  have hXp : Periodic X 1 := fun s => by simp only [hX, hper, hyp s]
  obtain ⟨η, hη, hη', hpk⟩ := exists_isPeaked hXs hmax h2
  have hl := abs_cos_two_pi_mul_lt_one hη hη'
  set l := cos (2 * π * η) with hldef
  have hη2 : η < 1 / 2 := hη'.trans (by norm_num)
  -- the coordinates of the moving curve
  set Xu : ℝ → ℝ → ℝ := fun u s => (1 - u) * X s + u * (3 / 2 * cos (2 * π * s)) with hXu
  set Yu : ℝ → ℝ → ℝ := fun u s => (1 - u) * y s + u * (3 / 2 * sin (2 * π * s)) with hYu
  set Zu : ℝ → ℝ → ℝ := fun u s => (1 - u) * windingHeight l s with hZu
  set P : ℝ → ℝ → ℂ × ℝ := fun u s =>
    (Complex.equivRealProdCLM.symm (Xu u s + (1 - u) * Yu u s ^ 2, Yu u s + (1 - u) * y₀),
      Zu u s) with hP
  have hperiod : ∀ u, Periodic (Xu u) 1 ∧ Periodic (Yu u) 1 ∧ Periodic (Zu u) 1 := fun u =>
    ⟨fun s => by simp [hXu, hXp s, mul_add],
      fun s => by simp [hYu, hyp s, mul_add],
      fun s => by simp [hZu, windingHeight_periodic l s]⟩
  have hsh : ContDiff ℝ ∞ (windingHeight l) :=
    ContDiff.comp (g := fun q : ℝ × ℝ => windingHeight l q.2) (f := fun t : ℝ => ((0 : ℝ), t))
      (contDiff_windingHeight (r := fun _ => l) contDiff_const fun _ => hl)
      (contDiff_const.prodMk contDiff_id)
  have hcX : ContDiff ℝ ∞ fun q : ℝ × ℝ => Xu q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hXs.comp contDiff_snd)).add (by fun_prop)
  have hcY : ContDiff ℝ ∞ fun q : ℝ × ℝ => Yu q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hys.comp contDiff_snd)).add (by fun_prop)
  have hcZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Zu q.1 q.2 :=
    (contDiff_const.sub contDiff_fst).mul (hsh.comp contDiff_snd)
  set C : ℝ → Fin 1 → ℝ → ℂ × ℝ := fun u _ s => P u (s - (1 - u) * t₀) with hC
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b c, P u b = P u c → ∃ k : ℤ, c = b + k := by
    intro u hu b c e
    simp only [hP, Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    have eY : Yu u b = Yu u c := by linarith
    rw [eY] at e1
    have eX : Xu u b = Xu u c := by linarith
    rcases hu.2.eq_or_lt with rfl | hu1
    · simp only [hXu, hYu, sub_self, zero_mul, zero_add, one_mul] at eX eY
      have eC : cos (2 * π * b) = cos (2 * π * c) := by linarith
      have eS : sin (2 * π * b) = sin (2 * π * c) := by linarith
      have : cos (2 * π * c - 2 * π * b) = 1 := by
        rw [cos_sub, ← eC, ← eS, ← sq, ← sq, cos_sq_add_sin_sq]
      obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 this
      exact ⟨k, mul_left_cancel₀ (two_pi_pos.ne') (by linarith)⟩
    · exact (hpk.convexCombination (isPeaked_cos hη2 (by norm_num))
        (hXs.differentiable (by simp)) (by fun_prop) hu).exists_int_of_eq hη hη' (hperiod u).1
        (mul_left_cancel₀ (sub_pos.2 hu1).ne' e3) eX
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (Yu u) s = 0 → deriv (Zu u) s = 0 →
      deriv (Xu u) s ≠ 0 := by
    intro u hu s hY hZ
    rcases hu.2.eq_or_lt with rfl | hu1
    · have e1 : Xu 1 = fun s => 3 / 2 * cos (2 * π * s) := by funext r; simp [hXu]
      have e2 : Yu 1 = fun s => 3 / 2 * sin (2 * π * s) := by funext r; simp [hYu]
      have d1 := (((hasDerivAt_id s).const_mul (2 * π)).cos.const_mul (3 / 2 : ℝ)).deriv
      have d2 := (((hasDerivAt_id s).const_mul (2 * π)).sin.const_mul (3 / 2 : ℝ)).deriv
      simp only [id_eq, mul_one] at d1 d2
      rw [e2, d2] at hY
      rw [e1, d1]
      intro hX0
      have hc : cos (2 * π * s) = 0 := by simpa [pi_ne_zero] using hY
      have hs' : sin (2 * π * s) = 0 := by simpa [pi_ne_zero] using hX0
      simpa [hc, hs'] using cos_sq_add_sin_sq (2 * π * s)
    · have hh : deriv (windingHeight l) s = 0 := by
        rw [show Zu u = fun r => (1 - u) * windingHeight l r from rfl, deriv_const_mul _
          (hsh.differentiable (by simp) s)] at hZ
        exact (mul_eq_zero.1 hZ).resolve_left (sub_pos.2 hu1).ne'
      exact (hpk.convexCombination (isPeaked_cos hη2 (by norm_num))
        (hXs.differentiable (by simp)) (by fun_prop) hu).deriv_ne_zero hη hη' (hperiod u).1 hh
  have hslice : ∀ u, ContDiff ℝ ∞ fun s => ((u, s - (1 - u) * t₀) : ℝ × ℝ) := fun u =>
    contDiff_const.prodMk (contDiff_id.sub contDiff_const)
  have hcA : ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm
      (Xu q.1 q.2 + (1 - q.1) * Yu q.1 q.2 ^ 2, Yu q.1 q.2 + (1 - q.1) * y₀) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((hcX.add ((contDiff_const.sub contDiff_fst).mul (hcY.pow 2))).prodMk
        (hcY.add ((contDiff_const.sub contDiff_fst).mul contDiff_const)))
  have hsm : ∀ i : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => C q.1 i q.2 := fun i => by
    have hsub : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2 - (1 - q.1) * t₀) : ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.sub ((contDiff_const.sub contDiff_fst).mul contDiff_const))
    exact (contMDiff_iff_contDiff.2 (hcA.comp hsub)).prodMk
      (contMDiff_iff_contDiff.2 (hcZ.comp hsub))
  have hcore : Fibred.IsCoreFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) C := by
    refine ⟨hsm, fun u hu => ⟨fun i => ?_, fun i s => ?_, fun i s => ?_, fun i j s s' e => ?_,
      fun i s => BoundarylessManifold.isInteriorPoint⟩⟩
    · exact (contMDiff_iff_contDiff.2 (hcA.comp (hslice u))).prodMk
        (contMDiff_iff_contDiff.2 (hcZ.comp (hslice u)))
    · obtain ⟨p1, p2, p3⟩ := hperiod u
      simp only [hC, hP, show s + 1 - (1 - u) * t₀ = s - (1 - u) * t₀ + 1 by ring,
        p1 (s - (1 - u) * t₀), p2 (s - (1 - u) * t₀), p3 (s - (1 - u) * t₀)]
    · set r := s - (1 - u) * t₀ with hr
      set A : ℝ → ℂ := fun s => Complex.equivRealProdCLM.symm
        (Xu u (s - (1 - u) * t₀) + (1 - u) * Yu u (s - (1 - u) * t₀) ^ 2,
          Yu u (s - (1 - u) * t₀) + (1 - u) * y₀) with hA
      set B : ℝ → ℝ := fun s => Zu u (s - (1 - u) * t₀) with hB
      have hd : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2) →
          HasDerivAt (fun x => F u (x - (1 - u) * t₀)) (deriv (F u) r) s := fun {F} hF => by
        have h1 : ContDiff ℝ ∞ (F u) :=
          hF.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun x : ℝ => ((u, x) : ℝ × ℝ))
        exact HasDerivAt.comp_sub_const s ((1 - u) * t₀)
          ((h1.differentiable (by simp) r).hasDerivAt)
      have dX := hd hcX
      have dY := hd hcY
      have dZ := hd hcZ
      have dA : HasDerivAt A (Complex.equivRealProdCLM.symm
          (deriv (Xu u) r + (1 - u) * (2 * Yu u r * deriv (Yu u) r), deriv (Yu u) r)) s := by
        have := (dX.add ((dY.pow 2).const_mul (1 - u))).prodMk (dY.add_const ((1 - u) * y₀))
        refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s this).congr_deriv ?_
        simp [pow_one, hr]
      have hm : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (C u i) s =
          (fderiv ℝ A s).prod (fderiv ℝ B s) := by
        rw [show C u i = fun s => (A s, B s) from rfl, mfderiv_prodMk
          dA.differentiableAt.mdifferentiableAt dZ.differentiableAt.mdifferentiableAt,
          mfderiv_eq_fderiv, mfderiv_eq_fderiv]
        rfl
      rw [hm]
      suffices hI : Injective ⇑((fderiv ℝ A s).prod (fderiv ℝ B s) : ℝ →L[ℝ] ℂ × ℝ) from hI
      have hne : (deriv A s, deriv B s) ≠ 0 := by
        intro h0
        rw [Prod.mk_eq_zero, dA.deriv, dZ.deriv, EmbeddingLike.map_eq_zero_iff] at h0
        obtain ⟨h0A, h0B⟩ := h0
        rw [Prod.mk_eq_zero] at h0A
        obtain ⟨hA1, hA2⟩ := h0A
        rw [hA2, mul_zero, mul_zero, add_zero] at hA1
        exact himm u hu r hA2 h0B hA1
      intro a b hab
      have e1 : a • deriv A s = b • deriv A s := by
        rw [← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv]
        exact (Prod.ext_iff.1 hab).1
      have e2 : a • deriv B s = b • deriv B s := by
        rw [← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv]
        exact (Prod.ext_iff.1 hab).2
      refine smul_left_injective ℝ hne (Prod.ext e1 e2)
    · obtain ⟨k, hk⟩ := hinj u hu _ _ e
      exact ⟨Subsingleton.elim i j, k, by linarith⟩
  -- the heights
  set g : Fin 1 → ℝ → ℝ := fun _ s => windingHeight l (s - t₀) with hg
  have hC0 : ∀ i s, C 0 i s = (γ i s, g i s) := fun i s => by
    obtain rfl := Subsingleton.elim i 0
    refine Prod.ext ?_ (by simp [hC, hP, hZu, hg])
    refine Complex.ext ?_ ?_ <;> simp [hC, hP, hXu, hYu, hX, hy]
  have hH : Goldman.IsHeights γ g := by
    refine ⟨fun _ => hsh.comp (contDiff_id.sub contDiff_const), fun _ s => ?_,
      fun i t j t' heq hne he => ?_⟩
    · simp only [hg]
      rw [show s + 1 - t₀ = s - t₀ + 1 by ring]
      exact windingHeight_periodic l _
    · exact hne ((hcore.2 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1 i j t t'
        (by rw [hC0, hC0, heq, he]))
  obtain ⟨r, hr⟩ := hH.exists_isGap h
  refine ⟨g, r, hH, hr, (Spanning.mk_mem_iff_of_isCoreFamily S ?_ ha hcore _
    (isBandFamily_circleBand_ofSpace ho) (fun i s => ?_) fun i s => ?_).2 ?_⟩
  · simp [Complex.finrank_real_complex]
  · rw [hC0, Goldman.liftBands_apply, mul_zero, add_zero]
  · rw [circleBand_ofSpace_apply]
    refine Prod.ext ?_ (by simp [hC, hP, hZu])
    refine Complex.ext ?_ ?_ <;> simp [hC, hP, hXu, hYu]
  · rw [mk_circleBand_ofSpace ho]
    exact S.smul_mem _ hS

end SkeinStructure.UnknotEvaluation
