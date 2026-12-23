/-
The Kauffman bracket of threadings along the blackboard bands of a link diagram.
-/
import Canon.Lemmas.Diagram.CableFamilyLink
import Canon.Lemmas.Skein.Bracket.Functional
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.ThreadFramedCurve
import Canon.LinkPoly.MultiBracket

/-!
# Blackboard bands and the multi-bracket of a diagram

Let an oriented code be placed on the projection of a link in `ℝ³`, and frame the link by its
horizontal normals.  The Kauffman bracket of a cable of this framed link is the state sum of the
same cable of the code, and so the bracket of the threading of polynomials along the framed link
is the multi-bracket of the code.

## Main results

* `Skein.bracket_mk_cable_horizontalFramed`: the cables.
* `Skein.bracket_thread_horizontalFramed`: the threadings.
-/

open scoped Manifold ContDiff
open Diagram Polynomial

noncomputable section

namespace Skein

open KauffmanSphere

variable {R : Type*} [CommRing R] {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {L : Knot.Link 𝓘(ℝ, E3) E3 n}

/-- The centre of each of the parallel strips lies in `[-1, 1]`. -/
theorem abs_stripCentre_le_one {k j : ℕ} (hj : j < k) : |stripCentre k j| ≤ 1 :=
  abs_le_one_of_strip hj (by simpa using (stripWidth_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)).le)

/-- The sub-band of the `i`-th band that is the `j`-th parallel copy in a cable, in formulas. -/
theorem cableBands_bandOfWidth_apply (K : Knot.FramedLink E3 n) (w : ℝ) (k : Fin n → ℕ)
    (l : Fin (∑ i, k i)) (s t : ℝ) :
    cableBands (K.bandOfWidth w) k l (s, t) =
      K.toFun (finSigmaFinEquiv.symm l).1 (2 * Real.pi * s) +
        (w * (stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 +
            stripWidth (k (finSigmaFinEquiv.symm l).1) * t)) •
          K.framing (finSigmaFinEquiv.symm l).1 (2 * Real.pi * s) := by
  simp only [cableBands, subBandFamily, subBand, widthAffine, Knot.FramedLink.bandOfWidth]
  congr 3
  ring

/-- **The bracket of a cable of a link with its horizontal normals.**  It is the state sum of the
same cable of a code of its diagram. -/
theorem bracket_mk_cable_horizontalFramed (A : Rˣ) (hP : P.IsMarking o D comp par)
    {e : P.Component ≃ Fin n} (he : ∀ d, e (P.componentOf d) = comp d)
    (hD : D.IsProjectionOf L) (m : Fin n → ℕ) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, E3) ((horizontalFramed L hD.deriv_horizontal).bandOfWidth w)) :
    SkeinModule.bracket A (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable 𝓘(ℝ, E3) ((horizontalFramed L hD.deriv_horizontal).bandOfWidth w) m)) =
      LinkPoly.bracketAt A (P.cable fun c => m (e c)) := by
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable (fun c => m (e c)) o
  obtain ⟨ε₀, hε₀, hcab⟩ := hP.exists_pos_presents_cable he hD (fun c => m (e c)) hoE
  set H₀ := horizontalFramed L hD.deriv_horizontal with hH₀
  set w' := min w ε₀ with hw'def
  have hw' : 0 < w' := lt_min hw hε₀
  have hb' := H₀.isBandFamily_bandOfWidth_of_le hw' (min_le_left _ _) hb
  rw [← thread_X_pow, H₀.thread_bandOfWidth_eq _ _ hw hw' hb hb', thread_X_pow]
  set b := cableBands (H₀.bandOfWidth w') m with hbdef
  have hbb : IsBandFamily 𝓘(ℝ, E3) b := hb'.cableBands m
  set K := Knot.FramedLink.ofBands b hbb with hKdef
  set own : Fin (∑ i, m i) → Fin n := fun l => (finSigmaFinEquiv.symm l).1 with hown
  set num : Fin (∑ i, m i) → ℕ := fun l => ((finSigmaFinEquiv.symm l).2 : ℕ) with hnumdef
  set lev : Fin (∑ i, m i) → ℝ := fun l => w' * stripCentre (m (own l)) (num l) with hlevdef
  have hnum : ∀ l, num l < m (own l) := fun l => (finSigmaFinEquiv.symm l).2.isLt
  have hC : ∀ l t, K.toFun l t = L (own l) t + lev l • leftNormal (deriv (L (own l)) t) := by
    intro l t
    rw [hKdef, Knot.FramedLink.ofBands_toFun, hbdef, cableBands_bandOfWidth_apply, mul_zero,
      add_zero, show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
    rfl
  obtain ⟨Dk, hpres, hproj, hpos⟩ := hcab own num lev
    (fun l => by rw [Equiv.apply_symm_apply]; exact hnum l)
    (fun i j hj => ⟨finSigmaFinEquiv ⟨i, j, by rwa [Equiv.apply_symm_apply] at hj⟩,
      congrArg (fun z : Σ i, Fin (m i) => z.1) (finSigmaFinEquiv.symm_apply_apply _),
      congrArg (fun z : Σ i, Fin (m i) => (z.2 : ℕ)) (finSigmaFinEquiv.symm_apply_apply _)⟩)
    (fun a c h1 h2 => by
      apply finSigmaFinEquiv.symm.injective
      exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg m h1)).2 h2))
    (fun l => by
      rw [hlevdef, abs_mul, abs_of_pos hw']
      exact (mul_le_of_le_one_right hw'.le (abs_stripCentre_le_one (hnum l))).trans
        (min_le_right _ _))
    (fun a c h1 h2 => by
      simp only [hlevdef, h1]
      have hk : 0 < m (own c) := Nat.lt_of_le_of_lt (Nat.zero_le _) (hnum c)
      exact mul_lt_mul_of_pos_left
        (by linarith [stripCentre_add_lt_sub hk h2, stripWidth_pos hk]) hw')
    K.toLink hC
  set H := horizontalFramed K.toLink hproj.deriv_horizontal with hHdef
  -- the field of the sub-bands is the horizontal normal of the component
  have hKf : ∀ l t, K.framing l t =
      (w' * stripWidth (m (own l))) • leftNormal (deriv (L (own l)) t) := by
    intro l t
    have hd := ((contMDiff_iff_contDiff.1 (hbb.1 l)).differentiable (by simp)).differentiableAt
      (x := (t / (2 * Real.pi), (0 : ℝ)))
    have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (t / (2 * Real.pi))).prodMk (hasDerivAt_id (0 : ℝ)))
    have e : b l ∘ Prod.mk (t / (2 * Real.pi)) = fun x =>
        L (own l) t + (lev l + (w' * stripWidth (m (own l))) * x) •
          leftNormal (deriv (L (own l)) t) := by
      funext x
      rw [Function.comp_apply, hbdef, cableBands_bandOfWidth_apply,
        show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
      simp only [hlevdef, hH₀, horizontalFramed_framing]
      congr 2
      ring
    rw [e] at h1
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul (w' * stripWidth (m (own l)))).const_add
      (lev l)).smul_const (leftNormal (deriv (L (own l)) t))).const_add (L (own l) t)
    rw [hKdef, Knot.FramedLink.ofBands_framing, h1.unique h2, mul_one]
  -- from this field to the horizontal normal of the push-off
  have hiso : K.IsotopicB H := by
    let G : ℝ → Knot.FramedLink E3 (∑ i, m i) := fun u =>
      { toLink := K.toLink
        framing := fun l t => (1 - Real.smoothTransition u) • K.framing l t +
          Real.smoothTransition u • H.framing l t
        contDiff_framing' := fun l =>
          ((K.contDiff_framing' l).const_smul _).add ((H.contDiff_framing' l).const_smul _)
        periodic_framing' := fun l t => by
          simp only [K.periodic_framing' l t, H.periodic_framing' l t]
        not_tangent' := fun l t c heq => by
          rw [hKf, hHdef, horizontalFramed_framing, smul_smul] at heq
          set a := (1 - Real.smoothTransition u) * (w' * stripWidth (m (own l))) with ha
          obtain ⟨v0, v1⟩ := hproj.deriv_apply l t
          obtain ⟨g0, g1⟩ := hD.deriv_apply (own l) t
          have e0 := congrArg (fun v : E3 => v 0) heq
          have e1 := congrArg (fun v : E3 => v 1) heq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, leftNormal_apply_zero,
            leftNormal_apply_one] at e0 e1
          have hp := hpos l t
          simp only [planeDet, quarter_apply_zero, quarter_apply_one, ← v0, ← v1, ← g0, ← g1] at hp
          have key : a * (deriv (K.toFun l) t 0 * deriv (L (own l)) t 0 -
              deriv (K.toFun l) t 1 * -deriv (L (own l)) t 1) +
              Real.smoothTransition u *
                (deriv (K.toFun l) t 0 ^ 2 + deriv (K.toFun l) t 1 ^ 2) = 0 := by
            linear_combination (deriv (K.toFun l) t 0) * e1 - (deriv (K.toFun l) t 1) * e0
          have hsq : 0 < deriv (K.toFun l) t 0 ^ 2 + deriv (K.toFun l) t 1 ^ 2 := by
            rcases hproj.deriv_horizontal l t with h | h
            · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
            · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
          have hW : 0 < w' * stripWidth (m (own l)) :=
            mul_pos hw' (stripWidth_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (hnum l)))
          rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
          · rw [← h0, zero_mul, add_zero, ha, ← h0, sub_zero, one_mul] at key
            nlinarith [mul_pos hW hp]
          · have h1 : 0 ≤ a :=
              mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one u)) hW.le
            nlinarith [mul_nonneg h1 hp.le, mul_pos h0 hsq] }
    refine ⟨G, fun l => (K.toLink.contDiff l).comp contDiff_snd, fun l => ?_, ?_, ?_⟩
    · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
        ((K.contDiff_framing' l).comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          ((H.contDiff_framing' l).comp contDiff_snd))
    · simp only [G, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    · simp only [G, Real.smoothTransition.one, sub_self, zero_smul, one_smul, zero_add]
      rfl
  obtain ⟨ε₁, hε₁, hfam₁⟩ := K.exists_pos_isBandFamily
  obtain ⟨ε₂, hε₂, hfam₂⟩ := H.exists_pos_isBandFamily
  have h1 := hfam₁ ε₁ hε₁ le_rfl
  have h2 := hfam₂ ε₂ hε₂ le_rfl
  rw [← thread_X (Manifold.Orientation.euclidean 3) A hbb _
      (coe_cable_eq_bandSet_cableBands hb' m),
    ← Knot.FramedLink.thread_bandOfWidth_ofBands _ A b hbb hε₁ h1,
    hiso.thread_bandOfWidth_eq _ A hε₁ hε₂ h1 h2,
    thread_X _ A h2 (H.bandLink ε₂ h2) (H.coe_bandLink ε₂ h2), SkeinModule.bracket_mk]
  have hcode : IsCode (H.bandLink ε₂ h2) (P.cable fun c => m (e c)) := by
    refine ⟨_, H.bandOfWidth ε₂, h2, oE, H.coe_bandLink ε₂ h2, ?_⟩
    have hcore : coreLink (H.bandOfWidth ε₂) h2 = K.toLink := Knot.Link.ext fun l t => by
      rw [coreLink_apply, Knot.FramedLink.bandOfWidth_zero_right,
        show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
      rfl
    rw [hcore]
    exact ⟨Dk, hpres, hproj.isDiagramOf⟩
  rw [FramedLink.bracket_eq_of_isCode A hcode,
    H.framing_bandLink_of_horizontal hproj (fun l t => ⟨rfl, inner_leftNormal_self _⟩) hpres h2
      hε₂, sub_self, zpow_zero, Units.val_one, one_mul]

/-- **The multi-bracket is the bracket of a threading.**  Threading polynomials along a link with
its horizontal normals and taking the Kauffman bracket gives the multi-bracket of a code of its
diagram, with the polynomials matched to the components of the code. -/
theorem bracket_thread_horizontalFramed (A : Rˣ) (hP : P.IsMarking o D comp par)
    {e : P.Component ≃ Fin n} (he : ∀ d, e (P.componentOf d) = comp d)
    (hD : D.IsProjectionOf L) (q : Fin n → R[X]) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, E3) ((horizontalFramed L hD.deriv_horizontal).bandOfWidth w)) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A q
        ((horizontalFramed L hD.deriv_horizontal).bandOfWidth w)) =
      LinkPoly.multiBracketAt A P fun c => q (e c) := by
  rw [map_thread, threadSum, LinkPoly.multiBracketAt]
  refine Finset.sum_bij' (fun k _ c => k (e c)) (fun k _ i => k (e.symm i))
    (fun k hk => ?_) (fun k hk => ?_) (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · exact Fintype.mem_piFinset.2 fun c => Fintype.mem_piFinset.1 hk (e c)
  · exact Fintype.mem_piFinset.2 fun i => by simpa using Fintype.mem_piFinset.1 hk (e.symm i)
  · funext i
    simp
  · funext c
    simp
  · rw [bracket_mk_cable_horizontalFramed A hP he hD k hw hb, smul_eq_mul,
      ← e.prod_comp fun i => (q i).coeff (k i)]

end Skein

end
