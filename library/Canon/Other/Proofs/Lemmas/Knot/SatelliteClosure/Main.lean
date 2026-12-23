import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlackboardFrame
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.ClosedAxis
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.FrameTransport
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.TorusWord
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.TubeCable
import Canon.Other.Proofs.Lemmas.Knot.Tube.Framing

/-!
# A cable of a closed braid is the closure of the satellite word

The `(p + q w, q)` cable, in a smooth Seifert framed tube, of a closed braid of writhe `w` is the
closure of the satellite of the braid word by the torus word of `(q, p)`: the tube is moved onto
the coordinates along the closed word, where its field turns `-w` times against the blackboard
field.

## Main results

* `Canon.CableFormula.isIsotopicUnoriented_satellite_of_cablePattern`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon

namespace CableFormula

open BraidWord StrandSystem SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A framing has one push-off linking number. -/
private lemma linking_unique {γ v : ℝ → E} {a b : ℤ} (ha : HasPushOffLinking γ v a)
    (hb : HasPushOffLinking γ v b) : a = b := by
  obtain ⟨ε, h₁, h₂⟩ := (ha.and hb).exists
  exact Int.cast_injective (h₁.symm.trans h₂)

/-- The circle pattern of a tube or of its flip finds the cable. -/
private lemma isIsotopicUnoriented_of_model {G : ℝ → ℂ → E} (hG : IsFrameMap G) {q : ℕ}
    (hq : 0 < q) {P : ℤ} (hP : IsCoprime P q) {K M : Link}
    (hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ L, IsPatternLink G q (circlePattern P) ε L →
      K.IsIsotopicUnoriented L)
    (h : IsPatternModel G q (circlePattern P) M ∨
      IsPatternModel (frameFlip G) q (circlePattern P) M) : K.IsIsotopicUnoriented M := by
  have hex : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ _u ∈ Icc (0 : ℝ) 1,
      ∃ L, IsPatternLink G q (circlePattern P) ε L :=
    (eventually_exists_isPatternLink (G := fun _ => G)
      (w := fun _ => circlePattern P) (hG.contDiff.comp contDiff_snd)
      ((contDiff_circlePattern P).comp contDiff_snd) (fun _ _ => hG)
      (fun _ _ => isSeparatedPattern_circlePattern hq hP) hq).filter_mono (nhdsGT_le_nhdsNE 0)
  rcases h with h | h
  · obtain ⟨ε, hε, hεK, hεM⟩ := (hex.and (hK.and h)).exists
    obtain ⟨L, hL⟩ := hε 0 (left_mem_Icc.2 zero_le_one)
    exact (hεK L hL).trans (hεM L hL).isIsotopicUnoriented
  · obtain ⟨ε, hε, hεK, hεM⟩ := (hex.and (hK.and h)).exists
    obtain ⟨L, e, hL⟩ := hε 0 (left_mem_Icc.2 zero_le_one)
    refine (hεK L ⟨e, hL⟩).trans ⟨fun _ => true, hεM _ ⟨e, funext fun t => ?_⟩⟩
    show L.curve (e 0) (-t) = frameFlip G (q * t) (ε • circlePattern P t)
    rw [hL]
    simp only [frameFlip]
    congr 1
    · ring
    · simp [circlePattern, ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat]

/-- The cable of a closed braid, its framing corrected by the writhe, is the closure of the
satellite word. -/
theorem isIsotopicUnoriented_satellite_of_cablePattern {m q p : ℕ} {w : BraidWord (m + 1)}
    (hw : w.closureDiagram.IsKnotDiagram) (hq : 2 ≤ q) (hp : Nat.Coprime p q)
    {τ : SolidTorus → SphereThree} (ho : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ)
    (hs : IsSmoothTube τ) {K K2 : Knot} (hK : tubeCore τ = K.1.sphereImage)
    (hiso : K.1.IsIsotopicUnoriented w.closedLink)
    (h2 : K2.1.sphereImage = τ '' cablePattern (p + q * w.closureDiagram.writhe) q) :
    K2.1.IsIsotopicUnoriented
      (toWord ((m + 1) * q) (satelliteLetters q (torusLetters q p) (natLetters w))).closedLink := by
  have hq₀ : 0 < q := by omega
  set P : ℤ := p + q * w.closureDiagram.writhe with hPdef
  have hP : IsCoprime P q := by
    rw [hPdef, mul_comm]
    exact (Nat.Coprime.isCoprime hp).add_mul_right_left _
  have hN : northPole ∉ tubeCore τ := by
    rw [hK]
    rintro ⟨x, -, hx⟩
    exact toSphereThree_ne_northPole x hx
  obtain ⟨f, ρ, hf, hfs, hfi, hfτ, hρ, hρf, hG⟩ :=
    exists_isFrameMap_tubeFrame_of_orientation hs ho hN
  set G := tubeFrame f ρ
  have hax : ∀ x, G x 0 = spaceLift f (x, 0) := fun x => by
    simp [G, tubeFrame, discCutoff_of_le hρ (show ‖(0 : ℂ)‖ ≤ ρ / 2 by simp; linarith)]
  obtain ⟨K₀, hK₀⟩ := hG.exists_axisKnot
  have hlink₀ : HasPushOffLinking (fun x => G x 0) (frameField G) 0 :=
    hK₀ ▸ hasPushOffLinking_frameField_tubeFrame hfs hf.injective hfi hρ hρf hS hfτ K₀
      (hK₀.trans (funext hax))
  -- the axis of the tube and the axis along the word
  have hcore : tubeCore τ = toSphereThree '' range K₀.curve := by
    have e : ∀ x, toSphereThree (K₀.curve x) = f (Circle.exp (2 * π * x), 0) := fun x => by
      rw [hK₀]
      simp only [hax]
      exact toSphereThree_ofSphereThree (hρf _ _ (by simpa using hρ))
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨_, ⟨θ / (2 * π), rfl⟩, ?_⟩
      rw [e, mul_div_cancel₀ θ Real.two_pi_pos.ne']
      simp [hfτ, SolidTorus.core]
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨Circle.exp (2 * π * t), by rw [e]; simp [hfτ, SolidTorus.core]⟩
  have h₀ : K₀.1.IsIsotopicUnoriented K.1 := by
    refine Link.isIsotopicUnoriented_of_range_eq (finCongr (K₀.2 : K₀.1.numComponents = 1).symm)
      (finCongr (K.2 : K.1.numComponents = 1).symm) ?_
    rw [Knot.curve_apply, Knot.curve_apply]
    refine toSphereThree_injective.image_injective ?_
    rw [← hcore, hK, Link.sphereImage, Knot.image_eq_range]
  have hn : 0 < m + 1 := m.succ_pos
  set W := closedSystem w
  have hi := minimalPeriod_track_perm hw (⟨0, hn⟩ : Fin (m + 1))
  have hGW : IsFrameMap (W.frameAlong ⟨0, hn⟩) := isFrameMap_frameAlong W hi
  set γ : ℝ → E := fun x => W.frameAlong ⟨0, hn⟩ x 0
  obtain ⟨K₁, hK₁⟩ := hGW.exists_axisKnot
  have h₁ : w.closedLink.IsIsotopic K₁.1 := by
    refine (W.isIsotopic_toLink_of_minimalPeriod hi
      (finCongr (K₁.2 : K₁.1.numComponents = 1).symm) fun t => ?_).symm
    rw [Knot.curve_apply, hK₁]
    simp [frameAlong, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  obtain ⟨r, e, ψ, g, H⟩ := h₀.trans (hiso.trans h₁.isIsotopicUnoriented)
  set i : Fin K₀.1.numComponents := finCongr (K₀.2 : K₀.1.numComponents = 1).symm 0
  -- the tube, run backwards if need be, moved onto the coordinates along the word
  obtain ⟨G₀, hG₀, hlinkG₀, hH, hfind⟩ : ∃ G₀, IsFrameMap G₀ ∧
      HasPushOffLinking (fun x => G₀ x 0) (frameField G₀) 0 ∧
      (∀ t, ψ.toFun 1 (G₀ t 0) = γ ((g i).toFun t)) ∧
      ∀ M, IsPatternModel G₀ q (circlePattern P) M → K2.1.IsIsotopicUnoriented M := by
    have hcable := eventually_isIsotopicUnoriented_tubeCable hf hfs hfi hq₀ hP hfτ hρ K2 h2
    have H' : ∀ t, ψ.toFun 1 (G (if r i then -t else t) 0) = γ ((g i).toFun t) := fun t => by
      have := H i t
      simp only [Link.reverseComponents, Knot.curve_apply, hK₀, hK₁] at this
      cases hr : r i <;> simp only [hr, if_true, Bool.false_eq_true, if_false] at this ⊢ <;>
        exact this
    cases hr : r i
    · exact ⟨G, hG, hlink₀, fun t => by simpa [hr] using H' t,
        fun M hM => isIsotopicUnoriented_of_model hG hq₀ hP hcable (.inl hM)⟩
    · exact ⟨frameFlip G, hG.flip, hG.hasPushOffLinking_flip hlink₀,
        fun t => by simpa [hr, frameFlip] using H' t,
        fun M hM => isIsotopicUnoriented_of_model hG hq₀ hP hcable (.inr hM)⟩
  obtain ⟨G₁, hG₁, hax₁, hlink₁, hmod₁⟩ := hG₀.exists_transport ψ (g i) hH hlinkG₀
  -- the turns of the field against the blackboard field
  have hγ : IsShadowImmersed γ := W.isShadowImmersed_frameAlong hi
  have hinj : ∀ x x', γ x = γ x' → ∃ k : ℤ, x' = x + k := hGW.injective_axis
  have hv : IsFraming γ (frameField G₁) := hax₁ ▸ hG₁.isFraming_frameField
  obtain ⟨k, hk⟩ := hγ.exists_areFramingsHomotopic_turnedField hv
  have hhom := hk (fun t => k * (2 * π) * t) (contDiff_const.mul contDiff_id) fun t => by ring
  obtain ⟨t₀, ht₀⟩ := w.exists_simple_parameter_frameAlong hw hn
  obtain ⟨c, hc⟩ := hγ.exists_hasPushOffLinking_turned hinj ht₀
  have hturn₀ : (turnedField γ fun t => (0 : ℤ) * (2 * π) * t) = blackboardField γ := by
    funext t
    simp [turnedField, normalField]
  have hwr : c = w.closureDiagram.writhe := by
    have := hc 0
    rw [hturn₀, add_zero] at this
    exact linking_unique this (w.hasPushOffLinking_frameAlong hw hn)
  have hk0 : c + k = 0 := by
    obtain ⟨V, hVs, hVf, hV0, hV1⟩ := hhom
    have h := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := V)
      (hγ.smooth.comp contDiff_snd) hVs (fun _ => hγ.periodic) (fun _ => hinj)
      (fun _ => deriv_ne_zero_of_isShadowImmersed hγ) hVf (k := 0) (by rw [hV0]; exact hlink₁)
    rw [hV1] at h
    exact linking_unique (hc k) h
  refine hfind _ (hmod₁ hq₀ (contDiff_circlePattern P) (isSeparatedPattern_circlePattern hq₀ hP) ?_)
  rw [isPatternModel_circlePattern_iff hγ hinj hG₁ hax₁ hhom hq₀ hP,
    show P + k * q = (p : ℤ) by rw [hPdef, ← hwr]; linear_combination (q : ℤ) * hk0,
    ← W.isPatternModel_frameAlong_iff hi hγ hq₀ (contDiff_circlePattern p)
      (isSeparatedPattern_circlePattern hq₀ hp.isCoprime)]
  exact isPatternModel_torusSatellite hq hp w hw hn

end CableFormula

end Canon
