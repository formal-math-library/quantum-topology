/-
The resolutions of two standard strands in a puncture ball are links.
-/
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYang.Quantum.StrandPair

/-!
# Resolutions in a given puncture ball

A puncture ball agrees on the standard ball with an axis ball which is injective on all of space.
So two standard strands of a link in a puncture ball have affine parameters in the squashed ball,
and the links with the resolutions in their place exist.

## Main statements

* `Skein.RogerYang.Quantum.exists_isAxisBall_eqOn`: the axis ball of a puncture ball.
* `Skein.RogerYang.Quantum.exists_isAxisTriple`, `exists_isBallTriple`: the resolutions exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- **A puncture ball as an axis ball.**  A puncture ball agrees on the standard ball with an axis
ball. -/
theorem exists_isAxisBall_eqOn (hV : V.Finite) (hφ : IsPunctureBall o V v φ) :
    ∃ φ', IsAxisBall o V v φ' ∧ EqOn φ' φ standardBall := by
  obtain ⟨hball, ψ, h, hmono, hψ, hval, hiff⟩ := hφ
  have hc : Continuous φ := hball.1.continuous
  have hloc := isLocalDiffeomorph_of_preserves hball.1 hball.2.1
  have hK : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨U, hU, hKU, hinj⟩ := hball.2.2.exists_isOpen_superset hK
    (fun p _ => hc.continuousAt) fun p _ => by
      obtain ⟨e, he, heq⟩ := hloc p
      exact ⟨e.source, e.open_source.mem_nhds he, e.toPartialEquiv.injOn.congr heq.symm⟩
  set axis : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => !₂[0, 0, p 2]
  have hax : Continuous axis := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hv : v ∈ V := by
    have := (hiff 0 fun k => by simp).2 ⟨rfl, rfl⟩
    rwa [hval, show ((0 : EuclideanSpace ℝ (Fin 3)) 0, (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ((0, 0) : ℝ × ℝ) from rfl, hψ] at this
  have hfst : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = 0 → p 1 = 0 → (φ p).1 = v := fun p h0 h1 => by
    simp [hval, h0, h1, hψ]
  -- near the standard ball the ball meets no other line over a puncture
  set W := U ∩ ((fun p => (φ p).1) ⁻¹' Vᶜ ∪ axis ⁻¹' U ∩ (fun p => (φ p).1) ⁻¹' (V \ {v})ᶜ)
  have hW : IsOpen W := hU.inter ((hV.isClosed.isOpen_compl.preimage hc.fst).union
    ((hU.preimage hax).inter (hV.sdiff.isClosed.isOpen_compl.preimage hc.fst)))
  have hKW : standardBall ⊆ W := fun p hp => by
    refine ⟨hKU hp, ?_⟩
    by_cases hpV : (φ p).1 ∈ V
    · obtain ⟨h0, h1⟩ := (hiff p hp).1 hpV
      exact Or.inr ⟨hKU fun k => by fin_cases k <;> simp [axis, hp 2],
        fun hn => hn.2 (hfst p h0 h1)⟩
    · exact Or.inl hpV
  have hWiff : ∀ p ∈ W, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0 := by
    rintro p ⟨hpU, hp⟩
    refine ⟨fun hpV => ?_, fun hp0 => hfst p hp0.1 hp0.2 ▸ hv⟩
    obtain ⟨ha, hn⟩ := hp.resolve_left (not_not.2 hpV)
    have e : (φ p).1 = v := by_contra fun hne => hn ⟨hpV, hne⟩
    have e' : p = axis p := hinj hpU ha (Prod.ext (e.trans (hfst _ rfl rfl).symm)
      (by simp [hval, axis]))
    rw [e']
    exact ⟨rfl, rfl⟩
  -- squeeze all of space into a slightly larger cube
  have hev : ∀ᶠ t : ℝ in 𝓝 1, ∀ p ∈ standardBall, t • p ∈ W := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    exact continuous_fst.smul continuous_snd |>.continuousAt.preimage_mem_nhds
      (hW.mem_nhds (by simpa using hKW hp))
  obtain ⟨d, hd, hdW⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ p, ballCompress d p ∈ W := fun p => by
    set q := ballCompress d p
    have hq : ∀ k, |q k| ≤ 3 + d := fun k => (abs_ballCompress_lt hd p k).le
    have hd3 : 0 < 1 + d / 3 := by linarith
    have := hdW (y := 1 + d / 3) (by simp [abs_of_pos hd]; linarith)
      ((1 + d / 3)⁻¹ • q) fun k => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hd3, inv_mul_le_iff₀ hd3]
        linarith [hq k]
    rwa [smul_inv_smul₀ hd3.ne'] at this
  have hcmono : StrictMono (compressLine d) := strictMono_of_deriv_pos (deriv_compressLine_pos hd)
  have hc0 : compressLine d 0 = 0 := compressLine_of_abs_le hd (by norm_num)
  have hcinj : Function.Injective (ballCompress d) := fun p q e => by
    ext k
    exact hcmono.injective (by rw [← ballCompress_apply, e, ballCompress_apply])
  have hczero : ∀ t, compressLine d t = 0 ↔ t = 0 := fun t => by
    conv_lhs => rw [← hc0]
    exact hcmono.injective.eq_iff
  have hinj' : Function.Injective (φ ∘ ballCompress d) := fun p q e =>
    hcinj (hinj (hmem p).1 (hmem q).1 e)
  refine ⟨φ ∘ ballCompress d,
    ⟨⟨hball.1.comp (contDiff_ballCompress d).contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := ballCompress d) (g := φ)
        (hball.2.1 _) (preserves_ballCompress hd x) (hball.1.mdifferentiableAt (by simp))
        ((contDiff_ballCompress d).contMDiff.mdifferentiableAt (by simp)),
      hinj'.injOn⟩, hinj', fun p => ?_, fun z => ?_, fun z z' hz => ?_,
      fun q => ψ (compressLine d q.1, compressLine d q.2), h ∘ compressLine d, fun p _ => ?_⟩,
    fun p hp => by simp [ballCompress_of_mem_standardBall hd hp]⟩
  · rw [Function.comp_apply, hWiff _ (hmem p)]
    simp [hczero]
  · exact hfst _ (by simp [hc0]) (by simp [hc0])
  · simpa [hval] using hmono (hcmono hz)
  · simp [hval]

/-- **Resolutions exist in an axis ball.**  Two standard strands of a link in an axis ball have
resolutions in that ball. -/
theorem exists_isAxisTriple (hφ : IsAxisBall o V v φ) {L : Link V}
    (hset : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    ∃ Ll Lr, IsAxisTriple o v φ L Ll Lr := by
  obtain ⟨n, m, c, a, j₁, j₂, c₁, c₂, hc, hpair⟩ := exists_isStrandPair_squash hφ hset
  have key : ∀ e : ℝ, |e| = 1 → ∃ K : Link V,
      K.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall) ∧
        L.1 \ φ '' standardBall = K.1 \ φ '' standardBall := by
    intro e he
    obtain ⟨n', m', c', a', hP, -, hs, -⟩ := hpair.exists_isLinkParam_band (isInnerBand_resBand he)
    rw [← hc, ← join_squash_eq hφ.injective hset (isInnerBand_resBand he) fun p hp => ?_,
      ← punctureResolution_inter_standardBall he] at hs
    · refine ⟨⟨_, n', m', c', a', hP, rfl⟩, ?_, ?_⟩ <;> simp only [hs]
      · rw [union_inter_distrib_right, disjoint_sdiff_left.inter_eq, empty_union,
          inter_eq_left.2 (image_mono inter_subset_right)]
      · rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 (image_mono inter_subset_right),
          union_empty]
    · refine ⟨(abs_le.2 hp.1).trans (by norm_num), ?_⟩
      have h₁ : |hill p.1| ≤ 1 := by
        rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simp [resBand, abs_mul, he]
      linarith
  obtain ⟨Ll, hl, hdl⟩ := key 1 abs_one
  obtain ⟨Lr, hr, hdr⟩ := key (-1) (by simp)
  exact ⟨Ll, Lr, hφ, hset, hl, hr, hdl, hdr⟩

/-- **Resolutions exist.**  Two standard strands of a link in a puncture ball have resolutions in
that ball. -/
theorem exists_isBallTriple (hV : V.Finite) (hφ : IsPunctureBall o V v φ) {L : Link V}
    (hL : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    ∃ Ll Lr, IsBallTriple o v φ L Ll Lr := by
  obtain ⟨φ', hφ', heq⟩ := exists_isAxisBall_eqOn hV hφ
  have himg : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ standardBall → φ '' S = φ' '' S :=
    fun hS => image_congr fun p hp => (heq (hS hp)).symm
  obtain ⟨Ll, Lr, -, -, hl, hr, hdl, hdr⟩ := exists_isAxisTriple hφ'
    (by rw [← himg subset_rfl, ← himg inter_subset_right, hL])
  simp only [← himg subset_rfl, ← himg inter_subset_right] at hl hr hdl hdr
  exact ⟨Ll, Lr, hφ, hL, hl, hr, hdl, hdr⟩

end Skein.RogerYang.Quantum
