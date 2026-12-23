import Canon.Lemmas.Manifold3.AxisGerm.Proofs.Bounded
import Canon.Lemmas.Manifold3.AxisGerm.Proofs.Squeeze
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Exists
import Canon.Lemmas.Topology.SupportedIsotopy

/-!
# Homeomorphisms of space near a line that they fix

An embedding of a neighbourhood of `0` in `ℂ × ℝ` that fixes the points of the axis is near `0` the
identity or a reflection, after an isotopy of small support that fixes the axis.

Route: read in a small ball the germ is that of a bounded homeomorphism (`exists_bounded`), which is
cut off (`exists_compactSupport_eqOn`); the isotopy is Alexander's.

## Main results

* `Manifold3.exists_isotopy_straighten_axis`
-/

open Set Metric Topology Filter
open scoped ComplexConjugate

namespace Manifold3

open AxisGerm

/-- **Two tubes of a line.**  An embedding that fixes the points of the axis is near `0` the
identity or the reflection `(z, x) ↦ (conj z, x)`, after an isotopy that fixes the axis and rests
outside a given neighbourhood of `0`. -/
theorem exists_isotopy_straighten_axis {h : ℂ × ℝ → ℂ × ℝ} {O V : Set (ℂ × ℝ)} (hO : O ∈ 𝓝 0)
    (hc : ContinuousOn h O) (hi : InjOn h O) (hax : ∀ x : ℝ, (0, x) ∈ O → h (0, x) = (0, x))
    (hV : V ∈ 𝓝 0) :
    ∃ Φ : DecompositionSpace.SupportedIsotopy (ℂ × ℝ) V,
      (∀ t x, Φ.slice t (0, x) = (0, x)) ∧
      ((∀ᶠ p in 𝓝 0, Φ.slice 1 (h p) = p) ∨
        ∀ᶠ p in 𝓝 0, Φ.slice 1 (h p) = (conj p.1, p.2)) := by
  obtain ⟨f, hfs, rfl⟩ :=
    FurtherProofs.TautFoliation.exists_openPartialHomeomorph_coe_eq rfl isOpen_interior
      (hc.mono interior_subset) (hi.mono interior_subset)
  obtain ⟨r, hr, hrV⟩ := nhds_basis_ball.mem_iff.1
    (inter_mem hV (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hO)))
  -- the germ read in the ball of radius `r`
  let ι := OpenPartialHomeomorph.univBall (0 : ℂ × ℝ) r
  have hιs : ι.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hιt : ι.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hι : ∀ p, ι p = (r / √(1 + ‖p‖ ^ 2)) • p := univBall_zero_apply hr
  have hιb : ∀ p, ι p ∈ ball (0 : ℂ × ℝ) r := fun p => hιt ▸ ι.map_source (hιs ▸ mem_univ p)
  have hfax : ∀ p : ℂ × ℝ, p ∈ ball (0 : ℂ × ℝ) r → p.1 = 0 → f p = p := fun p hp h0 => by
    have e : p = (0, p.2) := Prod.ext h0 rfl
    rw [e] at hp ⊢
    exact hax _ (interior_subset (hrV hp).2)
  let g := ι.trans (f.trans ι.symm)
  have hg : ∀ t : ℝ, ((0 : ℂ), t) ∈ g.source ∧ g (0, t) = (0, t) := fun t => by
    have e : f (ι (0, t)) = ι (0, t) := hfax _ (hιb _) (by simp [hι])
    have h1 : ((0 : ℂ), t) ∈ ι.source := hιs.symm ▸ mem_univ _
    refine ⟨⟨h1, ?_, ?_⟩, ?_⟩
    · show ι (0, t) ∈ f.source
      rw [hfs]
      exact (hrV (hιb _)).2
    · show f (ι (0, t)) ∈ ι.target
      rw [e, hιt]
      exact hιb _
    · show ι.symm (f (ι (0, t))) = _
      rw [e, ι.left_inv h1]
  obtain ⟨H, C, c, hH, hHC, hH0, hHg⟩ := exists_bounded g fun t _ => hg t
  obtain ⟨Ω, R, hΩ, hΩH, hΩ0⟩ := exists_compactSupport_eqOn hH hHC 1
  obtain ⟨T, hT, hTid⟩ := Canon.exists_homeomorph_extend (ι.isOpenEmbedding hιs) Ω
    (isCompact_closedBall 0 R) fun p hp => hΩ p (not_le.1 fun h => hp (mem_closedBall_zero_iff.2 h))
  have hT1 : ∀ p ∉ ball (0 : ℂ × ℝ) r, T p = p := fun p hp => hTid p fun ⟨q, _, e⟩ =>
    hp (e ▸ hιb q)
  have hT0 : ∀ t : ℝ, T (0, t) = (0, t) := fun t => by
    by_cases ht : ((0 : ℂ), t) ∈ ball (0 : ℂ × ℝ) r
    · have e := ι.right_inv (hιt ▸ ht)
      have h0 : (ι.symm (0, t)).1 = 0 := by
        have h1 := congrArg Prod.fst e
        rw [hι, Prod.smul_fst] at h1
        exact (smul_eq_zero.1 h1).resolve_left (by positivity)
      have e' : ι.symm (0, t) = (0, (ι.symm (0, t)).2) := Prod.ext h0 rfl
      calc T (0, t) = T (ι (ι.symm (0, t))) := by rw [e]
        _ = ι (Ω (ι.symm (0, t))) := hT _
        _ = ι (ι.symm (0, t)) := by rw [e', hΩ0 hH0]
        _ = (0, t) := e
    · exact hT1 _ ht
  have hTf : ∀ᶠ p in 𝓝 0, T (mirror c p) = f p := by
    have h0 : (0 : ℂ × ℝ) ∈ ball 0 r := mem_ball_self hr
    have hs : Tendsto ι.symm (𝓝 0) (𝓝 0) := by
      have h := (ι.symm.continuousAt (x := 0) (show (0 : ℂ × ℝ) ∈ ι.target from hιt ▸ h0)).tendsto
      rwa [OpenPartialHomeomorph.univBall_symm_apply_center] at h
    have hf : Tendsto (mirror c) (𝓝 0) (𝓝 0) := by
      have h := (mirror c).continuous.tendsto 0
      rwa [show mirror c 0 = 0 from
        Prod.ext (map_zero (Canon.CoreStraightening.signConj c)) rfl] at h
    have hf0 : Tendsto f (𝓝 0) (𝓝 0) := by
      have h := (f.continuousAt (x := 0) (hfs ▸ (hrV h0).2)).tendsto
      rwa [hfax 0 h0 rfl] at h
    filter_upwards [isOpen_ball.mem_nhds h0, hf0.eventually (isOpen_ball.mem_nhds h0),
      (hf.comp hs).eventually hHg, (hf.comp hs).eventually (closedBall_mem_nhds 0 one_pos)]
      with p hp hfp hpH hp1
    set q := ι.symm p
    have e : ι q = p := ι.right_inv (hιt ▸ hp)
    have hn : ‖mirror c q‖ = ‖q‖ :=
      congrArg (max · ‖q.2‖) (Canon.CoreStraightening.norm_signConj c q.1)
    have e' : mirror c p = ι (mirror c q) := by
      rw [← e, hι, hι, hn]
      exact Prod.ext (map_smul (Canon.CoreStraightening.signConj c) _ _) rfl
    have h1 : |(mirror c q).2| ≤ 1 :=
      (norm_snd_le (mirror c q)).trans (by simpa using hp1)
    rw [e', hT, hΩH _ h1, show H (mirror c q) = _ from hpH]
    show ι (ι.symm (f (ι (mirror c (mirror c q))))) = f p
    rw [mirror_mirror, e, ι.right_inv (hιt ▸ hfp)]
  -- the isotopy
  obtain ⟨Φ, hΦ⟩ := SmoothUniqueness.exists_supportedIsotopy_smul
    ((convex_ball (0 : ℂ × ℝ) r).starConvex (mem_ball_self hr)) isBounded_ball T.symm
    fun p hp => T.symm_apply_eq.2 (hT1 p hp).symm
  have hΦ1 : ∀ᶠ p in 𝓝 0, Φ.slice 1 (f p) = mirror c p := by
    filter_upwards [hTf] with p hp
    rw [hΦ 1 (by simp), ← hp]
    simp
  refine ⟨SmoothUniqueness.supportedIsotopyMono Φ fun p hp => (hrV hp).1, fun t x => ?_, ?_⟩
  · show Φ.slice t (0, x) = (0, x)
    rcases eq_or_ne t 0 with rfl | ht
    · exact Φ.slice_zero _
    · have ht' : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
      have e : (t : ℝ)⁻¹ • ((0 : ℂ), x) = (0, (t : ℝ)⁻¹ * x) := Prod.ext (smul_zero _) rfl
      rw [hΦ t ht', e, T.symm_apply_eq.2 (hT0 _).symm, ← e, smul_inv_smul₀ ht']
  · by_cases h1 : c = 1
    · refine .inl (hΦ1.mono fun p hp => hp.trans (Prod.ext ?_ rfl))
      simp [mirror_apply, Canon.CoreStraightening.signConj, h1]
    · refine .inr (hΦ1.mono fun p hp => hp.trans (Prod.ext ?_ rfl))
      simp [mirror_apply, Canon.CoreStraightening.signConj, h1]

end Manifold3
