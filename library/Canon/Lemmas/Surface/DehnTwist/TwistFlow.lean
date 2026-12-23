/-
The flow from the twist of a collar of a band to the identity.
-/
import Canon.Lemmas.Surface.BandAnnulus

/-!
# The flow from the twist of a collar to the identity

Let `τ` be a band of an oriented Hausdorff surface, with centre line `β s = τ (s, 0)`.  The
twist of the collar `τ (ℝ × [-1, 0])` of the centre line is joined to the identity by a family
of maps `K a`, `a ∈ ℝ`, which is continuous off the centre line: it turns the circle of the
collar at the height `t` by the profile of the twist times `1 - a`.  Near the centre line it is
the identity above and the rotation of the band by `a` turns below.

## Main statements

* `Surface.AnnulusExtension.continuousAt_extend_joint`,
  `Surface.AnnulusExtension.continuousAt_extend_joint_of_notMem_image`: continuity of a family
  of maps extended by the identity, at the image of an interior point and off the image of a
  compact set which contains the supports.
* `Surface.AnnulusExtension.exists_twistFlow`: the twist of the collar, or its inverse, with the
  flow to the identity and the rotations of the band.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface.AnnulusExtension

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Continuity of the extension, in a parameter and the point together, at the image of an
interior point at which the differential of `e` is invertible: there the maps `Φ τ` of `N`,
which depend continuously on `τ`, are read through a local inverse of `e`. -/
theorem continuousAt_extend_joint {e : N → S} (he : Injective e) (hsm : ContMDiff J I ∞ e)
    {Φ : ℝ → N → N} (hΦ : Continuous fun q : ℝ × N => Φ q.1 q.2) {p : N}
    (hp : J.IsInteriorPoint p) (hbij : Bijective (mfderiv J I e p)) (a : ℝ) :
    ContinuousAt (fun q : ℝ × S => extend e (Φ q.1) q.2) (a, e p) := by
  have hloc : IsLocalDiffeomorphAt J I ∞ e p :=
    isLocalDiffeomorphAt_of_isInteriorPoint hsm hp hbij
  have hopen : IsOpen {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
    hloc.localInverse.open_source.preimage continuous_snd
  have hmem : ((a, e p) : ℝ × S) ∈ {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
    hloc.localInverse_mem_source
  have h1 : ContinuousOn (fun r : ℝ × S => hloc.localInverse r.2)
      {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
    hloc.localInverse_contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun r hr => hr
  have h2 : ContinuousOn (fun r : ℝ × S => e (Φ r.1 (hloc.localInverse r.2)))
      {r : ℝ × S | r.2 ∈ hloc.localInverse.source} :=
    hsm.continuous.comp_continuousOn
      (hΦ.comp_continuousOn (continuous_fst.continuousOn.prodMk h1))
  refine (h2.continuousAt (hopen.mem_nhds hmem)).congr ?_
  filter_upwards [hopen.mem_nhds hmem] with r hr
  have h3 : e (hloc.localInverse r.2) = r.2 := hloc.localInverse_right_inv hr
  change e (Φ r.1 (hloc.localInverse r.2)) = extend e (Φ r.1) r.2
  conv_rhs => rw [← h3]
  exact (extend_apply he _ _).symm

/-- Continuity of the extension, in a parameter and the point together, off the image of a
compact set off which all the maps `Φ τ` are the identity: there the extension is the
identity. -/
theorem continuousAt_extend_joint_of_notMem_image [T2Space S] {e : N → S} (he : Injective e)
    (hec : Continuous e) {K : Set N} (hK : IsCompact K) {Φ : ℝ → N → N}
    (hid : ∀ τ p, p ∉ K → Φ τ p = p) {q : ℝ × S} (hq : q.2 ∉ e '' K) :
    ContinuousAt (fun q : ℝ × S => extend e (Φ q.1) q.2) q := by
  have hopen : IsOpen {r : ℝ × S | r.2 ∉ e '' K} :=
    (hK.image hec).isClosed.isOpen_compl.preimage continuous_snd
  refine continuousAt_snd.congr ?_
  filter_upwards [hopen.mem_nhds hq] with r hr
  exact (extend_of_notMem_image he (hid r.1) hr).symm

end General

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The flow from the twist of a collar to the identity.**  Let `τ` be a band of an oriented
Hausdorff surface which misses `P`, and let `ε` be a sign.  Some member `Ψ` of
`Surface.diffeoGroup o P`, the twist of the collar `τ (ℝ × [-1, 0])` of the centre line or its
inverse, is joined to the identity by a family `K a` of maps of the surface, continuous off
the centre line `s ↦ τ (s, 0)`, which are the identity on the other side `τ (ℝ × (0, 1])` of
the centre line and turn the part `τ (ℝ × [-1 / 3, 0))` of the collar by `ε a` turns; `Ψ`
fixes the centre line pointwise.  The rotations `rot a` of the band, by `a` turns, are
continuous on the band. -/
theorem exists_twistFlow [IsManifold I ∞ S] [T2Space S] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {P : Set S} {τ : ℝ × ℝ → S}
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) (hτP : ∀ s t, |t| ≤ 1 → τ (s, t) ∉ P)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (Ψ : diffeoGroup o P) (K rot : ℝ × S → S),
      (∀ x, K (0, x) = (Ψ : S ≃ₜ S) x) ∧ (∀ x, K (1, x) = x) ∧
      ContinuousOn K (univ ×ˢ (range fun s => τ (s, 0))ᶜ) ∧
      (∀ a s t, 0 < t → t ≤ 1 → K (a, τ (s, t)) = τ (s, t)) ∧
      (∀ a s t, -(1 / 3 : ℝ) ≤ t → t < 0 → K (a, τ (s, t)) = τ (s + ε * a, t)) ∧
      (∀ s, (Ψ : S ≃ₜ S) (τ (s, 0)) = τ (s, 0)) ∧
      ContinuousOn rot (univ ×ˢ (τ '' (univ ×ˢ Icc (-1) 1))) ∧
      ∀ a s t, |t| ≤ 1 → rot (a, τ (s, t)) = τ (s + a, t) := by
  have hper := hτ.2.1 0
  -- the collar below the centre line, and its twist
  have he : Injective (bandAnnulus τ (-1) 0) :=
    injective_bandAnnulus hτ le_rfl (by norm_num) (by norm_num)
  have hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ (bandAnnulus τ (-1) 0) :=
    contMDiff_bandAnnulus (hτ.1 0) hper (-1) 0
  have hbij := bijective_mfderiv_bandAnnulus hE hτ (a := -1) (b := 0) le_rfl (by norm_num)
    (by norm_num)
  have hexp : ∀ (s : ℝ) (h : Icc (0 : ℝ) 1),
      bandAnnulus τ (-1) 0 (Circle.exp (2 * Real.pi * s), h) = τ (s, -1 + h) := fun s h => by
    rw [bandAnnulus_exp hper]
    exact congrArg τ (Prod.ext rfl (by change -1 + (h : ℝ) * (0 - -1) = -1 + h; ring))
  have hrange : range (bandAnnulus τ (-1) 0) = τ '' (univ ×ˢ Icc (-1) 0) :=
    range_bandAnnulus hper (by norm_num)
  obtain ⟨f, hfe, hfo⟩ := exists_twist_bandAnnulus hE o hτ hτP (a := -1) (b := 0) le_rfl
    (by norm_num) (by norm_num)
  have hcollar : ∀ s t : ℝ, ∀ ht : t + 1 ∈ Icc (0 : ℝ) 1,
      τ (s, t) = bandAnnulus τ (-1) 0 (Circle.exp (2 * Real.pi * s), ⟨t + 1, ht⟩) :=
    fun s t ht => by
      rw [hexp]
      exact congrArg τ (Prod.ext rfl (by change t = -1 + (t + 1); ring))
  -- the flow
  let K : ℝ × S → S := fun q =>
    extend (bandAnnulus τ (-1) 0) (AnnulusTwist.twist (-ε * (1 - q.1))) q.2
  have hK1 : ∀ x, K (1, x) = x := fun x => by
    change extend (bandAnnulus τ (-1) 0) (AnnulusTwist.twist (-ε * (1 - 1))) x = x
    rw [sub_self, mul_zero, AnnulusTwist.twist_zero]
    by_cases hx : x ∈ range (bandAnnulus τ (-1) 0)
    · obtain ⟨p, rfl⟩ := hx
      rw [extend_apply he, Homeomorph.one_apply]
    · exact extend_of_notMem _ hx
  have hKout : ∀ a s t, 0 < t → t ≤ 1 → K (a, τ (s, t)) = τ (s, t) := fun a s t h0 h1 => by
    refine extend_of_notMem _ ?_
    rw [hrange]
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq⟩
    have h := (hτ.2.2.2.1 0 0 s' t' s t (abs_le.2 ⟨ht'.1, by linarith [ht'.2]⟩)
      (abs_le.2 ⟨by linarith, h1⟩) heq).2.1
    linarith [ht'.2]
  have hKin : ∀ a s t, -(1 / 3 : ℝ) ≤ t → t < 0 → K (a, τ (s, t)) = τ (s + ε * a, t) :=
    fun a s t h0 h1 => by
      have ht : t + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      change extend (bandAnnulus τ (-1) 0) (AnnulusTwist.twist (-ε * (1 - a))) (τ (s, t)) = _
      rw [hcollar s t ht, hcollar (s + ε * a) t ht, extend_apply he, AnnulusTwist.twist_apply]
      refine congrArg _ (Prod.ext ?_ rfl)
      change Circle.exp (2 * Real.pi * s) * Circle.exp (2 * Real.pi * (-ε * (1 - a)) *
        AnnulusTwist.profile (t + 1)) = Circle.exp (2 * Real.pi * (s + ε * a))
      rw [AnnulusTwist.profile_of_ge (by linarith), ← Circle.exp_add]
      rcases hε with rfl | rfl
      · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hKc : ContinuousOn K (univ ×ˢ (range fun s => τ (s, 0))ᶜ) := by
    have hΦ : Continuous fun q : ℝ × (Circle × Icc (0 : ℝ) 1) =>
        AnnulusTwist.twist (-ε * (1 - q.1)) q.2 := by
      have hprof := AnnulusTwist.contDiff_profile.continuous
      change Continuous fun q : ℝ × (Circle × Icc (0 : ℝ) 1) =>
        (q.2.1 * Circle.exp (2 * Real.pi * (-ε * (1 - q.1)) * AnnulusTwist.profile q.2.2), q.2.2)
      fun_prop
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx : q.2 ∈ bandAnnulus τ (-1) 0 '' {p | 1 / 3 ≤ (p.2 : ℝ)}
    · obtain ⟨p, hp, hpq⟩ := hx
      have hp1 : (p.2 : ℝ) < 1 := by
        refine lt_of_le_of_ne p.2.2.2 fun h1 => hq.2 ⟨Complex.arg (p.1 : ℂ) / (2 * Real.pi), ?_⟩
        rw [← hpq]
        change τ (_, 0) = τ (_, -1 + (p.2 : ℝ) * (0 - -1))
        rw [h1]
        norm_num
      have h := continuousAt_extend_joint he hsm
        (Φ := fun a => AnnulusTwist.twist (-ε * (1 - a))) hΦ
        (isInteriorPoint_annulus (lt_of_lt_of_le (by norm_num) hp) hp1) (hbij p) q.1
      rwa [hpq] at h
    · have hKc : IsCompact {p : Circle × Icc (0 : ℝ) 1 | 1 / 3 ≤ (p.2 : ℝ)} :=
        (isClosed_le continuous_const (by fun_prop)).isCompact
      refine continuousAt_extend_joint_of_notMem_image he hsm.continuous hKc
        (Φ := fun a => AnnulusTwist.twist (-ε * (1 - a))) (fun a p hp => ?_) hx
      rw [AnnulusTwist.twist_apply]
      refine Prod.ext ?_ rfl
      change p.1 * Circle.exp (2 * Real.pi * (-ε * (1 - a)) * AnnulusTwist.profile p.2) = p.1
      rw [AnnulusTwist.profile_of_le (not_le.1 hp).le, mul_zero, Circle.exp_zero, mul_one]
  have hseam : ∀ s, (f : S ≃ₜ S) (τ (s, 0)) = τ (s, 0) := fun s => by
    have h1 : (0 : ℝ) + 1 ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hcollar s 0 h1, hfe, AnnulusTwist.twist_apply]
    refine congrArg _ (Prod.ext ?_ rfl)
    change Circle.exp (2 * Real.pi * s) * Circle.exp (2 * Real.pi * 1 *
      AnnulusTwist.profile (0 + 1)) = Circle.exp (2 * Real.pi * s)
    rw [AnnulusTwist.profile_of_ge (by norm_num), mul_one, mul_one, Circle.exp_two_pi, mul_one]
  -- the rotations of the band
  have he₂ : Injective (bandAnnulus τ (-1) 1) := injective_bandAnnulus hτ le_rfl (by norm_num)
    le_rfl
  have hc₂ : Continuous (bandAnnulus τ (-1) 1) :=
    (contMDiff_bandAnnulus (hτ.1 0) hper (-1) 1).continuous
  have hband : ∀ s t : ℝ, ∀ ht : (t + 1) / 2 ∈ Icc (0 : ℝ) 1,
      τ (s, t) = bandAnnulus τ (-1) 1 (Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, ht⟩) :=
    fun s t ht => by
      rw [bandAnnulus_exp hper]
      exact congrArg τ (Prod.ext rfl (by change t = -1 + (t + 1) / 2 * (1 - -1); ring))
  let rot : ℝ × S → S := fun q => bandAnnulus τ (-1) 1
    ((invFun (bandAnnulus τ (-1) 1) q.2).1 * Circle.exp (2 * Real.pi * q.1),
      (invFun (bandAnnulus τ (-1) 1) q.2).2)
  have hrotτ : ∀ a s t, |t| ≤ 1 → rot (a, τ (s, t)) = τ (s + a, t) := fun a s t ht => by
    have ht' : (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    change bandAnnulus τ (-1) 1 ((invFun (bandAnnulus τ (-1) 1) (τ (s, t))).1 *
      Circle.exp (2 * Real.pi * a), (invFun (bandAnnulus τ (-1) 1) (τ (s, t))).2) = _
    rw [hband s t ht', hband (s + a) t ht', leftInverse_invFun he₂, mul_add, Circle.exp_add]
  have hrot : ContinuousOn rot (univ ×ˢ (τ '' (univ ×ˢ Icc (-1) 1))) := by
    rw [← range_bandAnnulus hper (by norm_num : (-1 : ℝ) < 1)]
    have hinv : ContinuousOn (invFun (bandAnnulus τ (-1) 1)) (range (bandAnnulus τ (-1) 1)) := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨bandAnnulus τ (-1) 1 '' C, (hC.isCompact.image hc₂).isClosed, ?_⟩
      ext x
      constructor
      · rintro ⟨hx, p, rfl⟩
        exact ⟨⟨p, by simpa [leftInverse_invFun he₂ p] using hx, rfl⟩, mem_range_self p⟩
      · rintro ⟨⟨p, hp, rfl⟩, -⟩
        exact ⟨by simpa [leftInverse_invFun he₂ p] using hp, mem_range_self p⟩
    have h1 : ContinuousOn (fun q : ℝ × S => invFun (bandAnnulus τ (-1) 1) q.2)
        (univ ×ˢ range (bandAnnulus τ (-1) 1)) :=
      hinv.comp continuous_snd.continuousOn fun q hq => hq.2
    have h2 : Continuous fun q : ℝ × S => Circle.exp (2 * Real.pi * q.1) := by fun_prop
    exact hc₂.comp_continuousOn (((continuous_fst.comp_continuousOn h1).mul
      h2.continuousOn).prodMk (continuous_snd.comp_continuousOn h1))
  -- the twist or its inverse
  rcases hε with rfl | rfl
  · refine ⟨f⁻¹, K, rot, fun x => ?_, hK1, hKc, hKout, hKin, fun s => ?_, hrot, hrotτ⟩
    · change extend (bandAnnulus τ (-1) 0) (AnnulusTwist.twist (-1 * (1 - 0))) x =
        (f : S ≃ₜ S)⁻¹ x
      rw [Homeomorph.inv_apply, eq_comm, Homeomorph.symm_apply_eq]
      by_cases hx : x ∈ range (bandAnnulus τ (-1) 0)
      · obtain ⟨p, rfl⟩ := hx
        rw [extend_apply he, hfe, ← Homeomorph.mul_apply, ← AnnulusTwist.twist_add]
        norm_num [AnnulusTwist.twist_zero]
      · rw [extend_of_notMem _ hx, hfo x hx]
    · change (f : S ≃ₜ S)⁻¹ (τ (s, 0)) = τ (s, 0)
      rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, hseam]
  · refine ⟨f, K, rot, fun x => ?_, hK1, hKc, hKout, hKin, hseam, hrot, hrotτ⟩
    change extend (bandAnnulus τ (-1) 0) (AnnulusTwist.twist (- -1 * (1 - 0))) x = _
    rw [show (- -1 : ℝ) * (1 - 0) = 1 by norm_num]
    by_cases hx : x ∈ range (bandAnnulus τ (-1) 0)
    · obtain ⟨p, rfl⟩ := hx
      rw [extend_apply he, hfe]
    · rw [extend_of_notMem _ hx, hfo x hx]

end Band

end Surface.AnnulusExtension
