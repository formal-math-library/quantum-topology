/-
The chord ends of a lifted arc.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.LogFamily

/-!
# The chords of a lifted arc

A lifted arc has a chord from every time to every later time before it comes back, with the
velocity as its first vector.  Along a path of pairs of times the chord ends follow the frames of
the secants of the lift, up to the sign of the frames of the velocity in space.

## Main definitions

* `Skein.RogerYang.Classical.scaleVec`: a nonzero multiple of a nonzero vector.

## Main statements

* `Skein.RogerYang.Classical.exists_chordFamily`: the chord ends along a path of pairs of times.
* `Skein.RogerYang.Classical.IsChordEnd.follow`: the chord ends follow the secants.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

open scoped _root_.Classical in
/-- The multiple of a nonzero vector, and the vector itself for the factor zero. -/
def scaleVec (r : ℝ) (V : PuncturedTangentBundle (𝓡 2) Sbar) :
    PuncturedTangentBundle (𝓡 2) Sbar :=
  if h : r = 0 then V else ⟨⟨V.1.1, r • V.1.2⟩, smul_ne_zero h V.2⟩

/-- The multiple by a nonzero factor. -/
theorem coe_scaleVec {r : ℝ} (hr : r ≠ 0) (V : PuncturedTangentBundle (𝓡 2) Sbar) :
    (scaleVec r V).1 = (⟨V.1.1, r • V.1.2⟩ : TangentBundle (𝓡 2) Sbar) := by
  rw [scaleVec, dif_neg hr]

/-- A positive multiple has the same frame. -/
theorem vectorFrame_scaleVec {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (V : PuncturedTangentBundle (𝓡 2) Sbar) :
    vectorFrame j N (scaleVec r V) = vectorFrame j N V := by
  rw [vectorFrame, vectorFrame, coe_scaleVec hr.ne']
  have h := flagFrame_smul_add (immersionDeriv (𝓡 2) j V.1.1 V.1.2) (WithLp.ofLp (N V.1.1)) hr 0
    one_pos
  rw [zero_smul, zero_add, one_smul, ← map_smul] at h
  exact h

variable [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}
  {k : ℝ → Sbar} {α : ℝ → ℍ} {V : ℝ → PuncturedTangentBundle (𝓡 2) Sbar}

/-- The pieces of a smooth curve between two moving times have continuous velocities. -/
theorem continuousOn_velocity_piece (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Ioo 0 1))
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, (V t).1 =
      (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
    {a b : ℝ} {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hst : ∀ x ∈ Icc a b, 0 < s x ∧ s x < t x ∧ t x < 1) :
    let y : ℝ → ℝ → Sbar := fun x u => k (s x + u * (t x - s x))
    let U : ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun x => scaleVec (t x - s x) (V (s x))
    (∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (y x) u) ∧
      ContinuousOn (fun q : ℝ × ℝ =>
        (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
        (Icc a b ×ˢ Icc 0 1) ∧
      (∀ x ∈ Icc a b,
        (⟨y x 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) 0 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) = (U x).1) ∧
      ContinuousOn U (Icc a b) := by
  intro y U
  have hmem : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, s x + u * (t x - s x) ∈ Ioo (0 : ℝ) 1 :=
    fun x hx u hu => by
      obtain ⟨h1, h2, h3⟩ := hst x hx
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ => s q.1 + q.2 * (t q.1 - s q.1)) (Icc a b ×ˢ Icc 0 1) :=
    (hs.comp continuousOn_fst fun q hq => hq.1).add (continuousOn_snd.mul
      ((ht.comp continuousOn_fst fun q hq => hq.1).sub (hs.comp continuousOn_fst fun q hq => hq.1)))
  have hvel : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (y x) u ∧
      (⟨y x u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) u (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) =
        tangentMapWithin 𝓘(ℝ, ℝ) (𝓡 2) k (Ioo 0 1)
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm
            (s x + u * (t x - s x), t x - s x)) := fun x hx u hu => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) k (s x + u * (t x - s x)) :=
      ((hk _ (hmem x hx u hu)).contMDiffAt (isOpen_Ioo.mem_nhds (hmem x hx u hu))).mdifferentiableAt
        (by simp)
    have hf : HasDerivAt (fun u : ℝ => s x + u * (t x - s x)) (t x - s x) u := by
      simpa using ((hasDerivAt_id u).mul_const (t x - s x)).const_add (s x)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => s x + u * (t x - s x)) u :=
      mdifferentiableAt_iff_differentiableAt.2 hf.differentiableAt
    refine ⟨h1.comp u h2, ?_⟩
    rw [tangentMapWithin_eq_tangentMap (isOpen_Ioo.uniqueMDiffWithinAt (hmem x hx u hu)) h1]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (k ∘ fun u : ℝ => s x + u * (t x - s x)) u (1 : ℝ) = _
    rw [mfderiv_comp u h1 h2, mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (s x + u * (t x - s x)))
      (by rw [hf.hasFDerivAt.fderiv]; exact one_smul ℝ (t x - s x))
  have hyc : ContinuousOn (fun q : ℝ × ℝ =>
      (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
      (Icc a b ×ˢ Icc 0 1) :=
    ((hk.continuousOn_tangentMapWithin (by simp) isOpen_Ioo.uniqueMDiffOn).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp_continuousOn
        (hc.prodMk ((ht.comp continuousOn_fst fun q hq => hq.1).sub
          (hs.comp continuousOn_fst fun q hq => hq.1))))
      fun q hq => hmem q.1 hq.1 q.2 hq.2).congr fun q hq => (hvel q.1 hq.1 q.2 hq.2).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hU : ∀ x ∈ Icc a b,
      (⟨y x 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) 0 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) = (U x).1 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hst x hx
    have hm : s x ∈ Ioo (0 : ℝ) 1 := ⟨h1, h2.trans h3⟩
    rw [(hvel x hx 0 h0).2, coe_scaleVec (sub_pos.2 h2).ne', hV _ hm, zero_mul, add_zero,
      tangentMapWithin_eq_tangentMap (isOpen_Ioo.uniqueMDiffWithinAt hm)
        (((hk _ hm).contMDiffAt (isOpen_Ioo.mem_nhds hm)).mdifferentiableAt (by simp))]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (s x)) (mul_one (t x - s x)).symm).trans
      (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k (s x)) (t x - s x) (1 : ℝ))
  exact ⟨fun x hx u hu => (hvel x hx u hu).1, hyc, hU,
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((hyc.comp (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) (by fun_prop) fun x hx => ⟨hx, h0⟩).congr
        fun x hx => (hU x hx).symm)⟩

/-- **A lifted arc does not come back to its points at once.** -/
theorem eventually_forall_ne (hΦ : IsChordField ι p D Φ)
    (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Ioo 0 1)) (hα : ContinuousOn α (Ioo 0 1))
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = k t)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, (V t).1 =
      (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc a b, ∀ y ∈ Ioc x (x + ε), α y ≠ α x := by
  set η := (1 - b) / 2
  have hη : 0 < η := half_pos (sub_pos.2 hb)
  have hst : ∀ x ∈ Icc a b, 0 < x ∧ x < x + η ∧ x + η < 1 := fun x hx =>
    ⟨ha.trans_le hx.1, by linarith, by simp only [η]; linarith [hx.2]⟩
  obtain ⟨h1, h2, h3, h4⟩ := continuousOn_velocity_piece hk hV (s := fun x => x)
    (t := fun x => x + η) continuousOn_id (by fun_prop) hst
  have hmem : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, x + u * (x + η - x) ∈ Ioo (0 : ℝ) 1 :=
    fun x hx u hu => by
      obtain ⟨h1, -, h3⟩ := hst x hx
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hα0 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => α (q.1.1 + q.2 * (q.1.1 + η - q.1.1)))
      ((Icc a b ×ˢ {0}) ×ˢ Icc 0 1) := hα.comp (by fun_prop) fun q hq => hmem _ hq.1.1 _ hq.2
  obtain ⟨ε₀, hε₀, -, H⟩ := hΦ (Icc a b ×ˢ {0}) (isCompact_Icc.prod isCompact_singleton)
    (fun q => α (q.1 + 0 * (q.1 + η - q.1))) (fun q => scaleVec (q.1 + η - q.1) (V q.1))
    (fun q u => k (q.1 + u * (q.1 + η - q.1))) 1 one_pos
    (hα0.comp (f := fun q : ℝ × ℝ => (q, (0 : ℝ))) (by fun_prop) fun q hq => ⟨hq, h0⟩)
    (h4.comp continuousOn_fst fun q hq => hq.1)
    (fun q hq => (hp _ (hmem _ hq.1 0 h0)).trans
      (congrArg Bundle.TotalSpace.proj (h3 _ hq.1)))
    (fun q hq u hu => h1 _ hq.1 u hu)
    (h2.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop) fun q hq => ⟨hq.1.1, hq.2⟩)
    fun q hq => h3 _ hq.1
  filter_upwards [Ioc_mem_nhdsGT (mul_pos hε₀.1 hη)] with ε hε x hx y hy e
  set u := (y - x) / η
  have hy' : x + u * η = y := by simp only [u]; field_simp; ring
  have hu : u ∈ Ioc 0 ε₀ := ⟨div_pos (sub_pos.2 hy.1) hη, (div_le_iff₀ hη).2 (by
    linarith [hy.2, hε.2])⟩
  refine ((H u hu).2.2.2 (fun q u => α (q.1 + u * (q.1 + η - q.1)))
    (hα0.mono (prod_mono le_rfl (Icc_subset_Icc_right (hu.2.trans hε₀.2)))) (fun _ _ => rfl)
    (fun q hq u' hu' => hp _ (hmem _ hq.1 u' ⟨hu'.1, hu'.2.trans (hu.2.trans hε₀.2)⟩)) (x, 0)
    ⟨hx, rfl⟩).1 ?_
  simpa [hy'] using e

/-- **The chord ends along a path of pairs of times** of a lifted arc that does not come back to
the first time up to the second. -/
theorem exists_chordFamily (hΨ : IsSpinor ι j N p D Ψ) (hΦ : IsChordField ι p D Φ)
    (hF : Continuous (vectorFrame j N)) (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Ioo 0 1))
    (hα : ContinuousOn α (Ioo 0 1)) (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = k t)
    (hVc : ContinuousOn V (Icc 0 1))
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, (V t).1 =
      (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
    {a b : ℝ} (hab : a ≤ b) {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b))
    (ht : ContinuousOn t (Icc a b)) (hst : ∀ x ∈ Icc a b, 0 < s x ∧ s x < t x ∧ t x < 1)
    (hne : ∀ x ∈ Icc a b, ∀ y ∈ Ioc (s x) (t x), α y ≠ α (s x)) :
    ∃ M : ℝ → SL(2, ℝ), ContinuousOn M (Icc a b) ∧ ∀ x ∈ Icc a b,
      CarriesFrame (M x) UpperHalfPlane.I Complex.I (α (s x)) (secantDir (α (s x)) (α (t x))) ∧
      IsChordEnd ι p Φ Ψ (fun u => α (s x + u * (t x - s x)))
        (scaleVec (t x - s x) (V (s x)))
        (signMatrix (seg (fun t => vectorFrame j N (V t)) (s a) (s x)) * M x) := by
  obtain ⟨h1, hyc, hU, hUc⟩ := continuousOn_velocity_piece hk hV hs ht hst
  have hmem : ∀ x ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, s x + u * (t x - s x) ∈ Ioo (0 : ℝ) 1 :=
    fun x hx u hu => by
      obtain ⟨h1, h2, h3⟩ := hst x hx
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ => s q.1 + q.2 * (t q.1 - s q.1)) (Icc a b ×ˢ Icc 0 1) :=
    (hs.comp continuousOn_fst fun q hq => hq.1).add (continuousOn_snd.mul
      ((ht.comp continuousOn_fst fun q hq => hq.1).sub (hs.comp continuousOn_fst fun q hq => hq.1)))
  have hy : ∀ x ∈ Icc a b, IsChordCurve ι p (fun u => α (s x + u * (t x - s x)))
      (scaleVec (t x - s x) (V (s x))) fun u => k (s x + u * (t x - s x)) := fun x hx =>
    { mdiff := h1 x hx
      continuousOn_velocity := hyc.comp (f := fun u : ℝ => ((x, u) : ℝ × ℝ)) (by fun_prop)
        fun u hu => ⟨hx, hu⟩
      velocity_zero := hU x hx
      continuousOn_lift := hα.comp (Continuous.continuousOn (by fun_prop)) (hmem x hx)
      proj := fun u hu => hp _ (hmem x hx u hu)
      ne_start := fun u hu => by
        have h := sub_pos.2 (hst x hx).2.1
        rw [zero_mul, add_zero]
        exact hne x hx _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩ }
  obtain ⟨M, hM, H⟩ := exists_chordEnd_family hΨ hΦ hab
    (hα.comp hc fun q hq => hmem q.1 hq.1 q.2 hq.2) hUc hy hyc
  refine ⟨M, hM, fun x hx => ⟨by simpa using (H x hx).2, ?_⟩⟩
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hseg : seg (fun r => vectorFrame j N (scaleVec (t r - s r) (V (s r)))) a x =
      seg (fun r => vectorFrame j N (V r)) (s a) (s x) := by
    have h := segValue_comp (φ := spin) (η := spider) (a := a) (b := x) (s := Icc (0 : ℝ) 1)
      ordConnected_Icc (hF.comp_continuousOn hVc) (θ := s)
      (hs.mono (by rw [uIcc_of_le hx.1]; exact hsub)) (fun r hr => by
        rw [uIcc_of_le hx.1] at hr
        obtain ⟨h1, h2, h3⟩ := hst r (hsub hr)
        exact ⟨h1.le, (h2.trans h3).le⟩)
    refine (segValue_congr fun r hr => ?_).trans h
    rw [uIcc_of_le hx.1] at hr
    exact vectorFrame_scaleVec (sub_pos.2 (hst r (hsub hr)).2.1) _
  exact hseg ▸ (H x hx).1

/-- **The chord ends follow the frames of the secants**, up to the sign of the frames of the
velocity in space. -/
theorem IsChordEnd.follow (hΨ : IsSpinor ι j N p D Ψ) (hΦ : IsChordField ι p D Φ)
    (hF : Continuous (vectorFrame j N)) (hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ k (Ioo 0 1))
    (hα : ContinuousOn α (Ioo 0 1)) (hp : ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = k t)
    (hVc : ContinuousOn V (Icc 0 1))
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, (V t).1 =
      (⟨k t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k t (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
    {a b : ℝ} (hab : a ≤ b) {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b))
    (ht : ContinuousOn t (Icc a b)) (hst : ∀ x ∈ Icc a b, 0 < s x ∧ s x < t x ∧ t x < 1)
    (hne : ∀ x ∈ Icc a b, ∀ y ∈ Ioc (s x) (t x), α y ≠ α (s x)) {R M : SL(2, ℝ)}
    (hR : IsFrameLiftOn (fun x => α (s x)) (fun x => secantDir (α (s x)) (α (t x))) a b R)
    (hM : IsChordEnd ι p Φ Ψ (fun u => α (s a + u * (t a - s a)))
      (scaleVec (t a - s a) (V (s a))) M) :
    IsChordEnd ι p Φ Ψ (fun u => α (s b + u * (t b - s b))) (scaleVec (t b - s b) (V (s b)))
      (signMatrix (seg (fun t => vectorFrame j N (V t)) (s a) (s b)) * (R * M)) := by
  obtain ⟨Q, hQ, H⟩ := exists_chordFamily hΨ hΦ hF hk hα hp hVc hV hab hs ht hst hne
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have e : Q a = M := by
    have h := (H a ha).2.unique hΦ hM
    rwa [show seg (fun t => vectorFrame j N (V t)) (s a) (s a) = 1 from segValue_self _ _,
      map_one, one_mul] at h
  obtain ⟨G, hG, hGa, hGb, hGc⟩ := hR
  have h : Q b = G b * M := eqOn_of_carriesFrame (F' := fun x => G x * M) isPreconnected_Icc
    Complex.I_ne_zero hQ (hG.continuousOn.mul continuousOn_const) (fun x hx => (H x hx).1)
    (fun x hx => (e ▸ (H a ha).1).mul (hGc x hx)) ha (by rw [e, hGa, one_mul]) hb
  rw [← hGb, ← h]
  exact (H b hb).2

end Skein.RogerYang.Classical
