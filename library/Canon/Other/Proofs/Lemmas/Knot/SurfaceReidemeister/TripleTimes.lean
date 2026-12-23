import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.TripleArcs

/-!
# The times next to a triple point

Just before and after a triple point of a moving link the three crossings of its branches lie
apart, so the projection is in general position there.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable {G : SurfaceFamily A} {τ₀ : ℝ}

variable {a : Fin 3 → Fin G.numComponents × ℝ}

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The parameters over a triple point are those of its three branches. -/
lemma IsTripleAt.shadow_eq_iff (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2))
    (q : Fin G.numComponents × ℝ) :
    G.shadow q.1 (τ₀, q.2) = G.shadow (a 0).1 (τ₀, (a 0).2) ↔ ∃ l, SameParam (a l) q := by
  constructor
  · intro hq
    by_cases hs : SameParam (a 0) q
    · exact ⟨0, hs⟩
    · rcases h.sameParam_of_isMeeting q ⟨hq.symm, hs⟩ with hs | hs
      exacts [⟨1, hs⟩, ⟨2, hs⟩]
  · rintro ⟨l, hl⟩
    rw [shadow_eq_of_sameParam hl]
    rcases eq_or_ne l 0 with rfl | hl0
    exacts [rfl, (h.isMeeting hl0).1]

omit [T2Space F] in
/-- The branches of a triple point have windows of parameters over one base that meet nowhere
else. -/
lemma IsTripleAt.exists_windows (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) {b : F} (hb : b = G.shadow (a 0).1 (τ₀, (a 0).2)) :
    ∃ δ > 0, ∀ l m, ∀ u ∈ Icc ((a l).2 - δ) ((a l).2 + δ),
      ∀ v ∈ Icc ((a m).2 - δ) ((a m).2 + δ), G.shadow (a l).1 (τ₀, u) ∈ A.base b ∧
        (G.plane b (a l).1 (τ₀, u) = G.plane b (a m).1 (τ₀, v) →
          l = m ∧ u = v ∨ u = (a l).2 ∧ v = (a m).2) := by
  have hsh : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) = b := fun l =>
    hb ▸ (h.shadow_eq_iff (a l)).2 ⟨l, rfl, 0, by simp⟩
  have hev : ∀ l m, ∀ᶠ d : ℝ × ℝ in 𝓝 0,
      G.shadow (a l).1 (τ₀, (a l).2 + d.1) ∈ A.base b ∧
      (G.shadow (a l).1 (τ₀, (a l).2 + d.1) = G.shadow (a m).1 (τ₀, (a m).2 + d.2) →
        l = m ∧ (a l).2 + d.1 = (a m).2 + d.2 ∨ d.1 = 0 ∧ d.2 = 0) := fun l m => by
    refine Eventually.and ?_ ?_
    · have hc : Continuous fun d : ℝ × ℝ => G.shadow (a l).1 (τ₀, (a l).2 + d.1) :=
        (G.contMDiff_shadow _).continuous.comp (by fun_prop)
      exact hc.continuousAt.eventually_mem ((A.isOpen_base b).mem_nhds (by simp [hsh, A.mem_base]))
    have hc : Tendsto (fun d : ℝ × ℝ => (τ₀, (a l).2 + d.1, (a m).2 + d.2)) (𝓝 0)
        (𝓝 (τ₀, (a l).2, (a m).2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    rcases eq_or_ne l m with rfl | hlm
    · have hev := eventually_eq_of_shadow_eq hτ₀ (i := (a l).1) (s := (a l).2) 0 (h.immersed _)
      rw [Int.cast_zero, add_zero] at hev
      filter_upwards [hc.eventually hev] with d hd he
      exact .inl ⟨rfl, by simpa using (hd he).symm⟩
    · obtain ⟨S, T, hS, hT, -, -, -, huniq⟩ :=
        G.exists_meeting_track hτ₀ (h.isMeeting hlm).1 (h.transverse _ _ (h.isMeeting hlm))
      filter_upwards [hc.eventually huniq] with d hd he
      obtain ⟨e₁, e₂⟩ := hd he
      exact .inr ⟨by simpa [hS] using e₁, by simpa [hT] using e₂⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun l => eventually_all.2 fun m => hev l m)
  refine ⟨δ / 2, half_pos hδ, fun l m u hu v hv => ?_⟩
  have hd : dist (u - (a l).2, v - (a m).2) (0 : ℝ × ℝ) < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_lt, abs_lt]
    obtain ⟨h₁, h₂⟩ := hu
    obtain ⟨h₃, h₄⟩ := hv
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨hb₁, heq⟩ := hball hd l m
  obtain ⟨hb₂, -⟩ := hball (show dist (v - (a m).2, u - (a l).2) (0 : ℝ × ℝ) < δ by
    rwa [dist_zero_right, Prod.norm_def, max_comm, ← Prod.norm_def (u - (a l).2, v - (a m).2),
      ← dist_zero_right]) m l
  simp only [add_sub_cancel, sub_eq_zero] at hb₁ hb₂ heq
  exact ⟨hb₁, fun he => heq ((G.plane_eq_iff hb₁ hb₂).1 he)⟩

/-- Next to a triple point the projection is in general position. -/
theorem IsTripleAt.eventually_isGenericAt (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) :
    ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → G.IsGenericAt τ := by
  set b := G.shadow (a 0).1 (τ₀, (a 0).2) with hb
  obtain ⟨δ, hδ, hwin⟩ := h.exists_windows hτ₀ hb
  obtain ⟨s, k, hk, -, -, hev⟩ := h.exists_arcCrossings hτ₀ hb (fun l => isCompact_Icc)
    (K := fun l => Icc ((a l).2 - δ) ((a l).2 + δ))
    (fun l => by rw [interior_Icc]; constructor <;> linarith)
    (fun l u hu => (hwin l l u hu u hu).1) fun l m u hu v hv => (hwin l m u hu v hv).2
  -- near the triple point the parameters of a meeting are those of its crossing
  have hnear : ∀ l m, l ≠ m → ∀ q r : ℤ,
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, (a l).2 + q, (a m).2 + r),
        G.shadow (a l).1 (z.1, z.2.1) = G.shadow (a m).1 (z.1, z.2.2) →
          z.2.1 - q = s z.1 l m := by
    intro l m hlm q r
    have hK : ∀ l, Icc ((a l).2 - δ) ((a l).2 + δ) ∈ 𝓝 (a l).2 := fun l =>
      Icc_mem_nhds (by linarith) (by linarith)
    have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - (q : ℝ), z.2.2 - (r : ℝ)))
        (𝓝 (τ₀, (a l).2 + q, (a m).2 + r)) (𝓝 (τ₀, (a l).2, (a m).2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hmap.eventually (prod_mem_nhds hev (prod_mem_nhds (hK l) (hK m)))]
      with z ⟨⟨_, _, huniq, _⟩, hu, hv⟩ he
    have he' : G.shadow (a l).1 (z.1, z.2.1 - q) = G.shadow (a m).1 (z.1, z.2.2 - r) := by
      rw [← G.shadow_add_int _ z.1 (z.2.1 - q) q, ← G.shadow_add_int _ z.1 (z.2.2 - r) r]
      simpa using he
    rcases huniq l m _ hu _ hv (congrArg (surfaceCoord I A.model b) he') with e | e
    exacts [absurd e.1 hlm, e.2.1]
  refine (eventually_isGenericOn_of_local (S := univ) (P := fun τ => τ ≠ τ₀) isClosed_univ
    (fun _ _ _ => trivial) (fun d _ => ?_) (fun d _ e _ hde => ?_)
    fun d _ e _ f _ heq heq' => ?_).mono fun _ hτ hne => isGenericOn_univ_iff.1 (hτ hne)
  · exact (eventually_velocity_ne_zero hτ₀ (h.immersed d)).mono fun _ hz _ => hz
  · by_cases hs : SameParam d e
    · exact (eventually_not_isMeeting hτ₀ (h.immersed d) hs).mono
        fun _ hz _ hm => absurd hm hz
    · exact (eventually_linearIndependent hτ₀ hde (h.transverse d e ⟨hde, hs⟩)).mono
        fun _ hz _ hm => hz hm.1
  · by_cases hs : SameParam d e ∨ SameParam d f ∨ SameParam e f
    · exact (eventually_sameParam_of_isMeeting hτ₀ (h.immersed d) (h.immersed e) hs).mono
        fun _ hz _ => hz
    obtain ⟨huv, hux, hvx⟩ : ¬SameParam d e ∧ ¬SameParam d f ∧ ¬SameParam e f := by
      simpa only [not_or] using hs
    obtain ⟨i, u⟩ := d
    obtain ⟨j, v⟩ := e
    obtain ⟨n, x⟩ := f
    have hc₁ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.1) := by fun_prop
    have hc₂ : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2.2) := by fun_prop
    -- three branches at one point: they are those of the triple point
    have hu : G.shadow i (τ₀, u) = b := by
      rcases h.sameParam (i, u) (j, v) (n, x) ⟨heq, huv⟩ ⟨heq', hux⟩ hvx with e | e | e
      exacts [(h.shadow_eq_iff (i, u)).2 ⟨0, e⟩, (h.shadow_eq_iff (i, u)).2 ⟨1, e⟩,
        (h.shadow_eq_iff (i, u)).2 ⟨2, e⟩]
    obtain ⟨L, hL⟩ := (h.shadow_eq_iff (i, u)).1 hu
    obtain ⟨P, hP⟩ := (h.shadow_eq_iff (j, v)).1 (heq.symm.trans hu)
    obtain ⟨Q, hQ⟩ := (h.shadow_eq_iff (n, x)).1 (heq'.symm.trans hu)
    have hLP : L ≠ P := fun e => huv (hL.symm.trans (e ▸ hP))
    have hLQ : L ≠ Q := fun e => hux (hL.symm.trans (e ▸ hQ))
    have hPQ : P ≠ Q := fun e => hvx (hP.symm.trans (e ▸ hQ))
    obtain ⟨rfl, q, hq⟩ := hL
    obtain ⟨rfl, q₁, hq₁⟩ := hP
    obtain ⟨rfl, q₂, hq₂⟩ := hQ
    simp only at hq hq₁ hq₂
    subst hq hq₁ hq₂
    have hτ : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => z.1)
        (𝓝 (τ₀, (a L).2 + q, (a P).2 + q₁, (a Q).2 + q₂)) (𝓝 τ₀) :=
      continuous_fst.tendsto _
    filter_upwards [(hc₁.tendsto _).eventually (hnear L P hLP q q₁),
      (hc₂.tendsto _).eventually (hnear L Q hLQ q q₂), hτ.eventually hev]
      with z e₁ e₂ ⟨_, _, _, hflip⟩ hne hm hm'
    have := hflip hne L P Q hLP hLQ hPQ
    rw [← e₁ hm.1, ← e₂ hm'.1, sub_self, mul_zero] at this
    exact absurd this (lt_irrefl _)

end SurfaceFamily

end Canon
