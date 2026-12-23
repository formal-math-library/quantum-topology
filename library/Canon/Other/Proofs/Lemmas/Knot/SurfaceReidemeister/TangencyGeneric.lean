import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.EventCoordinates
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes

/-!
# Times near a tangency

At all times near, but not at, the time of a tangency of a moving link over a surface the
projection is in general position.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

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

variable {G : SurfaceFamily A} {τ₀ : ℝ} {a c : Fin G.numComponents × ℝ}

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- Near the two parameters of a tangency, at other times, all meetings are transversal. -/
theorem IsTangencyAt.eventually_transverse_near (h : G.IsTangencyAt τ₀ a c) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, c.2), z.1 ≠ τ₀ →
      G.shadow a.1 (z.1, z.2.1) = G.shadow c.1 (z.1, z.2.2) →
        LinearIndependent ℝ ![G.velocity z.1 (a.1, z.2.1), G.velocity z.1 (c.1, z.2.2)] := by
  obtain ⟨δ, ρ, κ, hδ, -, hρ, -, hκ, hev⟩ := h.exists_unfolding G 1 one_pos
  have hI : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, c.2),
      z.2.1 ∈ Icc (a.2 - δ) (a.2 + δ) ∧ z.2.2 ∈ Icc (c.2 - ρ) (c.2 + ρ) :=
    Eventually.and
      ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show a.2 - δ < a.2 by linarith) (show a.2 < a.2 + δ by linarith)))
      ((continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show c.2 - ρ < c.2 by linarith) (show c.2 < c.2 + ρ by linarith)))
  filter_upwards [(continuous_fst.tendsto _).eventually hev, hI] with z hz ⟨hs, ht⟩ hne he
  obtain ⟨hb, -, hnone, -, htwo⟩ := hz
  rcases (mul_ne_zero hκ (sub_ne_zero.2 hne)).lt_or_gt with hl | hl
  swap
  · exact absurd he (hnone hl _ hs _ ht)
  obtain ⟨u, v, u', v', hu, hv, -, -, -, e₁, e₂, hx, huniq⟩ := htwo hl
  rcases huniq _ hs _ ht he with ⟨hzu, hzu'⟩ | ⟨hzv, hzv'⟩
  · rw [hzu, hzu']
    exact (G.linearIndependent_velocity_plane_iff (a := (a.1, u)) (c := (c.1, u')) e₁
      (hb u hu)).2 (left_ne_zero_of_mul hx.ne)
  · rw [hzv, hzv']
    exact (G.linearIndependent_velocity_plane_iff (a := (a.1, v)) (c := (c.1, v')) e₂
      (hb v hv)).2 (right_ne_zero_of_mul hx.ne)

/-- All times near a tangency, other than its own, are times of general position. -/
theorem IsTangencyAt.eventually_isGenericAt (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTangencyAt τ₀ a c) : ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → G.IsGenericAt τ := by
  refine (eventually_isGenericOn_of_local (S := univ) (P := fun τ => τ ≠ τ₀) isClosed_univ
    (fun _ _ _ => trivial) (fun d _ => ?_) (fun d _ e _ hde => ?_)
    fun d _ e _ f _ hde hdf => ?_).mono fun _ hτ hne => isGenericOn_univ_iff.1 (hτ hne)
  · exact (eventually_velocity_ne_zero hτ₀ (h.immersed d)).mono fun _ hz _ => hz
  · by_cases hst : SameParam d e
    · exact (eventually_not_isMeeting hτ₀ (h.immersed d) hst).mono
        fun _ hz _ hm => absurd hm hz
    by_cases hli : LinearIndependent ℝ ![G.velocity τ₀ d, G.velocity τ₀ e]
    · exact (eventually_linearIndependent hτ₀ hde hli).mono fun _ hz _ hm => hz hm.1
    obtain ⟨i, s⟩ := d
    obtain ⟨j, t⟩ := e
    rcases h.sameParam (i, s) (j, t) ⟨hde, hst⟩ hli with
      ⟨⟨hi, k, hk⟩, hj, m, hm⟩ | ⟨⟨hj, m, hm⟩, hi, k, hk⟩
    · simp only at hi hj hk hm
      have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - k, z.2.2 - m))
          (𝓝 (τ₀, s, t)) (𝓝 (τ₀, a.2, c.2)) := by
        have : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1 - (k : ℝ), z.2.2 - (m : ℝ)) := by
          fun_prop
        simpa [hk, hm] using this.tendsto (τ₀, s, t)
      filter_upwards [hmap.eventually h.eventually_transverse_near] with z hz hne hmz
      have e₁ : SameParam (a.1, z.2.1 - k) (i, z.2.1) := ⟨hi, k, by simp⟩
      have e₂ : SameParam (c.1, z.2.2 - m) (j, z.2.2) := ⟨hj, m, by simp⟩
      rw [velocity_eq_of_sameParam e₁, velocity_eq_of_sameParam e₂]
      exact hz hne (hmz.congr e₁.symm e₂.symm).1
    · simp only at hi hj hk hm
      have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - k, z.2.1 - m))
          (𝓝 (τ₀, s, t)) (𝓝 (τ₀, a.2, c.2)) := by
        have : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2 - (k : ℝ), z.2.1 - (m : ℝ)) := by
          fun_prop
        simpa [hk, hm] using this.tendsto (τ₀, s, t)
      filter_upwards [hmap.eventually h.eventually_transverse_near] with z hz hne hmz
      have e₁ : SameParam (a.1, z.2.2 - k) (j, z.2.2) := ⟨hi, k, by simp⟩
      have e₂ : SameParam (c.1, z.2.1 - m) (i, z.2.1) := ⟨hj, m, by simp⟩
      rw [velocity_eq_of_sameParam e₂, velocity_eq_of_sameParam e₁,
        LinearIndependent.pair_symm_iff]
      exact hz hne (hmz.congr e₂.symm e₁.symm).1.symm
  refine (eventually_sameParam_of_isMeeting hτ₀ (h.immersed d) (h.immersed e) ?_).mono
    fun _ hz _ => hz
  by_contra! hne
  exact hne.2.2 (h.noTriple d e f ⟨hde, hne.1⟩ ⟨hdf, hne.2.1⟩)

end SurfaceFamily

end Canon
