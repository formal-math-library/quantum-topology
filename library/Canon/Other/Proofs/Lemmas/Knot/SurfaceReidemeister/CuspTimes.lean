import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.CuspCoordinates
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GenericTimes

/-!
# Times near a cusp

At all times near, but not at, the time of a cusp of a moving link over a surface the projection
is in general position: by the unfolding of the cusp it is immersed there and has at most one
meeting, a transversal one.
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

variable {G : SurfaceFamily A} {τ₀ : ℝ} {x : Fin G.numComponents × ℝ}

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- Round the parameter of a cusp there is a window in which, at nearby other times, the projection
is immersed and has transversal double points only. -/
lemma IsCuspAt.exists_window (h : G.IsCuspAt τ₀ x) : ∃ l r : ℝ, l < x.2 ∧ x.2 < r ∧
    ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → (∀ t ∈ Icc l r, G.velocity τ (x.1, t) ≠ 0) ∧
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s ≠ t → G.shadow x.1 (τ, s) = G.shadow x.1 (τ, t) →
        LinearIndependent ℝ ![G.velocity τ (x.1, s), G.velocity τ (x.1, t)] ∧
        ∀ u ∈ Icc l r, u ≠ s → G.shadow x.1 (τ, s) = G.shadow x.1 (τ, u) → u = t := by
  obtain ⟨l, r, -, hl', hr', -, hev⟩ := h.exists_unfolding 1 one_pos
  refine ⟨l, r, hl', hr', ?_⟩
  filter_upwards [hev] with τ hτ hne
  obtain ⟨hbase, hinj, himm, htwo⟩ := hτ
  refine ⟨himm hne, fun s hs t ht hst he => ?_⟩
  rcases le_or_gt 0 (G.cuspTurn τ₀ x * G.cuspSpeed τ₀ x * (τ - τ₀)) with hp | hn
  · exact absurd (hinj hp hs ht he) hst
  obtain ⟨a, b, hla, hab, hbr, hab', hx, huniq⟩ := htwo hn
  have hor : ∀ y ∈ Icc l r, ∀ w ∈ Icc l r, y ≠ w → G.shadow x.1 (τ, y) = G.shadow x.1 (τ, w) →
      y = a ∧ w = b ∨ y = b ∧ w = a := fun y hy w hw hyw e => by
    rcases hyw.lt_or_gt with hlt | hlt
    · exact .inl (huniq y hy w hw hlt e)
    · exact .inr (huniq w hw y hy hlt e.symm).symm
  refine ⟨?_, fun u hu hus he' => ?_⟩
  · have hli : LinearIndependent ℝ ![G.velocity τ (x.1, a), G.velocity τ (x.1, b)] :=
      (G.linearIndependent_velocity_plane_iff (a := (x.1, a)) (c := (x.1, b)) hab'
        (hbase a ⟨hla, hab.le.trans hbr⟩)).2 (right_ne_zero_of_mul hx.ne)
    rcases hor s hs t ht hst he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hli, LinearIndependent.pair_symm_iff.1 hli]
  rcases hor s hs t ht hst he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases hor s hs u hu hus.symm he' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [h₂, h₄]
  · exact absurd (h₁.symm.trans h₃) hab.ne
  · exact absurd (h₃.symm.trans h₁) hab.ne
  · rw [h₂, h₄]

/-- All times near a cusp, other than its own, are times of general position. -/
theorem IsCuspAt.eventually_isGenericAt (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (h : G.IsCuspAt τ₀ x) :
    ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → G.IsGenericAt τ := by
  obtain ⟨l, r, hl, hr, hev⟩ := h.exists_window
  -- the parameters meeting an equivalent of the cusp are its equivalents
  have hcrit : ∀ {a b : Fin G.numComponents × ℝ}, SameParam x a →
      G.shadow a.1 (τ₀, a.2) = G.shadow b.1 (τ₀, b.2) → SameParam x b := fun {a b} ha e =>
    by_contra fun hb => h.not_isMeeting b ⟨(shadow_eq_of_sameParam ha τ₀).symm.trans e, hb⟩
  have himm : ∀ {a : Fin G.numComponents × ℝ}, ¬SameParam x a → G.velocity τ₀ a ≠ 0 :=
    fun {a} ha e => ha (h.sameParam a e)
  -- near an equivalent of the cusp parameters are equivalent to ones in the window
  have hin : ∀ k : ℤ, ∀ᶠ s : ℝ in 𝓝 (x.2 + (k : ℝ)), s - (k : ℝ) ∈ Icc l r := fun k => by
    have hc : Tendsto (fun s : ℝ => s - (k : ℝ)) (𝓝 (x.2 + (k : ℝ))) (𝓝 x.2) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact hc.eventually (Icc_mem_nhds hl hr)
  have hshift : ∀ (k : ℤ) (s : ℝ), SameParam (x.1, s) (x.1, s - k) := fun k s =>
    ⟨rfl, -k, by push_cast; ring⟩
  have hdist : ∀ {τ s t : ℝ} {k m : ℤ}, G.IsMeeting τ (x.1, s) (x.1, t) → s - k ≠ t - m :=
    fun {τ s t k m} hm e => hm.2 ⟨rfl, m - k, by push_cast; linarith⟩
  refine (eventually_isGenericOn_of_local (S := univ) (P := fun τ => τ ≠ τ₀) isClosed_univ
    (fun _ _ _ => trivial) (fun a _ => ?_) (fun a _ b _ hab => ?_)
    fun a _ b _ c _ hab hac => ?_).mono fun _ hτ hne => isGenericOn_univ_iff.1 (hτ hne)
  · by_cases hxa : SameParam x a
    · obtain ⟨i, s⟩ := a
      obtain ⟨hi, k, hk⟩ := hxa
      simp only at hi hk
      subst hi hk
      filter_upwards [(continuous_fst.tendsto _).eventually hev,
        continuous_snd.continuousAt.eventually (hin k)] with z hz hs hne
      rw [← velocity_eq_of_sameParam (hshift k z.2)]
      exact (hz hne).1 _ hs
    · exact (eventually_velocity_ne_zero hτ₀ (himm hxa)).mono fun _ hz _ => hz
  · by_cases hxa : SameParam x a
    · obtain ⟨i, s⟩ := a
      obtain ⟨j, t⟩ := b
      obtain ⟨hj, m, hm⟩ := hcrit hxa hab
      obtain ⟨hi, k, hk⟩ := hxa
      simp only at hi hk hj hm
      subst hi hk hj hm
      filter_upwards [(continuous_fst.tendsto _).eventually hev,
        (continuous_fst.comp continuous_snd).continuousAt.eventually (hin k),
        (continuous_snd.comp continuous_snd).continuousAt.eventually (hin m)]
        with z hz hs ht hne hmz
      rw [← velocity_eq_of_sameParam (hshift k z.2.1), ← velocity_eq_of_sameParam (hshift m z.2.2)]
      exact ((hz hne).2 _ hs _ ht (hdist hmz) (hmz.congr (hshift k _) (hshift m _)).1).1
    by_cases hs : SameParam a b
    · exact (eventually_not_isMeeting hτ₀ (himm hxa) hs).mono fun _ hz _ hm => absurd hm hz
    · exact (eventually_linearIndependent hτ₀ hab (h.transverse a b ⟨hab, hs⟩)).mono
        fun _ hz _ hm => hz hm.1
  by_cases hxa : SameParam x a
  · obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    obtain ⟨n, u⟩ := c
    obtain ⟨hj, m, hm⟩ := hcrit hxa hab
    obtain ⟨hn, q, hq⟩ := hcrit hxa hac
    obtain ⟨hi, k, hk⟩ := hxa
    simp only at hi hk hj hm hn hq
    subst hi hk hj hm hn hq
    filter_upwards [(continuous_fst.tendsto _).eventually hev,
      (continuous_fst.comp continuous_snd).continuousAt.eventually (hin k),
      ((continuous_fst.comp continuous_snd).comp continuous_snd).continuousAt.eventually (hin m),
      ((continuous_snd.comp continuous_snd).comp continuous_snd).continuousAt.eventually (hin q)]
      with z hz hs ht hu hne hmz hmz'
    have e := ((hz hne).2 _ hs _ ht (hdist hmz) (hmz.congr (hshift k _) (hshift m _)).1).2 _ hu
      (hdist hmz').symm (hmz'.congr (hshift k _) (hshift q _)).1
    simp only [Function.comp_apply] at e
    exact ⟨rfl, q - m, by push_cast; linarith⟩
  refine (eventually_sameParam_of_isMeeting hτ₀ (himm hxa)
    (himm fun hxb => hxa (hcrit hxb hab.symm)) ?_).mono fun _ hz _ => hz
  by_contra! hne
  exact hne.2.2 (h.noTriple a b c ⟨hab, hne.1⟩ ⟨hac, hne.2.1⟩)

end SurfaceFamily

end Canon
