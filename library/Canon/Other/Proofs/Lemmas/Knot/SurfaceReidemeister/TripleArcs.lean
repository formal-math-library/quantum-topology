import Canon.Other.Proofs.Lemmas.Analysis.TripleUnfolding
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.EventCoordinates

/-!
# Three short arcs through a triple point over a surface

Near the time of a triple point three short arcs through it cross in pairs once, with the heights
they have there, and on each arc the two crossings change places as the time passes, at speeds
tied together by the velocities of the arcs.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p} {G : SurfaceFamily A} {τ₀ : ℝ}
  {a : Fin 3 → Fin G.numComponents × ℝ}

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- The three branches of a triple point lie over one point, at different parameters. -/
lemma IsTripleAt.isMeeting (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2)) {l m : Fin 3} (hlm : l ≠ m) :
    G.IsMeeting τ₀ (a l) (a m) := by
  fin_cases l <;> fin_cases m
  all_goals first
    | exact absurd rfl hlm
    | exact h.isMeeting_top_middle
    | exact h.isMeeting_top_bottom
    | exact h.isMeeting_middle_bottom
    | exact h.isMeeting_top_middle.symm
    | exact h.isMeeting_top_bottom.symm
    | exact h.isMeeting_middle_bottom.symm

omit [T2Space F] in
/-- The crossings of three short arcs through a triple point at nearby times, read in the
coordinates at that point. -/
theorem IsTripleAt.exists_arcCrossings (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (h : G.IsTripleAt τ₀ (a 0) (a 1) (a 2))
    {b : F} (hb : b = G.shadow (a 0).1 (τ₀, (a 0).2)) {K : Fin 3 → Set ℝ}
    (hKc : ∀ l, IsCompact (K l)) (haK : ∀ l, (a l).2 ∈ interior (K l))
    (hbase : ∀ l, ∀ u ∈ K l, G.shadow (a l).1 (τ₀, u) ∈ A.base b)
    (honly : ∀ l m, ∀ u ∈ K l, ∀ v ∈ K m, G.plane b (a l).1 (τ₀, u) = G.plane b (a m).1 (τ₀, v) →
      l = m ∧ u = v ∨ u = (a l).2 ∧ v = (a m).2) :
    ∃ (s : ℝ → Fin 3 → Fin 3 → ℝ) (k : Fin 3 → Fin 3 → Fin 3 → ℝ),
      (∀ l m n, l ≠ m → l ≠ n → m ≠ n → k l m n ≠ 0) ∧
      (∀ l m n, l ≠ m → l ≠ n → m ≠ n →
        k l m n * Link.planeCross (partialParam (G.plane b (a l).1) (τ₀, (a l).2))
            (partialParam (G.plane b (a n).1) (τ₀, (a n).2)) =
          k m l n * Link.planeCross (partialParam (G.plane b (a m).1) (τ₀, (a m).2))
            (partialParam (G.plane b (a n).1) (τ₀, (a n).2))) ∧
      (∀ l m, s τ₀ l m = (a l).2 ∧ ContinuousAt (fun τ => s τ l m) τ₀) ∧
      ∀ᶠ τ in 𝓝 τ₀,
        (∀ l m, l ≠ m → s τ l m ∈ interior (K l) ∧
          G.plane b (a l).1 (τ, s τ l m) = G.plane b (a m).1 (τ, s τ m l)) ∧
        (∀ l m, l < m →
          G.height b (a m).1 (τ, s τ m l) < G.height b (a l).1 (τ, s τ l m)) ∧
        (∀ l m, ∀ u ∈ K l, ∀ v ∈ K m, G.plane b (a l).1 (τ, u) = G.plane b (a m).1 (τ, v) →
          l = m ∧ u = v ∨ l ≠ m ∧ u = s τ l m ∧ v = s τ m l) ∧
        (τ ≠ τ₀ → ∀ l m n, l ≠ m → l ≠ n → m ≠ n →
          0 < k l m n * (τ - τ₀) * (s τ l m - s τ l n)) := by
  have hsh : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) = b := fun l => by
    rcases eq_or_ne l 0 with rfl | hl
    · exact hb.symm
    · exact ((h.isMeeting hl.symm).1.symm).trans hb.symm
  have hb₀ : ∀ l, G.shadow (a l).1 (τ₀, (a l).2) ∈ A.base b := fun l =>
    (hsh l).symm ▸ A.mem_base b
  choose f hf hfe using fun l => G.exists_plane_extension (hb₀ l)
  have hp : ∀ l, partialParam (f l) (τ₀, (a l).2) =
      partialParam (G.plane b (a l).1) (τ₀, (a l).2) := fun l => by
    simp [partialParam, (hfe l).fderiv_eq]
  have ht : ∀ l, partialTime (f l) (τ₀, (a l).2) =
      partialTime (G.plane b (a l).1) (τ₀, (a l).2) := fun l => by
    simp [partialTime, (hfe l).fderiv_eq]
  have h₀ : ∀ l m, f l (τ₀, (a l).2) = f m (τ₀, (a m).2) := fun l m => by
    rw [(hfe l).self_of_nhds, (hfe m).self_of_nhds]
    exact congrArg (surfaceCoord I A.model b) ((hsh l).trans (hsh m).symm)
  have hne : ∀ l m, l ≠ m → (partialParam (f l) (τ₀, (a l).2)).1 *
      (partialParam (f m) (τ₀, (a m).2)).2 - (partialParam (f l) (τ₀, (a l).2)).2 *
        (partialParam (f m) (τ₀, (a m).2)).1 ≠ 0 := fun l m hlm => by
    rw [hp, hp]
    exact (G.linearIndependent_velocity_plane_iff (h.isMeeting hlm).1 (hb₀ l)).1
      (h.transverse _ _ (h.isMeeting hlm))
  have hspeed : ∀ l m n, l ≠ m → l ≠ n → m ≠ n → ¬∃ α β γ : ℝ,
      partialTime (f l) (τ₀, (a l).2) + α • partialParam (f l) (τ₀, (a l).2) =
          partialTime (f m) (τ₀, (a m).2) + β • partialParam (f m) (τ₀, (a m).2) ∧
        partialTime (f l) (τ₀, (a l).2) + α • partialParam (f l) (τ₀, (a l).2) =
          partialTime (f n) (τ₀, (a n).2) + γ • partialParam (f n) (τ₀, (a n).2) := by
    simp only [hp, ht]
    intro l m n hlm hln hmn ⟨α, β, γ, e₁, e₂⟩
    apply h.speed_ne
    rw [← hb]
    fin_cases l <;> fin_cases m <;> fin_cases n
    all_goals first
      | exact absurd rfl hlm
      | exact absurd rfl hln
      | exact absurd rfl hmn
      | exact ⟨α, β, γ, e₁, e₂⟩
      | exact ⟨α, γ, β, e₂, e₁⟩
      | exact ⟨β, α, γ, e₁.symm, e₁.symm.trans e₂⟩
      | exact ⟨β, γ, α, e₁.symm.trans e₂, e₁.symm⟩
      | exact ⟨γ, α, β, e₂.symm, e₂.symm.trans e₁⟩
      | exact ⟨γ, β, α, e₂.symm.trans e₁, e₂.symm⟩
  obtain ⟨s, k, hk, hrel, hs₀, hsd, huniq, hev⟩ := exists_triple_unfolding hf h₀ hne hspeed
  refine ⟨s, k, hk, fun l m n hlm hln hmn => ?_,
    fun l m => ⟨hs₀ l m, (hsd l m).continuousAt⟩, ?_⟩
  · rw [← hp, ← hp, ← hp]
    exact hrel l m n hlm hln hmn
  have hst : ∀ l m, Tendsto (fun τ => (τ, s τ l m)) (𝓝 τ₀) (𝓝 (τ₀, (a l).2)) := fun l m =>
    hs₀ l m ▸ continuousAt_id.prodMk (hsd l m).continuousAt
  have hin : ∀ᶠ τ in 𝓝 τ₀, ∀ l m, s τ l m ∈ interior (K l) ∧
      f l (τ, s τ l m) = G.plane b (a l).1 (τ, s τ l m) :=
    eventually_all.2 fun l => eventually_all.2 fun m => Eventually.and
      ((hsd l m).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (by rw [hs₀]; exact haK l))) ((hst l m).eventually (hfe l))
  -- the heights keep their order
  have hz : ∀ l m : Fin 3, l < m →
      G.height b (a m).1 (τ₀, (a m).2) < G.height b (a l).1 (τ₀, (a l).2) := by
    have h₁ := h.middle_lt_top
    have h₂ := h.bottom_lt_middle
    rw [← hb] at h₁ h₂
    intro l m hlm
    fin_cases l <;> fin_cases m
    all_goals first
      | exact absurd hlm (by decide)
      | exact h₁
      | exact h₂
      | exact h₂.trans h₁
  have hord : ∀ᶠ τ in 𝓝 τ₀, ∀ l m, l < m →
      G.height b (a m).1 (τ, s τ m l) < G.height b (a l).1 (τ, s τ l m) := by
    refine eventually_all.2 fun l => eventually_all.2 fun m => ?_
    by_cases hlm : l < m
    swap
    · exact Eventually.of_forall fun τ h' => absurd h' hlm
    have hc : ∀ l m, Tendsto (fun τ => G.height b (a l).1 (τ, s τ l m)) (𝓝 τ₀)
        (𝓝 (G.height b (a l).1 (τ₀, (a l).2))) := fun l m => by
      have h₁ : ContinuousAt (G.height b (a l).1) (τ₀, (a l).2) :=
        (A.contMDiffAt_height (hb₀ l)).continuousAt.comp
          (G.contMDiff (a l).1).continuous.continuousAt
      exact h₁.tendsto.comp (hst l m)
    exact ((hc m l).eventually_lt (hc l m) (hz l m hlm)).mono fun τ hτ _ => hτ
  have honly' : ∀ᶠ τ in 𝓝 τ₀, ∀ l m, ∀ u ∈ K l, ∀ v ∈ K m,
      G.plane b (a l).1 (τ, u) = G.plane b (a m).1 (τ, v) →
        l = m ∧ u = v ∨ l ≠ m ∧ u = s τ l m ∧ v = s τ m l := by
    refine eventually_all.2 fun l => eventually_all.2 fun m => ?_
    refine ((hKc l).prod (hKc m)).eventually_forall_of_forall_eventually
      (P := fun τ w => G.plane b (a l).1 (τ, w.1) = G.plane b (a m).1 (τ, w.2) →
        l = m ∧ w.1 = w.2 ∨ l ≠ m ∧ w.1 = s τ l m ∧ w.2 = s τ m l) (fun ⟨u, v⟩ ⟨hu, hv⟩ => ?_)
      |>.mono fun τ hτ u hu v hv => hτ (u, v) ⟨hu, hv⟩
    have h₁ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (τ₀, u, v)) (𝓝 (τ₀, u)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    have h₂ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (τ₀, u, v)) (𝓝 (τ₀, v)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
    by_cases heq : G.plane b (a l).1 (τ₀, u) = G.plane b (a m).1 (τ₀, v)
    swap
    · have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ => G.plane b (a l).1 (z.1, z.2.1) -
          G.plane b (a m).1 (z.1, z.2.2)) (τ₀, u, v) :=
        (((G.contDiffAt_plane (hbase l u hu)).continuousAt.tendsto.comp h₁).sub
          ((G.contDiffAt_plane (hbase m v hv)).continuousAt.tendsto.comp h₂))
      filter_upwards [hc.eventually_ne (sub_ne_zero.2 heq)] with z hz he
      exact absurd (sub_eq_zero.2 he) hz
    by_cases hlm : l = m
    · subst hlm
      obtain rfl : u = v := by
        rcases honly l l u hu v hv heq with h' | h'
        exacts [h'.2, h'.1.trans h'.2.symm]
      have hinj := eventually_eq_of_shadow_eq hτ₀ (i := (a l).1) (s := u) 0 (h.immersed _)
      rw [Int.cast_zero, add_zero] at hinj
      filter_upwards [hinj, h₁.eventually (G.eventually_mem_base (hbase l u hu)),
        h₂.eventually (G.eventually_mem_base (hbase l u hv))] with z hz b₁ b₂ he
      exact Or.inl ⟨rfl, by simpa using (hz ((G.plane_eq_iff b₁ b₂).1 he)).symm⟩
    · rcases honly l m u hu v hv heq with h' | ⟨rfl, rfl⟩
      · exact absurd h'.1 hlm
      filter_upwards [huniq l m hlm, h₁.eventually (hfe l), h₂.eventually (hfe m)]
        with z hz e₁ e₂ he
      exact Or.inr ⟨hlm, hz (e₁.trans (he.trans e₂.symm))⟩
  filter_upwards [hev, hin, hord, honly'] with τ hτ hτin hτord hτonly
  exact ⟨fun l m hlm => ⟨(hτin l m).1,
    (hτin l m).2.symm.trans ((hτ.1 l m hlm).trans (hτin m l).2)⟩, hτord, hτonly, hτ.2⟩

end SurfaceFamily

end Canon
