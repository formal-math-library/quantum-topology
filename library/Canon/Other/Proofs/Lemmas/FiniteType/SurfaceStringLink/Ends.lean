import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Straighten

/-!
# String links made straight at both ends

Turning the cylinder upside down exchanges the two ends, so straightening at the bottom twice,
with a turn after each, makes the arcs of a family straight at both ends uniformly in the time,
along paths that keep straight ends straight.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] {n : ℕ}

/-- The cylinder turned upside down. -/
def flipPoint (q : S × unitInterval) : S × unitInterval := cylinderPoint q.1 (1 - (q.2 : ℝ))

omit [TopologicalSpace S] in
lemma flipPoint_cylinderPoint (p : S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flipPoint (cylinderPoint p s) = cylinderPoint p (1 - s) := by
  rw [flipPoint, cylinderPoint_height _ hs, cylinderPoint_fst]

omit [TopologicalSpace S] in
lemma flipPoint_flipPoint (q : S × unitInterval) : flipPoint (flipPoint q) = q := by
  have h : 1 - (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩
  conv_lhs => arg 1; rw [flipPoint]
  rw [flipPoint_cylinderPoint _ h, sub_sub_cancel, cylinderPoint_coe]

/-- Each arc is straight over its point up to the parameter `η`. -/
def StraightBottom (x : Fin n → S) (γ : Fin n → ℝ → S × unitInterval) (η : ℝ) : Prop :=
  ∀ i, ∀ s ∈ Icc (0 : ℝ) η, γ i s = cylinderPoint (x i) s

/-- Each arc is straight over its point from the parameter `1 - η` on. -/
def StraightTop (x : Fin n → S) (γ : Fin n → ℝ → S × unitInterval) (η : ℝ) : Prop :=
  ∀ i, ∀ s ∈ Icc (1 - η) 1, γ i s = cylinderPoint (x i) s

variable [ChartedSpace H S]

omit [ChartedSpace H S] [TopologicalSpace S] in
/-- Straight near an end for a smaller amount. -/
lemma StraightBottom.mono {x : Fin n → S} {γ : Fin n → ℝ → S × unitInterval} {η η' : ℝ}
    (h : StraightBottom x γ η) (hle : η' ≤ η) : StraightBottom x γ η' :=
  fun i s hs => h i s ⟨hs.1, hs.2.trans hle⟩

omit [ChartedSpace H S] [TopologicalSpace S] in
/-- Straight near an end for a smaller amount. -/
lemma StraightTop.mono {x : Fin n → S} {γ : Fin n → ℝ → S × unitInterval} {η η' : ℝ}
    (h : StraightTop x γ η) (hle : η' ≤ η) : StraightTop x γ η' :=
  fun i s hs => h i s ⟨by linarith [hs.1], hs.2⟩

omit [ChartedSpace H S] [TopologicalSpace S] in
/-- The two halves of being straight near the ends. -/
lemma straightBottom_top_congr {x : Fin n → S} {γ γ' : Fin n → ℝ → S × unitInterval} {η : ℝ}
    (hη : η ≤ 1) (h : ∀ i, EqOn (γ i) (γ' i) (Icc 0 1)) :
    (StraightBottom x γ η → StraightBottom x γ' η) ∧ (StraightTop x γ η → StraightTop x γ' η) :=
  ⟨fun hb i s hs => (h i ⟨hs.1, hs.2.trans hη⟩).symm.trans (hb i s hs),
    fun ht i s hs => (h i ⟨by linarith [hs.1], hs.2⟩).symm.trans (ht i s hs)⟩

/-- A profile turned upside down. -/
lemma IsProfile.flip [IsManifold I ∞ S] {x : Fin n → S} {p : Fin n → ℝ → S}
    {h : Fin n → ℝ → ℝ} (P : IsProfile I x p h) :
    IsProfile I x (fun i t => p i (1 - t)) fun i t => 1 - h i (1 - t) := by
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) t := fun t =>
    ((hasDerivWithinAt_id t _).const_sub 1)
  have hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t => 1 - h i (1 - t)) (Icc 0 1) t =
      derivWithin (h i) (Icc 0 1) (1 - t) := fun i t ht => by
    have := ((((P.height_smooth i).differentiableOn (by simp) _
      (hmaps ht)).hasDerivWithinAt.comp t (hd t) hmaps).const_sub 1).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
    simpa [Function.comp_def] using this
  refine ⟨fun i => (P.shadow_smooth i).comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
    hmaps, fun i => contDiffOn_const.sub ((P.height_smooth i).comp
      (contDiff_const.sub contDiff_id).contDiffOn hmaps),
    fun i t ht => P.shadow_interior i _ (hmaps ht), fun i => by simp [P.shadow_one],
    fun i => by simp [P.shadow_zero], fun i t ht => ?_, fun i => by simp [P.height_one],
    fun i => by simp [P.height_zero], fun i => ?_, fun i => ?_, fun i t ht => ?_,
    fun i j s hs t ht hp hh => ?_⟩
  · have := P.height_mem i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [hder i 0 (by simp), sub_zero]; exact P.height_deriv_one i
  · rw [hder i 1 (by simp), sub_self]; exact P.height_deriv_zero i
  · rw [hder i t ht]
    refine (P.velocity i _ (hmaps ht)).imp_right fun hv h0 => hv ?_
    have hu := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have hc := mfderivWithin_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := I) (g := p i)
      (f := fun t : ℝ => 1 - t) t
      ((P.shadow_smooth i _ (hmaps ht)).mdifferentiableWithinAt (by simp))
      (hd t).differentiableWithinAt.mdifferentiableWithinAt hmaps hu
    have hd1 : fderivWithin ℝ (fun t : ℝ => 1 - t) (Icc 0 1) t 1 = (-1 : ℝ) • (1 : ℝ) := by
      rw [smul_eq_mul, mul_one]
      exact (hd t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have h1 : ((-1 : ℝ) •
        (mfderivWithin 𝓘(ℝ) I (p i) (Icc 0 1) (1 - t) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) =
        (0 : EuclideanSpace ℝ (Fin 2)) := by
      refine Eq.trans ?_ h0
      change _ = mfderivWithin 𝓘(ℝ) I (p i ∘ fun t : ℝ => 1 - t) (Icc 0 1) t (1 : ℝ)
      rw [hc]
      show _ = mfderivWithin 𝓘(ℝ) I (p i) (Icc 0 1) (1 - t)
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) (Icc 0 1) t (1 : ℝ))
      rw [mfderivWithin_eq_fderivWithin]
      exact ((congrArg _ hd1).trans (ContinuousLinearMap.map_smul _ _ _)).symm
    exact (smul_eq_zero.1 h1).resolve_left (by norm_num : (-1 : ℝ) ≠ 0)
  · obtain ⟨hij, hst⟩ := P.injective i j _ (hmaps hs) _ (hmaps ht) hp (by linarith)
    exact ⟨hij, by linarith⟩

variable [IsManifold I ∞ S] [T2Space S]

omit [IsManifold I ∞ S] [T2Space S] in
/-- A smooth map of parameters into `[0, 1]` and of times makes a family of a family. -/
lemma contMDiffOn_reparam {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Φ : E' → S × unitInterval} {A : Set E'}
    {f : E → E'} {B : Set E} (hΦ : ContMDiffOn 𝓘(ℝ, E') (surfaceCylinderModel I) ∞ Φ A)
    (hf : ContDiff ℝ ∞ f) (hB : MapsTo f B A) :
    ContMDiffOn 𝓘(ℝ, E) (surfaceCylinderModel I) ∞ (fun v => Φ (f v)) B :=
  hΦ.comp hf.contMDiff.contMDiffOn hB

/-- A family turned upside down. -/
lemma IsLinkFamily.flip {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}
    (hΨ : IsLinkFamily I x Ψ) (hx : ∀ i, I.IsInteriorPoint (x i)) :
    IsLinkFamily I x fun i q => flipPoint (Ψ i (q.1, 1 - q.2)) := by
  refine ⟨fun i => ?_, fun u => ((hΨ.profile hx u).flip).isProperLinkFamily _,
    fun i u => by simp [hΨ.finish, flipPoint, cylinderPoint],
    fun i u => by simp [hΨ.start, flipPoint, cylinderPoint]⟩
  have h := contMDiffOn_cylinder_iff.1 (contMDiffOn_reparam (hΨ.smooth i)
    (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd) :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 1 - q.2))
    (B := univ ×ˢ Icc 0 1) fun q hq => ⟨mem_univ _, by linarith [hq.2.2], by linarith [hq.2.1]⟩)
  exact contMDiffOn_cylinderPoint h.1 (contDiffOn_const.sub h.2) fun q _ =>
    ⟨by linarith [(Ψ i (q.1, 1 - q.2)).2.2.2], by linarith [(Ψ i (q.1, 1 - q.2)).2.2.1]⟩

omit [ChartedSpace H S] in
/-- Beyond the unit interval the smooth transition is constant. -/
lemma exists_smoothTransition_eq (u : ℝ) :
    ∃ v ∈ Icc (0 : ℝ) 1, smoothTransition u = smoothTransition v := by
  rcases le_or_gt u 0 with h | h
  · exact ⟨0, by simp, by
      rw [smoothTransition.zero_of_nonpos h, smoothTransition.zero_of_nonpos le_rfl]⟩
  rcases le_or_gt u 1 with h' | h'
  · exact ⟨u, ⟨h.le, h'⟩, rfl⟩
  · exact ⟨1, by simp, by
      rw [smoothTransition.one_of_one_le h'.le, smoothTransition.one_of_one_le le_rfl]⟩

/-- One turn: straighten at the bottom and turn upside down. -/
theorem exists_turned {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}
    (hΨ : IsLinkFamily I x Ψ)
    (hK : ∀ u, ∃ v ∈ Icc (0 : ℝ) 1, ∀ i t, Ψ i (u, t) = Ψ i (v, t))
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) :
    ∃ R : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x R ∧
      (∀ u, ∃ v ∈ Icc (0 : ℝ) 1, ∀ i t, R i (u, t) = R i (v, t)) ∧
      ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ (∀ u, StraightTop x (fun i t => R i (u, t)) δ) ∧
        (∀ u η, η ≤ 1 / 2 → StraightTop x (fun i t => Ψ i (smoothTransition u, t)) η →
          StraightBottom x (fun i t => R i (u, t)) η) ∧
        ∀ u, ∃ Q : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x Q ∧
          (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
            Q i (0, t) = flipPoint (Ψ i (smoothTransition u, 1 - t)) ∧ Q i (1, t) = R i (u, t)) ∧
          ∀ η, η ≤ 1 / 2 → StraightBottom x (fun i t => Ψ i (smoothTransition u, t)) η →
            StraightTop x (fun i t => Ψ i (smoothTransition u, t)) η →
            ∀ l, StraightBottom x (fun i t => Q i (l, t)) (min η δ) ∧
              StraightTop x (fun i t => Q i (l, t)) (min η δ) := by
  obtain ⟨Φ, hΦs, hΦl, hΦe, hΦ0, hΦh, -, hΦd⟩ :=
    exists_straightBottom hΨ hK hx hxi one_half_pos
  choose d hd hd1 hd' hd'' using hΦd
  obtain ⟨δ, hδ, hδd, hδ2⟩ : ∃ δ > (0 : ℝ), (∀ i, δ ≤ d i) ∧ δ ≤ 1 / 2 := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1 / 2, by norm_num, fun i => isEmptyElim i, le_rfl⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min d
      exact ⟨min (d i) (1 / 2), lt_min (hd i) (by norm_num),
        fun j => (min_le_left _ _).trans (hi j), min_le_right _ _⟩
  have hM : ∀ (l w : ℝ → ℝ), ContDiff ℝ ∞ l → ContDiff ℝ ∞ w →
      IsLinkFamily I x (fun i q => flipPoint (Φ i ((l q.1, w q.1), 1 - q.2))) := fun l w hl hw => by
    refine IsLinkFamily.flip (Ψ := fun i q => Φ i ((l q.1, w q.1), q.2))
      ⟨fun i => contMDiffOn_reparam (hΦs i)
        (((hl.comp contDiff_fst).prodMk (hw.comp contDiff_fst)).prodMk contDiff_snd)
        fun q hq => ⟨mem_univ _, hq.2⟩, fun u => hΦl (l u, w u), fun i u => (hΦe i _).1,
        fun i u => (hΦe i _).2⟩ hx
  refine ⟨fun i q => flipPoint (Φ i ((1, smoothTransition q.1), 1 - q.2)),
    hM (fun _ => 1) smoothTransition contDiff_const smoothTransition.contDiff, fun u => ?_,
    δ, hδ, hδ2, fun u i s hs => ?_, fun u η hη h i s hs => ?_, fun u => ?_⟩
  · obtain ⟨v, hv, he⟩ := exists_smoothTransition_eq u
    exact ⟨v, hv, fun i t => by simp only [he]⟩
  · have h1 : 1 - s ∈ Icc 0 (d i) := ⟨by linarith [hs.2], by linarith [hs.1, hδd i]⟩
    show flipPoint _ = _
    rw [hd' i _ _ h1, flipPoint_cylinderPoint _ ⟨h1.1, h1.2.trans (hd1 i)⟩, sub_sub_cancel]
  · show flipPoint _ = _
    rw [hΦh i 1 _ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rw [show Ψ i (smoothTransition u, 1 - s) = cylinderPoint (x i) (1 - s) from
        h i (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      flipPoint_cylinderPoint _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]
  · refine ⟨fun i q => flipPoint (Φ i ((q.1, smoothTransition u), 1 - q.2)),
      hM id (fun _ => smoothTransition u) contDiff_id contDiff_const,
      fun i t ht => ⟨?_, rfl⟩, fun η hη hb ht l => ⟨fun i s hs => ?_, fun i s hs => ?_⟩⟩
    · show flipPoint _ = _
      rw [hΦ0 i _ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    · have hsη : s ≤ η := hs.2.trans (min_le_left _ _)
      show flipPoint _ = _
      rw [hΦh i l _ (1 - s) ⟨by linarith, by linarith [hs.1]⟩]
      rw [show Ψ i (smoothTransition u, 1 - s) = cylinderPoint (x i) (1 - s) from
          ht i (1 - s) ⟨by linarith, by linarith [hs.1]⟩,
        flipPoint_cylinderPoint _ ⟨by linarith, by linarith [hs.1]⟩, sub_sub_cancel]
    · have hsη : 1 - s ≤ min η δ := by linarith [hs.1]
      show flipPoint _ = _
      rw [hd'' i _ η (hb i) l (1 - s) ⟨by linarith [hs.2],
          le_min (hsη.trans (min_le_left _ _)) (hsη.trans ((min_le_right _ _).trans (hδd i)))⟩,
        flipPoint_cylinderPoint _ ⟨by linarith [hs.2],
          by linarith [hs.1, hδ2, min_le_right η δ]⟩, sub_sub_cancel]

/-- A family is straightened at both ends, uniformly in the time; for each time there are two
paths to the new link, the first between links turned upside down, which keep straight ends. -/
theorem exists_straightEnds {x : Fin n → S} {Ψ : Fin n → ℝ × ℝ → S × unitInterval}
    (hΨ : IsLinkFamily I x Ψ)
    (hK : ∀ u, ∃ v ∈ Icc (0 : ℝ) 1, ∀ i t, Ψ i (u, t) = Ψ i (v, t))
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x) :
    ∃ R : Fin n → ℝ × ℝ → S × unitInterval, IsLinkFamily I x R ∧
      ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
        (∀ u, StraightBottom x (fun i t => R i (u, t)) δ ∧
          StraightTop x (fun i t => R i (u, t)) δ) ∧
        ∀ u, smoothTransition u = u → ∃ Q₁ Q₂ : Fin n → ℝ × ℝ → S × unitInterval,
          IsLinkFamily I x Q₁ ∧ IsLinkFamily I x Q₂ ∧
          (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Q₁ i (0, t) = flipPoint (Ψ i (u, 1 - t)) ∧
            Q₂ i (0, t) = flipPoint (Q₁ i (1, 1 - t)) ∧ Q₂ i (1, t) = R i (u, t)) ∧
          ∀ η, 0 < η → η ≤ 1 / 2 → StraightBottom x (fun i t => Ψ i (u, t)) η →
            StraightTop x (fun i t => Ψ i (u, t)) η → ∃ η' > (0 : ℝ), η' ≤ 1 / 2 ∧ ∀ l,
              (StraightBottom x (fun i t => Q₁ i (l, t)) η' ∧
                StraightTop x (fun i t => Q₁ i (l, t)) η') ∧
              StraightBottom x (fun i t => Q₂ i (l, t)) η' ∧
                StraightTop x (fun i t => Q₂ i (l, t)) η' := by
  obtain ⟨R₁, hR₁, hK₁, δ₁, hδ₁, hδ₁2, ht₁, hb₁, hQ₁⟩ := exists_turned hΨ hK hx hxi
  obtain ⟨R₂, hR₂, -, δ₂, hδ₂, hδ₂2, ht₂, hb₂, hQ₂⟩ := exists_turned hR₁ hK₁ hx hxi
  refine ⟨R₂, hR₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁2, fun u =>
    ⟨(hb₂ u δ₁ hδ₁2 (ht₁ _)).mono (min_le_left _ _), (ht₂ u).mono (min_le_right _ _)⟩,
    fun u hu => ?_⟩
  obtain ⟨Q₁, hQ₁f, hQ₁e, hQ₁s⟩ := hQ₁ u
  obtain ⟨Q₂, hQ₂f, hQ₂e, hQ₂s⟩ := hQ₂ u
  refine ⟨Q₁, Q₂, hQ₁f, hQ₂f, fun i t ht => ⟨?_, ?_, (hQ₂e i t ht).2⟩, fun η hη hη2 hb ht => ?_⟩
  · rw [(hQ₁e i t ht).1, hu]
  · rw [(hQ₂e i t ht).1, (hQ₁e i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2, hu]
  · have h₁ := hQ₁s η hη2 (by rw [hu]; exact hb) (by rw [hu]; exact ht)
    have hm : min η δ₁ ≤ 1 / 2 := (min_le_left _ _).trans hη2
    have hR : StraightBottom x (fun i t => R₁ i (smoothTransition u, t)) (min η δ₁) ∧
        StraightTop x (fun i t => R₁ i (smoothTransition u, t)) (min η δ₁) := by
      have e : ∀ i, EqOn (fun t => Q₁ i (1, t)) (fun t => R₁ i (smoothTransition u, t))
          (Icc 0 1) := fun i t ht' => by
        show Q₁ i (1, t) = R₁ i (smoothTransition u, t)
        rw [(hQ₁e i t ht').2, hu]
      exact ⟨(straightBottom_top_congr (by linarith) e).1 (h₁ 1).1,
        (straightBottom_top_congr (by linarith) e).2 (h₁ 1).2⟩
    have h₂ := hQ₂s (min η δ₁) hm hR.1 hR.2
    exact ⟨min (min η δ₁) δ₂, lt_min (lt_min hη hδ₁) hδ₂, (min_le_left _ _).trans hm, fun l =>
      ⟨⟨(h₁ l).1.mono (min_le_left _ _), (h₁ l).2.mono (min_le_left _ _)⟩, h₂ l⟩⟩

end Canon.SurfaceStringLink
