/-
A move with one hit is an event, and the sign of a move of a band through threaded bands.
-/
import Canon.Lemmas.Skein.Transparency.Assembly
import Canon.Lemmas.Skein.Transparency.Event

/-!
# From events to moves

A move of a band with exactly one hit gives an event (`Skein.IsEvent`) around the time of the
hit, and away from it nothing changes.  So a rule for events, that crossing multiplies the
threading along the germs by a square root `σ` of `1`, gives the rule for all moves: `k` hits
multiply it by `σ ^ k`.

## Main results

* `Skein.IsBandMove.exists_isEvent`: the event of a move with one hit.
* `Skein.IsBandMove.germThread_eq_smul_of_isEvent`: the rule for moves with one hit.
* `Skein.IsBandMove.threadFamily_eq_pow_smul_of_isEvent`: the rule for moves.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {Q : Fin n → Prop}
  {o : Manifold.Orientation I M} {A : Rˣ} {P : Fin n → R[X]} {σ : R}

omit [IsManifold I ∞ M] [T2Space M] in
/-- **The event of a single hit.**  A move with exactly one hit, at the time `u₀`, is an event on
every interval of times about `u₀` inside `[0, 1]`; the band hit is one of the allowed ones. -/
theorem IsBandMove.exists_isEvent {F : ℝ → ℝ × ℝ → M} {S : Finset (ℝ × ℝ)}
    (h : IsBandMove I b i₀ F Q S) {p : ℝ × ℝ} (hS : S = {p}) {δ : ℝ} (hδ : 0 < δ)
    (hδ0 : δ ≤ p.1) (hδ1 : δ ≤ 1 - p.1) :
    ∃ (i₁ : Fin n) (r : ℝ), Q i₁ ∧
      IsEvent I (fun v => update b i₀ (F (p.1 + v))) i₁ i₀ r p.2 δ := by
  have hp : p ∈ S := by simp [hS]
  obtain ⟨hu, hs, i₁, hi₁, r, heq⟩ := (h.mem_iff p).1 hp
  have hI : ∀ v ∈ Icc (-δ) δ, p.1 + v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hfix : ∀ {i : Fin n}, i ≠ i₀ → ∀ f : ℝ × ℝ → M, update b i₀ f i = b i :=
    fun hi f => update_of_ne hi f b
  refine ⟨i₁, r, h.allowed p.1 hu p.2 i₁ r hi₁ heq,
    { pos := hδ
      ne := hi₁
      smooth := fun i => ?_
      periodic := fun v i s t => ?_
      fixed := fun v i hi => by simp only [hfix hi]
      immersed := fun v hv i s => ?_
      interior := fun v hv i s => ?_
      embedded := fun v hv i s s' he => ?_
      disjoint := fun i j hi hj hij s s' he => hij ?_
      unique := fun v hv i hi s s' he => ?_
      meet := ?_
      transverse := ?_ }⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (p.1 + q.1, q.2) := by fun_prop
      simp only [update_self]
      exact h.smooth.comp (contMDiff_iff_contDiff.2 h1)
    · have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ × ℝ => q.2) :=
        contMDiff_iff_contDiff.2 contDiff_snd
      have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := by simpa [hfix hi] using h.start.1 i
      simp only [hfix hi]
      exact hb.comp hsnd
  · rcases eq_or_ne i i₀ with rfl | hi
    · simpa using h.periodic (p.1 + v) s t
    · simpa [hfix hi] using h.start.2.1 i s t
  · have key : ∀ f g : ℝ × ℝ → M, f = g →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) →
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)) := by
      rintro f g rfl hg
      exact hg
    rcases eq_or_ne i i₀ with rfl | hi
    · exact key _ _ (update_self ..) ((h.germ _ (hI v hv)).2.2.1 0 s)
    · exact key _ _ ((hfix hi _).trans (hfix hi (F 0)).symm) (h.start.2.2.1 i s)
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self]
      exact (h.germ _ (hI v hv)).2.2.2.2 0 s
    · simpa [hfix hi] using h.start.2.2.2.2 i s
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [update_self] at he
      exact ((h.germ _ (hI v hv)).2.2.2.1 0 0 s s' he).2
    · simp only [hfix hi] at he
      exact (h.start.2.2.2.1 i i s s' (by simpa [hfix hi] using he)).2
  · simp only [hfix hi, hfix hj] at he
    exact (h.start.2.2.2.1 i j s s' (by simpa [hfix hi, hfix hj] using he)).1
  · simp only [update_self, hfix hi] at he
    have hcore : coreMap F (p.1 + v, Int.fract s) = b i (s', 0) := by
      have e := apply_add_int_of_periodic (h.periodic (p.1 + v)) ⌊s⌋ (Int.fract s) 0
      rw [Int.fract_add_floor] at e
      rw [coreMap, ← e, he]
    have hmem : ((p.1 + v, Int.fract s) : ℝ × ℝ) ∈ S :=
      (h.mem_iff _).2 ⟨hI v hv, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, i, hi, s', hcore⟩
    rw [hS, Finset.mem_singleton] at hmem
    have hv0 : v = 0 := by
      have := congrArg Prod.fst hmem
      simp only at this
      linarith
    have hfr : Int.fract s = p.2 := congrArg Prod.snd hmem
    have hb : b i (s', 0) = b i₁ (r, 0) := by
      rw [← hcore, hv0, add_zero, hfr]
      exact heq
    obtain ⟨hi', k, hk⟩ := h.start.2.2.2.1 i i₁ s' r (by simpa [hfix hi, hfix hi₁] using hb)
    refine ⟨hv0, hi', ⟨⌊s⌋, ?_⟩, -k, ?_⟩
    · rw [← hfr]
      exact (Int.fract_add_floor s).symm
    · rw [hk]
      push_cast
      ring
  · simpa [coreMap, hfix hi₁] using heq
  · intro w
    obtain ⟨a, d, had⟩ := h.transverse p.1 hu p.2 hs i₁ r hi₁ heq w
    refine ⟨(a.2, a.1), d, ?_⟩
    have hL : HasFDerivAt (fun q : ℝ × ℝ => (p.1 + q.2, q.1))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (p.2, 0) :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((p.2, 0) : ℝ × ℝ))).const_add p.1).prodMk
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((p.2, 0) : ℝ × ℝ)))
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (coreMap F)
        ((fun q : ℝ × ℝ => (p.1 + q.2, q.1)) (p.2, 0)) :=
      (contMDiff_coreMap h.smooth).mdifferentiableAt (by simp)
    have e := mfderiv_comp (p.2, (0 : ℝ)) hd hL.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hL.fderiv] at e
    have key : ∀ (f : ℝ × ℝ → M) (g : ℝ → M),
        f = coreMap F ∘ (fun q : ℝ × ℝ => (p.1 + q.2, q.1)) → g = (fun y => b i₁ (y, 0)) →
        (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I f (p.2, (0 : ℝ)) (a.2, a.1)) +
          (show E from mfderiv 𝓘(ℝ, ℝ) I g r d) = w := by
      rintro f g rfl rfl
      have ep : (fun q : ℝ × ℝ => (p.1 + q.2, q.1)) (p.2, 0) = p := by simp
      have hq : ∀ q, q = p → (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap F) q a) =
          (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap F) p a) := by
        rintro q rfl
        rfl
      rw [e]
      exact (congrArg (fun x : E => x + (show E from mfderiv 𝓘(ℝ, ℝ) I
        (fun y => b i₁ (y, 0)) r d)) (hq _ ep)).trans had
    refine key _ _ (funext fun q => ?_) (funext fun y => ?_)
    · simp [coreMap]
    · simp [hfix hi₁]

/-- **One hit from the rule for events.**  If every event at an allowed band multiplies the
threading along the germs by a square root `σ` of `1`, so does every move with exactly one hit. -/
theorem IsBandMove.germThread_eq_smul_of_isEvent (hσ : σ * σ = 1)
    (hev : ∀ B i₁ s₁ s₂ δ, IsEvent I B i₁ i₀ s₁ s₂ δ → Q i₁ →
      ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Ioc 0 d, germThread o A P (B v) = σ • germThread o A P (B (-v)))
    {G : ℝ → ℝ × ℝ → M} {T : Finset (ℝ × ℝ)} (hG : IsBandMove I b i₀ G Q T) (hT : T.card = 1) :
    germThread o A P (update b i₀ (G 0)) = σ • germThread o A P (update b i₀ (G 1)) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hT
  have hp01 := hG.fst_mem_Ioo (p := p) (by simp [hp])
  set δ := min p.1 (1 - p.1) with hδ
  have hδpos : 0 < δ := lt_min hp01.1 (by linarith [hp01.2])
  obtain ⟨i₁, r, hQ, he⟩ :=
    hG.exists_isEvent hp hδpos (min_le_left _ _) (min_le_right _ _)
  obtain ⟨d, hd, hrule⟩ := hev _ _ _ _ _ he hQ
  set v := min d (δ / 2) with hv
  have hv0 : 0 < v := lt_min hd (half_pos hδpos)
  have hvlo : v < p.1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_lt_of_le (half_lt_self hδpos) (min_le_left _ _))
  have hvhi : v < 1 - p.1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_lt_of_le (half_lt_self hδpos) (min_le_right _ _))
  have hjump : germThread o A P (update b i₀ (G (p.1 + v))) =
      σ • germThread o A P (update b i₀ (G (p.1 + -v))) := hrule v ⟨hv0, min_le_left _ _⟩
  have hne : ∀ x : ℝ, p.1 ≠ x → ∀ q ∈ T, q.1 ≠ x := fun x hx q hq => by
    rw [hp, Finset.mem_singleton] at hq
    rw [hq]
    exact hx
  have before := (hG.restrict (a := 0) (c := p.1 + -v) (by linarith) le_rfl (by linarith)
    (hne 0 hp01.1.ne') (hne _ (by linarith))).germThread_eq_of_card_eq_zero (by
      rw [Finset.card_eq_zero, Finset.image_eq_empty, hp, Finset.filter_eq_empty_iff]
      intro q hq hI
      rw [Finset.mem_singleton] at hq
      subst hq
      linarith [hI.2]) o A P
  have after := (hG.restrict (a := p.1 + v) (c := 1) (by linarith) (by linarith) le_rfl
    (hne _ (by linarith)) (hne 1 hp01.2.ne)).germThread_eq_of_card_eq_zero (by
      rw [Finset.card_eq_zero, Finset.image_eq_empty, hp, Finset.filter_eq_empty_iff]
      intro q hq hI
      rw [Finset.mem_singleton] at hq
      subst hq
      linarith [hI.1]) o A P
  simp only [mul_zero, mul_one, add_zero, sub_zero, zero_add, add_sub_cancel] at before after
  rw [before, ← after, hjump, smul_smul, hσ, one_smul]

/-- **The rule for moves from the rule for events.**  If every event at an allowed band multiplies
the threading along the germs by a square root `σ` of `1`, then a move with `k` hits whose two
ends are band families multiplies the threading by `σ ^ k`. -/
theorem IsBandMove.threadFamily_eq_pow_smul_of_isEvent (hσ : σ * σ = 1)
    (hev : ∀ B i₁ s₁ s₂ δ, IsEvent I B i₁ i₀ s₁ s₂ δ → Q i₁ →
      ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Ioc 0 d, germThread o A P (B v) = σ • germThread o A P (B (-v)))
    {F : ℝ → ℝ × ℝ → M} {S : Finset (ℝ × ℝ)} (h : IsBandMove I b i₀ F Q S)
    (h0 : IsBandFamily I (update b i₀ (F 0))) (h1 : IsBandFamily I (update b i₀ (F 1))) :
    threadFamily o A P (update b i₀ (F 0)) =
      σ ^ S.card • threadFamily o A P (update b i₀ (F 1)) := by
  exact IsBandMove.threadFamily_eq_pow_smul
    (fun _ _ hG hT => hG.germThread_eq_smul_of_isEvent hσ hev hT) h h0 h1

end Skein
