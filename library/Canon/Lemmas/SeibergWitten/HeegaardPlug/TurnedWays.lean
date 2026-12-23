/-
Fields whose lines are turned about the axis of a handle in several steps.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentSaddles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WindingPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WoundField

/-!
# Fields that are turned in several steps

Three windings of a handle, one after another, make a full turn near its axis. They carry the fields
with bent necks, and at all times the field of the plug, to fields with turned handles.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_turnedWays`
-/

open Filter Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A time between `0` and `1` that runs from `1 / 6` to `5 / 6`. -/
private theorem exists_clock : let q := Real.smoothTransition
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, ρ u ∈ Icc (0 : ℝ) 1) ∧
      ∀ u, ∀ a ∈ Icc (1 : ℝ) 4, q (6 * ρ u - a) = q (u - a) := by
  intro q
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq0 {t : ℝ} (h : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos h
  have hq1 {t : ℝ} (h : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le h
  have hq01 (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let ρ (u : ℝ) : ℝ := q u * (1 - q (u - 5)) * u / 6 + q (u - 5) * (11 / 12)
  have h1 {u : ℝ} (hu : u ≤ 1) : ρ u ∈ Icc (0 : ℝ) (1 / 6) := by
    have h2 : ρ u = q u * u / 6 := by simp [ρ, hq0 (t := u - 5) (by linarith)]
    rw [h2]
    rcases le_total u 0 with hu0 | hu0
    · simp [hq0 hu0]
    · exact ⟨by have := (hq01 u).1; positivity,
        div_le_div_of_nonneg_right (mul_le_one₀ (hq01 u).2 hu0 hu) (by norm_num)⟩
  have h5 {u : ℝ} (hu : 5 ≤ u) : ρ u ∈ Icc (5 / 6 : ℝ) 1 := by
    have h2 : ρ u = (1 - q (u - 5)) * (u / 6) + q (u - 5) * (11 / 12) := by
      simp only [ρ, hq1 (show 1 ≤ u by linarith)]
      ring
    rw [h2]
    rcases le_total u 6 with hu6 | hu6
    · exact convex_Icc _ _ (x := u / 6) ⟨by linarith, by linarith⟩ (y := 11 / 12)
        ⟨by norm_num, by norm_num⟩ (sub_nonneg.2 (hq01 _).2) (hq01 _).1 (by ring)
    · rw [hq1 (t := u - 5) (by linarith)]
      norm_num
  have h15 {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 5) : ρ u = u / 6 := by
    simp [ρ, hq1 hu, hq0 (t := u - 5) (by linarith)]
  refine ⟨ρ, by fun_prop, fun u => ?_, fun u a ha => ?_⟩
  · rcases le_total u 1 with hu | hu
    · exact ⟨(h1 hu).1, (h1 hu).2.trans (by norm_num)⟩
    rcases le_total u 5 with hu' | hu'
    · rw [h15 hu hu']
      constructor <;> linarith
    · exact ⟨le_trans (by norm_num) (h5 hu').1, (h5 hu').2⟩
  · rcases le_total u 1 with hu | hu
    · rw [hq0 (t := u - a) (by linarith [ha.1]), hq0 (by linarith [ha.1, (h1 hu).2])]
    rcases le_total u 5 with hu' | hu'
    · rw [h15 hu hu', mul_div_cancel₀ u (by norm_num)]
    · rw [hq1 (t := u - a) (by linarith [ha.2]), hq1 (by linarith [ha.2, (h5 hu').1])]

variable {w d : ℝ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Fields turned by three windings**, one after another. -/
theorem AlignedField.exists_turnedWays [T2Space M] (H : Handle w d) (hw : 0 < w) {l C₀ : ℝ}
    (hl : H.core < l) (hl' : w / (π * H.core ^ 2) < l)
    {ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    {α : Fin 3 → ℝ → ℝ} (hψ : ∀ i, IsWindingPath (H.radius 1) l C₀ (α i) (ψ i)) : ∃ C,
    ∀ {thin thin' : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin' T L}
      {F : PlugField o ι a b c thin T L} {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B),
      F.form = F₀.form → N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) → 0 < μ → C < B →
      ∀ (j : Fin g ⊕ Fin g) (Φ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
        (∀ i, IsCompactlySupportedIsotopy (𝓡 3) (Φ i)) →
        (∀ i s, ∀ p ∈ ball 0 B, Φ i s (N.handle j p) = N.handle j (ψ i s p)) →
        (∀ i s, ∀ x ∉ (N.handle j).target, Φ i s x = x) →
        ∃ Ξ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ u, let q := Real.smoothTransition
          ⇑(Ξ u) = Φ 2 (q (u - 4)) ∘ Φ 1 (q (u - 3)) ∘ Φ 0 (q (u - 1))) ∧
          (∀ u ≤ 1, ⇑(Ξ u) = id) ∧ (∀ u ≥ 5, Ξ u = Ξ 5) ∧
          (∃ F' : ℝ → ExactField o, (∀ u, N.HasTurnedHandles l C 0 (F' u)) ∧
            (IsSmoothFunctionFamily fun u x k => (F' u).form x fun _ => N.frame k x) ∧
            ∀ u, pullback (𝓡 3) (𝓡 3) (Ξ u) (extDeriv (𝓡 3) (F' u).form) = extDeriv (𝓡 3) F.form) ∧
          ∀ G, N.HasBentNecks G → N.HasTurnedHandles l C 1 G ∧ ∀ (u : ℝ) (k : ℤ),
            (let q := Real.smoothTransition
             α 0 (q (u - 1)) + α 1 (q (u - 3)) + α 2 (q (u - 4)) = k) →
            ∃ G' : ExactField o, N.HasTurnedHandles l C 1 G' ∧
              pullback (𝓡 3) (𝓡 3) (Ξ u) (extDeriv (𝓡 3) G'.form) = extDeriv (𝓡 3) G.form := by
  obtain ⟨ρ, hρ, hρ1, hρq⟩ := exists_clock
  set q := Real.smoothTransition
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq0 {t : ℝ} (h : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos h
  have hq1 {t : ℝ} (h : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le h
  -- the clocks
  let σ (a s : ℝ) : ℝ := q (6 * s - a)
  have hσ (a : ℝ) : ContDiff ℝ ∞ (σ a) := by fun_prop
  have hσ0 {a : ℝ} (ha : 0 ≤ a) : σ a 0 = 0 := hq0 (by linarith)
  let X (s : ℝ) := ((ψ 0 (σ 1 s)).trans (ψ 1 (σ 3 s))).trans (ψ 2 (σ 4 s))
  have hX : IsWindingPath (H.radius 1) l C₀
      (fun s => α 0 (σ 1 s) + α 1 (σ 3 s) + α 2 (σ 4 s)) X :=
    ((hψ 0).trans (hψ 1) (hσ 1) (hσ 3) (hσ0 (by norm_num)) (hσ0 (by norm_num))).trans (hψ 2)
      contDiff_id (hσ 4) rfl (hσ0 (by norm_num))
  obtain ⟨C₁, h1⟩ := AlignedField.exists_turnedPath (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (T := T) (L := L) H hl hX.isIsotopy hX.isWinding hX.apply_eq hX.apply_of_le
  obtain ⟨C₂, h2⟩ := AlignedField.HasBentNecks.exists_hasTurnedHandles (o := o) (ι := ι) (a := a)
    (b := b) (c := c) (T := T) (L := L) H hw hl hl' hX.isIsotopy hX.isWinding hX.apply_of_le
  refine ⟨max (max C₁ C₂) (max C₀ 2), fun {thin thin' F₀ F A P ν ε δ μ B} N hF hN hμ hB j Φ hΦ hΦψ
    hΦN => ?_⟩
  simp only [max_lt_iff] at hB
  have hball (i s) {p} (hp : p ∈ ball 0 B) : ψ i s p ∈ ball 0 B :=
    (hψ i).apply_mem_ball hB.2.1.le s hp
  let Y (s : ℝ) := ((Φ 0 (σ 1 s)).trans (Φ 1 (σ 3 s))).trans (Φ 2 (σ 4 s))
  have hY : IsCompactlySupportedIsotopy (𝓡 3) Y :=
    ((hΦ 0).trans (hΦ 1) (hσ 1) (hσ 3) (hσ0 (by norm_num)) (hσ0 (by norm_num))).trans
      (hΦ 2) contDiff_id (hσ 4) rfl (hσ0 (by norm_num))
  have hYX (s) (p) (hp : p ∈ ball 0 B) : Y s (N.handle j p) = N.handle j (X s p) := by
    change Φ 2 _ (Φ 1 _ (Φ 0 _ _)) = N.handle j (ψ 2 _ (ψ 1 _ (ψ 0 _ _)))
    rw [hΦψ 0 _ p hp, hΦψ 1 _ _ (hball 0 _ hp), hΦψ 2 _ _ (hball 1 _ (hball 0 _ hp))]
  have hYN (s) (x) (hx : x ∉ (N.handle j).target) : Y s x = x := by
    change Φ 2 _ (Φ 1 _ (Φ 0 _ _)) = x
    rw [hΦN 0 _ x hx, hΦN 1 _ x hx, hΦN 2 _ x hx]
  obtain ⟨G, -, hGs, hG, hGd⟩ := h1 N hF hN hμ hB.1.1 j Y hY hYX hYN
  have hmono {C t : ℝ} {G : ExactField o} (hC : C = C₁ ∨ C = C₂) (hG : N.HasTurnedHandles l C t G) :
      N.HasTurnedHandles l (max (max C₁ C₂) (max C₀ 2)) t G :=
    hG.mono hl hF.symm F₀.scale_pos F₀.isFlatZero hN (by rcases hC with rfl | rfl <;> simp)
      (by simp) (by simpa using hB)
  have hYq (u : ℝ) : ⇑(Y (ρ u)) = Φ 2 (q (u - 4)) ∘ Φ 1 (q (u - 3)) ∘ Φ 0 (q (u - 1)) := by
    change Φ 2 (q _) ∘ Φ 1 (q _) ∘ Φ 0 (q _) = _
    rw [hρq u 1 ⟨le_rfl, by norm_num⟩, hρq u 3 ⟨by norm_num, by norm_num⟩,
      hρq u 4 ⟨by norm_num, le_rfl⟩]
  refine ⟨fun u => Y (ρ u), hYq, fun u hu => ?_, fun u hu => ?_, ⟨fun u => G (ρ u),
    fun u => hmono (.inl rfl) (hG _ (hρ1 u)),
    hGs.comp ((hρ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), fun u => ?_⟩,
    fun G₁ hG₁ => ?_⟩
  · rw [hYq, hq0 (t := u - 4) (by linarith), hq0 (t := u - 3) (by linarith),
      hq0 (t := u - 1) (by linarith), (hΦ 0).2.1, (hΦ 1).2.1, (hΦ 2).2.1]
    rfl
  · refine DFunLike.coe_injective ?_
    rw [hYq, hYq, hq1 (t := u - 4) (by linarith), hq1 (t := u - 3) (by linarith),
      hq1 (t := u - 1) (by linarith), hq1 (t := 5 - 4) (by norm_num),
      hq1 (t := 5 - 3) (by norm_num), hq1 (t := 5 - 1) (by norm_num)]
  · funext x
    ext v
    exact hGd _ x v
  · obtain ⟨h3, h4⟩ := h2 N G₁ hμ hB.1.2 hG₁
    refine ⟨hmono (.inr rfl) h3, fun u k hk => ?_⟩
    have h5 : α 0 (σ 1 (ρ u)) + α 1 (σ 3 (ρ u)) + α 2 (σ 4 (ρ u)) = k := by
      simp only [σ]
      rw [hρq u 1 ⟨le_rfl, by norm_num⟩, hρq u 3 ⟨by norm_num, by norm_num⟩,
        hρq u 4 ⟨by norm_num, le_rfl⟩]
      exact hk
    have h6 : Real.sin (k * (2 * π)) = 0 := by
      have := Real.sin_int_mul_pi (k * 2)
      push_cast at this
      rwa [mul_assoc] at this
    obtain ⟨G', hG', h7⟩ := h4 (ρ u) (hρ1 u) (fun p hp hp' => by
      rw [hX.apply_eq _ p hp hp', h5, mul_comm (2 * π), Real.cos_int_mul_two_pi, h6]
      ext i
      fin_cases i <;> simp) j (Y (ρ u)) (hYX _) (hYN _)
    refine ⟨G', hmono (.inr rfl) hG', funext fun x => ?_⟩
    ext v
    exact h7 x v

end SeibergWitten.HeegaardPlug
