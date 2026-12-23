/-
The fields of lines that slide, near the lines that rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingLines

/-!
# Fields of lines that slide, where nothing moves

A slide moves one of the lines that lead points to the handles, in the neck of a handle. Near the
points of these lines off the neck nothing moves, and the fields of the slide do not depend on the
place and on the speed of the line.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.eventually_field_eq`: the fields near them.
-/

open Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **Near the still lines nothing moves**, except in the neck of the slide. -/
theorem AlignedField.IsSlide.eventually_field_eq {E : Slide} {j : Fin g ⊕ Fin g}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hδ : 0 < δ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {s₁ : ℝ} {y : SymmetricProductSpace S g}
    {x : Fin g ⊕ Fin g → ℝ} {G : ExactField o} (hG : N.IsStillAt j E K y x G s₁) {n : ℂ × ℝ → M}
    (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    (hζ : ζ ∈ Ioc 0 (1 / 4)) (hnN : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) {z : M} (hz : z ∈ N.stillLines y x)
    (hz' : z ∉ N.handle j '' {p | √(p 0 ^ 2 + p 1 ^ 2) ∈
      Icc (H.radius (3 / 4)) (H.radius (d - 3 / 4)) ∧ |p 2| ≤ 1}) :
    ∀ᶠ q in 𝓝 z, (∀ i, (K 0).frame i q = N.frame i q) ∧
      ∀ s, Θ s q = q ∧ ∀ r, (Γ s r).field q = G.field q := by
  have hR := H.strictMono_radius
  have hE := hK.isFlat
  have h1 := hE.one_le
  have h2 := hE.lt
  have h3 := hE.le_sub
  have hB0 : H.radius 0 < B := by linarith [hR (by linarith : 0 < d)]
  have hs : ball 0 B ⊆ (N.handle j).source := (N.isScaled j).source_eq.ge
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hcont' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  -- the part of the handle in which the line moves
  have hEB := hE.part_subset hB
  have hD : IsClosed (N.handle j '' E.part H) := ((isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage hcont).inter (isClosed_le hcont' continuous_const))
    (isBounded_ball.subset hEB)).image_of_continuousOn
      ((N.handle j).continuousOn.mono (hEB.trans hs))).isClosed
  -- the box in which the field changes
  have hbox : closedBall (0 : ℂ) (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2) ⊆
      lineBox E.first E.last ζ :=
    prod_mono (closedBall_subset_ball (by linarith [hζ.1]))
      (Icc_subset_Ioo (by linarith [hζ.1]) (by linarith [hζ.1]))
  have hnc : ContinuousOn n (lineBox E.first E.last ζ) := fun p hp =>
    (hZ.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.continuousWithinAt
  have hC : IsClosed (n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))) :=
    (((isCompact_closedBall 0 _).prod isCompact_Icc).image_of_continuousOn fun p hp =>
      (hnc p (hbox hp)).mono hbox).isClosed
  have hzC : z ∉ N.handle j '' E.part H ∪
      n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) := by
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hz' ⟨p, ⟨Icc_subset_Icc (hR.monotone (by linarith)) (hR.monotone (by linarith)) hp.1,
        hp.2⟩, rfl⟩
    · have h4 := N.neckPoint_mem_ball (j := j) (k := fun t => E.curve (0, t))
        (hE.contDiff_curve.continuous.comp (by fun_prop)) hζ.1 (by linarith [hζ.2]) h2.le
        (by linarith [hR (by linarith : E.first < d)]) (hn ▸ hnc) (hn ▸ hnN) (hbox hp)
      have h5 : n p = N.handle j (neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2)) := by
        rw [hn]
        rfl
      rw [h5] at hz hz'
      refine hz' ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos (by linarith [hp.2.1, hζ.2])).le]
        exact ⟨hR.monotone (by linarith [hp.2.1, hζ.2]), hR.monotone (by linarith [hp.2.2, hζ.2])⟩
      · obtain ⟨r, -, hr⟩ | ⟨r, t, ht, -, hr⟩ :=
          AlignedField.exists_eq_of_mem_stillLines hδ hB0 hε hF h4 hz
        · simp [hr, spacePoint]
        · simp [hline _ h4 r t ht hr]
  have hV := (hD.union hC).isOpen_compl
  have hrest {q : M} (hq : q ∈ (N.handle j '' E.part H ∪
      n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)))ᶜ) :=
    hK.eq_of_notMem q fun h => hq (.inl h)
  have hform {q : M} (hq : q ∈ (N.handle j '' E.part H ∪
      n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)))ᶜ) (s r : ℝ) :
      (Γ s r).form q = (K 0).form q := by
    have h5 := hΓ.form_eq s r q fun h => hq (.inr h)
    rw [(hrest hq).1 s] at h5
    rw [h5, ← hK.pullback_form s, pullback_congr (g := id), pullback_id]
    filter_upwards [hV.mem_nhds hq] with q hq using (hrest hq).1 s
  filter_upwards [hV.mem_nhds hzC,
    hG.eventually_eq.filter_mono (nhds_le_nhdsSet (.inl (.inl hz)))] with q hq h6
  refine ⟨(hrest hq).2, fun s => ⟨(hrest hq).1 s, fun r => (ExactField.field_eq_of_eventually ?_
    fun k => by rw [hΓ.frame_eq, hK.frame_eq s₁]).trans h6.1⟩⟩
  filter_upwards [hV.mem_nhds hq] with q hq
  rw [hform hq, ← hΓ.eq_static s₁, hform hq]

end SeibergWitten.HeegaardPlug
