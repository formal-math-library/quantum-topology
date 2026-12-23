/-
The entries of the slides of two turns.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SignedCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.WholeSlides

/-!
# The slides of two turns

Two copies of a plug turn about two handles, and in both turns a generator slides along a neck. The
first copy slides beside the second one, and then the second copy slides beside the first one. The
entries of the slides are the signs of the ends of both copies, at the beginning and at the end.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForTurns_slides_mul_eq`: **the entries of both slides.**
-/

open ContinuousLog Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)} (hE : IsGenericDiagram E)
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)

include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx ha hx' hm hm1 hxl hj

/-- **One copy slides beside the other one**, which rests. -/
private theorem holdsForTurns_hasEntry_slide (n₀ : ℕ) (i q : Fin 2) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ _ _ K _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : ℝ) : StopEnd E := (K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∀ u : ℝ, u = 1 ∨ u = 4 → ∀ S,
        N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (u, 0) (O.line _) (O.line _)
          (swapMatrix (j 0) (j 1)) S → ∃ r₁ > 0,
          (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u, 0) (u + 1, 0)
            ↑(endPairSign S i (v i u, 0) (v i.rev (u + q)) *
              endPairSign S i (v i (u + 1), 0) (v i.rev (u + q))) := by
  borelize Y
  suffices key : ∀ u : Fin 2, HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ _ _ K _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let u' : ℝ := ![1, 4] u
      let v (i : Fin 2) (u : ℝ) : StopEnd E := (K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∀ S,
        N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (u', 0) (O.line _) (O.line _)
          (swapMatrix (j 0) (j 1)) S → ∃ r₁ > 0,
          (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u', 0) (u' + 1, 0)
            ↑(endPairSign S i (v i u', 0) (v i.rev (u' + q)) *
              endPairSign S i (v i (u' + 1), 0) (v i.rev (u' + q))) by
    refine ((key 0).and (key 1)).mono ?_
    rintro n d H μ B σ η N Q r G₀ Z₀ Z₁ K K' X X' lab ⟨h0, h1⟩ h act v hact hmN O u (rfl | rfl)
    exacts [h0 hact hmN O, h1 hact hmN O]
  intro u
  obtain ⟨μ₁, hμ₁, ε₁, hε₁, hparts⟩ := exists_holds_hasEntry_turnSlide hE hD hz hF ht hcl hshort
    hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 (l i).1 (hxl i) (j i) u
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, η₂, hη₂, hsign⟩ := exists_holds_hasClockSign_slide (x' := x') hD hz hF
    hcl hwind hv hw hA Ω hm hm1 hLT haL l x hxl j hj n₀
  refine ⟨μ₁, hμ₁, min ε₁ ε₂, lt_min hε₁ hε₂, fun μ hμ ε' hε' hfine C hC hC1 hC2 hC3 => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  have hmin {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') : ∃ b'', b'' ∈ Ioc 0 b ∧ b'' ∈ Ioc 0 b' :=
    ⟨min b b', ⟨lt_min hb hb', min_le_left ..⟩, lt_min hb hb', min_le_right ..⟩
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hmin (by norm_num : (0 : ℝ) < 1 / 10) hδ₂
  obtain ⟨η₁, hη₁, hη₁'⟩ := hmin (by norm_num : (0 : ℝ) < 1 / 4) hη₂
  refine ((hparts μ hμ ε' hε'1 hfine C hC hC1 hC2 hC3 δ₁ hδ₁ η₁ hη₁).and
    (hsign ε' hε'2 hfine δ₁ hδ₁' η₁ hη₁')).mono ?_
  intro n d H μ' B σ η N ⟨hparts, hsign⟩ G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ K K' hK
  by_cases hact : ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a
  swap
  · exact .of_forall fun r D _ X X' _ h => (hact h).elim
  by_cases hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]
  swap
  · exact .of_forall fun r D _ X X' _ _ h => (hmN h).elim
  choose hZ₀ hZ₁ Θ hΘ using hK
  obtain ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, hparts⟩ := hparts G G₀ Q hG hQ hG₀ hQs (Z₀ i) (Z₁ i) (Θ i) (K i)
    (K' i) (hZ₀ i) (hZ₁ i) (hΘ i) (l i).2 (hact i)
  obtain ⟨κ, hκ, hsign⟩ := hsign G G₀ Q hG hQ hQs hact hmN μ Z₀ Z₁ Θ K K'
    (fun i => ⟨hZ₀ i, hZ₁ i, hΘ i⟩) i u Z ζ Γ hζ hn hZ hΓ
  obtain ⟨M, t, R, ht0, htM, ht, hR, hparts⟩ := hparts κ hκ
  choose x₁ x₂ z hz hsign using fun q : Fin M => hsign (t q) (ht _) (t (q + 1)) (ht _)
    (hR q).1 (R q) (hR q).2.1 (hR q).2.2.2
  obtain ⟨X₀, hX₀, hX₀m⟩ := exists_isFieldPath (turnPart (K i) u 0) hm fun y h0 => by
    simpa [h0] using hm1 y
  filter_upwards [hparts x₁ x₂ z hz X₀ hX₀ hX₀m, eventually_all.2 fun q => hsign q X₀ hX₀ hX₀m]
    with r hparts hsign D hD X X' hX
  intro h act u' v _ _ O S hS
  obtain ⟨left, right, hrigid, hentry⟩ := hparts D hD
  -- the ends of the parts
  have hend (q : Fin M) : (R q).field (-(-23)) = turnPart (K i) u (t q) ∧
      (R q).field (-23) = turnPart (K i) u (t (q + 1)) := by
    have h1 (u : ℝ) : deriv (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) u =
        -((t (q + 1) - t q) * deriv Real.smoothTransition (-u)) := by
      rw [deriv_const_add', deriv_const_mul_field, deriv_comp_neg, mul_neg]
    rw [(hR q).2.1.field_eq, (hR q).2.1.field_eq, h1, h1, neg_neg,
      Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.deriv_smoothTransition_of_nonpos (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.deriv_smoothTransition_of_one_le (by norm_num)]
    simp only [mul_zero, neg_zero, add_zero, mul_one, add_sub_cancel, hΓ.eq_static, and_self]
  choose s₀ hs₀ using fun q => (hrigid q).isNondegenerate_left.exists_isLimitAt
  choose s₁ hs₁ using fun q => (hrigid q).isNondegenerate_right.exists_isLimitAt
  simp only [hend] at hs₀ hs₁
  obtain ⟨r₁, hr₁, hentry⟩ := hentry O s₀ s₁ _ fun q' => ⟨hs₀ q', hs₁ q',
    hsign q' X (fun i => (hX i).1) O S hS _ _ _ _ (hrigid q') (hs₀ q') (hs₁ q') q (by
      fin_cases q <;> simp)⟩
  refine ⟨r₁, hr₁, ?_⟩
  -- the parts cancel
  let f (q' : ℕ) : ℤˣ := endPairSign S i (v i (u' + t q'), 0) (v i.rev (u' + q))
  have h1 (q' : ℕ) : f q' * f (q' + 1) = f (q' + 1) / f q' := by
    rw [div_eq_mul_inv, Int.units_inv_eq_self, mul_comm]
  have h2 : ∏ q' : Fin M, f q' * f (q' + 1) = f 0 * f M := by
    rw [Fin.prod_univ_eq_prod_range fun q' => f q' * f (q' + 1)]
    simp only [h1, Finset.prod_range_div]
    rw [div_eq_mul_inv, Int.units_inv_eq_self, mul_comm]
  simp only [f, ht0, htM, add_zero] at h2
  rw [← h2]
  exact hentry (X i) (hX i).1

/-- **The entries of both slides.** The first copy slides beside the second one, and then the second
copy slides beside the first one. -/
theorem holdsForTurns_slides_mul_eq (n₀ : ℕ) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ _ _ K _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : ℝ) : StopEnd E := (K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∀ u : ℝ, u = 1 ∨ u = 4 → ∀ S,
        N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (u, 0) (O.line _) (O.line _)
          (swapMatrix (j 0) (j 1)) S →
          ∃ r₁ > 0, ∃ c : Fin 2 → ℤˣ,
          (∀ i, (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u, 0) (u + 1, 0)
            (c i)) ∧
          -- the first copy slides beside the second one, and then the second copy beside the first
          c 0 = S (v 0 u, 0) (v 1 u) * S (v 0 (u + 1), 0) (v 1 u) ∧
          c 1 = S (v 0 (u + 1), 0) (v 1 u) * S (v 0 (u + 1), 0) (v 1 (u + 1)) := by
  refine ((holdsForTurns_hasEntry_slide hE hD hz hF ht hcl hshort hpos hwind hv hw hA Ω hLT haL hx
    ha hx' hm hm1 l x hxl j hj n₀ 0 0).and (holdsForTurns_hasEntry_slide hE hD hz hF ht hcl hshort
      hpos hwind hv hw hA Ω hLT haL hx ha hx' hm hm1 l x hxl j hj n₀ 1 1)).mono ?_
  rintro n d H μ B σ η N Q r G₀ Z₀ Z₁ K K' X X' lab ⟨h1, h2⟩ h act v hact hmN O u hu S hS
  obtain ⟨r₁, hr₁, h1⟩ := h1 hact hmN O u hu S hS
  obtain ⟨r₂, hr₂, h2⟩ := h2 hact hmN O u hu S hS
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, ![_, _], Fin.forall_fin_two.2
    ⟨h1.of_signs_le (min_le_left ..), h2.of_signs_le (min_le_right ..)⟩,
    by simp [endPairSign, v], by simp [endPairSign, v]⟩

end SeibergWitten.HeegaardPlug
