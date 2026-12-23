/-
The curves of small parts of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.OneMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideEndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferenceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowSlideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WaveClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# The curves of small slides

In a turn about a handle, a line slides twice in the neck of the handle. While it slides through a
small part of its way, the wide curve of the line in the plug leads from one static end to another.
A second copy of the plug rests at the beginning or at the end of the same slide.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isRestCurve`: **the curve of a small part of a slide**,
  beside a static end of the other copy.
-/

open Filter HeegaardFloer Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Bounds of strips which are larger than finitely many numbers. -/
private theorem exists_stripBounds {w : ℝ} {I : Type*} [Fintype I] {k₀ k₁ : I → ℕ → ∀ {d : ℝ},
    FineScale w d → ℕ} (hk₀ : ∀ (i : I) (n : ℕ) {d : ℝ} (σ : FineScale w d) (K : ℝ),
      k₀ i n { σ with bound := K } = k₀ i n σ)
    (hk₁ : ∀ (i : I) (n : ℕ) {d : ℝ} (σ : FineScale w d) (K : ℝ),
      k₁ i n { σ with bound := K } = k₁ i n σ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) {E₀ : ℝ}
    (hE₀ : 0 ≤ E₀) : ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
      (∀ (n : ℕ) {d : ℝ} (σ : FineScale w d) (K : ℝ), b n { σ with bound := K } = b n σ) ∧
      ∀ (n : ℕ) {d : ℝ} (σ : FineScale w d), (b n σ).ℓ = ℓ n ∧ E₀ ≤ (b n σ).exchange ∧
        ∀ i, (b n σ).IsAtLeast (k₀ i n σ) ∧ (b n σ).IsAtLeast (k₁ i n σ) := by
  let k (n : ℕ) {d : ℝ} (σ : FineScale w d) : ℝ :=
    (Finset.univ.sup fun i => max (k₀ i n σ) (k₁ i n σ) : ℕ) + (E₀ + 1)
  have hk (n : ℕ) {d : ℝ} (σ : FineScale w d) : 0 < k n σ := by positivity
  refine ⟨fun n {_} σ => ⟨k n σ, k n σ, k n σ, ℓ n, k n σ, k n σ, k n σ, hk n σ, hk n σ,
    (hk n σ).le, hℓ n, (hk n σ).le, (hk n σ).le⟩, fun n _ σ K => ?_, fun n _ σ =>
      ⟨rfl, ?_, fun i => ?_⟩⟩
  · have h1 : k n { σ with bound := K } = k n σ := by simp only [k, hk₀, hk₁]
    simp only [h1]
  · exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · obtain ⟨h1, h2⟩ := max_le_iff.1
      (Finset.le_sup (f := fun i => max (k₀ i n σ) (k₁ i n σ)) (Finset.mem_univ i))
    have h3 {j : ℕ} (hj : j ≤ Finset.univ.sup fun i => max (k₀ i n σ) (k₁ i n σ)) :
        (j : ℝ) ≤ k n σ := (Nat.cast_le.2 hj).trans (le_add_of_nonneg_right (by positivity))
    exact ⟨⟨h3 h1, h3 h1, h3 h1, h3 h1, h3 h1, h3 h1⟩, h3 h2, h3 h2, h3 h2, h3 h2, h3 h2, h3 h2⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (l : Fin 2 → E.spinGenerators s × ℕ)
  (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
  (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)

include hD hz hF hcl hwind hv hw hA hm hm1 hLT haL hxl hj

/-- **The wide curve of a small part of a slide** of the copy `i`, while the other copy rests. The
part leads from the place `t₁` of the slide to the place `t₀`. -/
theorem exists_holds_isRestCurve (n₀ : ℕ) : ∃ ε₀ > 0, ∃ δ₂ > 0, ∃ η₂ > 0, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ δ₁ ∈ Ioc 0 δ₂, ∀ η₁ ∈ Ioc 0 η₂,
    ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
      (∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) ∧
    HoldsWithScale F w A P ν ε δ fun {n d _ _ _} σ η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        (∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a) →
        (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        -- the turns of both copies
        ∀ (ζ : ℝ) (Z₀ Z₁ : Fin 2 → ExactField (-o)) (Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
          (K K' : Fin 2 → ℝ × ℝ → ExactField (-o)), (∀ i, N.IsStill η (x i) (Z₀ i) ∧
          N.IsStill η (Function.update (x i) (j i) (x i (j i) + w)) (Z₁ i) ∧
          N.IsTurnWay (l i).1.1.1 (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i)) →
        -- the slide `u` of the copy `i`
        ∀ i u : Fin 2,
        let S := turnSlide w (x i (j i) + w) u d
        let K₁ := turnPart (K i) u
        ∀ Z ζ' Γ, ζ' ∈ Ioc 0 (1 / 4) →
        let n' (p : ℂ × ℝ) : Y := N.neck (j i) (p.1 + S.curve (0, p.2), p.2)
        MapsTo n' (lineBox S.first S.last ζ') (N.handle (j i)).target →
        IsSlidingLine K₁ (Θ i u.succ) Z n' S.first S.last ζ' →
        IsSpeedFamily K₁ (Θ i u.succ) Z n' S.first S.last ζ' Γ →
        -- a small part of it
        ∃ κ > 0, ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ κ →
          let c' (t : ℝ) : ℝ := t₀ + (t₁ - t₀) * Real.smoothTransition (-t)
          ∀ R : N.SolvableSurface (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) (K₁ t₁) (K₁ t₀)
              (l i).2 (l i).2 0 δ₁ η₁,
            R.IsSliding Γ (Θ i u.succ) c' (![0, 1] u) (l i).1.1.1
              (![Function.update (x i) (j i) (x i (j i) + w), x i] u) σ.bound → R.HasRoom σ →
            let v (i : Fin 2) (t : ℝ) : StopEnd E := (K i (![1, 4] u + t, 0), (l i).1.1, (l i).2)
            ∃ Z, N.IsStripSize σ Z ∧ Z.toStripBounds = b n σ ∧
              ∃ x₁ x₂ z, R.AreLines (l i).1.1.1 (l i).1.1.1 ε₁ x₁ x₂ z ∧ ∀ q ∈ ({0, 1} : Set ℝ),
                ∃ l₁ l₀ l₂ : N.StripLabel Ω σ n₀ m,
                  l₁.1 = (v i t₁, 0) ∧ l₀.1 = (v i t₀, 0) ∧ l₂.1 = (v i.rev q, 0) ∧
                  ∃ X, N.IsRestCurve Ω σ Z (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y)
                    (![swapMatrix (j 0) (j 1), (swapMatrix (j 0) (j 1))ᵀ] i) z l₁ l₀ l₂ X := by
  have hx (p : Fin 2 × Fin 2) (k : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
      P k (![Function.update (x p.1) (j p.1) (x p.1 (j p.1) + w), x p.1] p.2 k) ∈
        points (l p.1).1.1.1 := by
    obtain ⟨i, u⟩ := p
    fin_cases u
    exacts [hA.mem_points_update (hxl i) (j i) k, hxl i k]
  have hmin {f : Fin 2 × Fin 2 → ℝ} (hf : ∀ p, 0 < f p) : ∃ a > 0, ∀ p, a ≤ f p := by
    obtain ⟨q, hq⟩ := Finite.exists_min f
    exact ⟨f q, hf q, hq⟩
  obtain ⟨C, hC, hclock⟩ := exists_smoothTransition_clock
  obtain ⟨ε₀, hε₀, hone⟩ := exists_holds_hasOneMonopole_turn (s := s) hD hz hF hcl hv hwind hm hm1
    hw hA
  choose δ₂ hδ₂ η₂ hη₂ hM using fun p : Fin 2 × Fin 2 => exists_holds_plugLine_slide hD hF hwind
    hw hA Ω hm hm1 (l p.1).1.1 (hx p) (j p.1) (turnSlide w (x p.1 (j p.1) + w) p.2)
  choose k₀ hk₀ hstop using fun p : Fin 2 × Fin 2 => exists_holds_isEndCurve_slide hD hz hF hcl
    hv hwind hm hm1 hw hA Ω (l p.1).1.1 (hx p) (j p.1) (turnSlide w (x p.1 (j p.1) + w) p.2)
  obtain ⟨E₀, hE₀, hex⟩ := hA.exists_holds_isExchangeScale hw
  obtain ⟨δ₃, hδ₃, hδ⟩ := hmin hδ₂
  obtain ⟨η₃, hη₃, hη⟩ := hmin hη₂
  refine ⟨ε₀, hε₀, δ₃, hδ₃, η₃, hη₃, fun ε₁ hε₁ hfine δ₁ hδ₁ η₁ hη₁ => ?_⟩
  choose k₁ hk₁ hline using fun p => hM p hfine δ₁ ⟨hδ₁.1, hδ₁.2.trans (hδ p)⟩ η₁
    ⟨hη₁.1, hη₁.2.trans (hη p)⟩
  obtain ⟨b, hb, hbk⟩ := exists_stripBounds hk₀ hk₁ (fun n => ε n * δ n / 40)
    (fun n => div_pos (mul_pos (hA.pos_left n) (hA.pos_right n)) (by norm_num)) hE₀.le
  have hsize : HoldsWithScale F w A P ν ε δ fun {_ d _ _ _} σ _ _ =>
      156 ≤ σ.room ∧ 0 < σ.bound ∧ 2 < d :=
    .of_isFlat ⟨156, 3, 1, one_pos, fun l d _ _ _ _ hl hd _ _ _ => .of_forall fun _ => by
      filter_upwards [eventually_gt_atTop 0] with K hK
      exact .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall
        fun _ _ _ => ⟨hl, hK, by linarith⟩⟩
  refine ⟨b, hb, ((HoldsWithScale.finite_forall fun p => ((hstop p).and (hline p)).and
    ((hone ε₁ hε₁ hfine (l p.1).1 (x p.1) (hxl p.1) (j p.1)).holdsWithScale.and
      (holdsWithScale_le_bound F w A P ν ε δ (fun n _ σ => (k₀ p n σ : ℝ)) fun n _ σ K => by
        rw [hk₀ p]))).and
    ((hex.and (holdsWithScale_sign_eq_one hA Ω n₀ b hb)).and
      ((hA.holdsWithScale_isRaised hF hwind).and ((hA.holdsWithScale_hasSameEnd hF hD hw Ω m
        (hx (0, 0))).and hsize)))).mono ?_⟩
  rintro n d H μ B σ η N
    ⟨hp, ⟨hex, hsign⟩, ⟨hH, hcore, hε, hμ, hshort⟩, hsame, hroom, hbound, hd⟩
  intro G G₀ Q hG hQm hs hl hmH ζ Z₀ Z₁ Θ K K' hK i u S K₁ Z ζ' Γ hζ' n' hn' hZ hΓ
  replace hε : ε n ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hA.pos_left n, by linarith [hε.2]⟩
  have hT (i : Fin 2) : ((l i).2 : ℝ) < T := by
    linarith [hl i, hF.action_nonneg hD hv (l i).1.1 n]
  have hstill (p : Fin 2 × Fin 2) : N.IsStill η
      (![Function.update (x p.1) (j p.1) (x p.1 (j p.1) + w), x p.1] p.2)
        (![Z₁ p.1, Z₀ p.1] p.2) := by
    obtain ⟨i, u⟩ := p
    fin_cases u
    exacts [(hK i).2.1, (hK i).1]
  have hbase (i u : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit
      (N.inFrame (turnPart (K i) u t)).field y ⬝ᵥ N.exchangeUnit (turnPart (K i) u t).field y := by
    obtain ⟨κ, hκ, h⟩ := (hK i).2.2.exists_le_one_add_exchangeUnit hD.lt hcore
    rw [turnPart_of_mem ht]
    refine ⟨κ, hκ, h _ ?_⟩
    fin_cases u
    · exact .inl (show 1 + t ∈ Icc (0 : ℝ) 3 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact .inr (show 4 + t ∈ Icc (4 : ℝ) 6 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hs₁ (u : Fin 2) : (![0, 1] u : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases u <;> simp
  -- the labels of the static ends
  have hlabel (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ l' : N.StripLabel Ω σ n₀ m,
      l'.1 = ((K i (![1, 4] u + t, 0), (l i).1.1, (l i).2), 0) ∧
        ∀ Z : StripSize (E.genus + 1 - 1), Z.toStripBounds = b n σ → l'.IsOver Z := by
    obtain ⟨⟨h1, -⟩, -, h2⟩ := hp (i, u)
    obtain ⟨X, hX⟩ := h1 G₀ Q s hG.frame_eq hG.isFieldPath hG.isFitting hQm (l i).1.2 hs _
      (hstill (i, u)) _ _ ((hK i).2.2.isSlide u) ζ (fun t _ => (hK i).2.2.isVariant_slide u t) _
      (hs₁ u) ((hK i).2.2.isStillAt u) (hbase i u) _ (hT i) t ht
    rw [turnPart_of_mem ht] at hX
    exact ⟨⟨(_, 0), by simp, _, h2, X, hX⟩, rfl, fun Z hZ => ⟨_, hZ ▸ ((hbk n σ).2.2 (i, u)).1,
      hX.isEndCurve_endCurve⟩⟩
  -- the lines
  obtain ⟨κ, hκ, hline⟩ := (hp (i, u)).1.2 (hQm ▸ hG.isFitting) _ (hstill (i, u)) _ _
    ((hK i).2.2.isSlide u) ζ (fun t _ => (hK i).2.2.isVariant_slide u t) _ (hs₁ u)
    ((hK i).2.2.isStillAt u) (hbase i u) Z ζ' Γ hζ' hn' hZ hΓ _ (hT i)
  refine ⟨κ / C, by positivity, fun t₀ ht₀ t₁ ht₁ ht => ?_⟩
  intro c' R hR hroom' v
  obtain ⟨hc, hc₁, hc₀, hcC⟩ := hclock t₀ ht₀ t₁ ht₁
  have hCκ : C * |t₁ - t₀| ≤ κ := (le_div_iff₀' hC).1 ht
  obtain ⟨-, x₁, x₂, z, hz, hΛ⟩ := hline c' t₁ t₀ hc hc₁ hc₀ (fun t =>
    ⟨(hcC t).1, (hcC t).2.1.trans hCκ, (hcC t).2.2.trans hCκ⟩) R hR hroom'
  obtain ⟨Z', hZ'b, hZ'⟩ := N.exists_isStripSize (s := σ) hroom hbound hw hd hε.2 hμ.1 (b n σ)
    (hbk n σ).1
  refine ⟨Z', hZ', hZ'b, x₁, x₂, z, hz, fun q hq => ?_⟩
  obtain ⟨Λ, rfl, hΛn, hΛl, hΛF, hΛZ, hΛS, hΛ⟩ := hΛ hZ' (hZ'b ▸ ((hbk n σ).2.2 (i, u)).2)
  obtain ⟨l₁, hl₁, hl₁Z⟩ := hlabel i ht₁
  obtain ⟨l₀, hl₀, hl₀Z⟩ := hlabel i ht₀
  obtain ⟨l₂, hl₂, hl₂Z⟩ := hlabel i.rev (t := q) (by rcases hq with h | h <;> rw [h] <;> simp)
  have hfr (t : ℝ) : (K₁ t).frame = (K₁ 0).frame := ((hK i).2.2.isSlide u).frame_eq t
  have e₁ : l₁.1.1.1 = K₁ t₁ := by
    rw [hl₁]
    exact (turnPart_of_mem ht₁).symm
  have e₀ : l₀.1.1.1 = K₁ t₀ := by
    rw [hl₀]
    exact (turnPart_of_mem ht₀).symm
  -- the monopoles at the ends
  have hmon {l' : N.StripLabel Ω σ n₀ m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hl' : l'.1 = (v i t, 0)) (hl'Z : l'.IsOver Z') :
      (∀ᶠ r in atTop, (F n).HasOneMonopole m ε₁ r (l i).1.1.1 (l i).2 (K₁ t)) ∧
      ∀ᶠ r in atTop, IsStationary (K₁ t).isFrame (fun y => (K₁ t).vector (m y) y)
        (fun _ => (r • (K₁ t).field, 0)) (l'.curve.monopole r) ∧ (F n).HasLabel m ε₁ (l i).1.1.1
          (l i).2 ((l'.curve.monopole r).1, (√r)⁻¹ • (l'.curve.monopole r).2) := by
    obtain ⟨k, -, h⟩ := hl'Z
    have h1 := h.isStationary.and (h.hasLabel ((hF.isFine_iff n).2 hfine))
    rw [hl'] at h1
    have h2 : K₁ t = K i (![1, 4] u + t, 0) := turnPart_of_mem ht
    rw [h2]
    refine ⟨((hp (i, u)).2.1 G₀ (Z₀ i) (Z₁ i) Q hG.frame_eq hG.isFieldPath hG.isFitting hQm hs
      (hK i).1 (hK i).2.1 ζ _ _ _ (hK i).2.2 _ ?_).mono fun r h => h _ (hT i), h1⟩
    clear * - ht
    fin_cases u
    · exact ⟨by simpa using by linarith [ht.1], by simpa using by linarith [ht.2]⟩
    · exact ⟨by simpa using by linarith [ht.1], by simpa using by linarith [ht.2]⟩
  -- the fields at the ends
  have hrest {t' : ℝ} {f : Filter ℝ} (hf : f = atBot ∨ f = atTop) (h : ∀ᶠ t in f, c' t = t') :
      ∀ᶠ t in f, (Λ.surface.field t).field = (K₁ t').field := by
    have h1 : ∀ᶠ t in f, deriv c' t = 0 := by
      rcases hf with rfl | rfl
      · obtain ⟨a, ha⟩ := eventually_atBot.1 h
        filter_upwards [eventually_lt_atBot a] with t ht
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => t') (mem_of_superset (Iio_mem_nhds ht)
          fun s hs => ha s (le_of_lt hs)), deriv_const]
      · obtain ⟨a, ha⟩ := eventually_atTop.1 h
        filter_upwards [eventually_gt_atTop a] with t ht
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => t') (mem_of_superset (Ioi_mem_nhds ht)
          fun s hs => ha s (le_of_lt hs)), deriv_const]
    filter_upwards [h, h1] with t h h1
    rw [hΛF, hR.field_eq, h, h1, hΓ.eq_static]
  have hu (y : Y) : (K₁ 0).vector (m y) y = l₁.1.1.1.vector (m y) y := by
    simp only [e₁, ExactField.vector, hfr t₁]
  have hscale := hex Z' hZ' (hZ'b ▸ (hbk n σ).2.1)
  -- the ends of the curve
  have hend {l' : N.StripLabel Ω σ n₀ m} {t ς : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hl' : l'.1 = (v i t, 0)) (hl'Z : l'.IsOver Z') (hς : ς ∈ ({-1, 1} : Set ℝ))
      (h : (if ς = 1 then t₀ else t₁) = t) : ∃ X₀,
        Λ.curve.IsEnd (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) Z' ς X₀ ∧
        X₀.HasSameEnd (K₁ 0).isFrame (fun y => (K₁ 0).vector (m y) y) Z'
          (l'.curve.curve.turned (N.wholeTurn l'.1.2)) := by
    obtain ⟨X₀, h1, h2, h3, h4⟩ := hΛ ς hς
    have h5 : l'.1.1.1 = K₁ t := by
      rw [hl']
      exact (turnPart_of_mem ht).symm
    obtain ⟨k, hk, hX'⟩ := hl'Z
    have h6 : (K₁ 0).frame = l'.1.1.1.frame := by rw [h5, hfr t]
    obtain ⟨h7, h8⟩ := ExactField.of_frame_eq h6 (p := fun e he u => X₀.IsWide he u Z'.K Z'.κ Z'.A
      Z'.r Z'.ℓ Z'.α Z'.β Z'.h Z'.p Z'.q Z'.q' ∧ N.HasPlainWalls σ Z' he u X₀) ⟨h1.isWide, h2⟩
    have h9 : N.wholeTurn l'.1.2 = 1 := by
      rw [hl']
      exact funext fun t => congrFun FloerAnalysis.Orientation.middleTurn_zero _
    obtain ⟨ξ, η', h4⟩ := h4
    rw [h] at h4
    rw [h9, WideCurve.turned_one]
    refine ⟨X₀, h1, ExactField.of_frame_eq h6.symm (p := fun e he u => X₀.HasSameEnd he u Z'
      l'.curve.curve) (hsame hZ' hk hX' rfl rfl (ξ := ξ) (h := η') ?_ h7 h1.isStatic
        h1.eq_empty h8 ?_)⟩
    · rw [h5, hl']
      exact h4
    · rw [hl']
      exact h3
  refine ⟨l₁, l₀, l₂, hl₁, hl₀, hl₂, _, Λ.isRestCurve hscale hcore hH hshort hm1
    (fun k k' hk => N.eq_of_swapMatrix_ne_zero hmH hj i hk hscale.right_add_le) hΛn hΛl hΛZ
    (by rw [hl₂]) ⟨hl₁Z _ hZ'b, hl₀Z _ hZ'b, hl₂Z _ hZ'b⟩ ⟨by rw [e₁, hfr], by rw [e₀, hfr]⟩ hu ?_
    ⟨?_, ?_⟩ ?_ ?_⟩
  · rintro p (rfl | rfl)
    exacts [hend ht₁ hl₁ (hl₁Z _ hZ'b) (.inl rfl) (if_neg (by norm_num)),
      hend ht₀ hl₀ (hl₀Z _ hZ'b) (.inr rfl) (if_pos rfl)]
  · rw [e₁]
    exact hrest (.inl rfl) hc₁
  · rw [e₀]
    exact hrest (.inr rfl) hc₀
  · obtain ⟨h1, h2⟩ := hmon ht₁ hl₁ (hl₁Z _ hZ'b)
    obtain ⟨h3, h4⟩ := hmon ht₀ hl₀ (hl₀Z _ hZ'b)
    exact hz.eventually_tendsToField (ExactField.direction_eq hm1) hm1 h1 h3 h2 h4
  · intro σ₁ hσ h1 h2
    exact hsign hZ' hZ'b Λ.hasLine.isWide hΛS hσ (congrArg (fun l => (l.1.2.1, l.2)) hl₁)
      (congrArg (fun l => (l.1.2.1, l.2)) hl₀) h1 h2

end SeibergWitten.HeegaardPlug
