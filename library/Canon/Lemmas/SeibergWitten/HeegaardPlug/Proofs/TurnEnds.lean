/-
The ends of turns do not see the exchange of two cores.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PureExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StopFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars

/-!
# The ends of turns

Two copies of the plug turn about two handles, and the cores of these handles are exchanged. The
signs of pairs of static ends at the beginning and at the end of the turns have the same product as
without the exchange, where they belong to lifts of generators.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_ends_mul_eq`
-/

open Filter HeegaardFloer FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The exchange of two cores does not change the signs at the ends of turns.** The product of the
signs of the static ends at both stops is that of the signs of the lifts. -/
theorem exists_holdsForTurns_ends_mul_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
    {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) (hF : IsThinning F) (ht : (F 0).HasTime)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
    (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (l : Fin 2 → E.spinGenerators s × ℕ)
    (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
    (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (hj : (j 0).isLeft = (j 1).isLeft) : ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ η N Q r _ Z₀ Z₁ _ _ X _ _ =>
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (G : ExactField (-o)) : StopEnd E := (G, (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∀ S, N.AreStopSigns Ω n₀ σ r (X 0) (X 1) (0, 0) (O.line _) (O.line _)
          (swapMatrix (j 0) (j 1)) S → ∀ σ₀ e,
          N.ArePairSigns Ω n₀ σ η Q r (O.line (Q.opposite.datum r)) σ₀ e →
          S (v 0 (Z₁ 0), 0) (v 1 (Z₁ 1)) * S (v 0 (Z₀ 0), 0) (v 1 (Z₀ 1)) =
            e (x 0, (l 0).2) (x 1, (l 1).2) *
              e (Function.update (x 0) (j 0) (x 0 (j 0) + w), (l 0).2)
                (Function.update (x 1) (j 1) (x 1 (j 1) + w), (l 1).2) := by
  obtain ⟨n₁, h₂⟩ := exists_holdsWithScale_liftEnd hE hD hz hF ht hcl hwind hv hw hA Ω hLT haL
    (x' := x') hm hm1 l x hxl j
  refine ⟨n₁, fun n₀ hn => ?_⟩
  obtain ⟨k, hk, h₂⟩ := h₂ n₀ hn
  have h₁ := exists_holdsWithScale_arePartners hF hwind hm1 hw hA Ω n₀ k hk
  refine ⟨1, one_pos, 1, one_pos, fun ζ _ ε₁ _ _ C _ _ _ _ =>
    ((h₁.and h₂).and (holdsWithScale_exists_isExchange hA hw)).mono ?_⟩
  rintro n d H μ B σ η N ⟨⟨h₁, hkσ, h₂⟩, h₃⟩ G G₀ Q hG hQ hG₀ hs Z₀ Z₁ K K' hK
  by_cases hl : (∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a) ∧
    ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]
  swap
  · exact .of_forall fun r D _ X X' _ h h' => (hl ⟨h, h'⟩).elim
  obtain ⟨Z, hZ, h₁'⟩ := h₁ hl.2
  have h₀ (t) : Q.opposite.frame t = fun k y => -N.frame k y := by
    have h3 := (hG.isFieldPath.frame_eq t).trans hG.frame_eq
    exact congrArg (fun e => fun k y => -e k y) h3
  have h := h₁' Q.opposite h₀ hQ
  have hJ (r) {C₀} (hC : C₀ ∈ Matrix.orthogonalGroup _ ℝ)
      (hC' : ∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft) :=
    h₃ hZ (h₀ r) (fun i y hy => (congrFun hQ y).trans (hl.2 i y hy)) hC hC'
  have h₃ (i) := h₂ G G₀ Q hG hQ hs i (hl.1 i) _ _ (.inl rfl) (hK i).1
  have h₄ (i) := h₂ G G₀ Q hG hQ hs i (hl.1 i) _ _ (.inr rfl) (hK i).2.1
  subst hQ
  let p (i : Fin 2) : N.StripLabel Ω σ n₀ Q.direction :=
    ⟨((Z₁ i, (l i).1.1, (l i).2), 0), by simp, k n σ, hkσ, _, (h₄ i).2.2⟩
  let q (i : Fin 2) : N.StripLabel Ω σ n₀ Q.direction :=
    ⟨((Z₀ i, (l i).1.1, (l i).2), 0), by simp, k n σ, hkσ, _, (h₃ i).2.2⟩
  have hp (i) : (p i).1.1.1.frame = N.frame := (hK i).2.1.frame_eq
  have hq (i) : (q i).1.1.1.frame = N.frame := (hK i).1.frame_eq
  filter_upwards [h (p 0) (p 1) rfl rfl (hp 0) (hp 1) (h₄ 0).2.2 (h₄ 1).2.2,
    h (q 0) (q 1) rfl rfl (hq 0) (hq 1) (h₃ 0).2.2 (h₃ 1).2.2,
    h (q 0) (p 1) rfl rfl (hq 0) (hp 1) (h₃ 0).2.2 (h₄ 1).2.2,
    h (p 1) (p 1) rfl rfl (hp 1) (hp 1) (h₄ 1).2.2 (h₄ 1).2.2,
    h (q 1) (q 1) rfl rfl (hq 1) (hq 1) (h₃ 1).2.2 (h₃ 1).2.2]
    with r h₅ h₆ h₇ h₈ h₉ D _ X X' hX act v _ _ O S hS σ₀ e he
  obtain ⟨S', hS', he⟩ := he
  have hf (i) : Q.opposite.frame r = (X i).frame (0, 0) := by
    have h12 := (hK i).2.2.choose_spec
    rw [((hX i).1.eq _).1, (h12.isCopyWay.start 0).1, (hK i).2.1.frame_eq]
    exact congrArg (fun e => fun k y => -e k y)
      ((hG.isFieldPath.frame_eq r).trans hG.frame_eq)
  have h10 := (hS.congr (hf 0) (hf 1) (hX 0).1.direction_eq.symm
    (hX 1).1.direction_eq.symm).mul_eq_mul (h₀ r) hj hS' hZ (fun _ => hJ r) (p := p 0)
      (p' := q 0) (q := p 1) (q' := q 1) rfl rfl (by
        rintro _ (rfl | rfl | rfl | rfl)
        exacts [h₅.1, h₆.1, h₈.1, h₉.1]) h₅.2 h₆.2 h₇.2
  refine h10.trans ?_
  have h11 (u u') (h : IsEndLabel P n₀ (l 0).1.1 (u, (l 0).2))
      (h' : IsEndLabel P n₀ (l 1).1.1 (u', (l 1).2)) :
      S' ((N.stillField η u, (l 0).1.1, (l 0).2), 0) (N.stillField η u', (l 1).1.1, (l 1).2) =
        Ω.endSign σ₀ ((l 0).1.1, 0) * e (u, (l 0).2) (u', (l 1).2) :=
    he (l 0).1.1 (u, (l 0).2) (l 1).1.1 (u', (l 1).2) 0 h h'
  have h12 := h11 _ _ (h₃ 0).1 (h₃ 1).1
  have h13 := h11 _ _ (h₄ 0).1 (h₄ 1).1
  rw [(h₃ 0).2.1, (h₃ 1).2.1] at h12
  rw [(h₄ 0).2.1, (h₄ 1).2.1] at h13
  refine (congrArg₂ (· * ·) h13 h12).trans ?_
  rw [mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_comm]

end SeibergWitten.HeegaardPlug
