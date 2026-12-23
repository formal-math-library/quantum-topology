/-
Turns about handles in both copies of a fine field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LegSums
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnsExist

/-!
# Turns in both copies

Two copies of a fine field are exchanged beside each other. If in both copies a lift turns once
about a handle, and these handles belong to the same side of the diagram, then the signs of the
two turns multiply to those of the pairs of lifts. The closed ways have seven parts, and the signs
of the stops between them fall out.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_turn`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

/-- A product over neighbours. -/
private theorem prod_castSucc_mul_succ {n : ℕ} (T : Fin (n + 1) → ℤˣ) :
    ∏ u : Fin n, T u.castSucc * T u.succ = T 0 * T (Fin.last n) := by
  induction n with
  | zero => simp [Int.units_mul_self]
  | succ n ih =>
    have h : ∏ u : Fin n, T u.castSucc.castSucc * T u.castSucc.succ =
        T 0 * T (Fin.last n).castSucc := ih fun u => T u.castSucc
    rw [Fin.prod_univ_castSucc, h, Fin.succ_last, mul_assoc, ← mul_assoc (T (Fin.last n).castSucc),
      Int.units_mul_self, one_mul]

/-- **The parts of two ways**: their numbers give those at the ends. -/
private theorem exists_prod_mul_prod_eq {n : ℕ} [NeZero n] {e : Fin 2 → Fin n → ℝ → ℤˣ → Prop}
    (he : ∀ {i u r r' c}, r ≤ r' → e i u r' c → e i u r c) (T : Fin (n + 1) → ℤˣ)
    (h : ∀ u, ∃ r > 0, ∃ c : Fin 2 → ℤˣ, (∀ i, e i u r (c i)) ∧
      c 0 * c 1 = T u.castSucc * T u.succ) :
    ∃ r > 0, ∃ c : Fin 2 → Fin n → ℤˣ, (∀ i u, e i u r (c i u)) ∧
      (∏ u, c 0 u) * ∏ u, c 1 u = T 0 * T (Fin.last n) := by
  choose r hr c hc hT using h
  refine ⟨Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ r, (Finset.lt_inf'_iff _).2 fun u _ => hr u,
    fun i u => c u i, fun i u => he (Finset.inf'_le _ (Finset.mem_univ u)) (hc u i), ?_⟩
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun u _ => hT u, prod_castSucc_mul_succ]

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
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx hm hm1 ha hxl hj

/-- The parts of both closed ways have entries, and their product is the sign of the pairs of lifts
at both ends. -/
private theorem exists_holdsForTurns_mul_eq : ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ η N Q r _ _ _ _ _ X X' lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ O : OfficialLines, ∀ σ₀ e,
        N.ArePairSigns Ω n₀ σ η Q r (O.line (Q.opposite.datum r)) σ₀ e →
        ∃ r₁ > 0, ∃ c : Fin 2 → Fin 7 → ℤˣ, (∀ i, (∀ u : Fin 6,
          (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (u, 0) (u + 1, 0)
            (c i u.castSucc)) ∧
          (X' i).HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (6, 1) (7, 1)
            (c i (Fin.last 6))) ∧
          (∏ u, c 0 u) * ∏ u, c 1 u = e (x 0, (l 0).2) (x 1, (l 1).2) *
            e (Function.update (x 0) (j 0) (x 0 (j 0) + w), (l 0).2)
              (Function.update (x 1) (j 1) (x 1 (j 1) + w), (l 1).2) := by
  obtain ⟨n₁, h3⟩ := exists_holdsForTurns_ends_mul_eq (x' := x') hE hD hz hF ht hcl hwind hv hw hA Ω
    hLT haL hm hm1 l x hxl j hj
  refine ⟨n₁, fun n₀ hn₀ => (((holdsForTurns_legs_mul_eq hE hD hz hF ht hcl hshort hwind hv hw hA Ω
    hLT haL hx ha hx' hm hm1 l x hxl j hj n₀).and (holdsForTurns_slides_mul_eq hE hD hz hF ht hcl
      hshort hpos hwind hv hw hA Ω hLT haL hx ha hx' hm hm1 l x hxl j hj n₀)).and
        (h3 n₀ hn₀)).mono ?_⟩
  intro n d H μ B σ η N Q r G₀ Z₀ Z₁ K K' X X' lab ⟨⟨h1, h2⟩, h3⟩ h act hl hmN O σ₀ e he
  obtain ⟨S, hS, r₁, hr₁, c, hc⟩ := h1 hl hmN O
  let v (i : Fin 2) (u : Fin 8) : StopEnd E :=
    (if u = 0 then Z₁ i else if u = 7 then Z₀ i else K i (u, 0), (l i).1.1, (l i).2)
  let T (u : Fin 8) : ℤˣ := S (stopFrame u) (v 0 u, 0) (v 1 u)
  let en (i : Fin 2) (u : Fin 7) (ρ : ℝ) (c : ℤˣ) : Prop := if u = 6 then
      (X' i).HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab (l i) (O.signs ρ act a) (6, 1) (7, 1) c
    else (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs ρ act a) (u, 0) (u + 1, 0) c
  have h4 (u : Fin 7) : ∃ ρ > 0, ∃ c : Fin 2 → ℤˣ, (∀ i, en i u ρ (c i)) ∧
      c 0 * c 1 = T u.castSucc * T u.succ := by
    by_cases h5 : u = 1 ∨ u = 4
    · have h6 : ((u : ℕ) : ℝ) = 1 ∨ ((u : ℕ) : ℝ) = 4 := by rcases h5 with rfl | rfl <;> simp
      have h7 : stopFrame u.succ = stopFrame u.castSucc := by rcases h5 with rfl | rfl <;> rfl
      have h8 : u.castSucc ≠ 0 ∧ u.castSucc ≠ 7 ∧ u.succ ≠ 7 ∧ u ≠ 6 ∧ u.castSucc ≠ 3 := by
        rcases h5 with rfl | rfl <;> decide
      obtain ⟨ρ, hρ, c, hc, e1, e2⟩ := h2 hl hmN O u h6 (S (stopFrame u.castSucc))
        (hS u.castSucc h8.2.2.2.2 h8.2.1)
      refine ⟨ρ, hρ, c, fun i => (if_neg h8.2.2.2.1).mpr (hc i), ?_⟩
      have h9 (a b c : ℤˣ) : a * b * (b * c) = a * c := by
        rw [mul_assoc, ← mul_assoc b b, Int.units_mul_self, one_mul]
      simp only [T, v, if_neg h8.1, if_neg h8.2.1, if_neg h8.2.2.1, if_neg u.succ_ne_zero, h7, e1,
        e2, h9, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    · rw [not_or] at h5
      exact ⟨r₁, hr₁, fun i => c i u, hc u h5.1 h5.2⟩
  obtain ⟨ρ, hρ, c, hc, hcT⟩ := exists_prod_mul_prod_eq (e := en) (fun {i u ρ ρ' c} hρ h => by
    dsimp only [en] at h ⊢
    split_ifs at h ⊢ with h5
    exacts [h.of_signs_le hρ, h.of_signs_le hρ]) T h4
  refine ⟨ρ, hρ, c, fun i => ⟨fun u => ?_, ?_⟩, hcT.trans ?_⟩
  · have h5 := hc i u.castSucc
    rw [show en i u.castSucc ρ (c i u.castSucc) = _ from if_neg (Fin.castSucc_lt_last u).ne] at h5
    exact h5
  · exact (if_pos rfl).mp (hc i 6)
  · have h5 := hS 0 (by decide) (by decide)
    rw [show (((0 : Fin 8) : ℕ) : ℝ) = 0 by simp, show stopFrame 0 = 0 from rfl] at h5
    simpa [T, v, stopFrame] using h3 hl hmN O (S 0) h5 σ₀ e he

/-- **One turn in both copies**: the signs of the turns multiply to those of the pairs of lifts. -/
theorem exists_holdsForStars_turn : ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, HoldsForStars F w A P ν ε δ a x' m
    (Sum.elim x fun i => Function.update (x i) (j i) (x i (j i) + w))
    fun {n _ _ _ _} σ η N Q r G₀ _ Z lab =>
      (∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a) →
        (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) → ∀ {ρ κ},
        (Q.opposite.datum r).IsLimitLine ρ → SliceDatum.IsPathSign ρ κ →
        ∀ σ₀ e, N.ArePairSigns Ω n₀ σ η Q r ρ σ₀ e → ∃ c : Fin 2 → ℤˣ,
          (∀ i, Q.opposite.HasTurnSign r ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field)
            (r • (Z (.inr i)).field) (r • (Z (.inl i)).field) lab a ρ κ (l i) (c i)) ∧
          c 0 * c 1 = e (x 0, (l 0).2) (x 1, (l 1).2) *
            e (Function.update (x 0) (j 0) (x 0 (j 0) + w), (l 0).2)
              (Function.update (x 1) (j 1) (x 1 (j 1) + w), (l 1).2) := by
  obtain ⟨n₁, h⟩ := exists_holdsForTurns_mul_eq hE hD hz hF ht hcl hshort hpos hwind hv hw hA Ω hLT
    haL hx ha hx' hm hm1 l x hxl j hj
  refine ⟨n₁, fun n₀ hn₀ => (((exists_holdsForTurns_hasTurnSign hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT haL hx ha hm hm1 (fun i => (l i).1) x hxl j).and (h n₀ hn₀)).holdsForStars hA hF
      hD ht hv hw hm hm1 hxl).mono ?_⟩
  intro n d H μ B σ η N Q r G₀ G Z lab ⟨K, K', X, X', h1, h2⟩ hl hm ρ κ hρ hκ σ₀ e he
  obtain ⟨O, rfl, rfl⟩ := exists_officialLines _ hρ hκ
  obtain ⟨r₁, hr₁, c, hc, hcc⟩ := h2 hl hm O σ₀ e he
  refine ⟨fun i => ∏ u, c i u, fun i => ?_, hcc⟩
  push_cast
  exact h1 O r₁ hr₁ i (l i).2 (hl i) (fun u => c i u) (hc i).1 (hc i).2

end SeibergWitten.HeegaardPlug
