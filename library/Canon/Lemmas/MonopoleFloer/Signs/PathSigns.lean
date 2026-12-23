/-
Signs of operators over a cylinder whose limits run through paths.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms

/-!
# Signs when limits move

If the limits of an invertible operator over the cylinder run through two paths, its sign in normal
form changes by the product of two signs.  These depend on the paths only, and gauge transformations
of the paths keep them.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.LimitPath`: paths of limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign`: the signs of paths.

## Main results

* `FurtherProofs.InstantonKnot.IsNormalLine.exists_isMultiple`: signs in normal form are unique up
  to one sign for each orbit of limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isPathSign`: **the signs of paths** exist.
-/

open Set Filter MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [Group Γ]
  [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ σ' τ : 𝓛 → 𝓛 → BorderFunction E F}

/-- **Signs in normal form are unique** up to one sign for each orbit of limits. -/
theorem IsNormalLine.exists_isMultiple (hσ : IsNormalLine l Y 𝒟 a b C τ σ)
    (hσ' : IsNormalLine l Y 𝒟 a b C τ σ') (hΓ : IsLineAction l Y 𝒟 a b)
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t)) {s₀ : 𝓛}
    (hs₀ : ∀ g : Γ, g • s₀ ∈ C) : ∃ c : 𝓛 → ℤ, (∀ s, c s * c s = 1) ∧
      (∀ (g : Γ) s, c (g • s) = c s) ∧ ∀ s t, IsMultiple (c s * c t) (𝒟 s t) (σ s t) (σ' s t) := by
  obtain ⟨c, hc, h1⟩ := exists_isMultiple_mul h hσ.orients hσ'.orients hσ.multiplies hσ'.multiplies
  refine ⟨c, hc, fun g s => ?_, h1⟩
  obtain ⟨p, q, S, hS, i⟩ := (h s s s₀).exists.choose_spec.second.exists_isInvertible
  have h2 : c (g • s) * c (g • s₀) = c s * c s₀ := by
    have h3 := h1 (g • s) (g • s₀) (carried (a g) (b g) S)
      (by rw [corner_carried]; exact hΓ.mem g hS) (isInvertible_carried i)
    have h4 : σ (g • s) (g • s₀) (carried (a g) (b g) S) = _ := hσ.isKept g s s₀ S hS i
    have h5 : σ' (g • s) (g • s₀) (carried (a g) (b g) S) = _ := hσ'.isKept g s s₀ S hS i
    rw [h4, h5, h1 s s₀ S hS i] at h3
    linear_combination -σ s s₀ S * h3 -
      (c (g • s) * c (g • s₀) - c s * c s₀) * (hσ.orients s s₀).mul_self hS i
  have h0 : s₀ ∈ C := one_smul Γ s₀ ▸ hs₀ 1
  have h3 : c (g • s₀) * c s₀ = 1 := by
    obtain ⟨p, q, S, hS, i⟩ :=
      (h (g • s₀) (g • s₀) s₀).exists.choose_spec.second.exists_isInvertible
    have h4 := h1 (g • s₀) s₀ S hS i
    have h5 := hσ.eq_given (hs₀ g) h0 S hS i
    have h6 := hσ'.eq_given (hs₀ g) h0 S hS i
    rw [one_mul] at h5 h6
    rw [← h6, h5] at h4
    linear_combination -σ (g • s₀) s₀ S * h4 -
      (c (g • s₀) * c s₀ - 1) * (hσ.orients (g • s₀) s₀).mul_self hS i
  linear_combination c (g • s₀) * h2 + c s * h3 - c (g • s) * hc (g • s₀)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

variable (D) in
/-- Paths of limits whose terms move continuously. -/
abbrev LimitPath : Type := {p : unitInterval → D.Limit // Continuous fun z => (p z).term}

instance : MulAction D.turns D.LimitPath where
  smul g p := ⟨fun z => g • p.1 z, by
    simp only [Limit.term_smul]
    exact (continuous_turnTerm g).comp p.2⟩
  one_smul p := Subtype.ext (funext fun z => one_smul _ (p.1 z))
  mul_smul g h p := Subtype.ext (funext fun z => mul_smul g h (p.1 z))

/-- A limit which does not move. -/
def LimitPath.const (s : D.Limit) : D.LimitPath := ⟨fun _ => s, continuous_const⟩

/-- The numbers `c` are the signs by which operators over the cylinder change if their limits
move. -/
structure IsPathSign (ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (c : D.LimitPath → ℤ) : Prop where
  mul_self (p : D.LimitPath) : c p * c p = 1
  smul (g : D.turns) (p : D.LimitPath) : c (g • p) = c p
  eq_of_continuous {p q : D.LimitPath} {m n : ℕ} {S : unitInterval →
      D.spinc.pairs.jets × (Fin m → ℝ) →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin n → ℝ)} : Continuous S →
    (∀ z, corner (S z) ∈ D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term) →
    (∀ z, (S z).IsInvertible) →
      ρ (p.1 1) (q.1 1) (S 1) = c p * c q * ρ (p.1 0) (q.1 0) (S 0)

/-- **The operators over the cylinder are glued** from operators over two cylinders. -/
theorem isGlueing_limits (a : ℝ) (r s t : D.Limit) :
    IsGlueing atTop (D.cuts (-1) (by norm_num) a) (D.lines (-1) (by norm_num) r.term t.term)
      (D.lines (-1) (by norm_num) r.term s.term) (D.lines (-1) (by norm_num) s.term t.term) := by
  have h := MetricBundle.isGlueing_lineOperators
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs
    (β := (Limit.term : D.Limit → D.ZeroTerm))
  exact h Limit.isInvertible_line a r s t

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ)

private theorem isLineAction_path (z : unitInterval) :
    IsLineAction atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun p q : D.LimitPath => D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term)
      D.jetTurns D.lpTurns :=
  isLineAction (-1) (by norm_num) (τ := fun p : D.LimitPath => (p.1 z).term) fun g p =>
    Limit.carriesTerm_smul g (p.1 z)

include hρ

private theorem isNormalLine_path (z : unitInterval) :
    IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun p q : D.LimitPath => D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term)
      D.jetTurns D.lpTurns (range fun β => .const (.inr β))
      (fun _ _ => complexSigns D.jetsI D.lpI) fun p q => ρ (p.1 z) (q.1 z) :=
  hρ.comap (m := fun p : D.LimitPath => p.1 z) (fun _ _ => rfl) <| by
    rintro _ ⟨β, rfl⟩
    exact ⟨β, rfl⟩

/-- The normal form is continued along all paths of limits. -/
private theorem exists_orientsMoving :
    ∃ ς : unitInterval → D.LimitPath → D.LimitPath →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun p q : D.LimitPath => D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term)
          D.jetTurns D.lpTurns (range fun β => .const (.inr β))
          (fun _ _ => complexSigns D.jetsI D.lpI) (ς z)) ∧
      (∀ p q : D.LimitPath, IsMultiple 1
        (D.lines (-1) (by norm_num) (p.1 0).term (q.1 0).term) (ρ (p.1 0) (q.1 0)) (ς 0 p q)) ∧
      ∀ p q : D.LimitPath, ∃ K, OrientsMoving K
        (fun z => D.lines (-1) (by norm_num) (p.1 z).term (q.1 z).term) fun z => ς z p q := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have h1 := IsNormalLine.exists_lineOperators (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (hF' := D.isIdentification_pairs)
    (β := fun z (p : D.LimitPath) => (p.1 z).term) (z₀ := 0) (isNormalLine_path hρ 0)
  exact h1 (fun p => p.2) (fun z p => (p.1 z).isInvertible_line) isLineAction_path
    (by rintro z _ ⟨β, rfl⟩; rfl)

/-- **The signs by which operators change** if their limits move exist. -/
theorem exists_isPathSign : ∃ c, IsPathSign ρ c := by
  obtain ⟨ς, hς, hς', h3⟩ := exists_orientsMoving hρ
  obtain ⟨β₀⟩ : Nonempty D.ComplexTerm := inferInstance
  obtain ⟨c, hc, hc', h4⟩ := (isNormalLine_path hρ 1).exists_isMultiple (hς 1) (isLineAction_path 1)
    (fun r s t => .of_forall fun a => isGlueing_limits a.1 (r.1 1) (s.1 1) (t.1 1))
    (s₀ := .const (.inr β₀)) fun g => ⟨g • β₀, rfl⟩
  refine ⟨c, hc, hc', fun {p q m n S} hS hS' hi => ?_⟩
  obtain ⟨K, h5⟩ := h3 p q
  have h6 := h5.eq_of_continuous hS hS' hi 0 1
  have h7 := hς' p q _ (hS' 0) (hi 0)
  have h8 := h4 p q _ (hS' 1) (hi 1)
  rw [h7, h8, one_mul] at h6
  linear_combination -c p * c q * h6 - ρ (p.1 1) (q.1 1) (S 1) * (c q * c q * hc p + hc q)

end FurtherProofs.MonopoleKnot.SliceDatum
