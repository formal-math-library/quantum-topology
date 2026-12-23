/-
Empty stable loci.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CoordinateRing
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafArrow

/-!
# When the stable locus is empty

Without stable points the stable locus is empty: a semi-invariant vanishing at every point of the
fibre is nilpotent on it.  So it is empty for an arrow with `θ = 0`, whose variety is not empty.

## Main results

* `ShortProofs.QuiverReductionTests.stableLocus_eq_bot`: no stable point, no stable locus.
* `ShortProofs.QuiverReductionTests.stableLocus_arrow`: an arrow for `θ = 0` and `θ = (1, -1)`.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry SourceTargetQuiver

namespace ShortProofs.QuiverReductionTests

open QuiverSections

universe u v

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

/-- **Without a stable point of the fibre the stable locus is empty.** -/
theorem stableLocus_eq_bot
    (h : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ reductionFibre ℓ ξ, x z = 0) → ¬ FramedCoordinateRing.IsStablePoint θ x) :
    frobeniusStableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ = ⊥ := by
  simp only [frobeniusStableLocus, iSup_eq_bot]
  exact fun m f hm hf => (basicLocus_eq_bot_iff hm f).2 fun x hx =>
    by_contra fun hne => h x hx (hf x hx hne)

/-- **An arrow over `ξ ^ ℓ = 1`**: for `θ = (1, -1)` every point of its variety is stable, for
`θ = 0` none. -/
theorem stableLocus_arrow {ξ : Fin 2 → ℂˣ} (hξ : ∀ v, ξ v ^ ℓ = 1) :
    frobeniusStableLocus (parallelArrows 1) (fun _ => 1)
        (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ) = ⊤ ∧
      frobeniusStableLocus (parallelArrows 1) (fun _ => 1) (fun v => (ξ v : ℂ) ^ ℓ)
        (0 : Fin 2 → ℤ) = ⊥ := by
  constructor
  · obtain ⟨hsub, -, -⟩ := variety_arrow ℓ ξ hξ
    obtain ⟨x, hx, hval⟩ := exists_fibre_point (n := 1) hξ (fun _ => 1) (fun _ => 0) (by simp)
      (by simp)
    have hx0 : x (coord (0 : Fin 1)) ≠ 0 := by simp [(hval 0).1]
    refine top_le_iff.1 fun P _ => ?_
    rw [Subsingleton.elim P (pointOf x hx one_pos (coordClass ℓ ξ 0) hx0)]
    refine (pointOf_mem_stableLocus_iff x hx one_pos (coordClass ℓ ξ 0) hx0).2 ?_
    refine ⟨by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
    have step : U (0 : Fin 2) = ⊤ → U (1 : Fin 2) = ⊤ := fun hs =>
      (line_eq_bot_or_top _).resolve_left fun h1 => hx0 (by
        have h2 := hU (.inl (0 : Fin 1)) (fun _ => 1) (by simp [hs])
        simp only [Sum.elim_inl] at h2
        rw [h1, Submodule.mem_bot] at h2
        simpa [Matrix.vecMul, dotProduct] using congrFun h2 (0 : Fin 1))
    rcases line_eq_bot_or_top (U (0 : Fin 2)) with h0 | h0
    · rcases line_eq_bot_or_top (U (1 : Fin 2)) with h1 | h1
      · obtain ⟨v, hv⟩ := hb
        fin_cases v
        exacts [absurd h0 hv, absurd h1 hv]
      · have e0 : Module.finrank ℂ (U (0 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h0
        have e1 : Module.finrank ℂ (U (1 : Fin 2)) = 1 := by
          rw [h1, finrank_top, Module.finrank_fin_fun]
        simp [Fin.sum_univ_two, e0, e1]
    · obtain ⟨v, hv⟩ := ht
      fin_cases v
      exacts [absurd h0 hv, absurd (step h0) hv]
  · refine stableLocus_eq_bot fun x hx hs => ?_
    -- the product of the arrow and its reverse is zero, so a line is preserved
    have hzero : x (coord (0 : Fin 1)) * x (revCoord) = 0 := by
      have h1 := hx _ (Submodule.subset_span ⟨(1 : Fin 2), (0 : Fin 1), (0 : Fin 1), rfl⟩)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, momentMap_ends.2] at h1
      have hv : (ξ 1 : ℂ) ^ ℓ = 1 := by simpa using congrArg Units.val (hξ 1)
      simpa [hv, mul_comm] using h1
    rcases mul_eq_zero.1 hzero with h | h
    · exact not_isStablePoint_of_coord_eq_zero x (fun e => Subsingleton.elim e 0 ▸ h) hs
    · have h' := hs.2.2 (fun v => if v = (1 : Fin 2) then ⊤ else ⊥) ?_ ⟨(1 : Fin 2), by simp⟩
        ⟨(0 : Fin 2), by simp⟩
      · simp at h'
      · rintro (a | a) u hu <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
        · simp
        · simp only [Sum.elim_inr, zero_ne_one, ↓reduceIte, Submodule.mem_bot]
          funext j
          obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
          simp [Matrix.vecMul, dotProduct, h]

end ShortProofs.QuiverReductionTests

end
