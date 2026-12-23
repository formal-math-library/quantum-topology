/-
Quotients of a space by an involution: connectedness of the space from that of the quotient.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Quotients by an involution

Let `ι` be a continuous involution of a space `S` and `q : S → Y` a quotient map whose fibres are
the orbits `{x, ι x}`.

* `connectedSpace_of_involution_quotient`: if `Y` is connected and `ι` has a fixed point, then
  `S` is connected.  (Without a fixed point the claim fails: two copies of `Y` swapped by `ι`.)
* `continuous_mul_of_abs_le_one`: a product `b * f` of real functions is continuous as soon as
  `b` is continuous, `f` is bounded by `1` and `f` is continuous where `b` does not vanish.  This
  is the usual way to see that a map defined by an angle is continuous at a pole.
-/

/-- Let `ι` be a continuous involution of `S` and `q : S → Y` a quotient map with
`q x = q y ↔ y = x ∨ y = ι x`.  If `Y` is connected and `ι` fixes some point, then `S` is
connected: a clopen set `U` of `S` gives the clopen `ι`-invariant set of points `x` with
`x ∈ U ↔ ι x ∈ U`, which contains the fixed point, so it is everything and `U` is itself
invariant; the image of an invariant clopen set is clopen in `Y`. -/
theorem connectedSpace_of_involution_quotient {S Y : Type*} [TopologicalSpace S]
    [TopologicalSpace Y] [ConnectedSpace Y] (ι : S → S) (hι : Continuous ι)
    (hinv : ∀ x, ι (ι x) = x) (q : S → Y) (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ (y = x ∨ y = ι x)) (x₀ : S) (hx₀ : ι x₀ = x₀) :
    ConnectedSpace S := by
  have key : ∀ V : Set S, IsClopen V → (∀ x, ι x ∈ V ↔ x ∈ V) → V = ∅ ∨ V = Set.univ := by
    intro V hV hinvV
    have hsat : q ⁻¹' (q '' V) = V := by
      ext x
      constructor
      · rintro ⟨v, hv, hvx⟩
        rcases (hfib v x).1 hvx with rfl | rfl
        · exact hv
        · exact (hinvV v).2 hv
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hcl : IsClopen (q '' V) := by
      rw [← hq.isClopen_preimage, hsat]; exact hV
    rcases isClopen_iff.1 hcl with h | h
    · left
      rw [Set.image_eq_empty] at h
      exact h
    · right
      rw [← hsat, h, Set.preimage_univ]
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨x₀⟩, fun U hU => ?_⟩
  have hV : IsClopen {x | x ∈ U ↔ ι x ∈ U} := by
    have : {x | x ∈ U ↔ ι x ∈ U} = (U ∩ ι ⁻¹' U) ∪ (Uᶜ ∩ ι ⁻¹' Uᶜ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff]
      tauto
    rw [this]
    exact (hU.inter (hU.preimage hι)).union (hU.compl.inter (hU.compl.preimage hι))
  have hVinv : ∀ x, ι x ∈ {x | x ∈ U ↔ ι x ∈ U} ↔ x ∈ {x | x ∈ U ↔ ι x ∈ U} := by
    intro x
    simp only [Set.mem_ofPred_eq, hinv]
    tauto
  rcases key _ hV hVinv with h | h
  · have : x₀ ∈ {x | x ∈ U ↔ ι x ∈ U} := by simp [hx₀]
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · apply key U hU
    intro x
    have : x ∈ {x | x ∈ U ↔ ι x ∈ U} := by rw [h]; trivial
    exact this.symm

/-- If `b` is a continuous real function, `|f| ≤ 1` everywhere and `f` is continuous at every
point where `b` does not vanish, then `b * f` is continuous: at a zero of `b` the product is
squeezed between `-|b|` and `|b|`. -/
theorem continuous_mul_of_abs_le_one {X : Type*} [TopologicalSpace X] {b f : X → ℝ}
    (hb : Continuous b) (hf : ∀ p, |f p| ≤ 1) (hcont : ∀ p, b p ≠ 0 → ContinuousAt f p) :
    Continuous fun p => b p * f p := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : b p = 0
  · have h0 : Filter.Tendsto (fun p' => b p' * f p') (nhds p) (nhds 0) := by
      apply squeeze_zero_norm (a := fun p' => |b p'|)
      · intro p'
        rw [Real.norm_eq_abs, abs_mul]
        calc |b p'| * |f p'| ≤ |b p'| * 1 := by gcongr; exact hf p'
          _ = |b p'| := mul_one _
      · have : Filter.Tendsto (fun p' => |b p'|) (nhds p) (nhds |b p|) :=
          (continuous_abs.comp hb).continuousAt
        rwa [hp, abs_zero] at this
    have h1 : b p * f p = 0 := by rw [hp, zero_mul]
    have h2 : Filter.Tendsto (fun p' => b p' * f p') (nhds p) (nhds (b p * f p)) := by
      rw [h1]; exact h0
    exact h2
  · exact hb.continuousAt.mul (hcont p hp)
