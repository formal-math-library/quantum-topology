import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Chain maps of replacements compose and null maps form an ideal

Chain maps relative to the outside compose, those null up to homotopy relative to it absorb chain
maps on both sides, and equivalences compose, reverse and stay equivalences over a larger disc.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' D'' : LinkDiagram} {L : DiagramMatching D D'} {L' : DiagramMatching D' D''}
  {n : ℕ} {p p' : ZMod 2} {q q' : ℤ} {f f₁ f₂ : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}

/-! ### Maps of one replacement -/

/-- A rational multiple of a chain map is one. -/
lemma IsChainMap.smul (r : ℚ) (hf : L.IsChainMap n p q f) : L.IsChainMap n p q (r • f) := by
  obtain ⟨h₁, h₂, h₃, K, k₁, k₂, k₃⟩ := hf
  refine ⟨h₁.smul r, h₂.smul r, ?_, r • K, k₁.smul r, k₂.smul r, ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, h₃, smul_comm r]
  · refine LinearMap.ext fun v => ?_
    have e := LinearMap.congr_fun k₃ v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul] at e ⊢
    linear_combination (norm := module) r • e

/-- Chain maps of one degree add. -/
lemma IsChainMap.add (hf₁ : L.IsChainMap n p q f₁) (hf₂ : L.IsChainMap n p q f₂) :
    L.IsChainMap n p q (f₁ + f₂) := by
  obtain ⟨a₁, a₂, a₃, K, k₁, k₂, k₃⟩ := hf₁
  obtain ⟨b₁, b₂, b₃, K', k₁', k₂', k₃'⟩ := hf₂
  refine ⟨a₁.add b₁, a₂.add b₂, ?_, K + K', k₁.add k₁', k₂.add k₂', ?_⟩
  · rw [LinearMap.comp_add, LinearMap.add_comp, a₃, b₃, smul_add]
  · refine LinearMap.ext fun v => ?_
    have e₁ := LinearMap.congr_fun k₃ v
    have e₂ := LinearMap.congr_fun k₃' v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_add] at e₁ e₂ ⊢
    linear_combination (norm := module) e₁ + e₂

/-- A rational multiple of a null map is null. -/
lemma IsNullHomotopic.smul (r : ℚ) (hf : L.IsNullHomotopic n p q f) :
    L.IsNullHomotopic n p q (r • f) := by
  obtain ⟨h, K, h₁, h₂, h₃, k₁, k₂, rfl⟩ := hf
  refine ⟨r • h, r • K, h₁.smul r, h₂.smul r, ?_, k₁.smul r, k₂.smul r, ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, h₃, smul_comm r]
  · simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_comm r]

/-- Null maps add. -/
lemma IsNullHomotopic.add (hf₁ : L.IsNullHomotopic n p q f₁) (hf₂ : L.IsNullHomotopic n p q f₂) :
    L.IsNullHomotopic n p q (f₁ + f₂) := by
  obtain ⟨h, K, h₁, h₂, h₃, k₁, k₂, rfl⟩ := hf₁
  obtain ⟨h', K', h₁', h₂', h₃', k₁', k₂', rfl⟩ := hf₂
  refine ⟨h + h', K + K', h₁.add h₁', h₂.add h₂', ?_, k₁.add k₁', k₂.add k₂', ?_⟩
  · rw [LinearMap.comp_add, h₃, h₃', LinearMap.add_comp, smul_add]
  · simp only [LinearMap.comp_add, LinearMap.add_comp, smul_add]
    abel

/-- The negative of a null map is null. -/
lemma IsNullHomotopic.neg (hf : L.IsNullHomotopic n p q f) : L.IsNullHomotopic n p q (-f) := by
  exact (neg_one_smul ℚ f) ▸ hf.smul (-1)

/-- Null maps subtract. -/
lemma IsNullHomotopic.sub (hf₁ : L.IsNullHomotopic n p q f₁) (hf₂ : L.IsNullHomotopic n p q f₂) :
    L.IsNullHomotopic n p q (f₁ - f₂) := by
  exact (sub_eq_add_neg f₁ f₂).symm ▸ hf₁.add hf₂.neg

/-! ### Larger discs -/

section Restrict

variable {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}

/-- A chain map is one over a larger disc. -/
lemma IsChainMap.restrict (hf : L.IsChainMap n p q f) (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs) :
    (L.restrict σ τ α hσ hslot harc).IsChainMap n p q f := by
  obtain ⟨h₁, h₂, h₃, K, k₁, k₂, k₃⟩ := hf
  exact ⟨h₁.restrict hτ hα, h₂, h₃, K, k₁.restrict hτ hα, k₂, k₃⟩

/-- A null map is null over a larger disc. -/
lemma IsNullHomotopic.restrict (hf : L.IsNullHomotopic n p q f) (hτ : τ ≤ L.marks)
    (hα : α ≤ L.arcs) : (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n p q f := by
  obtain ⟨h, K, h₁, h₂, h₃, k₁, k₂, k₃⟩ := hf
  exact ⟨h, K, h₁.restrict hτ hα, h₂, h₃, k₁.restrict hτ hα, k₂, k₃⟩

end Restrict

/-! ### Composition -/

/-- Chain maps compose, adding parities and degrees. -/
lemma IsChainMap.comp (e : L.marking' = L'.marking) (hg : L'.IsChainMap n p' q' g)
    (hf : L.IsChainMap n p q f) :
    (L.trans L' e).IsChainMap n (p + p') (q + q') (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  obtain ⟨f₁, f₂, f₃, K, k₁, k₂, k₃⟩ := hf
  obtain ⟨g₁, g₂, g₃, K', k₁', k₂', k₃'⟩ := hg
  refine ⟨by simpa using g₁.comp rfl f₁, by simpa using g₂.comp rfl f₂,
    LinearMap.ext fun v => ?_, (-1 : ℚ) ^ p'.val • g ∘ₗ K + K' ∘ₗ f, ?_, ?_,
    LinearMap.ext fun v => ?_⟩
  · show ν'.totalDifferential n (g (f v)) =
      (-1 : ℚ) ^ (p + p').val • g (f (L.marking.totalDifferential n v))
    have e₁ : L.marking'.totalDifferential n (f v) =
        (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n v) := LinearMap.congr_fun f₃ v
    have e₂ : ν'.totalDifferential n (g (f v)) =
        (-1 : ℚ) ^ p'.val • g (L.marking'.totalDifferential n (f v)) :=
      LinearMap.congr_fun g₃ (f v)
    rw [e₂, e₁, map_smul, smul_smul, neg_one_pow_val_add]
  · refine IsOutsideLinear.add ?_ ?_
    · have h := g₁.comp rfl k₁
      rw [show p + 1 + p' = p + p' + 1 from by ring, show (1 : ZMod 2) + 0 = 1 from rfl] at h
      exact h.smul _
    · have h := k₁'.comp rfl f₁
      rwa [show p + (p' + 1) = p + p' + 1 from by ring, zero_add] at h
  · refine IsHomogeneous.add ?_ ?_
    · have h := g₂.comp rfl k₂
      rw [show p + 1 + p' = p + p' + 1 from by ring, add_zero,
        show q - (n + 1) + q' = q + q' - (n + 1) from by ring] at h
      exact h.smul _
    · have h := k₂'.comp rfl f₂
      rwa [show p + (p' + 1) = p + p' + 1 from by ring, zero_add,
        show q + (q' - (n + 1)) = q + q' - (n + 1) from by ring] at h
  · show ν'.edgeDifferential n (g (f v)) - g (f (L.marking.edgeDifferential n v)) =
      ν'.totalDifferential n ((-1 : ℚ) ^ p'.val • g (K v) + K' (f v)) +
        (-1 : ℚ) ^ (p + p').val • ((-1 : ℚ) ^ p'.val • g (K (L.marking.totalDifferential n v)) +
          K' (f (L.marking.totalDifferential n v)))
    have e₁ : L.marking'.edgeDifferential n (f v) - f (L.marking.edgeDifferential n v) =
        L.marking'.totalDifferential n (K v) +
          (-1 : ℚ) ^ p.val • K (L.marking.totalDifferential n v) := LinearMap.congr_fun k₃ v
    have e₂ : ν'.edgeDifferential n (g (f v)) - g (L.marking'.edgeDifferential n (f v)) =
        ν'.totalDifferential n (K' (f v)) +
          (-1 : ℚ) ^ p'.val • K' (L.marking'.totalDifferential n (f v)) :=
      LinearMap.congr_fun k₃' (f v)
    have e₃ : L.marking'.totalDifferential n (f v) =
        (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n v) := LinearMap.congr_fun f₃ v
    have e₄ : ν'.totalDifferential n (g (K v)) =
        (-1 : ℚ) ^ p'.val • g (L.marking'.totalDifferential n (K v)) :=
      LinearMap.congr_fun g₃ (K v)
    have e₅ := congrArg g e₁
    rw [map_sub, map_add, map_smul] at e₅
    rw [e₃, map_smul] at e₂
    rw [← sub_add_sub_cancel _ (g (L.marking'.edgeDifferential n (f v))) _, e₂, e₅, map_add,
      map_smul, e₄, neg_one_pow_val_add]
    rcases neg_one_pow_eq_or ℚ p.val with u | u <;>
      rcases neg_one_pow_eq_or ℚ p'.val with u' | u' <;> rw [u, u'] <;> module

/-- A chain map after a null map is null. -/
lemma IsChainMap.comp_isNullHomotopic (e : L.marking' = L'.marking)
    (hg : L'.IsChainMap n p' q' g) (hf : L.IsNullHomotopic n p q f) :
    (L.trans L' e).IsNullHomotopic n (p + p') (q + q')
      (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  obtain ⟨h, K, h₁, h₂, h₃, k₁, k₂, rfl⟩ := hf
  obtain ⟨g₁, g₂, g₃, K', k₁', k₂', k₃'⟩ := hg
  refine ⟨g ∘ₗ h, (-1 : ℚ) ^ p'.val • g ∘ₗ K + (-1 : ℚ) • K' ∘ₗ h,
    by have t := g₁.comp rfl h₁; rw [add_zero] at t; exact t,
    by have t := g₂.comp rfl h₂; rw [add_zero] at t; exact t,
    LinearMap.ext fun v => ?_, IsOutsideLinear.add ?_ ?_, IsHomogeneous.add ?_ ?_,
    LinearMap.ext fun v => ?_⟩
  · show ν'.totalDifferential n (g (h v)) =
      (-1 : ℚ) ^ (p + p').val • g (h (L.marking.totalDifferential n v))
    have e₁ : L.marking'.totalDifferential n (h v) =
        (-1 : ℚ) ^ p.val • h (L.marking.totalDifferential n v) := LinearMap.congr_fun h₃ v
    have e₂ : ν'.totalDifferential n (g (h v)) =
        (-1 : ℚ) ^ p'.val • g (L.marking'.totalDifferential n (h v)) :=
      LinearMap.congr_fun g₃ (h v)
    rw [e₂, e₁, map_smul, smul_smul, neg_one_pow_val_add]
  · have h := g₁.comp rfl k₁
    rw [show p + 1 + p' = p + p' + 1 from by ring, add_zero] at h
    exact h.smul _
  · have h := k₁'.comp rfl h₁
    rw [show p + (p' + 1) = p + p' + 1 from by ring, show (1 : ZMod 2) + 1 = 0 from rfl] at h
    exact h.smul _
  · have h := g₂.comp rfl k₂
    rw [show p + 1 + p' = p + p' + 1 from by ring, add_zero,
      show q - (n + 1) + q' = q + q' - (n + 1) from by ring] at h
    exact h.smul _
  · have h := k₂'.comp rfl h₂
    rw [show p + (p' + 1) = p + p' + 1 from by ring, show (-1 : ℤ) + 1 = 0 from rfl,
      show q + (q' - (n + 1)) = q + q' - (n + 1) from by ring] at h
    exact h.smul _
  · show g (L.marking'.edgeDifferential n (h v) + h (L.marking.edgeDifferential n v) +
        (L.marking'.totalDifferential n (K v) +
          (-1 : ℚ) ^ p.val • K (L.marking.totalDifferential n v))) =
      ν'.edgeDifferential n (g (h v)) + g (h (L.marking.edgeDifferential n v)) +
        (ν'.totalDifferential n ((-1 : ℚ) ^ p'.val • g (K v) + (-1 : ℚ) • K' (h v)) +
          (-1 : ℚ) ^ (p + p').val • ((-1 : ℚ) ^ p'.val • g (K (L.marking.totalDifferential n v)) +
            (-1 : ℚ) • K' (h (L.marking.totalDifferential n v))))
    have e₁ : L.marking'.totalDifferential n (h v) =
        (-1 : ℚ) ^ p.val • h (L.marking.totalDifferential n v) := LinearMap.congr_fun h₃ v
    have e₂ : ν'.edgeDifferential n (g (h v)) - g (L.marking'.edgeDifferential n (h v)) =
        ν'.totalDifferential n (K' (h v)) +
          (-1 : ℚ) ^ p'.val • K' (L.marking'.totalDifferential n (h v)) :=
      LinearMap.congr_fun k₃' (h v)
    have e₄ : ν'.totalDifferential n (g (K v)) =
        (-1 : ℚ) ^ p'.val • g (L.marking'.totalDifferential n (K v)) :=
      LinearMap.congr_fun g₃ (K v)
    rw [e₁, map_smul] at e₂
    rw [eq_add_of_sub_eq e₂, map_add, map_add, map_add, map_smul, map_add, map_smul, map_smul, e₄,
      neg_one_pow_val_add]
    rcases neg_one_pow_eq_or ℚ p.val with u | u <;>
      rcases neg_one_pow_eq_or ℚ p'.val with u' | u' <;> rw [u, u'] <;> module

/-- A null map after a chain map is null. -/
lemma IsNullHomotopic.comp (e : L.marking' = L'.marking) (hg : L'.IsNullHomotopic n p' q' g)
    (hf : L.IsChainMap n p q f) :
    (L.trans L' e).IsNullHomotopic n (p + p') (q + q')
      (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  obtain ⟨f₁, f₂, f₃, Kf, k₁, k₂, k₃⟩ := hf
  obtain ⟨h, K, h₁, h₂, h₃, l₁, l₂, rfl⟩ := hg
  refine ⟨h ∘ₗ f, K ∘ₗ f + (-1 : ℚ) ^ p'.val • h ∘ₗ Kf,
    by have t := h₁.comp rfl f₁; rw [zero_add] at t; exact t,
    by have t := h₂.comp rfl f₂; rw [zero_add] at t; exact t,
    LinearMap.ext fun v => ?_, IsOutsideLinear.add ?_ ?_, IsHomogeneous.add ?_ ?_,
    LinearMap.ext fun v => ?_⟩
  · show ν'.totalDifferential n (h (f v)) =
      (-1 : ℚ) ^ (p + p').val • h (f (L.marking.totalDifferential n v))
    have e₁ : L.marking'.totalDifferential n (f v) =
        (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n v) := LinearMap.congr_fun f₃ v
    have e₂ : ν'.totalDifferential n (h (f v)) =
        (-1 : ℚ) ^ p'.val • h (L.marking'.totalDifferential n (f v)) :=
      LinearMap.congr_fun h₃ (f v)
    rw [e₂, e₁, map_smul, smul_smul, neg_one_pow_val_add]
  · have h := l₁.comp rfl f₁
    rwa [show p + (p' + 1) = p + p' + 1 from by ring, add_zero] at h
  · have h := h₁.comp rfl k₁
    rw [show p + 1 + p' = p + p' + 1 from by ring, show (1 : ZMod 2) + 1 = 0 from rfl] at h
    exact h.smul _
  · have h := l₂.comp rfl f₂
    rwa [show p + (p' + 1) = p + p' + 1 from by ring, add_zero,
      show q + (q' - (n + 1)) = q + q' - (n + 1) from by ring] at h
  · have h := h₂.comp rfl k₂
    rw [show p + 1 + p' = p + p' + 1 from by ring, show (1 : ℤ) + -1 = 0 from rfl,
      show q - (n + 1) + q' = q + q' - (n + 1) from by ring] at h
    exact h.smul _
  · show ν'.edgeDifferential n (h (f v)) + h (L.marking'.edgeDifferential n (f v)) +
        (ν'.totalDifferential n (K (f v)) +
          (-1 : ℚ) ^ p'.val • K (L.marking'.totalDifferential n (f v))) =
      ν'.edgeDifferential n (h (f v)) + h (f (L.marking.edgeDifferential n v)) +
        (ν'.totalDifferential n (K (f v) + (-1 : ℚ) ^ p'.val • h (Kf v)) +
          (-1 : ℚ) ^ (p + p').val • (K (f (L.marking.totalDifferential n v)) +
            (-1 : ℚ) ^ p'.val • h (Kf (L.marking.totalDifferential n v))))
    have e₁ : L.marking'.totalDifferential n (f v) =
        (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n v) := LinearMap.congr_fun f₃ v
    have e₂ : L.marking'.edgeDifferential n (f v) - f (L.marking.edgeDifferential n v) =
        L.marking'.totalDifferential n (Kf v) +
          (-1 : ℚ) ^ p.val • Kf (L.marking.totalDifferential n v) := LinearMap.congr_fun k₃ v
    have e₃ : ν'.totalDifferential n (h (Kf v)) =
        (-1 : ℚ) ^ p'.val • h (L.marking'.totalDifferential n (Kf v)) :=
      LinearMap.congr_fun h₃ (Kf v)
    rw [e₁, eq_add_of_sub_eq e₂, map_add, map_add, map_smul, map_smul, map_add, map_smul, e₃,
      neg_one_pow_val_add]
    rcases neg_one_pow_eq_or ℚ p.val with u | u <;>
      rcases neg_one_pow_eq_or ℚ p'.val with u' | u' <;> rw [u, u'] <;> module

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
