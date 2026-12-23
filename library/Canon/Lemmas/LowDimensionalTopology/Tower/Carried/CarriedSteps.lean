/-
Normalisation keeps surfaces carried.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LiftClasses
import Canon.Lemmas.NormalSurfaces.Haken.Normalise

/-!
# Steps keep surfaces carried

Sewing the sides round two points of one polygon anew does not join classes of lifted flags, and
leaving out points with two sides neither.  So the steps of normalisation keep a state carried.

## Main results

* `LowDimensionalTopology.Tower.Carried.IsCarried.replace`, `isCarried_of_contraction`: the moves.
* `LowDimensionalTopology.Tower.Carried.isCarried_of_step`: the steps.

This file contains auxiliary lemmas only.
-/

open Relation Equiv StateCircles FlagSurface NormalSurfaces NormalSurfaces.FlagMove

namespace LowDimensionalTopology.Tower.Carried

variable {Φ Ψ G : Type*} [Group G] {r₀ r₂ τ σ : Perm Φ} {shift U : Φ → G} {Λ : Subgroup G}
  {a : Φ}

/-- A bijection that commutes with the changes and the shifts keeps a surface carried. -/
theorem IsCarried.congr [Finite Φ] (e : Φ ≃ Ψ) {r₁ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ}
    {shift' : Ψ → G} (h₀ : ∀ φ, e (r₀ φ) = s₀ (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) (hs : ∀ φ, shift' (e φ) = shift φ)
    (h : IsCarried r₀ r₁ r₂ shift Λ) : IsCarried s₀ s₁ s₂ shift' Λ := by
  have : Finite Ψ := Finite.of_equiv Φ e
  refine h.of_map e.symm 1 (fun ψ t => ?_) (fun ψ t => ?_) fun ψ t => ?_
  all_goals
    obtain ⟨φ, rfl⟩ := e.surjective ψ
    simp only [Pi.one_apply, mul_one, ← h₀, ← h₁, ← h₂, hs, symm_apply_apply]
  exacts [liftSetoid_apply₀ (φ, t), liftSetoid_apply₁ (φ, t), liftSetoid_apply₂ (φ, t)]

/-- Round a point the positions tell the translation. -/
theorem liftSetoid_of_circle (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹)
    (hUτ : ∀ φ, U (τ φ) = U φ) {x y : Φ} (e : circleSetoid r₂ τ x y) (k : G) :
    liftSetoid r₀ τ r₂ shift (x, k * (U x)⁻¹) (y, k * (U y)⁻¹) :=
  Quotient.exact (potential_eq_of_circle (P := fun φ t =>
      Quotient.mk (liftSetoid r₀ τ r₂ shift) (φ, t)) hU hUτ
    (fun φ t => (Quotient.sound (liftSetoid_apply₁ (φ, t))).symm)
    (fun φ t => (Quotient.sound (liftSetoid_apply₂ (φ, t))).symm) e k)

/-- Along a polygon the translation is one. -/
theorem liftSetoid_of_polygon {x y : Φ} (e : circleSetoid r₀ τ x y) (t : G) :
    liftSetoid r₀ τ r₂ shift (x, t) (y, t) :=
  (circleSetoid_le (r := (liftSetoid r₀ τ r₂ shift).comap fun z => (z, t))
    (fun z => liftSetoid_apply₀ (z, t)) (fun z => liftSetoid_apply₁ (z, t)) e :)

/-- **Sewing the sides round two points of one polygon anew keeps a surface carried.** -/
theorem IsCarried.replace [Finite Φ] (h : IsCarried r₀ τ r₂ shift Λ)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (τ φ) = U φ)
    (hUσ : ∀ φ, U (σ φ) = U φ) (hτ : ∀ x, τ (τ x) = x) (hσ : ∀ x, σ (σ x) = x)
    (hdiff : ∀ x, τ x ≠ σ x ↔ circleSetoid r₂ τ a x ∨ circleSetoid r₂ τ (σ a) x)
    (hsame : circleSetoid r₀ τ a (σ a)) : IsCarried r₀ σ r₂ shift Λ := by
  refine h.of_map id 1 (fun x t => ?_) (fun x t => ?_) fun x t => ?_
  · simpa using liftSetoid_apply₀ (x, t)
  · by_cases hx : τ x = σ x
    · simpa [← hx] using liftSetoid_apply₁ (x, t)
    have hσx : τ (σ x) ≠ σ (σ x) := fun e => hx (by rw [hσ] at e; conv_lhs => rw [← e, hτ])
    have key : ∀ z, τ z ≠ σ z →
        liftSetoid r₀ τ r₂ shift (z, t * U x * (U z)⁻¹) (a, t * U x * (U a)⁻¹) := fun z hz => by
      rcases (hdiff z).1 hz with e | e
      · exact liftSetoid_of_circle hU hUτ (Setoid.symm' _ e) (t * U x)
      · refine Setoid.trans' _ (liftSetoid_of_circle hU hUτ (Setoid.symm' _ e) (t * U x)) ?_
        rw [hUσ]
        exact Setoid.symm' _ (liftSetoid_of_polygon hsame _)
    have e := Setoid.trans' _ (key x hx) (Setoid.symm' _ (key (σ x) hσx))
    simpa [hUσ] using e
  · simpa using liftSetoid_apply₂ (x, t)

/-- **Leaving out points with two sides keeps a surface carried.** -/
theorem isCarried_of_contraction [Finite Φ] {j : Ψ → Φ} {s₀ s₁ s₂ : Perm Ψ}
    (hj : IsContraction r₀ σ r₂ j s₀ s₁ s₂) (h : IsCarried r₀ σ r₂ shift Λ) :
    IsCarried s₀ s₁ s₂ (shift ∘ j) Λ := by
  have : Finite Ψ := Finite.of_injective j hj.injective
  refine h.of_map j 1 (fun x t => ?_) (fun x t => ?_) fun x t => ?_
  · have hle : ChainEnd r₀ σ j ≤ (liftSetoid r₀ σ r₂ shift).comap fun z => (z, t) := by
      refine circleSetoid_le (fun z => liftSetoid_apply₀ (z, t)) fun z => ?_
      by_cases hz : z ∈ Set.range j
      · rw [(hj.chainStep_eq_self_iff z).2 hz]
      · have e : FlagMove.chainStep σ j z = σ z := by simp [FlagMove.chainStep, hz]
        rw [e]
        exact liftSetoid_apply₁ (z, t)
    have e : liftSetoid r₀ σ r₂ shift (j x, t) (j (s₀ x), t) := hle (hj.chain x)
    simpa using e
  · simpa [hj.map₁] using liftSetoid_apply₁ (j x, t)
  · simpa [hj.map₂] using liftSetoid_apply₂ (j x, t)

section States

variable {ι G : Type} [Group G] {g : TetrahedralGluing ι} {N : ℕ} {κ : ι × Fin 4 → G}
  {Λ : Subgroup G}

/-- The other side is carried when the state is. -/
theorem isCarried_dual_iff [Finite ι] (Q : State g N) :
    IsCarried Q.dual.endPerm Q.dual.sidePerm Q.dual.sheetPerm
        (fun φ => κ (φ.tetrahedron, φ.face)) Λ ↔
      IsCarried Q.endPerm Q.sidePerm Q.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  have key : ∀ R : State g N,
      IsCarried R.endPerm R.sidePerm R.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ →
      IsCarried R.dual.endPerm R.dual.sidePerm R.dual.sheetPerm
        (fun φ => κ (φ.tetrahedron, φ.face)) Λ := fun R h =>
    h.congr R.crossingDualEquiv R.swap_endPerm R.swap_sidePerm R.swap_sheetPerm fun _ => rfl
  exact ⟨fun h => State.dual_dual Q ▸ key _ h, key Q⟩

variable [Finite ι] {Q : State g N}

/-- **Filling a short gap keeps a state carried.** -/
theorem isCarried_fillGap (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ) {t : ι}
    {p r : Point N} (hs : Q.IsShort t p r)
    (hC : IsCarried Q.endPerm Q.sidePerm Q.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ) :
    IsCarried (Q.fillGap t p r).endPerm (Q.fillGap t p r).sidePerm (Q.fillGap t p r).sheetPerm
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  classical
  obtain ⟨U, hUsymm, hU⟩ := hκ
  obtain ⟨h, hconn₀⟩ := hs
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, -, -⟩ := id hq
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨s, hsa, hsb⟩ := key a b hab
  obtain ⟨φ, hφt, -, hφn, -, hψt, hψn, -, hconn, hφP, hends, -⟩ :=
    h.exists_sewing hrev s (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
  set hrun := h.isRunFamily
  have hcurve : circleSetoid Q.endPerm Q.sidePerm φ (hrun.sew φ) :=
    State.sameCurve_iff.2 ⟨hψt.trans hφt.symm, by rw [hφt, hφn, hψn]; exact hconn₀,
      hφt.symm ▸ hconn⟩
  have hC' := hC.replace (σ := hrun.sewPerm) (a := φ) (U := fun ψ => ψ.edgePosition U)
    (fun ψ => ψ.shift_eq hU) (fun _ => rfl) (hrun.edgePosition_sew hUsymm)
    Q.isFlagSurface.invol₁ hrun.sew_sew
    (fun x => (hrun.sidePerm_ne_sewPerm_iff x).trans ⟨hends x, fun e => e.elim
      (fun e' => (hrun.far_mem_iff_of_circle e').1 hφP)
      fun e' => (hrun.far_mem_iff_of_circle e').1 ((hrun.sew_far_mem_iff φ).2 hφP)⟩) hcurve
  have hd := isCarried_of_contraction hrun.isContraction hC'
  have e : (fun ψ : Q.Crossing => κ (ψ.tetrahedron, ψ.face)) ∘ hrun.unfill =
      fun ψ => κ (ψ.tetrahedron, ψ.face) := funext fun ψ => rfl
  rw [e] at hd
  exact hd

/-- **A step keeps a state carried.** -/
theorem isCarried_of_step (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ) {R : State g N}
    (h : Q.Step R)
    (hC : IsCarried Q.endPerm Q.sidePerm Q.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ) :
    IsCarried R.endPerm R.sidePerm R.sheetPerm (fun φ => κ (φ.tetrahedron, φ.face)) Λ := by
  rcases h with ⟨t, p, r, hs, rfl⟩ | ⟨t, p, r, hs, hR⟩
  · exact isCarried_fillGap hrev hκ hs hC
  · rw [← isCarried_dual_iff R, hR]
    exact isCarried_fillGap hrev hκ hs ((isCarried_dual_iff Q).2 hC)

end States

end LowDimensionalTopology.Tower.Carried
