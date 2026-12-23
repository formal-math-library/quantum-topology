/-
The regluing along two discs, with its points counted.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.DiscData
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.DiscTight
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.OrbitSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TwinTranslate

/-!
# The regluing along two discs

On the exact lift without involution let a closed trace curve and its twin bound sides `f` and
`f₂`, no translate of the twin curve meeting `f`.  The regluing copies what is below `f` and
removes what is below `f₂`; its lift is tight, and it gains the points of `f` and loses those of
`f₂`, each counted once for the translations that keep the curve.

## Main results

* `NormalSurfaces.Haken.Naming.exists_discRegluing`: the regluing and its number of points.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

/-- **The regluing along two discs**, with the number of its points. -/
theorem exists_discRegluing [Finite τ] {G : Type} [Group G] {κ : τ × Fin 4 → G}
    (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (hinf : ∀ φ, {ψ | flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) φ ψ}.Infinite)
    (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
    (hG : ∀ a : G, a * a = 1 → a = 1) (hu : IsVertexColour g x u)
    {p : CellFlag (liftCoordinates G x) × ℕ} (hp : (N.lift hκ).IsTrace p.1 p.2)
    {f f₂ : CellFlag (liftCoordinates G x) × ℕ → Bool}
    (hf : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass p) f)
    (hf₂ : (N.lift hκ).IsFiniteSide ((N.lift hκ).traceClass ((N.lift hκ).twin p)) f₂)
    (hout : ∀ k i, f (traceSide (translateRegion k ((N.lift hκ).twin p)) i) = false)
    (straight j : Bool) (hj : f (traceSide p j) = true)
    (hj₂ : f₂ (traceSide ((N.lift hκ).twin p) (j ^^ straight)) = true) :
    ∃ R : N.Regluing u, R.flip = straight ∧ (R.lift hκ).IsTight ∧
      (∀ r : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsRegion r.1 r.2 →
        ((R.mem true (flagBelow r.1, r.2) = true ↔ ∃ k, f (translateRegion k r) = true) ∧
        (R.mem false (flagBelow r.1, r.2) = true ↔ ∀ k, f₂ (translateRegion k r) = false))) ∧
      ∃ s : ℕ, 0 < s ∧ (Nat.card R.Node : ℤ) * s = Nat.card (CellFlag x) * s +
        (Nat.card {φ // (N.lift hκ).chosenAt f 2 φ = true} : ℕ) -
        (Nat.card {φ // (N.lift hκ).chosenAt f₂ 2 φ = true} : ℕ) := by
  have htw := (N.lift hκ).isTrace_twin hp
  have hdis := fun a b r (ha : f (translateRegion a r) = true)
    (hb : f (translateRegion b r) = true) => hf.translate_eq_of_mem hinf hp ha hb
  have hdis₂ := fun a b r (ha : f₂ (translateRegion a r) = true)
    (hb : f₂ (translateRegion b r) = true) => hf₂.translate_eq_of_mem hinf htw ha hb
  have hnt := N.not_traceSetoid_translate_twin hκ hG hp (hf.finite_traceClass hp)
    (hf.not_traceSetoid_twin hexact hp)
  obtain ⟨R, hflip, hcopy, hkept⟩ :=
    exists_regluing_of_sides hu hp hf hf₂ hdis hdis₂ hout straight j hj hj₂
  refine ⟨R, hflip, R.isTight_lift_of_shadow hp hf hf₂ hdis hdis₂ hnt hcopy hkept,
    fun r _ => ⟨by rw [hcopy]; exact shadow_below f r, ?_⟩,
    Nat.card {k : G // (N.lift hκ).traceSetoid p (translateRegion k p)}, ?_, ?_⟩
  · rw [hkept]
    show (!shadow f₂ (flagBelow r.1, r.2)) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, shadow_below]
    simp
  · have : Finite {k : G // (N.lift hκ).traceSetoid p (translateRegion k p)} :=
      (hf.finite_stabiliser hp).to_subtype
    exact Nat.card_pos_iff.2
      ⟨⟨1, by rw [translateRegion_one]⟩, ‹_›⟩
  let h : CellFlag x → ℕ := flagHeight N.point
  -- the points of the two layers
  let e : R.Node ≃ {φ // shadow f (φ, h φ) = true} ⊕ {φ // ¬ shadow f₂ (φ, h φ) = true} :=
    { toFun := fun n => match n with
        | ⟨(true, φ), hn⟩ => Sum.inl ⟨φ, by simpa [hcopy] using hn⟩
        | ⟨(false, φ), hn⟩ => Sum.inr ⟨φ, by simpa [hkept] using hn⟩
      invFun := Sum.elim (fun φ => ⟨(true, φ.1), by simpa [hcopy] using φ.2⟩)
        fun φ => ⟨(false, φ.1), by simpa [hkept] using φ.2⟩
      left_inv := fun ⟨⟨ℓ, φ⟩, hn⟩ => by cases ℓ <;> rfl
      right_inv := fun n => by rcases n with φ | φ <;> rfl }
  have hnode := (Nat.card_congr e).trans Nat.card_sum
  have hall := (Nat.card_congr (Equiv.sumCompl fun φ => shadow f₂ (φ, h φ) = true)).symm.trans
    Nat.card_sum
  have hA := hf.card_shadow_mul hinf hp 2
  have hB := hf₂.card_shadow_mul hinf htw 2
  rw [Nat.card_congr (Equiv.subtypeEquivRight (traceSetoid_translate_twin_iff hp))] at hB
  rw [hnode, hall, ← hA, ← hB]
  push_cast
  change (Nat.card {φ // shadow f (φ, h φ) = true} + _ : ℤ) * _ = _ +
    (Nat.card {φ // shadow f (φ, h φ) = true} : ℤ) * _ -
    (Nat.card {φ // shadow f₂ (φ, h φ) = true} : ℤ) * _
  ring

end NormalSurfaces.Haken.Naming
