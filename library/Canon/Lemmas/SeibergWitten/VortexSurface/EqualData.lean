/-
Equal data of two families have the same official signs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Signs of lines over equal data

Two families of frames and one-forms on a three-manifold have a datum in common if the frames, the
directions and the one-forms agree. Then the official signs of the lines over this datum agree, too.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.hasClockSign_of_eq`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The datum with the frame `e`, the direction `n` and the one-form `φ`. -/
private def frameDatum (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (n φ : Y → Fin 3 → ℝ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0)
    (hφ : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsTame he (fun y => ∑ k, n y k • e k y) fun _ => (φ, 0)) : SliceDatum where
  Slice := Y
  frame := e
  isLocalFrameOn := he
  field y := ∑ k, n y k • e k y
  contMDiff_field := .sum_section fun k _ => (contMDiff_pi_space.1 hn k).smul_section
    (contMDiffOn_univ.1 (he.contMDiffOn k))
  field_ne_zero y h := hn0 y <| funext <| Fintype.linearIndependent_iff.1
    (he.linearIndependent (mem_univ y)) _ h
  perturbation _ := (φ, 0)
  isTame := hφ

/-- **Data with equal frames, directions and one-forms** have the same signs of lines. -/
theorem DataPath.hasClockSign_of_eq {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : DataPath Y V} {P' : DataPath Y W} {v : V} {v' : W}
    (h : P.frame v = P'.frame v') (hd : P.direction = P'.direction) (hf : P.form v = P'.form v')
    (O : OfficialLines) {w : ℝ → Y → Fin 3 → ℝ} {T : ℝ} {n : ℕ} {x : Fin n → ℝ → ℝ}
    {y : Fin n → Y → Fin 3 → ℝ} {path : ℝ → MonopoleFloer.Field Y} {a b : Y → Fin 3 → ℝ} {c : ℤ}
    (H : ∀ left right s₀ s₁, (P.datum v).IsRigidLine w T x y left right path →
      (P.datum v).IsLimitAt a left s₀ → (P.datum v).IsLimitAt b right s₁ →
        (P.datum v).HasClockSign (O.line _) x y s₀ s₁ path c) (left right s₀ s₁)
    (hp : (P'.datum v').IsRigidLine w T x y left right path)
    (h₀ : (P'.datum v').IsLimitAt a left s₀) (h₁ : (P'.datum v').IsLimitAt b right s₁) :
    (P'.datum v').HasClockSign (O.line _) x y s₀ s₁ path c := by
  have key (e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (he he') (n₁ n₂ φ φ' : Y → Fin 3 → ℝ)
      (hn hn' hn0 hn0' hφ hφ') (h1 : e = e') (h2 : n₁ = n₂) (h3 : φ = φ')
      (H : let D := frameDatum e he n₁ φ hn hn0 hφ
        ∀ left right s₀ s₁, D.IsRigidLine w T x y left right path → D.IsLimitAt a left s₀ →
          D.IsLimitAt b right s₁ → D.HasClockSign (O.line _) x y s₀ s₁ path c) :
      let D := frameDatum e' he' n₂ φ' hn' hn0' hφ'
        ∀ left right s₀ s₁, D.IsRigidLine w T x y left right path → D.IsLimitAt a left s₀ →
          D.IsLimitAt b right s₁ → D.HasClockSign (O.line _) x y s₀ s₁ path c := by
    subst h1 h2 h3
    exact H
  exact key _ _ (P.isLocalFrameOn v) (P'.isLocalFrameOn v') _ _ _ _ P.contMDiff_direction
    P'.contMDiff_direction P.direction_ne_zero P'.direction_ne_zero (P.isTame v) (P'.isTame v') h
    hd hf H left right s₀ s₁ hp h₀ h₁

end FurtherProofs.MonopoleKnot
