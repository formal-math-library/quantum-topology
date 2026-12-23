/-
The maps of Deligne–Mumford intersection data as maps of spaces of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Transport of the maps of Deligne–Mumford data

Under the homeomorphisms of Deligne–Mumford intersection data with the spaces of stable curves
relabelling, gluing and forgetting are `relabelMap`, `glueSepMap`, `glueNonsepMap` and
`forgetClass`, and the integrals count the centres of local universal families.

## Main results

* `relabel_eq_relabelMap`, `glueSep_eq_glueSepMap`: the maps under given homeomorphisms.
* `exists_moduliHomeomorph`.
-/

open ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

variable {M : ModuliIntersectionData.{1}}
  {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

/-- Under homeomorphisms under which relabelling relabels curves it is `relabelMap`. -/
theorem relabel_eq_relabelMap
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
      D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
        e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D)
    (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n) :
    e g n (M.relabel σ x) = relabelMap g σ (e g n x) := by
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => C
  rw [← hC, relabelMap_eq hD, ← hr g n σ C D hD, hC, Homeomorph.symm_apply_apply]

/-- Under homeomorphisms under which separating gluing glues curves it is `glueSepMap`. -/
theorem glueSep_eq_glueSepMap
    (hs : ∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g)
      (h' : ns false + ns true = n) (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1))
      (C : StableNodalCurve g n),
      C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
        (fun j => Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
          (finSumFinEquiv.symm (Fin.cast h'.symm j))) →
        e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) =
          .mk C)
    (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)) :
    e g n (M.glueSep h h' (x, y)) =
      glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y) := by
  obtain ⟨A, hA⟩ := exists_mk_eq (e g₁ (n₁ + 1) x)
  obtain ⟨B, hB⟩ := exists_mk_eq (e g₂ (n₂ + 1) y)
  let Cs : ∀ v : Bool, StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1) := fun v =>
    Bool.rec (motive := fun v => StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1)) A B v
  obtain ⟨D, hD⟩ := exists_isGluing
    (isGluingPattern_sep (fun v => cond v g₂ g₁) (fun v => cond v n₂ n₁) h h') Cs
  have key := hs (fun v => cond v g₂ g₁) (fun v => cond v n₂ n₁) g n h h' Cs D hD
  have key' : glueSepMap h h' (StableNodalCurve.Moduli.mk A, StableNodalCurve.Moduli.mk B) =
      .mk D := glueSepMap_eq (gs := fun v => cond v g₂ g₁) (ns := fun v => cond v n₂ n₁) h h' hD
  rw [← hA, ← hB, key', ← key, show Cs false = A from rfl, show Cs true = B from rfl, hA, hB]
  simp only [cond_false, cond_true, Homeomorph.symm_apply_apply]

/-- **The maps of Deligne–Mumford data are those of the spaces of stable curves**, for suitable
homeomorphisms with these spaces. -/
theorem exists_moduliHomeomorph (hM : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
        e g n (M.relabel σ x) = relabelMap g σ (e g n x)) ∧
      (∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
        (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
        e g n (M.glueSep h h' (x, y)) =
          glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y)) ∧
      (∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
        e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x)) ∧
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
        e g n (M.forget h x) = forgetClass h (e g (n + 1) x)) ∧
      ∀ g n, 2 < 2 * g + n →
        ∀ (φ : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
          (C : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
          StableNodalCurve.IsLocalFamily (3 * g + n - 3) φ C →
            CountsPoint (fun b => (e g n).symm (φ b)) (C ⟨0, by simp⟩).automorphismCount
              (M.integral g n) := by
  obtain ⟨e, hr, hs, hn, -, hf, hint, -⟩ := hM
  refine ⟨e, relabel_eq_relabelMap hr, glueSep_eq_glueSepMap hs, fun g g' n h x => ?_,
    fun g n h x => ?_, fun g n h => (hint g n h).2⟩
  · obtain ⟨C₀, hC₀⟩ := exists_mk_eq (e g' (n + 2) x)
    obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
    rw [← hC₀, glueNonsepMap_eq h hD, ← hn g g' n h C₀ D hD, hC₀, Homeomorph.symm_apply_apply]
  · obtain ⟨C', hC'⟩ := exists_mk_eq (e g (n + 1) x)
    obtain ⟨C, hC⟩ := exists_isStabilisation h C'
    rw [← hC', forgetClass_eq h hC, ← hf g n h C' C hC, hC', Homeomorph.symm_apply_apply]

end StableMappingClass.Moduli
