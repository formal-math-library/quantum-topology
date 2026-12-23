import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow

/-!
# Subfamilies of families of points on the surface of a gluing pattern

Renumbering a family of discs and forgetting its first disc select points of its shadow. The
selected points jump as they do in the whole family.

## Main definitions

* `Canon.GluingPattern.subfamily`: the selected points of families.

## Main results

* `Canon.GluingPattern.jumps_subfamily`: the jumps of selected points.
* `Canon.GluingPattern.shadow_relabel_precomp`, `Canon.GluingPattern.shadow_drop_precomp`.
-/

open Topology

noncomputable section

namespace Canon

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r r' r'' : ℕ}

/-- The selected points of families. -/
def subfamily (σ : Fin r' → Fin r) (hσ : Function.Injective σ) :
    C(P.PointFamily r, P.PointFamily r') where
  toFun c := ⟨c.1 ∘ σ, c.2.1.comp hσ, fun i => c.2.2 (σ i)⟩
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun i =>
      (continuous_apply (A := fun _ : Fin r => P.Surface × ℂ) (σ i)).comp continuous_subtype_val) _

variable {σ : Fin r' → Fin r} (hσ : Function.Injective σ) (c y : P.PointFamily r)

@[simp]
theorem subfamily_apply (i : Fin r') : (P.subfamily σ hσ c).1 i = c.1 (σ i) :=
  rfl

theorem key_subfamily : P.key (P.subfamily σ hσ c) = P.key c ∘ σ :=
  rfl

theorem landing_subfamily (i : Fin r') (o : Option (Fin n)) :
    P.landing (P.subfamily σ hσ c) i o = P.landing c (σ i) o := by
  cases o <;> rfl

variable {c y}

/-- Selected points jump as in the whole family. -/
theorem jumps_subfamily (h : y ∈ P.moveNhd c)
    (h' : P.subfamily σ hσ y ∈ P.moveNhd (P.subfamily σ hσ c)) (i : Fin r') :
    P.jumps (P.subfamily σ hσ c) (P.subfamily σ hσ y) i = P.jumps c y (σ i) := by
  obtain ⟨h₁, h₂⟩ := canLand_jumps h (σ i)
  refine jumps_eq h' ?_ ?_
  · cases e : P.jumps c y (σ i) with
    | none => trivial
    | some p => rw [e] at h₁; exact h₁
  · rw [landing_subfamily]
    have := (P.isRadius_radius c).le_quarter
    have := (P.isRadius_radius (P.subfamily σ hσ c)).le_quarter
    exact h₂.trans_le (by linarith)

variable (c)

/-- The families whose move from a family and that of whose selected points are small. -/
theorem subfamily_moveNhd_mem_nhds :
    interior (P.moveNhd c) ∩
      P.subfamily σ hσ ⁻¹' interior (P.moveNhd (P.subfamily σ hσ c)) ∈ 𝓝 c :=
  Filter.inter_mem (interior_mem_nhds.2 (P.moveNhd_mem_nhds c))
    ((P.subfamily σ hσ).continuous.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 (P.moveNhd_mem_nhds _)))

/-- The shadow of renumbered discs. -/
theorem shadow_relabel_precomp (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) :
    P.shadow r ((DiscConfiguration.relabel τ).precomp e) =
      P.subfamily τ τ.injective (P.shadow r e) :=
  Subtype.ext <| funext fun i => P.shadow_apply_eq fun w =>
    congrArg e.1 (Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun,
      DiscConfiguration.relabel])))

/-- The shadow of discs without the first one. -/
theorem shadow_drop_precomp (e : DiscEmbeddings P.orientation (r + 1)) :
    P.shadow r ((DiscConfiguration.drop r).precomp e) =
      P.subfamily Fin.succ (Fin.succ_injective r) (P.shadow (r + 1) e) :=
  Subtype.ext <| funext fun i => P.shadow_apply_eq fun w =>
    congrArg e.1 (Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun,
      DiscConfiguration.drop])))

end GluingPattern

end Canon

end
