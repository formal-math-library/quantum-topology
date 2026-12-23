import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Maps of two variables between one-point compactifications

A map `g : A × B → C` extends to a map `OnePoint A × OnePoint B → OnePoint C` that sends every
pair with a point at infinity to the point at infinity (`OnePoint.prodLift`); the extension is
continuous when `g` is continuous and proper (`OnePoint.continuous_prodLift`).
-/

open scoped OnePoint

open Topology Filter

namespace OnePoint

variable {A B C : Type*}

/-- The extension of a map `g : A × B → C` to the one-point compactifications: it sends
`(a, b)` to `g (a, b)` and every pair with a point at infinity to the point at infinity. -/
def prodLift (g : A × B → C) (p : OnePoint A × OnePoint B) : OnePoint C :=
  OnePoint.rec ∞ (fun a => OnePoint.rec ∞ (fun b => ((g (a, b) : C) : OnePoint C)) p.2) p.1

@[simp]
theorem prodLift_coe (g : A × B → C) (a : A) (b : B) :
    prodLift g ((a : OnePoint A), (b : OnePoint B)) = (g (a, b) : OnePoint C) := rfl

@[simp]
theorem prodLift_infty_left (g : A × B → C) (q : OnePoint B) : prodLift g (∞, q) = ∞ := rfl

@[simp]
theorem prodLift_infty_right (g : A × B → C) (p : OnePoint A) : prodLift g (p, ∞) = ∞ := by
  induction p using OnePoint.rec <;> rfl

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- The extension to the one-point compactifications of a continuous map `g : A × B → C` under
which the preimages of compact sets are compact is continuous. -/
theorem continuous_prodLift [T2Space (OnePoint A)] [T2Space (OnePoint B)] {g : A × B → C}
    (hg : Continuous g) (hK : ∀ K : Set C, IsCompact K → IsCompact (g ⁻¹' K)) :
    Continuous (prodLift g) := by
  have key : ∀ z : OnePoint A × OnePoint B, prodLift g z = ∞ → ContinuousAt (prodLift g) z := by
    intro z hz
    rw [ContinuousAt, hz]
    refine hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
    rintro K ⟨-, hKk⟩
    have hcomp : IsCompact (Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B) '' (g ⁻¹' K)) :=
      (hK K hKk).image (continuous_coe.prodMap continuous_coe)
    refine mem_of_superset (hcomp.isClosed.isOpen_compl.mem_nhds ?_) ?_
    · rintro ⟨⟨a, b⟩, -, rfl⟩
      exact coe_ne_infty _ hz
    · rintro ⟨p, q⟩ hw
      induction p using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe a =>
        induction q using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe b =>
          refine Or.inl ⟨g (a, b), fun hab => hw ⟨(a, b), hab, rfl⟩, rfl⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨p, q⟩
  induction p using OnePoint.rec with
  | infty => exact key _ rfl
  | coe a =>
    induction q using OnePoint.rec with
    | infty => exact key _ rfl
    | coe b =>
      have he : IsOpenEmbedding (Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B)) :=
        isOpenEmbedding_coe.prodMap isOpenEmbedding_coe
      exact (he.continuousAt_iff (g := prodLift g) (x := (a, b))).mp
        (continuous_coe.comp hg).continuousAt

end OnePoint
