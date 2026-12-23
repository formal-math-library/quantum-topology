/-
The signs along the paths of a band on a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeShape

/-!
# Signs along paths

The signs of a rim are false along its paths.  If those of two bands are false along their paths,
so are those of the band on a tube between them, along the paths of the parts.

## Main results

* `IsSubdividedRim.rimSign_eq_false`: **the signs of a rim along its paths.**
* `sign_eq_false_of_tube`: **the signs on a tube.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm Rm₁ Rm₂ κ : Type t} {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}

/-- **The signs of a rim are false along its paths.** -/
theorem IsSubdividedRim.rimSign_eq_false (h : IsSubdividedRim S pair b₀ T arcs cs segs)
    {Ps : List (List Rm)} (hPs : ∀ A ∈ Ps, A ∈ rimPaths S arcs cs) {a : Rm}
    (ha : a ∈ pathSides Ps) : rimSign pair arcs a = false := by
  classical
  obtain ⟨L, hL, haL⟩ := List.mem_flatten.1 ha
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hL
  simp only [rimSign]
  exact decide_eq_false
    (h.notMem_map_pair (hPs A hA) (List.mem_of_mem_tail (List.mem_reverse.1 haL)))

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {q₁ : Orientation M₁} {q₂ : Orientation M₂} {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂}
  {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool} {sgn : Rm → Bool}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {f g : F₁ ⊕ F₂} {hfg : f ≠ g}

/-- **The signs on a tube are false along the paths of the parts.** -/
theorem sign_eq_false_of_tube {P₁ : List (List Rm₁)} {P₂ : List (List Rm₂)}
    {Ps : List (List Rm)}
    (hPs : Ps.map (·.map j) = P₁.map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
      P₂.map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]])
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b) (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (hq : ∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
      (sumOrientation q₁ q₂) hfg).1
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          hfg).flip (j b)) = sgn b)
    (h₁ : ∀ a ∈ pathSides P₁, sgn₁ a = false) (h₂ : ∀ a ∈ pathSides P₂, sgn₂ a = false)
    {a : Rm} (ha : a ∈ pathSides Ps) : sgn a = false := by
  obtain ⟨L, hL, haL⟩ := List.mem_flatten.1 ha
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hL
  have haj : j a ∈ (A.map j).tail := by
    rw [← List.map_tail]
    exact List.mem_map_of_mem (List.mem_reverse.1 haL)
  have hAj : A.map j ∈ Ps.map (·.map j) := List.mem_map_of_mem hA
  rw [hPs, List.mem_append, List.mem_append, List.mem_singleton] at hAj
  rcases hAj with (hB | hB) | hB
  · obtain ⟨B, hB', e⟩ := List.mem_map.1 hB
    rw [← e, ← List.map_tail] at haj
    obtain ⟨b, hb, eb⟩ := List.mem_map.1 haj
    rw [← hq, ← eb]
    exact (hq₁ b).trans (h₁ b (List.mem_flatten.2
      ⟨_, List.mem_map_of_mem hB', List.mem_reverse.2 hb⟩))
  · obtain ⟨B, hB', e⟩ := List.mem_map.1 hB
    rw [← e, ← List.map_tail] at haj
    obtain ⟨b, hb, eb⟩ := List.mem_map.1 haj
    rw [← hq, ← eb]
    exact (hq₂ b).trans (h₂ b (List.mem_flatten.2
      ⟨_, List.mem_map_of_mem hB', List.mem_reverse.2 hb⟩))
  · simp [hB] at haj

end ShortProofs.TuraevViroExtended

end
