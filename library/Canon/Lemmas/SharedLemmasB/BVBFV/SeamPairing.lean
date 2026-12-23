/-
The pairing along a seam in the plain and in the composite form.
-/
import Canon.Lemmas.SharedLemmasB.BVBFV.SeamContraction
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.ExactVectors
import Canon.Lemmas.FurtherNotions.BVBFV.SeamUniqueness
import Canon.Lemmas.QuantisationTheory.BVBFV.SublistSplits

/-!
# The two pairings along a seam

A variable of two glued theories with one component, a residual coordinate of one piece or a field
of one letter, is a field of the glued abelian theory, and the restrictions of the two to the pieces
agree.  So the pairing of two functionals of the variables is at every number `ħ` the pairing of
their values, functions of the fields of the abelian theories.

## Main definitions

* `SharedLemmasB.gluedField G c₁ c₂ x`: the field of the glued abelian theory for a variable.

## Main results

* `SharedLemmasB.restriction_gluedField`: the restrictions to the pieces agree.
* `SharedLemmasB.hbarValue_eq_of_isSeamPairing`: the two pairings agree.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB

/-- The divisions of the images of a list are the images of its divisions. -/
theorem splits_map {W W' : GradedSpace.{0}} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (g : W.Point → W'.Point) : ∀ {l : List W.Point},
      (∀ x ∈ l, W'.degree (g x).1 = W.degree x.1) → splits R' (l.map g) =
        (splits R l).map fun s => (s.1.map g, s.2.1.map g, φ s.2.2)
  | [], _ => by simp [splits]
  | x :: l, h => by
    rw [List.map_cons, splits, splits_map φ g fun y hy => h y (List.mem_cons_of_mem x hy), splits,
      List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun s hs => ?_
    have hd : W'.listDegree (s.1.map g) = W.listDegree s.1 := by
      simp only [GradedSpace.listDegree, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun y hy =>
        h y (List.mem_cons_of_mem x ((sublist_of_mem_splits hs).1.subset hy)))
    simp [hd, h x List.mem_cons_self, koszulSign]

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- The field of the glued theory for a variable of a theory with one component: a multiple of a
class on one of the pieces, or a form on the boundary. -/
def gluedField : (gluedVariables c₁ c₂ G Unit).Point → (gluedFields G).Point
  | ⟨Sum.inl (true, _, Sum.inl r), t⟩ =>
      ⟨Sum.inl ⟨1 - (r.1 : ℕ)⟩, ((show ℝ from t) • residualA P₁ r.1 (c₁.basisA r.1 r.2), 0)⟩
  | ⟨Sum.inl (false, _, Sum.inl r), t⟩ =>
      ⟨Sum.inl ⟨(n : ℤ) - 1 - (n + 1 - r.1 : ℕ)⟩,
        ((show ℝ from t) • residualB P₁ (n + 1 - r.1) (c₁.basisB r.1 r.2), 0)⟩
  | ⟨Sum.inl (true, _, Sum.inr r), t⟩ =>
      ⟨Sum.inl ⟨1 - (r.1 : ℕ)⟩, (0, (show ℝ from t) • residualA P₂ r.1 (c₂.basisA r.1 r.2))⟩
  | ⟨Sum.inl (false, _, Sum.inr r), t⟩ =>
      ⟨Sum.inl ⟨(n : ℤ) - 1 - (n + 1 - r.1 : ℕ)⟩,
        (0, (show ℝ from t) • residualB P₂ (n + 1 - r.1) (c₂.basisB r.1 r.2))⟩
  | ⟨Sum.inr (true, _, q), α⟩ => ⟨Sum.inr (Sum.inl q), α⟩
  | ⟨Sum.inr (false, _, q), β⟩ => ⟨Sum.inr (Sum.inr q), β⟩

variable {c₁ c₂}

/-- The degrees of a variable and of its field agree. -/
theorem degree_gluedField {x : (gluedVariables c₁ c₂ G Unit).Point} (hx : IsPlain x.1) :
    (gluedFields G).degree (gluedField G c₁ c₂ x).1 = (gluedVariables c₁ c₂ G Unit).degree x.1 := by
  obtain ⟨⟨inA, i, r | r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · cases inA
    · show (n : ℤ) - 1 - (n + 1 - r.1 : ℕ) = (r.1 : ℕ) - 2
      have := r.1.2
      omega
    · rfl
  · cases inA
    · show (n : ℤ) - 1 - (n + 1 - r.1 : ℕ) = (r.1 : ℕ) - 2
      have := r.1.2
      omega
    · rfl
  · have hI : I.1.length = 1 := hx _ rfl
    cases inA
    · show (n : ℤ) - 1 - q = compositeDegree n false I.1.length - q
      simp [hI, compositeDegree]
    · show (1 : ℤ) - q = compositeDegree n true I.1.length - q
      simp [hI, compositeDegree]

/-- **The restrictions to the pieces** of a variable and of its field agree; a coordinate of the
other piece gives the residual field zero. -/
theorem restriction_gluedField {x : (gluedVariables c₁ c₂ G Unit).Point} (hx : IsPlain x.1)
    {x₁ : Option (c₁.gaugeData.variables Unit).Point}
    {x₂ : Option (c₂.gaugeData.variables Unit).Point} (h : IsVariableRestriction G x x₁ x₂) :
    ((∀ y ∈ x₁, IsPlain y.1 ∧ G.leftRestriction (gluedField G c₁ c₂ x) = plainField c₁ y) ∧
      (x₁ = none → (G.leftRestriction (gluedField G c₁ c₂ x)).2 = 0)) ∧
    (∀ y ∈ x₂, IsPlain y.1 ∧ G.rightRestriction (gluedField G c₁ c₂ x) = plainField c₂ y) ∧
      (x₂ = none → (G.rightRestriction (gluedField G c₁ c₂ x)).2 = 0) := by
  obtain ⟨⟨inA, i, r | r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨fun y hy => ?_, fun h => (Option.some_ne_none _ h).elim⟩,
      fun y hy => (Option.not_mem_none _ hy).elim, fun _ => ?_⟩
    · obtain rfl := Option.some_injective _ hy
      exact ⟨fun b hb => (Option.some_ne_none _ hb.symm).elim, by cases inA <;> rfl⟩
    · cases inA <;> rfl
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨fun y hy => (Option.not_mem_none _ hy).elim, fun _ => ?_⟩, fun y hy => ?_,
      fun h => (Option.some_ne_none _ h).elim⟩
    · cases inA <;> rfl
    · obtain rfl := Option.some_injective _ hy
      exact ⟨fun b hb => (Option.some_ne_none _ hb.symm).elim, by cases inA <;> rfl⟩
  · obtain ⟨α₁, α₂, rfl, rfl, h0, hα⟩ := h
    have hI : I.1.length = 1 := hx _ rfl
    refine ⟨⟨fun y hy => ?_, fun h => (Option.some_ne_none _ h).elim⟩, fun y hy => ?_,
      fun h => (Option.some_ne_none _ h).elim⟩
    · obtain rfl := Option.some_injective _ hy
      refine ⟨fun b hb => ?_, ?_⟩
      · obtain rfl := Option.some_injective _ hb
        exact hI
      · cases inA
        · exact congrArg _
            (G.restrict_unique G.outer_bPart_left G.outer_bPart_right v α₁ α₂ h0 hα).1.symm
        · exact congrArg _
            (G.restrict_unique G.outer_aPart_left G.outer_aPart_right v α₁ α₂ h0 hα).1.symm
    · obtain rfl := Option.some_injective _ hy
      refine ⟨fun b hb => ?_, ?_⟩
      · obtain rfl := Option.some_injective _ hb
        exact hI
      · cases inA
        · exact congrArg _
            (G.restrict_unique G.outer_bPart_left G.outer_bPart_right v α₁ α₂ h0 hα).2.symm
        · exact congrArg _
            (G.restrict_unique G.outer_aPart_left G.outer_aPart_right v α₁ α₂ h0 hα).2.symm

variable {G} {ħ : ℝ} {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}

/-- The contraction on outer fields one of which is zero. -/
theorem eq_zero_of_isSeamContraction (h₁ : f₁ ∈ formalFunctionals (stateFields P₁) ℂ)
    (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ) {a : List (stateFields P₁).Point}
    {c : List (stateFields P₂).Point} {z : ℂ} (h : IsSeamContraction G ħ f₁ f₂ a c z)
    (h0 : (∃ x ∈ a, x.2 = 0) ∨ ∃ x ∈ c, x.2 = 0) : z = 0 := by
  rcases h0 with ⟨x, hx, h0⟩ | ⟨x, hx, h0⟩ <;> obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  · have hf : ∀ l, f₁ (l ++ (s ++ x :: t)) = 0 := fun l => by
      rw [← List.append_assoc]
      exact apply_zero_entry h₁ _ _ h0
    exact FurtherNotions.GluedState.isSeamContraction_unique h₂ h ⟨0, fun _ _ => 0,
      fun _ _ t => t.elim0, fun _ _ t => t.elim0, fun _ _ _ _ => hf _, by simp [hf], by simp⟩
  · have hf : ∀ l, f₂ (l ++ (s ++ x :: t)) = 0 := fun l => by
      rw [← List.append_assoc]
      exact apply_zero_entry h₂ _ _ h0
    obtain ⟨K, T, coeff, J, -, -, rfl⟩ := h
    simp [hf]

/-- The images of the restrictions of a list, if all of these exist. -/
theorem map_filterMap_of_isSome {A B C : Type*} {r : A → Option B} {g : B → C} {h : A → C}
    {l : List A} (hl : ∀ x ∈ l, (r x).isSome) (hr : ∀ x ∈ l, ∀ y ∈ r x, h x = g y) :
    (l.filterMap r).map g = l.map h := by
  rw [List.map_filterMap, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun x hx => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hl x hx)
  rw [hy, Option.map_some, Function.comp_apply, hr x hx y hy]

variable {F₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
  {F₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
  {F : List (gluedVariables c₁ c₂ G Unit).Point → StateRing} {f : List (gluedFields G).Point → ℂ}

/-- **The two pairings along a seam agree**: for functionals of one component, in dimension at
least two, the composite pairing at a number `ħ` is the plain pairing of the values at `ħ`. -/
theorem hbarValue_eq_of_isSeamPairing (hħ : ħ ≠ 0) (hn : 1 ≤ n) (h : SeamContractible G F₁ F₂)
    (h₁ : f₁ ∈ formalFunctionals (stateFields P₁) ℂ)
    (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ) (hf₁ : IsValueAt hħ F₁ f₁)
    (hf₂ : IsValueAt hħ F₂ f₂) (hf : IsSeamPairing G ħ f₁ f₂ f)
    (hF : IsCompositeSeamPairing G F₁ F₂ F) {l : List (gluedVariables c₁ c₂ G Unit).Point}
    (hl : ∀ x ∈ l, IsPlain x.1) : hbarValue hħ (F l) = f (l.map (gluedField G c₁ c₂)) := by
  obtain ⟨-, r₁, r₂, hr, hf⟩ := hf
  obtain rfl : r₁ = G.leftRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).1
  obtain rfl : r₂ = G.rightRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).2
  obtain ⟨-, s₁, s₂, hs, hF⟩ := hF
  obtain ⟨z, hz, hfl⟩ := hf (l.map (gluedField G c₁ c₂))
  obtain ⟨w, hw, hw0, hFl⟩ := hF l
  rw [splits_map (hbarValue hħ) _ fun x hx => degree_gluedField G (hl x hx)] at hz hfl
  rw [hfl, hFl, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s hsl => ?_)
  show hbarValue hħ (s.2.2 * w s.1 s.2.1) = hbarValue hħ s.2.2 * z _ _
  rw [map_mul]
  refine congrArg _ ?_
  have hzs := hz _ (List.mem_map_of_mem hsl)
  have h₁' := fun x hx => (restriction_gluedField G
    (hl x ((sublist_of_mem_splits hsl).1.subset hx)) (hs x)).1
  have h₂' := fun x hx => (restriction_gluedField G
    (hl x ((sublist_of_mem_splits hsl).2.subset hx)) (hs x)).2
  by_cases hsome : (∀ x ∈ s.1, (s₁ x).isSome) ∧ ∀ x ∈ s.2.1, (s₂ x).isSome
  · refine (eq_hbarValue_of_isSeamContraction G hħ hn h hf₁ hf₂ (fun y hy => ?_) (fun y hy => ?_)
      ?_ (hw s hsl hsome)).symm
    · obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 hy
      exact ((h₁' x hx).1 y hxy).1
    · obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 hy
      exact ((h₂' x hx).1 y hxy).1
    · rw [map_filterMap_of_isSome hsome.1 fun x hx y hy => ((h₁' x hx).1 y hy).2,
        map_filterMap_of_isSome hsome.2 fun x hx y hy => ((h₂' x hx).1 y hy).2]
      rw [List.map_map, List.map_map] at hzs
      exact hzs
  · rw [hw0 s hsl hsome, map_zero]
    refine (eq_zero_of_isSeamContraction h₁ h₂ hzs ?_).symm
    rw [not_and_or] at hsome
    push Not at hsome
    refine hsome.imp (fun ⟨x, hx, h0⟩ => ?_) fun ⟨x, hx, h0⟩ => ?_
    · exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hx), (h₁' x hx).2 (by simpa using h0)⟩
    · exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hx), (h₂' x hx).2 (by simpa using h0)⟩

end SharedLemmasB
