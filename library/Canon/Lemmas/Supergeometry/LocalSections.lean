import Canon.Supergeometry.ModuleSheaf

/-!
# Sections given by local conditions

A section of a family of topological vector spaces exists and is unique if it does so locally.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} (V : ModuleSheaf S) {U : Opens S.space}

/-- Sections that agree on a cover are equal. -/
theorem ext_restrict {ι : Type u} {U : ι → Opens S.space} {y y' : V.sections (iSup U)}
    (h : ∀ i, V.restrict (le_iSup U i) y = V.restrict (le_iSup U i) y') : y = y' := by
  obtain ⟨c, -, hc⟩ := V.glue U (fun i => V.restrict (le_iSup U i) y) fun i j => by
    rw [V.restrict_restrict, V.restrict_restrict]
  exact (hc y fun _ => rfl).trans (hc y' fun i => (h i).symm).symm

/-- Sections that agree near every point are equal. -/
theorem ext_near {x y : V.sections U}
    (h : ∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ V.restrict hW x = V.restrict hW y) :
    x = y := by
  choose W hW hs e using fun s : U => h s.1 s.2
  have hU : iSup W = U :=
    le_antisymm (iSup_le hW) fun s hs' => Opens.mem_iSup.2 ⟨⟨s, hs'⟩, hs _⟩
  suffices ∀ O (hO : iSup W = O) (h : ∀ s, W s ≤ O) (x y : V.sections O),
      (∀ s, V.restrict (h s) x = V.restrict (h s) y) → x = y from this U hU hW x y e
  rintro _ rfl h x y
  exact V.ext_restrict

/-- A map to the sections is continuous if it is so near every point. -/
theorem continuous_of_near {X : Type*} [TopologicalSpace X] {f : X → V.sections U}
    (h : ∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧
      Continuous fun x => V.restrict hW (f x)) : Continuous f := by
  choose W hW hs hf using fun s : U => h s.1 s.2
  have hU : iSup W = U :=
    le_antisymm (iSup_le hW) fun s hs' => Opens.mem_iSup.2 ⟨⟨s, hs'⟩, hs _⟩
  suffices ∀ O (hO : iSup W = O) (h : ∀ s, W s ≤ O) (f : X → V.sections O),
      (∀ s, Continuous fun x => V.restrict (h s) (f x)) → Continuous f from this U hU hW f hf
  rintro _ rfl h f hf
  exact (V.isInducing_restrict W).continuous_iff.2 (continuous_pi hf)

/-- A condition on sections that has exactly one solution near every point has exactly one
solution. -/
theorem existsUnique_of_near {P : ∀ W : Opens S.space, W ≤ U → V.sections W → Prop}
    (hP : ∀ {W W' : Opens S.space} (h : W' ≤ W) (hW : W ≤ U) x, P W hW x →
      P W' (h.trans hW) (V.restrict h x))
    (hP' : ∀ x, (∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ P W hW (V.restrict hW x)) →
      P U le_rfl x)
    (h : ∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ (∃ x, P W hW x) ∧
      ∀ (W' : Opens S.space) (h : W' ≤ W) x y, P W' (h.trans hW) x → P W' (h.trans hW) y → x = y) :
    ∃! x, P U le_rfl x := by
  choose W hW hs hx hu using fun s : U => h s.1 s.2
  choose x hx using hx
  have hU : iSup W = U :=
    le_antisymm (iSup_le hW) fun s hs' => Opens.mem_iSup.2 ⟨⟨s, hs'⟩, hs _⟩
  have key : ∃ y : V.sections U, ∀ s, V.restrict (hW s) y = x s := by
    suffices ∀ O (hO : iSup W = O) (h : ∀ s, W s ≤ O),
        ∃ y : V.sections O, ∀ s, V.restrict (h s) y = x s from this U hU hW
    rintro _ rfl h
    exact (V.glue W x fun s t => hu s _ inf_le_left _ _ (hP _ _ _ (hx s))
      (hP inf_le_right _ _ (hx t))).exists
  obtain ⟨y, hy⟩ := key
  refine ⟨y, hP' y fun s hs' => ⟨W ⟨s, hs'⟩, hW _, hs _, hy ⟨s, hs'⟩ ▸ hx _⟩, fun z hz => ?_⟩
  refine V.ext_near fun s hs' => ⟨W ⟨s, hs'⟩, hW _, hs _, ?_⟩
  rw [hy]
  exact hu ⟨s, hs'⟩ _ le_rfl _ _ (hP _ _ _ hz) (hx _)

end Supermanifold.ModuleSheaf

end
