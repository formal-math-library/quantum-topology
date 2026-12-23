import Canon.Lemmas.WFoam.Eval.FoamValue
import Canon.Lemmas.WFoam.Eval.CapPullOut
import Canon.Lemmas.WFoam.Eval.DeleteValue
import Canon.Lemmas.WFoam.Eval.MoveR4
import Canon.Lemmas.WFoam.Eval.SwitchValue

/-!
# The boxes of a pair of conjugate solutions

Wenjugation exchanges the cap series `C` and its conjugate `C*`, and the disc unzip at a
negative vertex asks the vertex to solve the cap equation for the conjugate of the cap. So the
standard boxes with, at every vertex, one of two vertex series `V`, `V₁` with cap equations for
`C` and for `C*`, and with `C` or `C*` at all caps, form one family. For it the relations of
orientable foams, the orientation switches, the deletions and wenjugation are checked here; the
unzips are a hypothesis of `WFoamB.ArrowSpace.IsConjugatePair.isValueFamily`.

## Main definitions

* `WFoamB.ArrowSpace.IsConjugatePair`, `WFoamB.ArrowSpace.standardFamily`.

## Main results

* `WFoamB.ArrowSpace.IsConjugatePair.value_of_oRel`,
  `WFoamB.ArrowSpace.IsConjugatePair.isValueFamily`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- `V` and `V₁` are vertex series with cap equations for `C` and for the conjugate of `C`. -/
structure IsConjugatePair (V V₁ : Series K 2) (C : Series K 1) : Prop where
  /-- The first vertex series. -/
  vertex : IsVertexSeries V
  /-- The second vertex series. -/
  vertex₁ : IsVertexSeries V₁
  /-- The cap equation of the first one. -/
  cap : IsCapSeries V C
  /-- The cap equation of the second one, for the conjugate cap. -/
  cap₁ : IsCapSeries V₁ (tailSignSeries K (fun _ => true) C)

/-- The standard boxes with `V` or `V₁` at every vertex and `C` or its conjugate at the caps. -/
def standardFamily (V V₁ : Series K 2) (C : Series K 1) : Set (BoxValues K) :=
  {X | ∃ (W : ℕ → Series K 2) (C₁ : Series K 1), (∀ v, W v = V ∨ W v = V₁) ∧
    (C₁ = C ∨ C₁ = tailSignSeries K (fun _ => true) C) ∧ X = BoxValues.standard W C₁}

variable {V V₁ : Series K 2} {C : Series K 1}

/-- The boxes with `V` at every vertex and `C` at the caps are in the family. -/
theorem standard_mem_standardFamily :
    BoxValues.standard (fun _ => V) C ∈ standardFamily V V₁ C :=
  ⟨_, C, fun _ => Or.inl rfl, Or.inl rfl, rfl⟩

/-- The vertex series of the family are vertex series. -/
theorem IsConjugatePair.isVertexSeries_of_mem (h : IsConjugatePair V V₁ C) {W : ℕ → Series K 2}
    (hW : ∀ v, W v = V ∨ W v = V₁) (v : ℕ) : IsVertexSeries (W v) := by
  rcases hW v with e | e <;> rw [e]
  exacts [h.vertex, h.vertex₁]

/-- The cap series of the family commute with a strand that passes over. -/
theorem IsConjugatePair.commute_of_mem (h : IsConjugatePair V V₁ C) {C₁ : Series K 1}
    (hC : C₁ = C ∨ C₁ = tailSignSeries K (fun _ => true) C) :
    Commute (crossingSeries K true) (placeSeries K ![1] (by decide) C₁) := by
  rcases hC with rfl | rfl
  exacts [h.cap.commute, h.cap₁.commute]

/-- The relations of orientable foams keep the values of the family. -/
theorem IsConjugatePair.value_of_oRel (o : Bool) (h : IsConjugatePair V V₁ C) {X : BoxValues K}
    (hX : X ∈ standardFamily V V₁ C) {d d' : Diagram Bool} (hd : ORel d d') :
    value K o X d' = value K o X d := by
  obtain ⟨W, C₁, hW, hC, rfl⟩ := hX
  have hc : ∀ s, (BoxValues.standard W C₁).crossing s = crossingSeries K s := fun _ => rfl
  obtain ⟨hv, hv', e | e | e | e | e | e | e | e⟩ := hd
  · exact (value_same K o _ hv hv' e).symm
  · exact value_renumber K o _ hv e
  · exact value_moveR1s K o _ hc hv e
  · exact value_moveR2 K o _ hc hv e
  · exact value_moveR3 K o _ hc hv e
  · exact value_eq_of_moveR4 o (h.isVertexSeries_of_mem hW) C₁ hv e
  · exact value_moveOC K o _ hc hv e
  · exact value_moveCP K o _ hc (h.commute_of_mem hC) (fun _ => rfl) hv e

/-- **The family is one for the congruence of orientable foams**, given that the unzips carry
its values to its values. -/
theorem IsConjugatePair.isValueFamily (h : IsConjugatePair V V₁ C)
    (hunzip : ∀ X ∈ standardFamily V V₁ C, ∀ (ε : End) (d : Diagram Bool), d.Valid →
      ∃ X' ∈ standardFamily V V₁ C, ∀ d' : Diagram Bool, d'.Valid →
        Same (d.skeleton : Diagram Bool) d'.skeleton → ∀ m,
          value K true X (unzipAt ε d') m -
            aux K true (Sum.inl (Sum.inr (Sum.inl ε))) (value K true X' d' m) ∈
            wenfulSpan K true) :
    IsValueFamily (standardFamily V V₁ C) where
  shift := by
    rintro _ ⟨W, C₁, hW, hC, rfl⟩ n
    exact ⟨_, C₁, fun v => hW (v + n), hC, BoxValues.shift_standard W C₁ n⟩
  rel X hX d d' hd m := by
    rw [h.value_of_oRel true hX hd, sub_self]
    exact Submodule.zero_mem _
  aux := by
    rintro X hX ((ε | ε | ε) | u) d hd
    · refine ⟨X, hX, fun d' hd' _ m => ?_⟩
      obtain ⟨W, C₁, -, -, rfl⟩ := hX
      change value K true _ (switchEdge ε d') m - _ ∈ _
      rw [value_switchEdge K true W C₁ hd' ε, sub_self]
      exact Submodule.zero_mem _
    · exact hunzip X hX ε d hd
    · refine ⟨X, hX, fun d' hd' _ m => ?_⟩
      obtain ⟨W, C₁, -, -, rfl⟩ := hX
      change value K true _ (Diagram.delete ε d') m - _ ∈ _
      rw [value_delete K true W C₁ hd' ε, sub_self]
      exact Submodule.zero_mem _
    · obtain ⟨W, C₁, hW, hC, rfl⟩ := hX
      refine ⟨BoxValues.standard W (tailSignSeries K (fun _ => true) C₁),
        ⟨W, _, hW, ?_, rfl⟩, fun d' hd' _ m => ?_⟩
      · rcases hC with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (tailSignSeries_tailSignSeries _ _)
      · change value K true _ (WFoamB.wenjugate d') m - _ ∈ _
        rw [value_wenjugate K true W C₁ hd', sub_self]
        exact Submodule.zero_mem _

omit [CharZero K] in
/-- Diagrams on a skeleton without caps have no caps. -/
theorem caps_eq_zero_of_isCapFree {s : oSkeletonSig.Kind} (hs : IsCapFree s) {d : Diagram Bool}
    (hd : d.Valid) (hds : IsOnSkeleton true s d.skeleton) : d.caps = 0 := by
  obtain ⟨e, he, hc⟩ := hs
  have h1 : Quot.mk _ d = (Quot.mk _ e : Skeleton ORel ofoamAux) := by
    rw [← he, ← mk_skeleton_eq_mk d hd, ← skeleton_unit_skeleton]
    exact hds
  have h2 := ((Cong.equivalence _ ofoamAux).eqvGen_iff.1
    (Quot.eqvGen_exact h1)).same_skeleton_orientable
  have h3 : e.proper.caps = d.proper.caps := h2.2.2.1
  rw [proper_of_valid hd] at h3
  rw [← h3]
  unfold Diagram.proper
  split_ifs
  exacts [hc, rfl]

end ArrowSpace

end WFoamB
