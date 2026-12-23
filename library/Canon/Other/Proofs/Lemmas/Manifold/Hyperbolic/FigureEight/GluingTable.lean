import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold

/-!
# The table of the two tetrahedra of the figure-eight knot

The two ideal tetrahedra of the figure-eight group with their face pairings, written as a table of
glued tetrahedra with all corners ideal, have the orbit space as their glued space.

## Main results

* `nonempty_homeomorph_tileTable`
-/

noncomputable section

open Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open GluedTetrahedra EisensteinInt

/-- The two ideal tetrahedra with their face pairings, taken in both directions. -/
def idealGluing : IdealGluing (Fin 2) where
  vertex i a k := toComplex (vertex i a k)
  neighbour i _ := i.rev
  perm := ![pairingEquiv, fun a => (pairingEquiv (a - 1)).symm]
  pairing := ![fun a => toSL (pairingMatrix a), fun a => toSL (pairingMatrix (a - 1))⁻¹]

/-- The table of the two tetrahedra. -/
def tileTable : Table :=
  [⟨397, 472, 436, 286, 15⟩, ⟨75, 114, 216, 180, 15⟩]

/-- The table lists the gluing. -/
theorem tileTable_spec : ∀ (i : Fin 2) (a : Fin 4),
    target tileTable i a = idealGluing.neighbour i a ∧ isIdeal tileTable i a ∧
      ∀ b, across tileTable 0 a b = pairingPerm a b ∧
        pairingPerm (a - 1) (across tileTable 1 a b) = b := by
  decide +kernel

/-- The table lists the permutations of the gluing. -/
theorem across_tileTable (i : Fin 2) (a b : Fin 4) :
    across tileTable i a b = idealGluing.perm i a b := by
  obtain ⟨h₁, h₂⟩ := (tileTable_spec i a).2.2 b
  fin_cases i
  · exact h₁
  · exact (Equiv.eq_symm_apply _).2 h₂

/-- The weighted points in the two senses are the same. -/
def weightHomeomorph : IdealGluing.WeightedPoint (Fin 2) ≃ₜ WeightedPoint where
  toFun p := ⟨p.1, ⟨p.2.1.1, p.2.1.2, p.2.2⟩⟩
  invFun p := ⟨p.1, ⟨p.2.nonneg, p.2.sum_eq_one⟩, p.2.ne_one⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- A gluing of the tetrahedra is one of the face pairings, in one of the two senses. -/
theorem glueRel_or_glueRel {p q : IdealGluing.WeightedPoint (Fin 2)}
    (h : idealGluing.Glue p q) :
    GlueRel (weightHomeomorph p) (weightHomeomorph q) ∨
      GlueRel (weightHomeomorph q) (weightHomeomorph p) := by
  obtain ⟨⟨⟨i, u⟩, hu⟩, ⟨w, hw⟩⟩ := p, q
  obtain ⟨a, ha, rfl⟩ := h
  fin_cases i
  · exact Or.inl ⟨a, u, rfl, rfl, ⟨hu.1.1, hu.1.2, hu.2⟩, ha⟩
  · have hm : pairingEquiv (a - 1) (a - 1) = a := by
      rw [pairingEquiv_apply, (pairing_spec _).2.1, sub_add_cancel]
    refine Or.inr ⟨a - 1, u ∘ pairingEquiv (a - 1), ?_, ?_, ⟨hw.1.1, hw.1.2, hw.2⟩, ?_⟩
    · rfl
    · refine Prod.ext rfl (funext fun c => ?_)
      exact congrArg u ((Equiv.apply_symm_apply _ c).symm)
    · simpa [hm] using ha

/-- A face pairing is a gluing of the tetrahedra. -/
theorem glue_of_glueRel {p q : WeightedPoint} (h : GlueRel p q) :
    idealGluing.Glue (weightHomeomorph.symm p) (weightHomeomorph.symm q) := by
  obtain ⟨m, u, hp, hq, -, hm⟩ := h
  refine ⟨m, ?_, ?_⟩
  · change p.1.2 m = 0
    rw [hp]
    exact hm
  · change q.1 = _
    rw [hq]
    change _ = (idealGluing.neighbour p.1.1 m, p.1.2 ∘ (idealGluing.perm p.1.1 m).symm)
    rw [hp]
    rfl

/-- The glued space of the table is the orbit space of the figure-eight group. -/
theorem nonempty_homeomorph_tileTable : Nonempty (Space tileTable ≃ₜ OrbitSpace) := by
  obtain ⟨e⟩ := idealGluing.nonempty_homeomorph_space (T := tileTable) rfl
    (fun i a => (tileTable_spec i a).1) across_tileTable fun i a => (tileTable_spec i a).2.1
  let q : C(IdealGluing.WeightedPoint (Fin 2), OrbitSpace) :=
    ⟨toOrbit ∘ weightHomeomorph, continuous_toOrbit.comp weightHomeomorph.continuous⟩
  let mk : C(IdealGluing.WeightedPoint (Fin 2), Quot idealGluing.Glue) :=
    ⟨Quot.mk _, continuous_quot_mk⟩
  have hq : IsQuotientMap q := isQuotientMap_toOrbit.comp weightHomeomorph.isQuotientMap
  have hker : Setoid.ker q = Setoid.ker mk := Setoid.ext fun p p' => by
    change toOrbit (weightHomeomorph p) = toOrbit (weightHomeomorph p') ↔
      Quot.mk idealGluing.Glue p = Quot.mk _ p'
    rw [toOrbit_eq_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have key : ∀ x y, Relation.EqvGen GlueRel x y →
          Quot.mk idealGluing.Glue (weightHomeomorph.symm x) =
            Quot.mk _ (weightHomeomorph.symm y) := fun x y hxy =>
        congrArg (Quot.map weightHomeomorph.symm fun _ _ => glue_of_glueRel) (Quot.eqvGen_sound hxy)
      simpa using key _ _ h
    · exact Quot.eqvGen_exact (congrArg
        (Quot.lift (fun x => Quot.mk GlueRel (weightHomeomorph x)) fun x y hxy =>
          (glueRel_or_glueRel hxy).elim Quot.sound fun h' => (Quot.sound h').symm) h)
  have e₂ : Quotient (Setoid.ker q) ≃ₜ Quot idealGluing.Glue :=
    hker ▸ (isQuotientMap_quot_mk : IsQuotientMap mk).homeomorph
  exact ⟨e.trans (e₂.symm.trans hq.homeomorph)⟩

end Canon.UpperHalfSpace3.FigureEight
