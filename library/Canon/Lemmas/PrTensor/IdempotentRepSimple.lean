/-
Representations of the two-element monoid with an idempotent on vector spaces: the two lines
are the simple objects and every object is a direct sum of simple objects.
-/
import Canon.Lemmas.PrTensor.SignRep

/-!
# Vector spaces with an idempotent endomorphism are semisimple

The representations on vector spaces over a field `k` of the monoid `WithZero Unit`, whose
elements are `1` and the idempotent `0`, are the vector spaces with an idempotent endomorphism
(see `Canon/Lemmas/PrTensor/IdempotentRep.lean`). The two lines `PrTensorLemmas.lineRep`, on
which `0` acts by the identity and by zero, are simple and not isomorphic, and every simple
representation is isomorphic to one of them. So every representation is a coproduct of simple
objects and there are two simple objects up to isomorphism, although the line on which `0`
acts by zero has no dual.

## Main results

* `PrTensorLemmas.simple_lineRep`, `PrTensorLemmas.isEmpty_iso_lineRep`,
  `PrTensorLemmas.exists_iso_lineRep_of_simple`: the two lines are, up to isomorphism, the
  simple representations, and they are not isomorphic.
* `PrTensorLemmas.exists_cofan_simple_action_withZero_unit`: every representation is a
  coproduct of simple representations.
* `PrTensorLemmas.exists_fin_two_simple_action_withZero_unit`: a list of two simple representations
  contains an isomorphic copy of each simple representation.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k]

/-- The two lines are simple objects. -/
theorem simple_lineRep (b : Bool) : Simple (lineRep k b) := by
  have : Simple (lineRep k b).V := simple_of_finrank_eq_one (Module.finrank_self k)
  exact simple_action_of_simple k (WithZero Unit) (lineRep k b)

/-- The line on which `0` acts by the identity and the line on which `0` acts by zero are not
isomorphic. -/
theorem isEmpty_iso_lineRep : IsEmpty (lineRep k true ≅ lineRep k false) := by
  refine ⟨fun e => ?_⟩
  have h1 := e.hom.comm 0
  rw [lineRep_ρ_zero, lineRep_ρ_zero, if_pos rfl, if_neg Bool.false_ne_true] at h1
  let φ : k →ₗ[k] k := e.hom.hom.hom
  let ψ : k →ₗ[k] k := e.inv.hom.hom
  have h2 : φ 1 = 0 :=
    congrArg (fun f : (lineRep k true).V ⟶ (lineRep k false).V => (f.hom (1 : k) : k)) h1
  have h3 : ψ (φ 1) = 1 :=
    congrArg (fun f : lineRep k true ⟶ lineRep k true => (f.hom.hom (1 : k) : k))
      e.hom_inv_id
  rw [h2, map_zero] at h3
  exact zero_ne_one h3

/-- Every simple representation is isomorphic to one of the two lines. -/
theorem exists_iso_lineRep_of_simple (Y : Action (ModuleCat.{u} k) (WithZero Unit))
    [Simple Y] : ∃ b : Bool, Nonempty (Y ≅ lineRep k b) := by
  -- a non-zero vector
  obtain ⟨v, hv⟩ : ∃ v : Y.V, v ≠ 0 := by
    by_contra hcon
    have h0 : ∀ v : Y.V, v = 0 := fun v => by_contra fun h => hcon ⟨v, h⟩
    refine id_nonzero Y ?_
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    exact (h0 _).trans (h0 _).symm
  -- a non-zero vector that the idempotent fixes or kills
  obtain ⟨b, w, hw, hpw⟩ : ∃ (b : Bool) (w : Y.V), w ≠ 0 ∧
      (ρZero Y).hom w = if b then w else 0 := by
    by_cases h : (ρZero Y).hom v = 0
    · exact ⟨false, v, hv, h⟩
    · exact ⟨true, (ρZero Y).hom v, h,
        congrArg (fun f : Y.V ⟶ Y.V => f.hom v) (ρZero_comp_ρZero Y)⟩
  -- the map from the corresponding line is a monomorphism and not zero
  let f : lineRep k b ⟶ Y := lineRepHom b Y w hpw
  have hf1 : ∀ a : k, f.hom.hom a = a • w := fun a => rfl
  have hf : f ≠ 0 := fun h0 => hw (by
    have h1 := hf1 1
    rw [one_smul, h0] at h1
    exact h1.symm)
  have hmono : Mono f.hom := by
    rw [ModuleCat.mono_iff_injective]
    intro (a : k) (a' : k) haa
    exact smul_left_injective k hw ((hf1 a).symm.trans (haa.trans (hf1 a')))
  have : Mono f := (Action.forget (ModuleCat.{u} k) (WithZero Unit)).mono_of_mono_map hmono
  have : IsIso f := isIso_of_mono_of_nonzero hf
  exact ⟨b, ⟨(asIso f).symm⟩⟩

/-- Every representation is a coproduct of a small family of simple representations. -/
theorem exists_cofan_simple_action_withZero_unit
    (Y : Action (ModuleCat.{u} k) (WithZero Unit)) :
    ∃ (ι : Type u) (S : ι → Action (ModuleCat.{u} k) (WithZero Unit)) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (Y ≅ c.pt) := by
  obtain ⟨ι, b, c, hc, rfl⟩ := nonempty_isColimit_cofan_lineRep Y
  exact ⟨ι, _, c, fun x => simple_lineRep k _, hc, ⟨Iso.refl _⟩⟩

/-- A list of two simple representations, the two lines, contains an isomorphic copy of each
simple representation. -/
theorem exists_fin_two_simple_action_withZero_unit :
    ∃ S : Fin 2 → Action (ModuleCat.{u} k) (WithZero Unit), (∀ i, Simple (S i)) ∧
      ∀ X : Action (ModuleCat.{u} k) (WithZero Unit), Simple X → ∃ i, Nonempty (X ≅ S i) := by
  refine ⟨fun i => lineRep k (i = 0), fun i => simple_lineRep k _, fun X hX => ?_⟩
  obtain ⟨b, hb⟩ := exists_iso_lineRep_of_simple k X
  cases b
  · exact ⟨1, by simpa using hb⟩
  · exact ⟨0, by simpa using hb⟩

end PrTensorLemmas
