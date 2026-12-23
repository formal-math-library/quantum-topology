import Canon.Lemmas.SatakeTheory.Existence.Duals.JoinedValues

/-!
# Joins of values with disjoint labels

Every operation from steps to a step of Hecke kind whose labels are disjoint joins first the steps
at each label and then the results.  So every join of values to a step of Hecke kind agrees, once
the labels are disjoint, with a join of one value at each label.

## Main results

* `SatakeTheory.exists_comp_joinSteps`: operations to disjoint labels.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.exists_separate`: joins of values.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {n p : ℕ}

/-- A step at each label is joined in its order. -/
theorem followsRank_joinSteps (o : Equiv.Perm (Fin (n + 1))) :
    FollowsRank (joinSteps.{w} n o) fun a : Fin (n + 1) => o a :=
  fun _ _ _ _ h => h

/-- Steps joined at disjoint labels have no order. -/
theorem followsRank_joinSteps_separateLabels (o : Equiv.Perm (Fin (n + 1)))
    (r : Fin (steps.{w} (n + 1)).index.card → ℕ) :
    FollowsRank (joinSteps.{w} n o ≫ separateLabels n) r := by
  have key : ∀ o' : Equiv.Perm (Fin (n + 1)), FollowsRank (joinSteps.{w} n o ≫ separateLabels n)
      fun a : Fin (n + 1) => o' a := fun o' => joinSteps_separateLabels o' o ▸
    (followsRank_joinSteps o').comp (p := fun _ => 0) (fun _ _ _ _ h => h.elim)
      fun _ _ _ _ _ _ h => absurd h (lt_irrefl _)
  intro b j a a' h
  have h₁ := key (Equiv.refl _) b j a a' h
  have h₂ := key Fin.revPerm b j a a' h
  exact absurd h₁ (lt_asymm (Fin.rev_lt_rev.1 h₂))

/-- **Operations to disjoint labels** join the steps at each label, and then the results. -/
theorem exists_comp_joinSteps (o : Equiv.Perm (Fin (n + 1)))
    (f : steps.{w} p ⟶ single ⟨n, ⊥, true⟩) :
    ∃ h : steps p ⟶ steps (n + 1), h ≫ joinSteps n o ≫ separateLabels n = f := by
  obtain ⟨m, g, φ, f, hφ, hf, rfl⟩ := exists_select_isOrdered (c := ⟨n, ⊥, true⟩) rfl f
  let ψ : Fin m → HeckeLabel (steps.{w} (n + 1)) := fun a => ⟨⟨φ a, rfl⟩, (0 : Fin 1)⟩
  have hψ : Function.Surjective ψ := fun ⟨⟨b, _⟩, i⟩ => by
    obtain ⟨a, ha⟩ := hφ b
    obtain rfl : (0 : Fin 1) = i := Subsingleton.elim _ _
    obtain rfl : φ a = b := ha
    exact ⟨a, rfl⟩
  refine ⟨selectSteps g ≫ word ψ hψ 1, (Category.assoc _ _ _).trans (congrArg _ ?_)⟩
  refine IsOrdered.eq ⟨fun a => ?_, ?_⟩ hf
  · exact Sends.comp (b := φ a) (j := (0 : Fin 1)) ⟨rfl, rfl⟩
      (Sends.comp (b := (0 : Fin 1)) (j := φ a) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  · exact FollowsRank.comp (p := fun _ => 0) (fun _ _ _ _ h => h.2.2)
      (followsRank_joinSteps_separateLabels o _) fun _ _ _ _ _ _ h => absurd h (lt_irrefl _)

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] {𝒳 : Type u₂} [Category.{v₂} 𝒳] [MonoidalCategory C]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} (hP : HasTuples P)

include hP

/-- Values joined to several steps are a tuple of values. -/
theorem IsValueJoin.exists_isValueTuple {V : Fin p → C} {f : steps p ⟶ steps n} {T : 𝒳}
    (hT : F.IsValueJoin V f T) : ∃ W : Fin n → C, F.IsValueTuple W T := by
  obtain ⟨U, a, hU, ha⟩ := hT
  have h : ∀ b : Fin n, ∃ (W : C) (π : T ⟶ F.toFunctor.obj W),
      P.IsStronglyCocartesian (positionMap (steps n) b) π := fun b => by
    obtain ⟨z, π, hπ⟩ := hP.hasImages (positionMap (steps n) b) T (IsHomLift.codomain_eq P f a)
    obtain ⟨W, i, hi⟩ := IsValueJoin.exists_iso hP
      ⟨U, a ≫ π, hU, isStronglyCocartesian_comp ha hπ rfl⟩
    exact ⟨W, π ≫ i.hom, isStronglyCocartesian_comp hπ (Functor.IsStronglyCocartesian.of_iso P _ i)
      (Category.comp_id _).symm⟩
  choose W π hπ using h
  exact ⟨W, IsHomLift.codomain_eq P f a, fun b => ⟨π b, hπ b⟩⟩

/-- Tuples of the same values are isomorphic. -/
theorem IsValueTuple.exists_hom {V : Fin p → C} {T T' : 𝒳} (hT : F.IsValueTuple V T)
    (hT' : F.IsValueTuple V T') : ∃ t : T ⟶ T', P.IsStronglyCocartesian (𝟙 (steps p)) t := by
  choose π hπ using hT.2
  choose π' hπ' using hT'.2
  have h : ∀ b, P.IsStronglyCocartesian (𝟙 _ ≫ positionMap (steps p) b) (π b) := fun b =>
    (Category.id_comp (positionMap (steps p) b)).symm ▸ hπ b
  obtain ⟨t, ⟨ht, e⟩, -⟩ := hP.hasMembers (𝟙 (steps p)) hT.1 hT'.1 π' hπ' π
    fun b => (h b).toIsHomLift
  exact ⟨t, hP.isStronglyCocartesian_of_members hπ' ht fun b => (e b).symm ▸ h b⟩

/-- **Joins of values agree with joins of one value at each label** once the labels are disjoint. -/
theorem IsValueJoin.exists_separate {V : Fin p → C} {f : steps p ⟶ single (.whole n true)}
    {J y : 𝒳} (hJ : F.IsValueJoin V f J) {θ : J ⟶ y}
    (hθ : P.IsStronglyCocartesian (separateLabels n) θ) :
    ∃ W : Fin (n + 1) → C, ∀ {o : Equiv.Perm (Fin (n + 1))} {T : 𝒳},
      F.IsValueJoin W (joinSteps n o) T →
        ∃ θ' : T ⟶ y, P.IsStronglyCocartesian (separateLabels n) θ' := by
  obtain ⟨U, a, hU, ha⟩ := hJ
  obtain ⟨h, hh⟩ := exists_comp_joinSteps (Equiv.refl _) (f ≫ separateLabels n)
  obtain ⟨U', b, hb⟩ := hP.hasImages h U hU.1
  obtain ⟨W, hW⟩ := IsValueJoin.exists_isValueTuple hP ⟨U, b, hU, hb⟩
  have hc := isStronglyCocartesian_comp ha hθ hh
  obtain ⟨c, hc', e⟩ := exists_fac hb hc.toIsHomLift rfl
  have hc'' := isStronglyCocartesian_of_fac hb hc' (e ▸ hc) rfl
  refine ⟨W, fun {o T} ⟨U₁, a₁, hU₁, ha₁⟩ => ?_⟩
  obtain ⟨t, ht⟩ := hU₁.exists_hom hP hW
  have hd := isStronglyCocartesian_comp ht hc''
    ((joinSteps_separateLabels o _).trans (Category.id_comp _).symm)
  obtain ⟨θ', hθ', e'⟩ := exists_fac ha₁ hd.toIsHomLift rfl
  exact ⟨θ', isStronglyCocartesian_of_fac ha₁ hθ' (e' ▸ hd) rfl⟩

end OneLabelFunctor

end SatakeTheory
