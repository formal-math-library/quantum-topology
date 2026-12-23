import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.SeparatedValues
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bounds of joined values

Values of a functor of one label that are joined at one label give the value at a tensor product.
So a bound that is additive in tensor products passes to joins: where labels of a join agree and the
others are disjoint, the join is one value at each label, with the sum of the bounds of the steps at
this label.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueJoin.exists_separate_of_add`: the bounds of separated values.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] {𝒳 : Type u₂} [Category.{v₂} 𝒳] [MonoidalCategory C]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} (hP : HasTuples P) {M : Type*}
  [AddCommMonoid M] {Q : M → C → Prop}
  (hQ : ∀ {a b : M} {V W : C}, Q a V → Q b W → Q (a + b) (V ⊗ W)) {n l : ℕ}

include hP hQ

/-- Values joined in order at one label have the sum of their bounds. -/
theorem IsValueTuple.exists_value_of_add {m : Fin (n + 1) → M} {V : Fin (n + 1) → C}
    (hV : ∀ i, Q (m i) (V i)) {T : 𝒳} (hT : F.IsValueTuple V T)
    {f : steps (n + 1) ⟶ single oneLabel} (hf : IsOrdered f fun _ => (0 : Fin 1)) :
    ∃ (W : C) (a : T ⟶ F.toFunctor.obj W), Q (∑ i, m i) W ∧ P.IsStronglyCocartesian f a := by
  induction n generalizing T with
  | zero =>
    obtain ⟨π, hπ⟩ := hT.2 0
    have e : f = positionMap (steps 1) (0 : Fin 1) :=
      hf.eq ⟨fun a => ⟨index_positionMap.2 (Subsingleton.elim (α := Fin 1) _ _),
        Subsingleton.elim (α := Fin 1) _ _⟩, followsRank_of_injective
          (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) _⟩
    exact ⟨V 0, π, (Fin.sum_univ_one m).symm ▸ hV 0, e ▸ hπ⟩
  | succ n ih =>
    obtain ⟨π, hπ⟩ := hT.2 (Fin.last (n + 1))
    obtain ⟨T', t', ht'⟩ :=
      hP.hasImages (selectSteps (Fin.castSuccOrderEmb (n := n + 1)).toEmbedding) T hT.1
    obtain ⟨f', hf'⟩ := exists_isOrdered (c := oneLabel.{w}) rfl
      (φ := fun _ : Fin (n + 1) => (0 : Fin 1)) fun b => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    obtain ⟨W, a, hW, ha⟩ := ih (fun i => hV i.castSucc) (hT.of_select ht') hf'
    obtain ⟨k, θ, hθ, hk, hk'⟩ := exists_toAdd hP
      (index_select_ne fun b => (Fin.castSucc_lt_last b).ne)
        (isStronglyCocartesian_comp ht' ha rfl) hπ
    have h := F.isStronglyCocartesian_mulAdded hP W (V (Fin.last (n + 1)))
    refine ⟨_, θ ≫ F.mulAdded hP _ _, (Fin.sum_univ_castSucc m).symm ▸ hQ hW (hV _),
      isStronglyCocartesian_comp hθ h (hf.eq ?_)⟩
    exact IsOrdered.attachStep (hc := rfl) (o := Equiv.swap 0 1) (φ := fun _ => (0 : Fin 1))
      (g := Fin.castSuccOrderEmb) hf'
      (fun a => (Fin.eq_castSucc_or_eq_last a).symm.imp_right fun ⟨b, h⟩ => ⟨b, h.symm⟩)
      (fun b => ⟨fun _ => Fin.castSucc_lt_last b, fun h => absurd h (by decide)⟩) hk hk'

open Classical in
/-- Joins of values at one label are values, with the sum of the bounds of the steps they join. -/
theorem IsValueJoin.exists_iso_of_add {m : Fin n → M} {V : Fin n → C} (hV : ∀ i, Q (m i) (V i))
    {f : steps n ⟶ single oneLabel} {J : 𝒳} (hJ : F.IsValueJoin V f J) :
    ∃ (W : C) (i : J ≅ F.toFunctor.obj W),
      Q (∑ a : Fin n with f.index a = some (0 : Fin 1), m a) W ∧
        P.IsHomLift (𝟙 (single oneLabel)) i.hom := by
  obtain ⟨p, g, φ, f, hφ, hf, rfl⟩ := exists_select_isOrdered (c := oneLabel.{w}) rfl f
  obtain ⟨T, a, hT, ha⟩ := hJ.of_select hP
  obtain _ | p := p
  · exact (hφ (0 : Fin 1)).choose.elim0
  obtain rfl : φ = fun _ => (0 : Fin 1) := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨W, b, hW, hb⟩ := hT.exists_value_of_add hP hQ (m := m ∘ g) (fun i => hV (g i)) hf
  have e : ∑ a : Fin n with (selectSteps g ≫ f).index a = some (0 : Fin 1), m a =
      ∑ i, (m ∘ g) i := by
    refine (congrArg (Finset.sum · m) (Finset.ext fun a => ?_)).trans (Finset.sum_map _ g m)
    rw [Finset.mem_filter_univ, Finset.mem_map]
    refine ⟨fun h => ?_, fun ⟨b, _, h⟩ => h ▸
      comp_eq_some (selectSteps_index.{w} g b) (hf.1 b).choose⟩
    obtain ⟨b, h, -⟩ := exists_of_comp_eq_some h
    exact ⟨b, Finset.mem_univ _, eq_of_selectSteps_index.{w} h⟩
  exact ⟨W, Functor.IsCocartesian.codomainUniqueUpToIso P f a b, e ▸ hW, inferInstanceAs
    (P.IsHomLift _ (Functor.IsCocartesian.map P f a b))⟩

open Classical in
/-- **Joins of one value at each label, some of them identified**, are joins of one value at each
label that is left, whose bounds are the sums of those at the labels identified with it. -/
theorem IsValueJoin.exists_separate_of_add {m : Fin (n + 1) → M} {V : Fin (n + 1) → C}
    (hV : ∀ i, Q (m i) (V i)) {q : Fin (n + 1) → Fin (l + 1)} (hq : Function.Surjective q)
    {J y : 𝒳} (hJ : F.IsValueJoin V (joinSteps n (Equiv.refl _)) J) {θ : J ⟶ y}
    (hθ : P.IsStronglyCocartesian (identifyLabels q hq ≫ separateLabels l) θ) :
    ∃ W : Fin (l + 1) → C, (∀ b, Q (∑ i with q i = b, m i) (W b)) ∧
      ∀ {o : Equiv.Perm (Fin (l + 1))} {T : 𝒳}, F.IsValueJoin W (joinSteps l o) T →
        ∃ θ' : T ⟶ y, P.IsStronglyCocartesian (separateLabels l) θ' := by
  obtain ⟨U, a, hU, ha⟩ := hJ
  obtain ⟨h, hh⟩ := exists_comp_joinSteps (Equiv.refl _)
    (joinSteps n (Equiv.refl _) ≫ identifyLabels q hq ≫ separateLabels l)
  obtain ⟨U', b, hb⟩ := hP.hasImages h U hU.1
  have hi : ∀ (i : Fin (n + 1)) (x : Fin (l + 1)),
      (h ≫ positionMap (steps (l + 1)) x).index i = some (0 : Fin 1) ↔ q i = x := by
    intro i x
    have hs : h.index i = some (q i) := by
      obtain ⟨p, e⟩ : Sends (h ≫ joinSteps l (Equiv.refl _) ≫ separateLabels l) i (0 : Fin 1)
        (0 : Fin 1) (q i) := hh ▸ ⟨rfl, rfl⟩
      obtain ⟨z, hz, hz'⟩ := exists_of_comp_eq_some p
      exact hz.trans (congrArg some ((compLabel_eq h _ hz hz' (0 : Fin 1)).symm.trans e))
    refine ⟨fun h' => ?_, fun h' => comp_eq_some (h' ▸ hs) (index_positionMap.2 rfl)⟩
    obtain ⟨z, hz, hz'⟩ := exists_of_comp_eq_some h'
    obtain rfl : z = x := index_positionMap.1 hz'
    exact Option.some_injective _ (hs.symm.trans hz)
  have hW : ∀ x : Fin (l + 1), ∃ (W : C) (π : U' ⟶ F.toFunctor.obj W),
      Q (∑ i with q i = x, m i) W ∧ P.IsStronglyCocartesian (positionMap (steps (l + 1)) x) π := by
    intro x
    obtain ⟨z, π, hπ⟩ := hP.hasImages (positionMap (steps (l + 1)) x) U'
      (IsHomLift.codomain_eq P h b)
    obtain ⟨W, i, hW, hi'⟩ := IsValueJoin.exists_iso_of_add hP hQ hV
      ⟨U, b ≫ π, hU, isStronglyCocartesian_comp hb hπ rfl⟩
    exact ⟨W, π ≫ i.hom, by simpa only [hi] using hW, isStronglyCocartesian_comp hπ
      (Functor.IsStronglyCocartesian.of_iso P _ i) (Category.comp_id _).symm⟩
  choose W π hW hπ using hW
  have hU' : F.IsValueTuple W U' := ⟨IsHomLift.codomain_eq P h b, fun x => ⟨π x, hπ x⟩⟩
  have hc := isStronglyCocartesian_comp ha hθ hh
  obtain ⟨c, hc', e⟩ := exists_fac hb hc.toIsHomLift rfl
  have hc'' := isStronglyCocartesian_of_fac hb hc' (e ▸ hc) rfl
  refine ⟨W, hW, fun {o T} ⟨U₁, a₁, hU₁, ha₁⟩ => ?_⟩
  obtain ⟨t, ht⟩ := hU₁.exists_hom hP hU'
  have hd := isStronglyCocartesian_comp ht hc''
    ((joinSteps_separateLabels o _).trans (Category.id_comp _).symm)
  obtain ⟨θ', hθ', e'⟩ := exists_fac ha₁ hd.toIsHomLift rfl
  exact ⟨θ', isStronglyCocartesian_of_fac ha₁ hθ' (e' ▸ hd) rfl⟩

end SatakeTheory.OneLabelFunctor
