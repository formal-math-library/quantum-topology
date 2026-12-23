import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.LabelCounts
import Canon.Lemmas.SatakeTheory.Existence.StratumCriterion

/-!
# Strongly cocartesian arrows over the factorisation operad from generators

Let a category over the operators of the factorisation operad be detected on strata, and let a
functor to it keep the strongly cocartesian arrows over all maps with at most one Hecke input to one
colour with separate labels: restrictions to strata and actions of sheaves on tuples.  It keeps all
strongly cocartesian arrows as soon as it keeps the joins over different labels and the convolution
of the objects of some class with one label, provided that every object over a tuple with separate
labels is a retract of a product of these objects with objects over base colours.

## Main definitions and results

* `SatakeTheory.HasStepsIn`: the steps of an object belong to a class.
* `SatakeTheory.IsRetractOfSteps`: objects built from a class.
* `SatakeTheory.KeptGenerators`: the hypotheses.
* `SatakeTheory.KeptGenerators.keepsAt`: the criterion.
* `SatakeTheory.KeptGenerators.keepsTransports`: the criterion for coCartesian edges of a map of
  families.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₁} {𝒴 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒴]
  (P : 𝒳 ⥤ FactorisationOperad.{w}) (Q : 𝒴 ⥤ FactorisationOperad.{w}) (Φ : 𝒳 ⥤ 𝒴)
  (𝒱 : ObjectProperty 𝒳)

/-- The members with one label of an object over a tuple belong to a class. -/
def HasStepsIn (U : FactorisationOperad.{w}) (x : 𝒳) : Prop :=
  ∀ a (ha : IsSingleStep U a) ⦃v : 𝒳⦄ (φ : x ⟶ v),
    P.IsStronglyCocartesian (stepAt a ha) φ → 𝒱 v

/-- An object over a tuple is a retract of the product of some objects with one label each, from a
class and one for each label of Hecke kind, with objects over base colours. -/
def IsRetractOfSteps (X : FactorisationOperad.{w}) (y : 𝒳) : Prop :=
  ∃ (U : FactorisationOperad.{w}) (u : U ⟶ X) (x x' : 𝒳) (φ : x ⟶ x') (i : y ⟶ x') (r : x' ⟶ y),
    HasSingleSteps U ∧ IsOrderless u ∧ (∀ a, (U.colour a).isHecke = true → u.index a ≠ none) ∧
      HasStepsIn P 𝒱 U x ∧ P.IsStronglyCocartesian u φ ∧
        P.IsHomLift (𝟙 X) i ∧ P.IsHomLift (𝟙 X) r ∧ i ≫ r = 𝟙 y

/-- A functor keeps the strongly cocartesian arrows over maps with at most one Hecke input, and the
joins and convolutions of the objects of a class, which generates all objects. -/
structure KeptGenerators : Prop where
  /-- Restrictions to strata and actions are kept. -/
  keepsAt_of_hasOneStep : ∀ ⦃X Z : FactorisationOperad.{w}⦄ (f : X ⟶ Z) {c}, IsSeparateAt Z c →
    HasOneStep f → ∀ x, KeepsAt P Q Φ f x
  /-- Joins over different labels are kept. -/
  keepsAt_joinLabels : ∀ ⦃d : FactorisationColour.{w}⦄, d.isHecke = true → d.cluster = ⊥ →
    ∀ ⦃x : 𝒳⦄, HasStepsIn P 𝒱 (steps (labelCount (single d))) x →
      KeepsAt P Q Φ (joinLabels (single d)) x
  /-- Convolutions are kept. -/
  keepsAt_convolve : ∀ ⦃x : 𝒳⦄, HasStepsIn P 𝒱 (steps 2) x → KeepsAt P Q Φ (convolveSteps 1) x
  /-- The class generates all objects. -/
  isRetractOfSteps : ∀ X : FactorisationOperad.{w}, IsSeparate X → ∀ y, P.obj y = X →
    IsRetractOfSteps P 𝒱 X y

variable {P Q Φ 𝒱} {U X Y Z : FactorisationOperad.{w}}

/-- The steps of an object and of its restriction. -/
theorem HasStepsIn.of_isUnaryMap {x y : 𝒳} (hx : HasStepsIn P 𝒱 U x) (hU : HasSingleSteps U) {n : ℕ}
    {s : U ⟶ steps n} (hs : IsUnaryMap s) (φ : x ⟶ y) [P.IsStronglyCocartesian s φ] :
    HasStepsIn P 𝒱 (steps n) y := fun b hb v ψ hψ => by
  obtain ⟨a, ha, -⟩ := hs.existsUnique b
  have hk : (U.colour a).isHecke = true := (hs.isHecke_eq a b ha).symm
  refine hx a ⟨hk, hU a hk⟩ (φ ≫ ψ) ?_
  rw [← hs.comp_stepAt ⟨hk, hU a hk⟩ ha]
  infer_instance

variable (hΦ : Φ ⋙ Q = P) (hP : HasLifts P) (hQ : HasLifts Q)
  (hd : ∀ Z, Detects Q fun g : StratumMap Z => g.1.2) (h : KeptGenerators P Q Φ 𝒱)

namespace KeptGenerators

include h in
/-- Restrictions to strata are kept. -/
theorem keepsAt_of_isStratumMap {f : X ⟶ Z} (hf : IsStratumMap f) (x : 𝒳) : KeepsAt P Q Φ f x :=
  h.keepsAt_of_hasOneStep f hf.isSeparateAt.choose_spec hf.hasOneStep x

include hΦ hP hQ hd h

/-- What is kept over composites with restrictions to strata is kept. -/
theorem keepsAt_of_strata (f : X ⟶ Y) {x : 𝒳}
    (hf : ∀ g : StratumMap Y, KeepsAt P Q Φ (f ≫ g.1.2) x) : KeepsAt P Q Φ f x :=
  .of_detects hΦ hP hQ (hd Y) hf fun g _ _ _ => h.keepsAt_of_isStratumMap g.2 _

/-- Families of restrictions are kept. -/
theorem keepsAt_of_isUnaryMap {f : X ⟶ Y} (hf : IsUnaryMap f) (x : 𝒳) : KeepsAt P Q Φ f x :=
  keepsAt_of_strata hΦ hP hQ hd h f fun g => h.keepsAt_of_isStratumMap (hf.comp_stratum g.2) _

/-- Products over different labels are kept. -/
theorem keepsAt_of_isOrderless (hU : HasSingleSteps U) (f : U ⟶ Z) (hf : IsOrderless f)
    {c : Fin Z.index.card} (hZ : IsSeparateAt Z c) {x : 𝒳} (hx : P.obj x = U)
    (hxv : HasStepsIn P 𝒱 U x) : KeepsAt P Q Φ f x := by
  by_cases hk : (Z.colour c).isHecke = true
  · obtain ⟨V, u, v, rfl, hv, huv⟩ := exists_join_comp hU f hf hZ hk
    obtain ⟨y, φ, hφ⟩ := hP u hx
    refine .comp φ (keepsAt_of_strata hΦ hP hQ hd h u fun g => ?_)
      (h.keepsAt_of_hasOneStep v hZ hv y)
    obtain ⟨c', hc'⟩ := g.2.isSeparateAt
    obtain hg | ⟨d, s, t, hdk, hdc, hs, ht, e⟩ := huv g.1.2 g.2
    · exact h.keepsAt_of_hasOneStep _ hc' hg x
    · rw [← e]
      obtain ⟨z, ψ, hψ⟩ := hP s hx
      obtain ⟨z', ψ', hψ'⟩ := hP (joinLabels (single d)) (IsHomLift.codomain_eq P s ψ)
      exact .comp ψ (keepsAt_of_isUnaryMap hΦ hP hQ hd h hs x)
        (.comp ψ' (h.keepsAt_joinLabels hdk hdc (hxv.of_isUnaryMap hU hs ψ))
          (h.keepsAt_of_isStratumMap ht z'))
  · exact h.keepsAt_of_hasOneStep f hZ
      (hasOneStep_of_not_isHecke f fun b => hZ.1 b ▸ by simpa using hk) x

/-- Merging two steps is kept. -/
theorem keepsAt_mergeStep (hU : HasSingleSteps U) {x : 𝒳} (hx : P.obj x = U)
    (hxv : HasStepsIn P 𝒱 U x) {a' a : Fin U.index.card} (ha' : IsSingleStep U a')
    (ha : IsSingleStep U a) (hne : a' ≠ a) : KeepsAt P Q Φ (mergeStep ha' ha hne) x := by
  refine keepsAt_of_strata hΦ hP hQ hd h _ fun g => ?_
  obtain ⟨⟨W, s⟩, hg⟩ := g
  obtain ⟨c, hW⟩ := hg.isSeparateAt
  by_cases hs' : s.index a' = none
  · exact keepsAt_of_isOrderless hΦ hP hQ hd h hU _ (hg.isOrderless.mergeStep_comp hs') hW hx hxv
  -- the merged step is seen: the others are forgotten, and it is a convolution
  obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hs'
  obtain ⟨t, rfl, -, -⟩ := exists_stepsAt_comp (U := dropStep U a)
    (g := ⟨fun _ : Fin 1 => a', fun _ _ _ => Subsingleton.elim _ _⟩) (fun _ => ha'.drop hne) s
    fun b d hb => ⟨0, by
      obtain rfl := (hW.1 c').trans (hW.1 d).symm
      exact (hg.existsUnique c').unique hc' hb⟩
  let e : U ⟶ steps 2 := stepsAt (pairAt hne) (isSingleStep_pairAt ha' ha)
  have he : IsUnaryMap e := isUnaryMap_stepsAt _ _
  obtain ⟨p, π, hπ⟩ := hP e hx
  obtain ⟨v, μ, hμ⟩ := hP (convolveSteps 1) (IsHomLift.codomain_eq P e π)
  have key : KeepsAt P Q Φ (e ≫ convolveSteps 1 ≫ t) x :=
    .comp π (keepsAt_of_isUnaryMap hΦ hP hQ hd h he x)
      (.comp μ (h.keepsAt_convolve (hxv.of_isUnaryMap hU he π))
        (h.keepsAt_of_isStratumMap hg.of_stepsAt_comp v))
  rwa [← Category.assoc, ← mergeStep_stepAt ha' ha hne, Category.assoc] at key

/-- **Strongly cocartesian arrows over the factorisation operad from generators.** -/
theorem keepsAt (f : X ⟶ Z) (x : 𝒳) : KeepsAt P Q Φ f x := by
  obtain ⟨n, hn⟩ : ∃ n, labelCount X = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing X Z x with
  | _ n ih =>
    intro z φ hφ
    refine keepsAt_of_strata hΦ hP hQ hd h f (fun g => ?_) φ hφ
    obtain ⟨c, hZ⟩ := g.2.isSeparateAt
    obtain ⟨Y, u, v, huv, hu, hv⟩ := exists_unary_separate (f ≫ g.1.2) hZ
    rw [← huv]
    obtain ⟨y, ψ, hψ⟩ := hP u (IsHomLift.domain_eq P f φ)
    refine .comp ψ (keepsAt_of_isUnaryMap hΦ hP hQ hd h hu x) ?_
    obtain ⟨U, w, a, b, χ, i, r, hU, hw, hwn, ha, hχ, hi, hr, hir⟩ :=
      h.isRetractOfSteps Y hv.cluster_eq y (IsHomLift.codomain_eq P u ψ)
    have hPa := IsHomLift.domain_eq P w χ
    have hwk : KeepsAt P Q Φ w a := keepsAt_of_strata hΦ hP hQ hd h w fun g =>
      keepsAt_of_isOrderless hΦ hP hQ hd h hU _ (hw.comp g.2.isOrderless)
        g.2.isSeparateAt.choose_spec hPa ha
    refine .of_retract hΦ hP i r hir (.of_comp hΦ χ hwk ?_)
    by_cases hf : IsOrderless (w ≫ v)
    · exact keepsAt_of_isOrderless hΦ hP hQ hd h hU _ hf hZ hPa ha
    -- merge two neighbouring steps
    simp only [IsOrderless, not_forall, not_not] at hf
    obtain ⟨e, j, a', a₀, h₀⟩ := hf
    obtain rfl := hZ.1 e
    have : IsTrans _ ((w ≫ v).before e j) := ⟨(w ≫ v).before_trans e j⟩
    have : Std.Irrefl ((w ≫ v).before e j) := ⟨(w ≫ v).before_irrefl e j⟩
    obtain ⟨a₁, hlt, hadj⟩ := (Finite.wellFounded_of_trans_of_irrefl
      ((w ≫ v).before e j)).has_min {x | (w ≫ v).before e j a' x} ⟨a₀, h₀⟩
    have hm := (w ≫ v).meets_of_before e j a' a₁ hlt
    have ha' : IsSingleStep U a' := ⟨hm.1.1, hU a' hm.1.1⟩
    have ha₁ : IsSingleStep U a₁ := ⟨hm.2.1, hU a₁ hm.2.1⟩
    have hne : a' ≠ a₁ := fun h => (w ≫ v).before_irrefl e j a₁ (h ▸ hlt)
    obtain ⟨g', hg'⟩ := exists_mergeStep_comp ha' ha₁ hne (w ≫ v) hZ hlt hadj
    rw [← hg']
    obtain ⟨b', φ', hφ'⟩ := hP (mergeStep ha' ha₁ hne) hPa
    refine .comp φ' (keepsAt_mergeStep hΦ hP hQ hd h hU hPa ha ha' ha₁ hne) (ih _ ?_ g' b' rfl)
    rw [← hn]
    refine (labelCount_lt (f := mergeStep ha' ha₁ hne) (x := ⟨⟨a', ha'.1⟩, 0⟩)
      (x' := ⟨⟨a₁, ha₁.1⟩, 0⟩) (y := ⟨⟨a', (ha'.drop hne).1⟩, 0⟩) ?_ ?_ ?_).trans_le
        ((labelCount_le_of_isOrderless w hU hw hwn).trans (labelCount_le u))
    · have := (ha'.drop hne).subsingleton
      exact ⟨mergeStep_index_of_ne ha' ha₁ hne hne, Subsingleton.elim _ _⟩
    · have := (ha'.drop hne).subsingleton
      exact ⟨mergeStep_index_self ha' ha₁ hne, Subsingleton.elim _ _⟩
    · exact fun h => hne (congrArg (fun x : HeckeLabel U => x.1.1) h)

omit hΦ hP hQ hd h in
/-- **CoCartesian edges over the factorisation operad from generators.** -/
theorem keepsTransports {A B : SSet.{w}} {p : A ⟶ nerve FactorisationOperad.{w}}
    {q : B ⟶ nerve FactorisationOperad.{w}} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hqs : IsDetectedOnStrata q) {Φ : A ⟶ B} (hΦ : Φ ≫ q = p)
    {𝒱 : ObjectProperty ((truncation 2).obj A).HomotopyCategory}
    (h : KeptGenerators (indexFunctor p) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map Φ)) 𝒱) (f : X ⟶ Z) : KeepsTransports p q Φ f := by
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  exact .of_keepsAt hq fun x => keepsAt
    ((mapHomotopyCategory_comp_indexFunctor q Φ).trans (congrArg indexFunctor hΦ))
    (hasLifts_indexFunctor hp) (hasLifts_indexFunctor hq)
    (fun Z => AreConservative.detects hq (hqs Z)) h f x

end KeptGenerators

end SatakeTheory
