import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues
import Canon.Lemmas.SatakeTheory.Existence.Duals.OrderedSteps

/-!
# Joins of values

The values of a functor of one label may be joined by an operation to a colour of Hecke kind.  If
the value at the unit, joined before such a join, gives it back, then the last value of a join can
be split off: the join is that of this value after the join of a unit and the other values.  So a
property of objects over the colour holds for all joins of values when it holds for those of units
and passes to the join of a value after an object.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsValueJoin`: joins of values.
* `SatakeTheory.OneLabelFunctor.KeepsUnitsFirst`: the hypothesis on units.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.induction`: properties of joins of values.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] {𝒳 : Type u₂} [Category.{v₂} 𝒳] [MonoidalCategory C]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P) {m p : ℕ}
  {X : FactorisationOperad.{w}}

/-- The object `T` is the tuple of the values at `V`. -/
def IsValueTuple (V : Fin p → C) (T : 𝒳) : Prop :=
  P.obj T = steps p ∧ ∀ b : Fin p, ∃ π : T ⟶ F.toFunctor.obj (V b),
    P.IsStronglyCocartesian (positionMap (steps p) b) π

/-- The object `J` is the join by `f` of the values at `V`. -/
def IsValueJoin (V : Fin p → C) (f : steps p ⟶ X) (J : 𝒳) : Prop :=
  ∃ (T : 𝒳) (a : T ⟶ J), F.IsValueTuple V T ∧ P.IsStronglyCocartesian f a

/-- Joining the value at the unit before a join of values to a colour of Hecke kind gives the join
back. -/
def KeepsUnitsFirst : Prop :=
  ∀ ⦃c : FactorisationColour.{w}⦄ (hc : c.isHecke = true) (j : c.Label) ⦃p : ℕ⦄ ⦃V : Fin p → C⦄
    ⦃f : steps p ⟶ single c⦄ ⦃J : 𝒳⦄, F.IsValueJoin V f J →
      ∃ v : F.add hP J (𝟙_ C) ⟶ J, P.IsStronglyCocartesian (attachStep hc j 1) v

variable {F hP} {V : Fin p → C}

/-- Some of the values. -/
theorem IsValueTuple.of_select {g : Fin m ↪ Fin p} {T T' : 𝒳} (hT : F.IsValueTuple V T)
    {t : T ⟶ T'} (ht : P.IsStronglyCocartesian (selectSteps g) t) : F.IsValueTuple (V ∘ g) T' := by
  refine ⟨IsHomLift.codomain_eq P (selectSteps g) t, fun b => ?_⟩
  obtain ⟨π, hπ⟩ := hT.2 (g b)
  obtain ⟨π', hπ', rfl⟩ := exists_fac ht hπ.toIsHomLift (selectSteps_positionMap g b).symm
  exact ⟨π', isStronglyCocartesian_of_fac ht hπ' hπ (selectSteps_positionMap g b).symm⟩

theorem IsValueJoin.obj_eq {f : steps p ⟶ X} {J : 𝒳} (hJ : F.IsValueJoin V f J) : P.obj J = X := by
  obtain ⟨T, a, -, ha⟩ := hJ
  exact IsHomLift.codomain_eq P f a

variable (hP)
include hP

theorem exists_isValueTuple (V : Fin p → C) : ∃ T, F.IsValueTuple V T := by
  obtain ⟨T, π, hT, hπ⟩ := hP.exists_tuple (steps p) (fun b => F.toFunctor.obj (V b))
    fun b => F.obj_toFunctor (V b)
  exact ⟨T, hT, fun b => ⟨π b, hπ b⟩⟩

/-- The map that chooses some of the values. -/
theorem IsValueTuple.exists_select {g : Fin m ↪ Fin p} {T T' : 𝒳} (hT : F.IsValueTuple V T)
    (hT' : F.IsValueTuple (V ∘ g) T') :
    ∃ t : T ⟶ T', P.IsStronglyCocartesian (selectSteps g) t := by
  choose π hπ using hT.2
  choose π' hπ' using hT'.2
  have h : ∀ b, P.IsStronglyCocartesian (selectSteps g ≫ positionMap (steps m) b) (π (g b)) :=
    fun b => (selectSteps_positionMap g b).symm ▸ hπ (g b)
  obtain ⟨t, ⟨ht, e⟩, -⟩ := hP.hasMembers (selectSteps g) hT.1 hT'.1 π' hπ' (fun b => π (g b))
    fun b => (h b).toIsHomLift
  exact ⟨t, hP.isStronglyCocartesian_of_members hπ' ht fun b => (e b).symm ▸ h b⟩

/-- The joins of some of the values. -/
theorem IsValueJoin.of_select {g : Fin m ↪ Fin p} {f : steps m ⟶ X} {J : 𝒳}
    (hJ : F.IsValueJoin V (selectSteps g ≫ f) J) : F.IsValueJoin (V ∘ g) f J := by
  obtain ⟨T, a, hT, ha⟩ := hJ
  obtain ⟨T', t, ht⟩ := hP.hasImages (selectSteps g) T hT.1
  obtain ⟨b, hb, rfl⟩ := exists_fac ht ha.toIsHomLift rfl
  exact ⟨T', b, hT.of_select ht, isStronglyCocartesian_of_fac ht hb ha rfl⟩

/-- An arrow to an object with an added value. -/
theorem exists_toAdd {R : FactorisationOperad.{w}} {f : R ⟶ X} {g : R ⟶ steps 1}
    (h : ∀ a b, f.index a = some b → g.index a ≠ some (0 : Fin 1)) {U A : 𝒳} {V : C} {α : U ⟶ A}
    {β : U ⟶ F.toFunctor.obj V} (hα : P.IsStronglyCocartesian f α)
    (hβ : P.IsStronglyCocartesian g β) : ∃ (k : R ⟶ addStep X) (θ : U ⟶ F.add hP A V),
      P.IsStronglyCocartesian k θ ∧ k ≫ forgetStep X = f ∧ k ≫ addedStep X = g := by
  obtain ⟨k, rfl, rfl⟩ := exists_toAddStep f g h
  have hA : P.obj A = X := IsHomLift.codomain_eq P (k ≫ forgetStep X) α
  have hp := F.isStronglyCocartesian_base hP hA (V := V)
  have hq := F.isStronglyCocartesian_added hP hA (V := V)
  obtain ⟨θ, ⟨hθ, rfl, rfl⟩, -⟩ := hP.existsUnique_added hp hq hα.toIsHomLift hβ.toIsHomLift
  exact ⟨k, θ, hP.isStronglyCocartesian_added hp hq hθ hα hβ, rfl, rfl⟩

omit hP in
theorem index_select_ne {g : Fin m ↪ Fin p} {x : Fin p} (hg : ∀ b, g b ≠ x) {f : steps.{w} m ⟶ X}
    (a : Fin p) (b : Fin X.index.card) (h : (selectSteps g ≫ f).index a = some b) :
    (positionMap (steps.{w} p) x).index a ≠ some (0 : Fin 1) := fun h' => by
  obtain ⟨b', hb', -⟩ := exists_of_comp_eq_some h
  exact hg b' ((eq_of_selectSteps_index.{w} hb').trans (index_positionMap.1 h'))

variable {c : FactorisationColour.{w}} {hc : c.isHecke = true}

/-- **The last value of a join can be split off**, when a unit is put before the others. -/
theorem IsValueJoin.exists_last {V : Fin (m + 2) → C} (hV : V 0 = 𝟙_ C) {φ : Fin (m + 2) → c.Label}
    (hφ : Function.Surjective (φ ∘ Fin.castSucc)) {f : steps (m + 1) ⟶ single c}
    (hf : IsOrdered f (φ ∘ Fin.succ)) {J : 𝒳} (hJ : F.IsValueJoin (V ∘ Fin.succ) f J)
    {v : F.add hP J (𝟙_ C) ⟶ J} (hv : P.IsStronglyCocartesian (attachStep hc (φ 0) 1) v) :
    ∃ (f' : steps (m + 1) ⟶ single c) (J' : 𝒳) (i : F.add hP J' (V (Fin.last (m + 1))) ⟶ J),
      IsOrdered f' (φ ∘ Fin.castSucc) ∧ F.IsValueJoin (V ∘ Fin.castSucc) f' J' ∧
        P.IsStronglyCocartesian (attachStep hc (φ (Fin.last (m + 1))) (Equiv.swap 0 1)) i := by
  obtain ⟨T, a, hT, ha⟩ := hJ
  obtain ⟨U, hU⟩ := exists_isValueTuple (F := F) hP V
  obtain ⟨f', hf'⟩ := exists_isOrdered hc hφ
  obtain ⟨t, ht⟩ := hU.exists_select hP (g := (Fin.succOrderEmb (m + 1)).toEmbedding) hT
  obtain ⟨π, hπ⟩ : ∃ π : U ⟶ F.toFunctor.obj (𝟙_ C),
    P.IsStronglyCocartesian (positionMap (steps (m + 2)) (0 : Fin (m + 2))) π := hV ▸ hU.2 0
  obtain ⟨π', hπ'⟩ := hU.2 (Fin.last (m + 1))
  obtain ⟨k, θ, hθ, hk, hk'⟩ := exists_toAdd hP (index_select_ne Fin.succ_ne_zero)
    (isStronglyCocartesian_comp ht ha rfl) hπ
  obtain ⟨T', t', ht'⟩ :=
    hP.hasImages (selectSteps (Fin.castSuccOrderEmb (n := m + 1)).toEmbedding) U hU.1
  have hT' := hU.of_select ht'
  obtain ⟨J', a', ha'⟩ := hP.hasImages f' T' hT'.1
  obtain ⟨l, ζ, hζ, hl, hl'⟩ := exists_toAdd hP
    (index_select_ne fun b => (Fin.castSucc_lt_last b).ne)
      (isStronglyCocartesian_comp ht' ha' rfl) hπ'
  have e : k ≫ attachStep hc (φ 0) 1 = l ≫ attachStep hc (φ (Fin.last (m + 1))) (Equiv.swap 0 1) :=
    (hf.attachStep (g := Fin.succOrderEmb (m + 1))
      (fun a => (Fin.eq_zero_or_eq_succ a).imp_right fun ⟨b, h⟩ => ⟨b, h.symm⟩)
      (fun b => ⟨fun h => absurd h (by decide), fun _ => Fin.succ_pos b⟩) hk hk').eq
    (hf'.attachStep (g := Fin.castSuccOrderEmb)
      (fun a => (Fin.eq_castSucc_or_eq_last a).symm.imp_right fun ⟨b, h⟩ => ⟨b, h.symm⟩)
      (fun b => ⟨fun _ => Fin.castSucc_lt_last b, fun h => absurd h (by decide)⟩) hl hl')
  have hu := isStronglyCocartesian_comp hθ hv rfl
  obtain ⟨i, hi, h⟩ := exists_fac hζ hu.toIsHomLift e
  exact ⟨f', J', i, hf', ⟨T', a', hT', ha'⟩, isStronglyCocartesian_of_fac hζ hi (h ▸ hu) e⟩

variable {hP} in
/-- **Properties of joins of values** hold when they hold for joins of units and pass to the join of
a value after an object. -/
theorem IsValueJoin.induction (hF : F.KeepsUnitsFirst hP) {Q : 𝒳 → Prop}
    (h₀ : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : 𝒳}, F.IsValueJoin (fun _ => 𝟙_ C) f J → Q J)
    (h₁ : ∀ {N J : 𝒳} {V : C} {j : c.Label} {i : F.add hP N V ⟶ J}, P.obj N = single c →
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i → Q N → Q J)
    {f : steps p ⟶ single c} {J : 𝒳} (hJ : F.IsValueJoin V f J) : Q J := by
  obtain ⟨m, g, φ, f, hφ, hf, rfl⟩ := exists_select_isOrdered hc f
  replace hJ := hJ.of_select hP
  obtain _ | m := m
  · exact (hφ 0).choose.elim0
  suffices ∀ (k : ℕ) {V : Fin (m + 1) → C} {φ : Fin (m + 1) → c.Label}
      {f : steps (m + 1) ⟶ single c} {J : 𝒳}, Function.Surjective φ → IsOrdered f φ →
        F.IsValueJoin V f J → (∀ i, i.val + k < m + 1 → V i = 𝟙_ C) → Q J from
    this (m + 1) hφ hf hJ fun i h => absurd h (by omega)
  intro k
  induction k with
  | zero =>
    intro V φ f J _ _ hJ hV
    obtain rfl : V = fun _ => 𝟙_ C := funext fun i => hV i i.2
    exact h₀ hJ
  | succ k ih =>
    intro V φ f J hφ hf hJ hV
    obtain ⟨v, hv⟩ := hF hc (φ (Fin.last m)) hJ
    have hs : Function.Surjective
        ((Fin.cons (φ (Fin.last m)) φ : Fin (m + 2) → c.Label) ∘ Fin.castSucc) := fun l => by
      obtain ⟨a, rfl⟩ := hφ l
      obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
      exacts [⟨b.succ, rfl⟩, ⟨0, rfl⟩]
    obtain ⟨f', J', i, hf', hJ', hi⟩ := IsValueJoin.exists_last hP (V := Fin.cons (𝟙_ C) V) rfl hs
      (φ := Fin.cons (φ (Fin.last m)) φ) hf hJ hv
    exact h₁ hJ'.obj_eq hi (ih hs hf' hJ' (Fin.cases (fun _ => rfl) fun b h => hV b.castSucc (by
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega)))

end SatakeTheory.OneLabelFunctor
