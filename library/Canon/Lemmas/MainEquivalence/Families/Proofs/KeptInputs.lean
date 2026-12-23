import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues

/-!
# Readings at operations with one input

An arrow over a map of tuples, one position of which is the only one that goes to a given position,
has readings at all operations that factor through these positions.  They are inverse images of the
reading at the map itself, so they are isomorphisms if this one is.

## Main results

* `SatakeTheory.MainEquivalence.RootTuple.isIso_part_operation`: the map of positions.
* `SatakeTheory.MainEquivalence.ImagedReadings.isIso_read_single`: the readings.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

/-- A map of sets with one element each is an isomorphism. -/
theorem isIso_of_card_eq_one {m n : FinPtd.{w}} (hm : m.card = 1) (hn : n.card = 1) {f : m ⟶ n}
    (hf : ∀ j, f j ≠ none) : IsIso f := by
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  obtain rfl : m = 1 := hm
  obtain rfl : n = 1 := hn
  have : f = 𝟙 _ := funext fun j => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hf j)
    exact hi.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact this ▸ IsIso.id (FinPtd.of.{w} 1)

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- An operation is an isomorphism on positions if its output comes from one input. -/
theorem isIso_part_operation {σ : Operation π} {i : Fin (π.obj σ.src).card}
    (hi : ∀ j, positionMap π σ.hom j = some σ.root ↔ j = i) :
    IsIso ((part σ).map (operation σ)) := by
  have hs : {j | positionMap π σ.hom j = some σ.root} = {i} := Set.ext hi
  refine isIso_of_card_eq_one ?_ (PartTuple.card_ofSet_singleton σ.root) fun j h => ?_
  · exact (congrArg (fun s => (PartTuple.ofSet σ.src s : PartTuple π).part.card) hs).trans
      (PartTuple.card_ofSet_singleton i)
  · have e : positionMap π σ.hom ((inputs σ).tuple.position j) = some σ.root :=
      PartTuple.position_mem_ofSet j
    exact PartTuple.select_ofSet.1 ((congrArg (Option.bind · _) e).symm.trans h) rfl

/-- Only the chosen position goes to the chosen position of the second tuple. -/
theorem eq_of_positionMap_eq {ρ : Operation π} {S T : O} {i : Fin (π.obj S).card}
    {r : Fin (π.obj T).card} {v : ρ ⟶ Operation.identity S i} {w : ρ ⟶ Operation.identity T r}
    (f : single v ⟶ single w) {j : Fin (π.obj S).card}
    (hj : positionMap π ((operator ρ).map f) j = some r) : j = i := by
  by_contra h
  let l : Fin (single w).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton r).symm ▸ Nat.one_pos⟩
  exact PartTuple.positionMap_ne (Hom.map f) (PartTuple.select_ofSet.2 h) l
    (hj.trans (congrArg some (PartTuple.position_mem_ofSet (s := {r}) l).symm))

end RootTuple

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

/-- **Readings at operations with one input** are isomorphisms if the reading at the map is one. -/
theorem ImagedReadings.isIso_read_single {ρ : Operation π} {S T : O} {i : Fin (π.obj S).card}
    {r : Fin (π.obj T).card} {v : ρ ⟶ Operation.identity S i} {w : ρ ⟶ Operation.identity T r}
    (f : RootTuple.single v ⟶ RootTuple.single w) {g : S ⟶ T}
    (hg : (RootTuple.operator ρ).map f = g) (hi : ∃ j, positionMap π g j = some r)
    {x z : 𝒴} {φ : x ⟶ z} (hx : P.obj x = S) (hz : P.obj z = T) (e : P.IsHomLift g φ)
    (h : IsIso ((R.read (operationAt g r)).map (⟨RootTuple.operation _, φ, e⟩ :
      (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩))) :
    IsIso ((R.read ρ).map (⟨f, φ, hg.symm ▸ e⟩ :
      (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)) := by
  have hi' (j) : positionMap π g j = some r ↔ j = i := by
    subst hg
    obtain ⟨l, hl⟩ := hi
    obtain rfl := RootTuple.eq_of_positionMap_eq f hl
    exact ⟨RootTuple.eq_of_positionMap_eq f, fun h => h ▸ hl⟩
  have hv : v.pre ≫ g = w.pre := (congrArg (v.pre ≫ ·) hg.symm).trans (RootTuple.Hom.pre_map f)
  have hw : g ≫ w.post = v.post :=
    (congrArg (· ≫ w.post) hg.symm).trans (RootTuple.Hom.map_post f)
  let u : ρ ⟶ operationAt g r :=
    ⟨v.pre, w.post, (congrArg (v.pre ≫ ·) hw).trans (RootTuple.single v).fac, w.map_root⟩
  have key : ∀ {U : O} {s s' : Set (Fin (π.obj U).card)} (_ : s = s') {a a' : ρ.src ⟶ U}
      (_ : a = a') {b b' : U ⟶ ρ.tgt} (_ : b = b') (h₁ h₂ h₁' h₂'),
      (⟨PartTuple.ofSet U s, a, b, h₁, h₂⟩ : RootTuple ρ) =
        ⟨PartTuple.ofSet U s', a', b', h₁', h₂'⟩ := by
    rintro _ _ _ rfl _ _ rfl _ _ rfl _ _ _ _
    rfl
  have key' : ∀ {Y Y' : RootTuple ρ} (_ : (RootTuple.along u).obj (RootTuple.inputs _) = Y)
      (_ : (RootTuple.along u).obj (RootTuple.output _) = Y') (f : Y ⟶ Y') (hx' hz')
      (e' : P.IsHomLift ((RootTuple.operator ρ).map f) φ),
      IsIso ((R.read ρ).map (⟨f, φ, e'⟩ : (⟨Y, x, hx'⟩ : BaseChange _ P) ⟶ ⟨Y', z, hz'⟩)) := by
    rintro _ _ rfl rfl f hx' hz' e'
    obtain rfl : f = (RootTuple.along u).map (RootTuple.operation _) :=
      RootTuple.hom_ext ((IsHomLift.fac P _ φ).trans (IsHomLift.fac P g φ).symm)
    exact (NatIso.isIso_map_iff (eqToIso (R.moveBase_read u)) (⟨RootTuple.operation _, φ, e⟩ :
      (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)).2
        (@Functor.map_isIso _ _ _ _ _ _ (pullImaged u) _ h)
  exact key' (key (Set.ext hi') (Category.comp_id _) hw _ _ _ _)
    (key rfl hv (Category.id_comp _) _ _ _ _) f _ _ _

end SatakeTheory.MainEquivalence
