import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons

/-!
# Comparisons that commute with composites

A map of tuples may be a composite in the category of tuples.  When an operation factors through it,
it factors through the tuple in the middle, with the positions that go to chosen ones.  So two pairs
of arrows with which comparisons commute can be composed.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PartTuple.ofSet`: a tuple with the positions in a set.
* `SatakeTheory.MainEquivalence.RootTuple.between`: the tuple in the middle.
* `SatakeTheory.MainEquivalence.Comparison.Commutes.comp`: comparisons commute with composites.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {D : Type w} [Category.{0} D] {F : D ⥤ FinPtd.{w}}

namespace PartTuple

theorem ofSet_aux {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (j : Fin s.card) :
    (if h : i ∈ s then some ((s.orderIsoOfFin rfl).symm ⟨i, h⟩) else none) = some j ↔
      s.orderEmbOfFin rfl j = i := by
  by_cases h : i ∈ s
  · rw [dif_pos h, Option.some_inj, OrderIso.symm_apply_eq, Subtype.ext_iff, eq_comm,
      Finset.coe_orderIsoOfFin_apply]
  · rw [dif_neg h]
    exact iff_of_false (fun h' => nomatch h') fun h' => h (h' ▸ s.orderEmbOfFin_mem rfl j)

open Classical in
/-- A tuple with the positions in a set. -/
def ofSet (X : D) (s : Set (Fin (F.obj X).card)) : PartTuple F where
  whole := X
  part := FinPtd.of s.toFinset.card
  select := fun i => if h : i ∈ s.toFinset then
    some ((s.toFinset.orderIsoOfFin rfl).symm ⟨i, h⟩) else none
  position := s.toFinset.orderEmbOfFin rfl
  strictMono := (s.toFinset.orderEmbOfFin rfl).strictMono
  select_eq_some {i j} := ofSet_aux s.toFinset i j

theorem position_mem_ofSet {X : D} {s : Set (Fin (F.obj X).card)} (j) :
    (ofSet X s : PartTuple F).position j ∈ s := by
  classical
  exact Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem s.toFinset rfl j)

/-- The positions outside the set are forgotten. -/
theorem select_ofSet {X : D} {s : Set (Fin (F.obj X).card)} {i} :
    positionMap (𝟭 FinPtd.{w}) (ofSet X s : PartTuple F).select i = none ↔ i ∉ s := by
  refine ⟨fun h hi => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun j hj =>
    h ((ofSet X s).select_eq_some.1 hj ▸ position_mem_ofSet j)⟩
  classical
  obtain ⟨j, hj⟩ : i ∈ Set.range (s.toFinset.orderEmbOfFin rfl) :=
    (Finset.range_orderEmbOfFin s.toFinset rfl).symm ▸ Set.mem_toFinset.2 hi
  exact Option.some_ne_none j (((ofSet X s).select_eq_some.2 hj).symm.trans h)

variable {x y : PartTuple F}

/-- Forgotten positions do not go to positions that are kept. -/
theorem positionMap_ne (g : x ⟶ y) {i : Fin (F.obj x.whole).card}
    (hi : positionMap (𝟭 FinPtd.{w}) x.select i = none) (j : Fin y.part.card) :
    positionMap F (Hom.whole g) i ≠ some (y.position j) := fun h => by
  have e : (positionMap F (Hom.whole g) i).bind (positionMap (𝟭 FinPtd.{w}) y.select) =
    (positionMap (𝟭 FinPtd.{w}) x.select i).bind (Hom.part g) := congrFun (Hom.comm g) i
  rw [h, hi, Option.bind_some, y.select_eq_some.2 rfl] at e
  exact Option.some_ne_none j e

/-- Maps of tuples determine those of the positions that are kept. -/
theorem hom_ext {f g : x ⟶ y} (h : Hom.whole f = Hom.whole g) : f = g := by
  refine Hom.ext h (funext fun j => ?_)
  have e := congrFun (Hom.comm f) (x.position j)
  have e' := congrFun (Hom.comm g) (x.position j)
  have hj : positionMap (𝟭 FinPtd.{w}) x.select (x.position j) = some j :=
    x.select_eq_some.2 rfl
  have key : ∀ q : x.part ⟶ y.part, (x.select ≫ q) (x.position j) = q j := fun q => by
    change (positionMap (𝟭 FinPtd.{w}) x.select (x.position j)).bind q = q j
    rw [hj, Option.bind_some]
  rw [← key (Hom.part f), ← key (Hom.part g), ← e, ← e', h]

/-- A map of tuples that sends forgotten positions to forgotten ones. -/
def homMk (f : x.whole ⟶ y.whole) (h : ∀ i, positionMap (𝟭 FinPtd.{w}) x.select i = none →
    (positionMap F f i).bind (positionMap (𝟭 FinPtd.{w}) y.select) = none) : x ⟶ y where
  whole := f
  part := fun j => (positionMap F f (x.position j)).bind (positionMap (𝟭 FinPtd.{w}) y.select)
  comm := funext fun i => by
    change (positionMap F f i).bind (positionMap (𝟭 FinPtd.{w}) y.select) =
      (positionMap (𝟭 FinPtd.{w}) x.select i).bind _
    cases hi : positionMap (𝟭 FinPtd.{w}) x.select i with
    | none => exact h i hi
    | some j => rw [Option.bind_some, x.select_eq_some.1 hi]

end PartTuple

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ : Operation π} {Y Y' : RootTuple ρ}

/-- Maps are determined by those of the tuples. -/
theorem hom_ext {f g : Y ⟶ Y'} (h : (operator ρ).map f = (operator ρ).map g) : f = g :=
  Hom.ext (PartTuple.hom_ext h)

variable {g : Y ⟶ Y'} {T : O} {a : Y.tuple.whole ⟶ T} {b : T ⟶ Y'.tuple.whole}
  (h : a ≫ b = (operator ρ).map g)

/-- **The tuple in the middle** of a composite, with the positions that go to chosen ones. -/
def between : RootTuple ρ where
  tuple := PartTuple.ofSet T {i | ∃ j, positionMap π b i = some (Y'.tuple.position j)}
  pre := Y.pre ≫ a
  post := b ≫ Y'.post
  fac := (Category.assoc Y.pre a _).trans ((congrArg (Y.pre ≫ ·) ((Category.assoc a b _).symm.trans
    ((congrArg (· ≫ Y'.post) h).trans (Hom.map_post g)))).trans Y.fac)
  positionMap_eq s :=
    have ⟨j, hj⟩ := PartTuple.position_mem_ofSet s
    (positionMap_comp π b Y'.post _).trans
      ((congrArg (Option.bind · (positionMap π Y'.post)) hj).trans (Y'.positionMap_eq j))

/-- The map to the tuple in the middle. -/
def toBetween : Y ⟶ between h where
  map := PartTuple.homMk a fun i hi => Option.bind_eq_none_iff.2 fun _ ht =>
    PartTuple.select_ofSet.2 fun ⟨j, hj⟩ => PartTuple.positionMap_ne (Hom.map g) hi j <|
      (congrArg (positionMap π · i) h).symm.trans <| (positionMap_comp π a b i).trans <|
        (congrArg (Option.bind · (positionMap π b)) ht).trans hj
  pre_map := rfl
  map_post := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y'.post) h).trans (Hom.map_post g))

/-- The map from the tuple in the middle. -/
def ofBetween : between h ⟶ Y' where
  map := PartTuple.homMk b fun _ hi => Option.bind_eq_none_iff.2 fun _ ht =>
    Option.eq_none_iff_forall_ne_some.2 fun j hj => PartTuple.select_ofSet.1 hi
      ⟨j, ht.trans (congrArg some (Y'.tuple.select_eq_some.1 hj).symm)⟩
  pre_map := (Category.assoc _ _ _).trans ((congrArg (Y.pre ≫ ·) h).trans (Hom.pre_map g))
  map_post := rfl

/-- The map is the composite. -/
theorem toBetween_ofBetween : toBetween h ≫ ofBetween h = g :=
  hom_ext h

end RootTuple

namespace Comparison

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂}

/-- **Comparisons commute with composites.** -/
theorem Commutes.comp {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {e : Comparison R₁ R₂ Z z₁ z₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {b₁ : y₁ ⟶ z₁} {b₂ : y₂ ⟶ z₂}
    (h : c.Commutes d a₁ a₂) (h' : d.Commutes e b₁ b₂) : c.Commutes e (a₁ ≫ b₁) (a₂ ≫ b₂) where
  map_eq := by
    rw [P₁.map_comp, P₂.map_comp, h.map_eq, h'.map_eq]
    simp
  map_comp_app {ρ} hρ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂ := by
    have hf : (eqToHom h₁.symm ≫ P₁.map a₁) ≫ P₁.map b₁ ≫ eqToHom h₁' =
        (RootTuple.operator ρ).map f := by
      rw [IsHomLift.fac P₁ ((RootTuple.operator ρ).map f) (a₁ ≫ b₁), P₁.map_comp]
      simp
    let T := RootTuple.between hf
    let s : Y ⟶ T := RootTuple.toBetween hf
    let t : T ⟶ Y' := RootTuple.ofBetween hf
    have hy₁ : P₁.obj y₁ = (RootTuple.operator ρ).obj T := rfl
    have hy₂ : P₂.obj y₂ = (RootTuple.operator ρ).obj T := d.obj_eq.symm
    have s₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) a₁ :=
      IsHomLift.of_fac P₁ (eqToHom h₁.symm ≫ P₁.map a₁) a₁ h₁ rfl (by simp)
    have t₁ : P₁.IsHomLift ((RootTuple.operator ρ).map t) b₁ :=
      IsHomLift.of_fac P₁ (P₁.map b₁ ≫ eqToHom h₁') b₁ rfl h₁' (by simp)
    have s₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) a₂ :=
      IsHomLift.of_fac P₂ (eqToHom h₁.symm ≫ P₁.map a₁) a₂ h₂ hy₂ (by rw [h.map_eq]; simp)
    have t₂ : P₂.IsHomLift ((RootTuple.operator ρ).map t) b₂ :=
      IsHomLift.of_fac P₂ (P₁.map b₁ ≫ eqToHom h₁') b₂ hy₂ h₂' (by rw [h'.map_eq]; simp)
    have q₁ : @Eq ((⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', z₁, h₁'⟩) ⟨f, a₁ ≫ b₁, e₁⟩
        ((show (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨T, y₁, hy₁⟩ from ⟨s, a₁, s₁⟩) ≫
          (show (⟨T, y₁, hy₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', z₁, h₁'⟩ from ⟨t, b₁, t₁⟩)) :=
      BaseChange.Hom.ext (RootTuple.toBetween_ofBetween hf).symm rfl
    have q₂ : @Eq ((⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', z₂, h₂'⟩) ⟨f, a₂ ≫ b₂, e₂⟩
        ((show (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨T, y₂, hy₂⟩ from ⟨s, a₂, s₂⟩) ≫
          (show (⟨T, y₂, hy₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', z₂, h₂'⟩ from ⟨t, b₂, t₂⟩)) :=
      BaseChange.Hom.ext (RootTuple.toBetween_ofBetween hf).symm rfl
    rw [q₁, q₂, Functor.map_comp, Functor.map_comp, Category.assoc,
      h'.map_comp_app hρ t hy₁ hy₂ h₁' h₂' t₁ t₂, ← Category.assoc,
      h.map_comp_app hρ s h₁ h₂ hy₁ hy₂ s₁ s₂, Category.assoc]

end Comparison

end SatakeTheory.MainEquivalence
