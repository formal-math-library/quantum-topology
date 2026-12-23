import Canon.Lemmas.MainEquivalence.Families.Proofs.ComparedSquares
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledComparisons

/-!
# Comparisons commute with arrows to one colour

Colours go to one colour.  Comparisons of the colours and of this one commute with arrows over that
map if their sheaves do, on the chains with the modifications of all the colours.  The labels of the
module beside the colours do not matter.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relabelTuple`: a change of the labels of the module, between tuples
  with the same positions.
* `SatakeTheory.MainEquivalence.ColourReadings.IsRead.isIso_relabelTuple`: it is read as an
  isomorphism.
* `SatakeTheory.MainEquivalence.ColourComparison.commutes_of_joined`: the sheaves suffice.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition toOperation)
open LanglandsTheory (IsNodeBijective)
open SatakeTheory.ModuleFibre (mapOperation relabelModule)
open SatakeTheory.PlainOperator (colours toHecke)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {𝒟 : Type*} [Category* 𝒟] {A B A' B' Z D : 𝒟}

private theorem eq_of_comp_eqToHom (h : B = B') {f g : A ⟶ B}
    (e : f ≫ eqToHom h = g ≫ eqToHom h) : f = g := by
  subst h
  simpa using e

private theorem comp_ids (f : A ⟶ B) : (𝟙 A ≫ 𝟙 A ≫ 𝟙 A) ≫ f = f ≫ 𝟙 B ≫ 𝟙 B := by simp

private theorem comp_of_eq {f : A ⟶ A'} {g : A' ⟶ B'} {p : B' ⟶ Z} {s : A ⟶ B} {k : B ⟶ D}
    {r : D ⟶ Z} (h : 𝟙 A ≫ (s ≫ k) ≫ r = f ≫ g ≫ p) : f ≫ (g ≫ p) ≫ 𝟙 Z = (s ≫ k) ≫ r := by
  simpa using h.symm

private theorem comp_of_square {f : A ⟶ A'} {g : A' ⟶ B'} {s : A ⟶ B} {f' : B ⟶ B'}
    (h : f ≫ g = s ≫ f') : (𝟙 A ≫ 𝟙 A ≫ s) ≫ f' = f ≫ 𝟙 A' ≫ g := by
  simpa using h.symm

private theorem comp_of_square' {f' : B ⟶ B'} {p : B' ⟶ Z} {k : B ⟶ D} {r : D ⟶ Z}
    (h : f' ≫ p = k ≫ r) : f' ≫ (𝟙 B' ≫ p) ≫ 𝟙 Z = (𝟙 B ≫ k) ≫ r := by
  simpa using h

end

section Operators

variable {C D : FactorisationOperad.{u}} {s t t' : ℕ}

/-- Maps of colours and changes of the labels of the module commute. -/
theorem relabelModule_comp_eq
    (g : PlainOperator.operator.{u} ⟨C, t⟩ ⟶ PlainOperator.operator ⟨D, t'⟩)
    (hg : ∀ a, g.act a = none) : relabelModule C Fin.elim0 ≫ g =
      toHecke.map (PlainOperator.besideModule.map g.points) ≫
        relabelModule D Fin.elim0 := by
  have key {X Y Z : HeckeActionOperad.{u}} {f : X ⟶ Y} {f' : Y ⟶ Z} (hf : ∀ a, f.act a = none)
      (hf' : ∀ a, f'.act a = none) (a) : compAct f f' a = none :=
    Option.not_isSome_iff_eq_none.1 fun h => ((isSome_compAct f f' a).1 h).elim
      (fun h => nomatch hf a ▸ h) fun ⟨b, _, h⟩ => nomatch hf' b ▸ h
  have h₁ := key (f := relabelModule C Fin.elim0) (fun _ => rfl) hg
  have h₂ := key (f := toHecke.map (PlainOperator.besideModule.map g.points))
    (f' := relabelModule D (Fin.elim0 : Fin 0 → Fin t')) (fun _ => rfl) fun _ => rfl
  refine Hom.ext_of ?_ (funext fun i => Fin.elim0 i) (fun a => (h₁ a).trans (h₂ a).symm)
    (funext fun i => Fin.elim0 i) fun a a' => iff_of_false (fun h => ?_) fun h => ?_
  · exact (Category.id_comp g.points).trans (Category.comp_id g.points).symm
  · exact nomatch (h₁ a) ▸ h.1.1
  · exact nomatch (h₂ a) ▸ h.1.1

/-- The positions of one colour beside a module. -/
theorem eq_castAdd_or_eq_modulePosition {n : ℕ}
    (i : Fin (PlainOperator.operator.{u} ⟨(heckeObject n).points, t⟩).positions) :
    i = Fin.castAdd _ (0 : Fin 1) ∨ i = modulePosition _ := by
  induction i using Fin.addCases with
  | left a => exact Or.inl (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a 0))
  | right a => exact Or.inr (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) a _))

/-- A change of the labels of the module keeps all positions. -/
theorem positionMap_relabelModule (l : Fin s → Fin t) (i) :
    InfinityCat.positionMap toFinPtd (relabelModule C l) i = some i := by
  induction i using Fin.addCases with
  | left a => exact (positionsMap_relabelModule l a _).2 rfl
  | right i =>
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact positionsMap_modulePosition (relabelModule C l)

end Operators

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  {C : FactorisationOperad.{u + 1}} {n s t t' : ℕ} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂}

section Relabel

variable {S : Set (Fin (toFinPtd.obj (PlainOperator.operator ⟨C, s⟩)).card)}
  {S' : Set (Fin (toFinPtd.obj (PlainOperator.operator ⟨C, t⟩)).card)}

/-- **A change of the labels of the module**, between tuples with the same positions. -/
def relabelTuple {ρ : Operation toFinPtd.{u + 1}} (l : Fin s → Fin t) (hS : S = S')
    {p q fac hp p' q' fac' hp'} (h : p ≫ relabelModule C l = p') (h' : relabelModule C l ≫ q' = q) :
    (⟨PartTuple.ofSet _ S, p, q, fac, hp⟩ : RootTuple ρ) ⟶
      ⟨PartTuple.ofSet _ S', p', q', fac', hp'⟩ where
  map := PartTuple.homMk (relabelModule C l) fun i hi =>
    (congrArg (Option.bind · _) (positionMap_relabelModule l i)).trans
      (PartTuple.select_ofSet.2 (hS ▸ PartTuple.select_ofSet.1 hi))
  pre_map := h
  map_post := h'

/-- **The readings of colours do not change** with the labels of the module. -/
theorem ColourReadings.IsRead.isIso_relabelTuple [CharZero k] (H : R₁.IsRead)
    {ρ : Operation toFinPtd.{u + 1}} (hρ : moduleOutputs ρ) (hT : P₁.obj T₁ = C)
    (l : Fin s → Fin t) (hS : S = S') (hc : ∀ i ∈ S', ∃ j : Fin C.index.card, i = Fin.castAdd _ j)
    {p q fac hp p' q' fac' hp'} {f : (⟨PartTuple.ofSet _ S, p, q, fac, hp⟩ : RootTuple ρ) ⟶
      ⟨PartTuple.ofSet _ S', p', q', fac', hp'⟩}
    (hf : (RootTuple.operator ρ).map f = relabelModule C l)
    (e : (BaseChange.toBase colours P₁ ⋙ toHecke).IsHomLift
      ((RootTuple.operator ρ).map f) (relabelArrow l hT)) {h h'} :
    IsIso ((R₁.read ρ).map
      (⟨f, relabelArrow l hT, e⟩ : (⟨_, _, h⟩ : BaseChange _ _) ⟶ ⟨_, _, h'⟩)) := by
  have hm (i) : InfinityCat.positionMap toFinPtd ((RootTuple.operator ρ).map f) i = some i :=
    (congrArg (InfinityCat.positionMap toFinPtd · i) hf).trans (positionMap_relabelModule l i)
  subst hS
  refine ImagedReadings.isIso_read_of_single H.keepsSelections (RootTuple.isIso_part_map
    (fun {a b c} ha hb => ?_) (fun j => ?_) fun i => ?_) e fun {i j} g hg hij e' => ?_
  · exact Option.some_injective _ ((hm a).symm.trans (ha.trans (hb.symm.trans (hm b))))
  · let p : Fin (toFinPtd.obj (PlainOperator.operator ⟨C, s⟩)).card :=
      (PartTuple.ofSet (PlainOperator.operator ⟨C, t⟩) S : PartTuple toFinPtd).position j
    exact ⟨p, hm p⟩
  · have r := hm
      ((PartTuple.ofSet (PlainOperator.operator ⟨C, s⟩) S : PartTuple toFinPtd).position i)
    exact ⟨i, r⟩
  · have key {a b} (i' j') (ha : a = Fin.castAdd _ i') (hb : b = Fin.castAdd _ j')
        (v : ρ ⟶ Operation.identity (PlainOperator.operator ⟨C, s⟩) a)
        (w : ρ ⟶ Operation.identity (PlainOperator.operator ⟨C, t⟩) b)
        (g : RootTuple.single v ⟶ RootTuple.single w)
        (e : (BaseChange.toBase colours P₁ ⋙ toHecke).IsHomLift
          ((RootTuple.operator ρ).map g) (relabelArrow l hT)) (h h') :
        IsIso ((R₁.read ρ).map (⟨g, relabelArrow l hT, e⟩ :
          (⟨RootTuple.single v, _, h⟩ : BaseChange _ _) ⟶ ⟨RootTuple.single w, _, h'⟩)) := by
      subst ha hb
      have : P₁.IsHomLift (𝟙 C) (𝟙 T₁) := IsHomLift.id hT
      exact H.isIso_read hρ (relabelArrow l hT)
        (inferInstanceAs (P₁.IsStronglyCocartesian (𝟙 C) (𝟙 T₁)))
        (isKeptColour_relabelModule l j') v w g e
    obtain ⟨i', hi⟩ := hc _ (PartTuple.position_mem_ofSet i)
    obtain ⟨j', hj⟩ := hc _ (PartTuple.position_mem_ofSet j)
    exact key i' j' hi hj _ _ g e' _ _

end Relabel

namespace ColourComparison

open ColourReadings (alone)

/-- The map of the sheaves of two colours, on the chains with more modifications. -/
theorem app_comp_read_joined (d : ColourComparison R₁ R₂ K₁ K₂)
    (h₁ : P₁.obj K₁ = (heckeObject n).points) (h₂ : P₂.obj K₂ = (heckeObject n).points)
    (s : C ⟶ (heckeObject n).points) :
    (d.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl
        ((RootTuple.along (toJoined s)).obj (RootTuple.output (joinedColours s))) rfl rfl ≫
          eqToHom (R₂.read_joined h₂ s) = eqToHom (R₁.read_joined h₁ s) ≫
      (pullImaged (toOperation.map (toOneStep s))).map (d.letter h₁ h₂) := by
  have key : ∀ {Y Y' : RootTuple (joinedAction s).toOperationObj} (_ : Y = Y') k₁ k₂ k₁' k₂',
      HEq ((d.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl Y k₁ k₂)
        ((d.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl Y' k₁'
          k₂') := by
    rintro _ _ rfl _ _ _ _
    rfl
  have r := (d.app (X := ⟨_, 0⟩) h₁ h₂).along (ρ := (joinedAction s).toOperationObj)
    (σ := (mapOperation (heckeMap n)).toOperationObj) rfl rfl
    (toOperation.map (toOneStep s))
    (RootTuple.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)) rfl rfl
  exact (comp_eqToHom_iff _ _ _).2 (((conj_eqToHom_iff_heq _ _ (R₁.read_joined h₁ s)
    (R₂.read_joined h₂ s)).2 ((key (along_toJoined s) rfl rfl rfl rfl).trans r)).trans
      (Category.assoc _ _ _).symm)

/-- The equation of the sheaves as one of readings. -/
theorem map_comp_app_of_joined {s : C ⟶ (heckeObject n).points} (c : ColourComparison R₁ R₂ T₁ T₂)
    (d : ColourComparison R₁ R₂ K₁ K₂) {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} (h₁ : P₁.obj T₁ = C)
    (h₂ : P₂.obj T₂ = C) (h₁' : P₁.obj K₁ = (heckeObject n).points)
    (h₂' : P₂.obj K₂ = (heckeObject n).points) (e₁ : P₁.IsHomLift s a₁) (e₂ : P₂.IsHomLift s a₂)
    (h : R₁.joined h₁ h₁' e₁ ≫ (pullImaged (toOperation.map (toOneStep s))).map
      (d.letter h₁' h₂') = c.letters s h₁ h₂ ≫ R₂.joined h₂ h₂' e₂) :
    (R₁.read (joinedAction s).toOperationObj).map
        (⟨(RootTuple.along (toJoined s)).map (RootTuple.operation _),
          ⟨PlainOperator.besideModule.map s, a₁, e₁⟩,
          isHomLift_toHecke (⟨PlainOperator.besideModule.map s, a₁, e₁⟩ : alone h₁ ⟶ alone h₁')⟩ :
          (⟨(RootTuple.along (toJoined s)).obj (RootTuple.inputs _), alone h₁, rfl⟩ :
            BaseChange (RootTuple.operator _) (BaseChange.toBase colours P₁ ⋙ toHecke)) ⟶
              ⟨(RootTuple.along (toJoined s)).obj (RootTuple.output _), alone h₁', rfl⟩) ≫
        (d.app (X := ⟨_, 0⟩) h₁' h₂').app (ρ := (joinedAction s).toOperationObj) rfl _ rfl rfl =
      (c.app (X := ⟨_, 0⟩) h₁ h₂).app (ρ := (joinedAction s).toOperationObj) rfl _ rfl rfl ≫
        (R₂.read (joinedAction s).toOperationObj).map
        (⟨(RootTuple.along (toJoined s)).map (RootTuple.operation _),
          ⟨PlainOperator.besideModule.map s, a₂, e₂⟩,
          isHomLift_toHecke (⟨PlainOperator.besideModule.map s, a₂, e₂⟩ : alone h₂ ⟶ alone h₂')⟩ :
          (⟨(RootTuple.along (toJoined s)).obj (RootTuple.inputs _), alone h₂, rfl⟩ :
            BaseChange (RootTuple.operator _) (BaseChange.toBase colours P₂ ⋙ toHecke)) ⟶
              ⟨(RootTuple.along (toJoined s)).obj (RootTuple.output _), alone h₂', rfl⟩) :=
  eq_of_comp_eqToHom (R₂.read_joined h₂' s) (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (d.app_comp_read_joined h₁' h₂' s))).trans
      ((Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _).symm)))

variable (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead)

include hE H₁ H₂

/-- **Comparisons commute with arrows to one colour** if their sheaves do. -/
theorem commutes_of_joined [CharZero k] {s : C ⟶ (heckeObject n).points}
    (hs : ∀ i, s.index i = some (0 : Fin 1)) (c : ColourComparison R₁ R₂ T₁ T₂)
    (d : ColourComparison R₁ R₂ K₁ K₂) {a₁ : T₁ ⟶ K₁} {a₂ : T₂ ⟶ K₂} (h₁ : P₁.obj T₁ = C)
    (h₂ : P₂.obj T₂ = C) (h₁' : P₁.obj K₁ = (heckeObject n).points)
    (h₂' : P₂.obj K₂ = (heckeObject n).points) (e₁ : P₁.IsHomLift s a₁) (e₂ : P₂.IsHomLift s a₂)
    (h : R₁.joined h₁ h₁' e₁ ≫ (pullImaged (toOperation.map (toOneStep s))).map
      (d.letter h₁' h₂') = c.letters s h₁ h₂ ≫ R₂.joined h₂ h₂' e₂) : c.Commutes d a₁ a₂ := by
  rintro ⟨C', t⟩ ⟨D, t'⟩ g k₁ k₂ k₁' k₂' i₁ i₂
  obtain rfl : C' = C := k₁.symm.trans h₁
  obtain rfl : D = (heckeObject n).points := k₁'.symm.trans h₁'
  obtain rfl : colours.map g = s := (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ i₁).trans
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ s a₁ e₁).symm
  have hg (a) : Hom.act g a = none := Option.not_isSome_iff_eq_none.1 fun h =>
    nomatch (hs a).symm.trans (Hom.index_of_act g a h)
  have hφ := relabelModule_comp_eq (toHecke.map g) hg
  let b₁ : (⟨⟨_, t⟩, T₁, h₁⟩ : BaseChange colours P₁) ⟶ ⟨⟨_, t'⟩, K₁, h₁'⟩ :=
    ⟨g, a₁, i₁⟩
  let b₂ : (⟨⟨_, t⟩, T₂, h₂⟩ : BaseChange colours P₂) ⟶ ⟨⟨_, t'⟩, K₂, h₂'⟩ :=
    ⟨g, a₂, i₂⟩
  let c₁ : alone h₁ ⟶ alone h₁' :=
    ⟨PlainOperator.besideModule.map (colours.map g), a₁, e₁⟩
  let c₂ : alone h₂ ⟶ alone h₂' :=
    ⟨PlainOperator.besideModule.map (colours.map g), a₂, e₂⟩
  have j₁ := isHomLift_toHecke b₁
  have j₂ := isHomLift_toHecke b₂
  have l₁ := isHomLift_toHecke c₁
  have l₂ := isHomLift_toHecke c₂
  have E := c.map_comp_app_of_joined d h₁ h₂ h₁' h₂' e₁ e₂ h
  refine Comparison.commutes_of_single H₂.keepsSelections j₁ j₂ rfl rfl
    fun {ρ} hρ {i} u {V} f f₁ f₂ m₁ m₂ => ?_
  obtain hi | rfl := eq_castAdd_or_eq_modulePosition i
  · let i' : Fin (PlainOperator.operator ⟨(heckeObject n).points, t'⟩).positions :=
      Fin.castAdd _ (0 : Fin 1)
    obtain rfl : i = i' := hi
    obtain ⟨A, B, a, r⟩ := ρ
    obtain rfl : r = modulePosition B := hρ
    let p : PlainOperator.operator ⟨(heckeObject n).points, t'⟩ ⟶ B := u.post
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
      (isSome_act_of_positionsMap p (0 : Fin 1) u.map_root)
    obtain ⟨r, -, hr⟩ := exists_heckeMap_comp p hl
    let ρ₀ := mapOperation (relabelModule C' (Fin.elim0 : Fin 0 → Fin t) ≫
      toHecke.map g ≫ p)
    let v : ρ₀ ⟶ mapOperation (toHecke.map g ≫ p) := relabelFirst Fin.elim0 _
    have hw : 𝟙 _ ≫ (toHecke.map (PlainOperator.besideModule.map (colours.map g)) ≫
        heckeMap n) ≫ r = relabelModule C' Fin.elim0 ≫ toHecke.map g ≫ p :=
      (Category.id_comp _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hφ.symm).trans
          (Category.assoc _ _ _)))))
    let w : ρ₀ ⟶ joinedAction (colours.map g) :=
      ⟨𝟙 _, r, hw, positionsMap_modulePosition r⟩
    have hS : {i | InfinityCat.positionMap toFinPtd
          (toHecke.map (PlainOperator.besideModule.map (colours.map g))) i =
            some (Fin.castAdd _ (0 : Fin 1))} =
        {i | InfinityCat.positionMap toFinPtd (toHecke.map g) i =
          some (Fin.castAdd _ (0 : Fin 1))} := Set.ext fun i =>
      (positionsMap_eq_castAdd (toHecke.map
        (PlainOperator.besideModule.map (colours.map g))) i _).trans
          (positionsMap_eq_castAdd (toHecke.map g) i _).symm
    have hc : ∀ i ∈ {i | InfinityCat.positionMap toFinPtd (toHecke.map g) i =
        some (Fin.castAdd _ (0 : Fin 1))}, ∃ j : Fin C'.index.card, i = Fin.castAdd _ j :=
      fun i hi => ((positionsMap_eq_castAdd (toHecke.map g) i _).1 hi).imp
        fun _ h => h.1.symm
    let m : (RootTuple.along (toOperation.map w)).obj
          ((RootTuple.along (toJoined (colours.map g))).obj (RootTuple.inputs _)) ⟶
        (RootTuple.along (toOperation.map v)).obj
          ((RootTuple.along (toOperationAt u (toHecke.map g))).obj
            (RootTuple.inputs _)) :=
      relabelTuple Fin.elim0 hS (comp_ids _) (comp_of_eq hw)
    let m' : (RootTuple.along (toOperation.map w)).obj
          ((RootTuple.along (toJoined (colours.map g))).obj (RootTuple.output _)) ⟶
        (RootTuple.along (toOperation.map v)).obj
          ((RootTuple.along (toOperationAt u (toHecke.map g))).obj
            (RootTuple.output _)) :=
      relabelTuple Fin.elim0 (S := {(joinedColours (colours.map g)).root})
        (S' := {i'}) rfl
        (comp_of_square hφ) (comp_of_square' hr)
    have hm := H₁.isIso_relabelTuple (ρ := ρ₀.toOperationObj) rfl h₁ Fin.elim0 hS hc (f := m) rfl
      (isHomLift_toHecke (relabelArrow Fin.elim0 h₁)) (h := rfl) (h' := rfl)
    have hv := (hE v (isNodeBijective_relabelFirst _ _)).faithful
    have W₁ : relabelArrow Fin.elim0 h₁ ≫ b₁ = c₁ ≫ relabelArrow Fin.elim0 h₁' :=
      BaseChange.Hom.ext hφ ((Category.id_comp _).trans (Category.comp_id _).symm)
    have W₂ : relabelArrow Fin.elim0 h₂ ≫ b₂ = c₂ ≫ relabelArrow Fin.elim0 h₂' :=
      BaseChange.Hom.ext hφ ((Category.id_comp _).trans (Category.comp_id _).symm)
    have Hφ := c.commutes (X := ⟨C', 0⟩) (Y := ⟨C', t⟩) (relabelModule C' Fin.elim0) h₁ h₂ h₁ h₂
      (IsHomLift.id h₁) (IsHomLift.id h₂)
    have Hψ := d.commutes (X := ⟨_, 0⟩) (Y := ⟨_, t'⟩)
      (relabelModule (heckeObject n).points Fin.elim0) h₁' h₂' h₁' h₂' (IsHomLift.id h₁')
      (IsHomLift.id h₂')
    have W : m ≫ (RootTuple.along (toOperation.map v)).map ((RootTuple.along
          (toOperationAt u (toHecke.map g))).map (RootTuple.operation _)) =
        (RootTuple.along (toOperation.map w)).map ((RootTuple.along
          (toJoined (colours.map g))).map (RootTuple.operation _)) ≫ m' := RootTuple.hom_ext hφ
    have hσ : moduleOutputs (⟨A, B, a, modulePosition B⟩ : Operation toFinPtd.{u + 1}) := rfl
    have hτ : moduleOutputs (⟨_, B, toHecke.map g ≫ u.post, modulePosition B⟩ :
        Operation toFinPtd.{u + 1}) := rfl
    have E' := Comparison.map_comp_app_of_roof Hφ Hψ W₁ W₂ (ρ := ρ₀.toOperationObj) rfl rfl hτ
      (toOperation.map w) (toOperation.map v) hv (m := m) (m' := m')
      W (k₂ := rfl) (k₁' := rfl) (k₂' := rfl) (isHomLift_toHecke (relabelArrow Fin.elim0 h₁))
      (isHomLift_toHecke (relabelArrow Fin.elim0 h₂))
      (isHomLift_toHecke (relabelArrow Fin.elim0 h₁'))
      (isHomLift_toHecke (relabelArrow Fin.elim0 h₂')) l₁ l₂ j₁ j₂ hm E
    exact Comparison.map_comp_app_of_post (c := c.app (X := ⟨_, t⟩) k₁ k₂)
      (d := d.app (X := ⟨_, t'⟩) k₁' k₂') (g := toHecke.map g) hσ u hτ j₁ j₂
      (h₁ := rfl) (h₂ := rfl) (h₁' := rfl) (h₂' := rfl) E' f m₁ m₂
  · have q₁ := isHomLift_of_comp_eq (R₁.read_index ρ)
      (⟨f, b₁, m₁⟩ : (⟨V, _, f₁⟩ : BaseChange _ _) ⟶ ⟨.single u, _, rfl⟩)
    have q₂ := isHomLift_of_comp_eq (R₂.read_index ρ)
      (⟨f, b₂, m₂⟩ : (⟨V, _, f₂⟩ : BaseChange _ _) ⟶ ⟨.single u, _, rfl⟩)
    have q₃ := (c.app (X := ⟨_, t⟩) k₁ k₂).isHomLift hρ V f₁ f₂
    have q₄ := (d.app (X := ⟨_, t'⟩) k₁' k₂').isHomLift hρ (RootTuple.single u) rfl rfl
    exact H₂.hom_ext hρ (A := ⟨⟨_, t'⟩, K₂, h₂'⟩) (v := u) ((RootTuple.part ρ).map f)
      (@IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ _ q₁ _ q₄)
      (@IsHomLift.comp_lift_id_left _ _ _ _ _ _ _ _ _ _ _ _ q₂ _ q₃)

end ColourComparison

end SatakeTheory.MainEquivalence

end
