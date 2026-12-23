/-
A dicategory object with two 0-cells, weighted arrows and labelled inequalities.
-/
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds
import Canon.Lemmas.FieldTheoryResults.ThinDicategory

/-!
# Weighted arrows

A small dicategory object of categories. It has two 0-cells, `false` and `true`, with arrows
`false ≤ true`. The 1-cells are the arrows with a weight, and weights add under composition. The
2-cells from a weight to a larger one carry a label, and labels add. All isomorphisms are
equalities.

## Main definitions

* `StatementNotions.Weighted.dicategory`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.Weighted

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory ThinDicategory

/-- An arrow between two of the two points, with a weight. -/
@[ext]
structure Arrow where
  /-- The source. -/
  src : Bool
  /-- The target. -/
  tgt : Bool
  /-- The weight. -/
  weight : ℕ
  le : src ≤ tgt

/-- An arrow with two weights, the second not smaller, and a label. -/
@[ext]
structure Cell where
  /-- The arrow with the first weight. -/
  top : Arrow
  /-- The second weight. -/
  weight : ℕ
  /-- The label. -/
  label : ℕ
  le : top.weight ≤ weight

/-- The arrow with the second weight. -/
abbrev Cell.bottom (h : Cell) : Arrow := { h.top with weight := h.weight }

/-- The composite of two arrows. -/
abbrev Arrow.comp (D E : Arrow) (h : D.tgt = E.src) : Arrow :=
  ⟨D.src, E.tgt, D.weight + E.weight, D.le.trans (h ▸ E.le)⟩

/-- Points, weighted arrows and labelled inequalities. -/
abbrev cells : Cells cat.{0, 0} where
  C₀ := discrete Bool
  C₁ := discrete Arrow
  C₂ := discrete Cell
  s₀ := ofFun Arrow.src
  t₀ := ofFun Arrow.tgt
  s₁ := ofFun Cell.top
  t₁ := ofFun Cell.bottom
  target_source := discrete_ext _ _ fun _ => rfl
  target_target := discrete_ext _ _ fun _ => rfl
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete Bool) f)
  isIso₁ f := inferInstanceAs (IsIso (C := Discrete Arrow) f)
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Weights add along composition of arrows, labels along composition of inequalities. -/
abbrev operations : Operations cat.{0, 0} where
  toCells := cells
  id₁ := ofFun fun a => ⟨a, a, 0, le_rfl⟩
  id₁_source := discrete_ext _ _ fun _ => rfl
  id₁_target := discrete_ext _ _ fun _ => rfl
  hcomp := toDiscrete (fun x => x.fst.as.comp x.snd.as (congrArg Discrete.as x.eq)) fun m => by
    simp only [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  hcomp_source := discrete_ext _ _ fun _ => rfl
  hcomp_target := discrete_ext _ _ fun _ => rfl
  id₂ := ofFun fun D => ⟨D, D.weight, 0, le_rfl⟩
  id₂_source := discrete_ext _ _ fun _ => rfl
  id₂_target := discrete_ext _ _ fun _ => rfl
  vcomp := toDiscrete (fun x => (⟨x.fst.as.top, x.snd.as.weight, x.fst.as.label + x.snd.as.label,
      x.fst.as.le.trans ((congrArg (fun D => D.as.weight) x.eq).trans_le x.snd.as.le)⟩ : Cell))
    fun m => by simp only [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  vcomp_source := discrete_ext _ _ fun _ => rfl
  vcomp_target := discrete_ext _ _ fun x =>
    congrArg (fun D => ({ D.as with weight := x.snd.as.weight } : Arrow)) x.eq
  whiskerR := toDiscrete (fun x => (⟨x.fst.as.top.comp x.snd.as (congrArg Discrete.as x.eq),
      x.fst.as.weight + x.snd.as.weight, x.fst.as.label, Nat.add_le_add_right x.fst.as.le _⟩ :
        Cell)) fun m => by
    simp only [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  whiskerR_source := discrete_ext _ _ fun _ => rfl
  whiskerR_target := discrete_ext _ _ fun _ => rfl
  whiskerL := toDiscrete (fun x => (⟨x.fst.as.comp x.snd.as.top (congrArg Discrete.as x.eq),
      x.fst.as.weight + x.snd.as.weight, x.snd.as.label, Nat.add_le_add_left x.snd.as.le _⟩ :
        Cell)) fun m => by
    simp only [Discrete.eq_of_hom m.fst, Discrete.eq_of_hom m.snd]
  whiskerL_source := discrete_ext _ _ fun _ => rfl
  whiskerL_target := discrete_ext _ _ fun _ => rfl
  leftId := ofFun fun D => ⟨{ D with weight := 0 + D.weight }, D.weight, 0, (Nat.zero_add _).le⟩
  leftId_source := discrete_ext _ _ fun _ => rfl
  leftId_target := discrete_ext _ _ fun _ => rfl
  rightId := ofFun fun D => ⟨{ D with weight := D.weight + 0 }, D.weight, 0, le_rfl⟩
  rightId_source := discrete_ext _ _ fun _ => rfl
  rightId_target := discrete_ext _ _ fun _ => rfl

/-- The isomorphism of equal cells. -/
abbrev cellIso {x y : cells.C₂.carrier} (h : x.as = y.as) : x ≅ y := eqToIso (Discrete.ext h)

/-- The structure isomorphisms are equalities. -/
abbrev transformations : Transformations cat.{0, 0} where
  toOperations := operations
  topId _ := cellIso (Cell.ext rfl rfl (Nat.zero_add _))
  bottomId _ := cellIso rfl
  vassoc _ _ _ _ _ := cellIso (Cell.ext rfl rfl (Nat.add_assoc _ _ _))
  expandR _ _ _ := cellIso rfl
  expandL _ _ _ := cellIso rfl
  topId_source _ := isEqToHom_discrete _
  topId_target _ := isEqToHom_discrete _
  bottomId_source _ := isEqToHom_discrete _
  bottomId_target _ := isEqToHom_discrete _
  vassoc_source _ _ _ _ _ := isEqToHom_discrete _
  vassoc_target _ _ _ _ _ := isEqToHom_discrete _
  expandR_source _ _ _ := isEqToHom_discrete _
  expandR_target _ _ _ := isEqToHom_discrete _
  expandL_source _ _ _ := isEqToHom_discrete _
  expandL_target _ _ _ := isEqToHom_discrete _
  topId_isTwoIso := isTwoIso_discrete
  bottomId_isTwoIso := isTwoIso_discrete
  vassoc_isTwoIso := isTwoIso_discrete
  expandR_isTwoIso := isTwoIso_discrete
  expandL_isTwoIso := isTwoIso_discrete
  dewhiskerR _ _ _ _ _ := cellIso rfl
  dewhiskerL _ _ _ _ _ := cellIso rfl
  switch _ _ _ := cellIso (Cell.ext rfl rfl (Nat.add_comm _ _))
  dewhiskerR_source _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_discrete _
  switch_source _ _ _ := isEqToHom_discrete _
  switch_target _ _ _ := isEqToHom_discrete _
  dewhiskerR_isTwoIso := isTwoIso_discrete
  dewhiskerL_isTwoIso := isTwoIso_discrete
  switch_isTwoIso := isTwoIso_discrete
  whiskerAssocR _ _ _ _ _ :=
    cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _) rfl)
  whiskerAssocL _ _ _ _ _ :=
    cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _) rfl)
  whiskerAssocM _ _ _ _ _ :=
    cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)) (Nat.add_assoc _ _ _) rfl)
  hassoc _ _ _ _ _ := eqToIso (Discrete.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)))
  hassoc_source _ _ _ _ _ := isEqToHom_discrete _
  hassoc_target _ _ _ _ _ := isEqToHom_discrete _
  whiskerAssocR_source _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocL_source _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocM_source _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocR_target _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocL_target _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocM_target _ _ _ _ _ := isEqUpTo_discrete rfl
  whiskerAssocR_isTwoIso := isTwoIso_discrete
  whiskerAssocL_isTwoIso := isTwoIso_discrete
  whiskerAssocM_isTwoIso := isTwoIso_discrete
  hassoc_isTwoIso := isTwoIso_discrete
  passL _ := cellIso (Cell.ext rfl rfl (Nat.zero_add _).symm)
  passR _ := cellIso (Cell.ext rfl rfl (Nat.zero_add _).symm)
  swap _ := cellIso rfl
  idExpandL _ _ _ := cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)) rfl rfl)
  idExpandR _ _ _ := cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _).symm) rfl rfl)
  flip _ _ _ := cellIso (Cell.ext (Arrow.ext rfl rfl (Nat.add_assoc _ _ _)) rfl rfl)
  passL_source _ := isEqToHom_discrete _
  passL_target _ := isEqToHom_discrete _
  passR_source _ := isEqToHom_discrete _
  passR_target _ := isEqToHom_discrete _
  swap_source _ := isEqToHom_discrete _
  swap_target _ := isEqToHom_discrete _
  idExpandL_source _ _ _ := isEqUpTo_discrete rfl
  idExpandL_target _ _ _ := isEqToHom_discrete _
  idExpandR_source _ _ _ := isEqUpTo_discrete rfl
  idExpandR_target _ _ _ := isEqToHom_discrete _
  flip_source _ _ _ := isEqUpTo_discrete rfl
  flip_target _ _ _ := isEqToHom_discrete _
  passL_isTwoIso := isTwoIso_discrete
  passR_isTwoIso := isTwoIso_discrete
  swap_isTwoIso := isTwoIso_discrete
  idExpandL_isTwoIso := isTwoIso_discrete
  idExpandR_isTwoIso := isTwoIso_discrete
  flip_isTwoIso := isTwoIso_discrete

/-- All diagrams of equalities commute. -/
theorem coherent :
    VerticalCoherence transformations ∧ CompositionCoherence transformations ∧
      AssociatorCoherence transformations ∧ PentagonCoherence transformations ∧
      PassCoherence transformations ∧ SwitchIdentityCoherence transformations ∧
      IdentityExpansionCoherence transformations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- A family of unlabelled inequalities between equal weights is invertible. -/
theorem isInvertibleFamily (u : cells.C₁ ⟶ cells.C₂)
    (h : ∀ D, (Hom.obj u D).as.weight = (Hom.obj u D).as.top.weight)
    (h' : ∀ D, (Hom.obj u D).as.label = 0) : IsInvertibleFamily transformations u :=
  ⟨toDiscrete (fun D => (⟨(Hom.obj u D).as.bottom, (Hom.obj u D).as.top.weight, 0, (h D).le⟩ :
      Cell)) (fun m => by obtain rfl := Discrete.ext (Discrete.eq_of_hom m); rfl),
    discrete_ext _ _ fun _ => rfl, discrete_ext _ _ fun _ => rfl,
    fun D => cellIso (Cell.ext rfl rfl (h' D)),
    fun D => cellIso (Cell.ext rfl rfl ((Nat.zero_add _).trans (h' D))),
    isTwoIso_discrete, isTwoIso_discrete,
    fun _ => isEqToHom_discrete _, fun _ => isEqToHom_discrete _,
    fun _ => isEqToHom_discrete _, fun _ => isEqToHom_discrete _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Weighted arrows and labelled inequalities as a dicategory object of categories. -/
def dicategory : Dicategory cat.{0, 0} where
  toTransformations := transformations
  leftId_invertible := isInvertibleFamily _ (fun D => (Nat.zero_add D.as.weight).symm) fun _ => rfl
  rightId_invertible := isInvertibleFamily _ (fun _ => rfl) fun _ => rfl
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

end StatementNotions.Weighted
