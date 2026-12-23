import Canon.Lemmas.MainEquivalence.Families.Proofs.ForgottenOutputs
import Canon.Lemmas.MainEquivalence.Families.Proofs.LongerOperations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CutColours

/-!
# Comparisons of tuples of colours commute with arrows

Two comparisons of tuples of colours commute with arrows between these if they do so for each colour
of the target.  An operation is cut after the colour, and after the first part the other colours may
be forgotten.

## Main results

* `SatakeTheory.MainEquivalence.ColourReadings.IsRead.map_comp_app_of_kept`: arrows that keep a colour
  may be added.
* `SatakeTheory.MainEquivalence.ComparedLetters.Restricts.commutes`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.ModuleOperation (modulePosition positionsMap_modulePosition)
open LanglandsTheory (IsNodeBijective)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.ModuleFibre (mapOperation colourAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Arrows lie over their operations. -/
theorem isHomLift_toHecke {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    {A B : BaseChange PlainOperator.colours P} (f : A ⟶ B) :
    (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
      (PlainOperator.toHecke.map f.base) f :=
  inferInstanceAs ((BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
    ((BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).map f) f)

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}

namespace ColourReadings.IsRead

/-- There is one map to the reading at a module over each map of positions. -/
theorem hom_ext (H₂ : R₂.IsRead) {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}}
    (hρ : moduleOutputs ρ) {A : BaseChange PlainOperator.colours P₂}
    {v : ρ ⟶ Operation.identity A.base.operator (modulePosition _)}
    {x : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory}
    {φ ψ : x ⟶ (R₂.read ρ).obj ⟨RootTuple.single v, A, rfl⟩} {a b : FinPtd.{u + 1}} (f : a ⟶ b)
    (hφ : (imagedIndex hlift hfac ρ).IsHomLift f φ)
    (hψ : (imagedIndex hlift hfac ρ).IsHomLift f ψ) : φ = ψ := by
  obtain rfl := IsHomLift.domain_eq (imagedIndex hlift hfac ρ) f φ
  obtain rfl : (RootTuple.part ρ).obj (RootTuple.single v) = b :=
    (Functor.congr_obj (R₂.read_index ρ) ⟨RootTuple.single v, A, rfl⟩).symm.trans
      (IsHomLift.codomain_eq (imagedIndex hlift hfac ρ) f φ)
  exact (H₂.existsUnique_module hρ v f).unique hφ hψ

variable {x₁ y₁ z₁ : BaseChange PlainOperator.colours P₁}
  {x₂ y₂ z₂ : BaseChange PlainOperator.colours P₂}

/-- **Comparisons commute with two arrows at a colour** if they do so after arrows that keep it. -/
theorem map_comp_app_of_kept (H₂ : R₂.IsRead) {c : Comparison R₁ R₂ moduleOutputs x₁ x₂}
    {d : Comparison R₁ R₂ moduleOutputs y₁ y₂} {e : Comparison R₁ R₂ moduleOutputs z₁ z₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {b₁ : y₁ ⟶ z₁} {b₂ : y₂ ⟶ z₂} (hd : d.Commutes e b₁ b₂)
    (hc : c.Commutes e (a₁ ≫ b₁) (a₂ ≫ b₂))
    (hb : P₂.IsStronglyCocartesian (PlainOperator.colours.map b₂.base) b₂.total)
    {i : Fin y₂.base.points.index.card} {j : Fin z₂.base.points.index.card}
    (hj : IsKeptColour b₂.base j) {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}}
    (hρ : moduleOutputs ρ) {v : ρ ⟶ Operation.identity y₂.base.operator (Fin.castAdd _ i)}
    {w : ρ ⟶ Operation.identity z₂.base.operator (Fin.castAdd _ j)}
    (g : RootTuple.single v ⟶ RootTuple.single w)
    (j₁ : (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map g) b₁)
    (j₂ : (BaseChange.toBase PlainOperator.colours P₂ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map g) b₂) {Y : RootTuple ρ} (f : Y ⟶ RootTuple.single v) (k₁ k₂ k₁')
    (i₁ : (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map f) a₁)
    (i₂ : (BaseChange.toBase PlainOperator.colours P₂ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, i₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ _) ⟶ ⟨.single v, y₁, k₁'⟩) ≫
        d.app hρ (RootTuple.single v) k₁' rfl =
      c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, i₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ _) ⟶ ⟨.single v, y₂, rfl⟩) := by
  have := H₂.isIso_read hρ b₂ hb hj v w g j₂
  exact (cancel_mono _).1 (hd.comp_read_eq hc hρ f g (h₁ := k₁) (h₂ := k₂) (h₁' := k₁')
    (h₂' := rfl) (h₂'' := rfl) i₁ i₂ j₁ j₂)

end ColourReadings.IsRead

namespace ComparedLetters.Restricts

variable {D : FactorisationOperad.{u + 1}} {S₁ T₁ : 𝒳₁} {S₂ T₂ : 𝒳₂}
  {l : ComparedLetters R₁ R₂ D T₁ T₂} {X Y : PlainOperator.{u + 1}} {h₁ : P₁.obj S₁ = X.points}
  {h₂ : P₂.obj S₂ = X.points} {c : Comparison R₁ R₂ moduleOutputs ⟨X, S₁, h₁⟩ ⟨X, S₂, h₂⟩}
  {h₁' : P₁.obj T₁ = Y.points} {h₂' : P₂.obj T₂ = Y.points}
  {d : Comparison R₁ R₂ moduleOutputs ⟨Y, T₁, h₁'⟩ ⟨Y, T₂, h₂'⟩}

/-- **Comparisons commute with arrows to tuples of colours** if they do so for each colour. -/
theorem commutes [CharZero k] (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ),
      IsNodeBijective o → (pullImaged (hlift := hlift) (hfac := hfac)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
    (H₂ : R₂.IsRead) (hd : l.Restricts d) (hY : Y.points = D) (g : X ⟶ Y) {a₁ : S₁ ⟶ T₁}
    {a₂ : S₂ ⟶ T₂} (e₁ : P₁.IsHomLift (PlainOperator.colours.map g) a₁)
    (e₂ : P₂.IsHomLift (PlainOperator.colours.map g) a₂)
    (h : ∀ (i) {Z : PlainOperator.{u + 1}} (p : Y ⟶ Z) (k₁ k₂)
      (f₁ : P₁.IsHomLift (PlainOperator.colours.map (g ≫ p)) (a₁ ≫ l.toLeft i))
      (f₂ : P₂.IsHomLift (PlainOperator.colours.map (g ≫ p)) (a₂ ≫ l.toRight i)),
      c.Commutes ((l.comparison i).app k₁ k₂) ⟨g ≫ p, a₁ ≫ l.toLeft i, f₁⟩
        ⟨g ≫ p, a₂ ≫ l.toRight i, f₂⟩) :
    c.Commutes d ⟨g, a₁, e₁⟩ ⟨g, a₂, e₂⟩ := by
  subst hY
  let b₁ : (⟨X, S₁, h₁⟩ : BaseChange PlainOperator.colours P₁) ⟶ ⟨Y, T₁, h₁'⟩ := ⟨g, a₁, e₁⟩
  let b₂ : (⟨X, S₂, h₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨Y, T₂, h₂'⟩ := ⟨g, a₂, e₂⟩
  have hg₁ := isHomLift_toHecke b₁
  have hg₂ := isHomLift_toHecke b₂
  refine Comparison.commutes_of_single H₂.keepsSelections hg₁ hg₂ rfl rfl ?_
  intro ρ hρ i u W f k₁ k₂ i₁ i₂
  induction i using Fin.addCases with
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    have l₁ := isHomLift_of_comp_eq (R₁.read_index ρ)
      (⟨f, b₁, i₁⟩ : (⟨W, ⟨X, S₁, h₁⟩, k₁⟩ : BaseChange _ _) ⟶ ⟨.single u, ⟨Y, T₁, h₁'⟩, rfl⟩)
    have l₂ := isHomLift_of_comp_eq (R₂.read_index ρ)
      (⟨f, b₂, i₂⟩ : (⟨W, ⟨X, S₂, h₂⟩, k₂⟩ : BaseChange _ _) ⟶ ⟨.single u, ⟨Y, T₂, h₂'⟩, rfl⟩)
    have l₃ := c.isHomLift hρ W k₁ k₂
    have l₄ := d.isHomLift hρ (RootTuple.single u) rfl rfl
    exact H₂.hom_ext hρ (A := ⟨Y, T₂, h₂'⟩) (v := u) ((RootTuple.part ρ).map f)
      (@IsHomLift.comp_lift_id_right _ _ _ _ _ _ _ _ _ _ _ _ l₁ _ l₄)
      (@IsHomLift.comp_lift_id_left _ _ _ _ _ _ _ _ _ _ _ _ l₂ _ l₃)
  | left i =>
    have hcut := (l.keepsLetter i).exists_cut u.post
      (isSome_act_of_positionsMap u.post i (u.map_root.trans (congrArg some hρ)))
    obtain ⟨Y', b, w, p, e, hi, hw, hp, hb⟩ := hcut
    -- the first part of the operation
    let σ : ModuleOperation.{u + 1} := mapOperation (PlainOperator.toHecke.map (g ≫ b))
    have hσ : moduleOutputs σ.toOperationObj := rfl
    let v : σ.toOperationObj ⟶ Operation.identity Y.operator (Fin.castAdd _ i) :=
      ⟨PlainOperator.toHecke.map g, PlainOperator.toHecke.map b,
        congrArg (PlainOperator.toHecke.map g ≫ ·) (Category.id_comp _),
        (toActingColour (PlainOperator.toHecke.map b) hi).map_root⟩
    refine Comparison.map_comp_app_of_longer hρ hσ v hg₁ hg₂ ?_ u hw
      ((positionsMap_modulePosition w).trans (congrArg some hρ.symm)) f k₁ k₂ i₁ i₂
    clear f k₁ k₂ i₁ i₂
    intro W f k₁ k₂ i₁ i₂
    -- the other colours are forgotten
    let τ : ModuleOperation.{u + 1} :=
      mapOperation (PlainOperator.toHecke.map (g ≫ b ≫ Y'.toModule))
    have hτ : moduleOutputs τ.toOperationObj := rfl
    let o : τ ⟶ σ := ⟨𝟙 _, PlainOperator.toHecke.map Y'.toModule,
      (Category.id_comp _).trans (Category.assoc g b Y'.toModule), positionsMap_modulePosition _⟩
    have ho := hE o (isNodeBijective_of_pre_eq o rfl (fun _ => rfl) Function.bijective_id)
    refine Comparison.read_comp_app_of_along hτ hσ (ModuleOperation.toOperation.map o) ho.faithful
      f i₁ i₂ ?_
    -- the colour acts last
    have q₁ : P₁.IsStronglyCocartesian (PlainOperator.colours.map p) (l.toLeft i) :=
      hp ▸ l.isStronglyCocartesian_toLeft i
    have q₂ : P₂.IsStronglyCocartesian (PlainOperator.colours.map p) (l.toRight i) :=
      hp ▸ l.isStronglyCocartesian_toRight i
    have hk : KeepsLetter (PlainOperator.colours.map p) i := hp ▸ l.keepsLetter i
    let Z : PlainOperator.{u + 1} := ⟨(heckeObject (l.card i)).points, Y'.size⟩
    let w' : τ.toOperationObj ⟶ Operation.identity Z.operator (Fin.castAdd _ (0 : Fin 1)) :=
      ⟨PlainOperator.toHecke.map (g ≫ p), colourAction _ e,
        (congrArg (PlainOperator.toHecke.map (g ≫ p) ≫ ·) (Category.id_comp _)).trans
          ((Category.assoc g p _).trans (congrArg (g ≫ ·) hb.symm)),
        (toActingColour (colourAction _ e) (i := (0 : Fin 1)) rfl).map_root⟩
    let m : RootTuple.single (ModuleOperation.toOperation.map o ≫ v) ⟶ RootTuple.single w' :=
      { map := PartTuple.homMk (PlainOperator.toHecke.map p) fun j hj =>
          Option.bind_eq_none_iff.2 fun r hr => PartTuple.select_ofSet.2 fun h => by
            obtain rfl : r = Fin.castAdd _ (0 : Fin 1) := h
            obtain ⟨x, rfl, hx⟩ := (positionsMap_eq_castAdd _ j _).1 hr
            exact PartTuple.select_ofSet.1 hj (congrArg (Fin.castAdd _) ((hk.index_eq_some x).1 hx))
        pre_map := congrArg (· ≫ PlainOperator.toHecke.map p) (Category.id_comp _)
        map_post := hb.symm }
    have hz₁ := IsHomLift.codomain_eq P₁ (PlainOperator.colours.map p) (l.toLeft i)
    have hz₂ := IsHomLift.codomain_eq P₂ (PlainOperator.colours.map p) (l.toRight i)
    exact H₂.map_comp_app_of_kept (hd i p hz₁ hz₂ q₁.toIsHomLift q₂.toIsHomLift)
      (h i p hz₁ hz₂ (by rw [Functor.map_comp]; infer_instance)
        (by rw [Functor.map_comp]; infer_instance)) q₂ hk.isKeptColour hτ m
      (isHomLift_toHecke (⟨p, l.toLeft i, q₁.toIsHomLift⟩ : (⟨Y, T₁, h₁'⟩ : BaseChange _ _) ⟶
        ⟨Z, l.left i, hz₁⟩)) (isHomLift_toHecke (⟨p, l.toRight i, q₂.toIsHomLift⟩ :
          (⟨Y, T₂, h₂'⟩ : BaseChange _ _) ⟶ ⟨Z, l.right i, hz₂⟩))
      ((RootTuple.along (ModuleOperation.toOperation.map o)).map f) k₁ k₂ rfl i₁ i₂

end ComparedLetters.Restricts

end SatakeTheory.MainEquivalence

end
