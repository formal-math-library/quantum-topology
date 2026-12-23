import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LabelInduction

/-!
# Objects that are values of one colour

Let every module of a family over the operators of Hecke actions be the value of a colour that acts
at all its labels.  Then every object with further colours is the value of a new colour, which acts
at all labels of the module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.exists_carries_actOn`: values of a new colour, when the module is one.
* `SatakeTheory.exists_edge_actOn`: every object is the value of a new colour.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {A R K : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R}
  {hc : c ≫ r = Q ≫ nerveMap algebraPart}

/-- **Objects with further colours** are values of one colour if the module is. -/
theorem exists_carries_actOn (hQ : IsCoCartesianFibration Q) (hr : IsCoCartesianFibration r)
    (hcc : ∀ e, IsCoCartesianEdge Q e → IsCoCartesianEdge r (c.app _ e))
    (hid : ∀ (P : FactorisationOperad.{u + 1}) (s : ℕ),
      IdentifiesFibre hc (ModuleFibre.forgetColours P s)) {P : FactorisationOperad.{u + 1}} {m : ℕ}
    (hR : ∃ (T : (fibre r (nerveEquiv.symm (withModule P m)) : SSet.{u + 1}) ⟶
          fibre r (nerveEquiv.symm P))
        (T' : (fibre r (nerveEquiv.symm (withModule P m)) : SSet.{u + 1}) ⟶
          fibre r (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst P m)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (colours.map (toModuleAlone (labelled P m)))) T' ∧
          IsEquivalence (lift T T'))
    {x : K ⟶ (fibre Q (nerveEquiv.symm (ModuleFibre.withModule P (m + 1))) : SSet.{u + 1})}
    {N : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject (m + 1))) : SSet.{u + 1})}
    (hN : Carries Q (ModuleFibre.forgetColours P (m + 1)) x N)
    {g : K ⟶ (fibre Q (nerveEquiv.symm (ModuleFibre.withModule
      (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) (m + 1))) : SSet.{u + 1})}
    (hg : Carries Q (relabelMap (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) g N) :
    ∃ g', Carries Q (relabelMap (actOn P m)) g' x := by
  have := hQ.1
  have := hr.1
  have (Y : FactorisationOperad.{u + 1}) : Quasicategory (fibre r (nerveEquiv.symm Y) : SSet) :=
    InfinityCat.quasicategory_fibre _ _
  -- the colours
  obtain ⟨T, T', hT, hT', -, -, G, -, hG⟩ := hR
  have h := hG.comp_left (lift (x ≫ coloursAt hc _) (g ≫ coloursAt hc _))
  rw [← Category.assoc, Category.comp_id] at h
  have h₁ := h.comp_right (fst _ _)
  have h₂ := h.comp_right (snd _ _)
  rw [Category.assoc, lift_fst, lift_fst] at h₁
  rw [Category.assoc, lift_snd, lift_snd] at h₂
  -- the module
  obtain ⟨N', hN'⟩ := exists_carries hQ (ModuleFibre.forgetColours _ (m + 1)) g
  obtain ⟨g', hg'⟩ := exists_isPair hc hQ hr.1 (hid (withModule P m) (m + 1))
    (lift (x ≫ coloursAt hc _) (g ≫ coloursAt hc _) ≫ G) N'
  refine ⟨g', ?_⟩
  have h₃ : Carries Q (relabelMap (absorb (toModuleAlone (labelled P m)))) g' g := by
    refine hg'.carries hQ hr hcc (hid _ _) (l := 𝟙 _) ?_
      ⟨areNaturallyEquivalent_refl _, hN'⟩ ((carries_comp hT' _).of_target h₂) (.id _)
    exact (ModuleFibre.ofPoints_comp_forgetColours _ _).trans
      (congrArg (_ ≫ ·) (ModuleFibre.relabelModule_id _ _))
  refine IsPair.carries hQ hr hcc (hid _ _) (m := g) (l := relabelMap (actOn _ m)) ?_ ⟨hg'.1, h₃⟩
    ⟨areNaturallyEquivalent_refl _, hN⟩ ((carries_comp hT _).of_target h₁) hg
  exact ((relabelMap_comp _ _).symm.trans ((congrArg relabelMap
    (absorb_comp_actOn (toModuleAlone (labelled P m)))).trans (relabelMap_comp _ _))).symm

/-- The action of one Hecke colour, with the labels of the module as new ones. -/
theorem exists_carries_actOn_of_colourAction {m : ℕ}
    {N : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject (m + 1))) : SSet.{u + 1})}
    (h : ∃ g, Carries Q (ModuleFibre.colourAction m id) g N) :
    ∃ g, Carries Q (relabelMap (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) g N := by
  have key : ∀ (P : FactorisationOperad.{u + 1}) (_ : P = (heckeObject m).points)
      (f : (⟨P, MarkedFin.of 0, m + 1⟩ : HeckeActionOperad.{u + 1}) ⟶ moduleObject (m + 1))
      (_ : ∀ a, ∃ l, f.act a = some l ∧ ∀ i, (l i).val = i.val) (_ : f.label = id),
      ∃ g, Carries Q f g N := by
    rintro P rfl f hf hl
    obtain rfl : f = ModuleFibre.colourAction m id := hom_moduleObject_ext rfl (fun a => by
      obtain ⟨l, hl, h⟩ := hf a
      exact hl.trans (congrArg some (funext fun i => Fin.ext (h i)))) hl
      fun a a' _ _ => Subsingleton.elim (α := Fin 1) _ _
    exact h
  have h₁ : withModule ⟨FinPtd.of 0, Fin.elim0⟩ m = (heckeObject.{u + 1} m).points :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  refine key _ h₁ (relabelMap (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) (fun a => ?_) rfl
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun i => i, rfl, fun _ => rfl⟩

/-- **All objects are values of one colour** if the modules are. -/
theorem exists_edge_actOn (hQ : IsCoCartesianFibration Q) (hr : IsCoCartesianFibration r)
    (hcc : ∀ e, IsCoCartesianEdge Q e → IsCoCartesianEdge r (c.app _ e))
    (hid : ∀ (P : FactorisationOperad.{u + 1}) (s : ℕ),
      IdentifiesFibre hc (ModuleFibre.forgetColours P s))
    (hR : ∀ X : LabelledOperator.{u + 1},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{u + 1}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{u + 1}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    (hval : ∀ {m : ℕ}
      (N : Δ[0] ⟶ (fibre Q (nerveEquiv.symm (moduleObject (m + 1))) : SSet.{u + 1})),
      ∃ g, Carries Q (ModuleFibre.colourAction m id) g N)
    (P : FactorisationOperad.{u + 1}) (m : ℕ)
    (x : (relabelled (pullback.snd Q (nerveMap PlainOperator.toHecke))) _⦋0⦌)
    (hx : (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)).app _ x = nerveEquiv.symm (labelled P m)) :
    ∃ e : (relabelled (pullback.snd Q (nerveMap PlainOperator.toHecke))) _⦋1⦌,
      IsCoCartesianEdge (pullback.snd _ _) e ∧
        (relabelled (pullback.snd Q (nerveMap PlainOperator.toHecke))).δ 0 e = x ∧
        (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
          ComposableArrows.mk₁ (actOn P m) := by
  have sq : IsPullback (pullback.fst _ (nerveMap LabelledOperator.relabel) ≫ pullback.fst _ _) _ Q
      (nerveMap (LabelledOperator.relabel ⋙ PlainOperator.toHecke)) :=
    (IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))
  have hθ (Z : LabelledOperator.{u + 1}) := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm Z) (v := nerveEquiv.symm (PlainOperator.toHecke.obj (relabel.obj Z)))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨θ, hθ₁⟩ := hθ (labelled P m)
  obtain ⟨η, hη⟩ := hθ (labelled (withModule P m) m)
  let x' : (fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm (labelled P m)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, mem_fibre_of_app_eq (𝟙 _) (hx.trans (ConcreteCategory.congr_hom
      ((nerve LabelledOperator).map_id (Opposite.op ⦋0⦌)) (nerveEquiv.symm (labelled P m))).symm)⟩
  obtain ⟨N, hN⟩ := exists_carries hQ (ModuleFibre.forgetColours P (m + 1))
    ((SSet.const x' : Δ[0] ⟶ _) ≫ θ.hom)
  obtain ⟨g, hg⟩ := exists_carries_actOn_of_colourAction (hval N)
  obtain ⟨g', hg'⟩ := exists_carries_actOn hQ hr hcc hid (hR (labelled P m)) hN hg
  have h : Carries (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) (actOn P m) (g' ≫ η.inv) (SSet.const x' : Δ[0] ⟶ _) := by
    refine .of_isPullback sq hQ hη hθ₁ θ.isIso_hom
      ((congrArg (Carries Q _ · _) ?_).mpr hg')
    exact (Category.assoc _ _ _).trans ((congrArg (g' ≫ ·) η.inv_hom_id).trans
      (Category.comp_id g'))
  obtain ⟨e, he, hpe, -, h₀⟩ := h.exists_edge (stdSimplex.obj₀Equiv.symm 0)
  rw [SSet.const_app_vertex] at h₀
  exact ⟨e, he, h₀, hpe⟩

end SatakeTheory

end
