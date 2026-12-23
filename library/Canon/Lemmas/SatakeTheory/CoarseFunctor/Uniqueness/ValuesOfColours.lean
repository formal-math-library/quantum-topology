import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ValuesOnModules
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.FamilyPullback
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Values of one colour on modules

In a family over the operators of Hecke actions, colours with new labels act on modules without
labels.  The values are transports of pairs of a colour and a module.  If there is one new colour,
these are the transports along its action.

## Main results

* `SatakeTheory.CoarseFunctor.ActsWithValues.exists_isPair`: values as transports of pairs.
* `SatakeTheory.CoarseFunctor.ActsWithValues.carries_heckeMap`: one colour.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Equivalent values. -/
theorem ActsWithValues.of_equivalent {E R K : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
    {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} {v : K ⟶ newColours r} {m : K ⟶ E}
    {z z' : K ⟶ relabelled q} (hq : IsCoCartesianFibration q) (h : ActsWithValues q r col v m z)
    (e : AreNaturallyEquivalentOver (pullback.snd _ _) z z') : ActsWithValues q r col v m z' := by
  have := hq.1
  obtain ⟨h, b, hb, hc, ha⟩ := h
  refine ⟨?_, b, hb, hc, ha.congr_right hq
    (areNaturallyEquivalentOver_comp_base (pullback.fst _ _) pullback.condition e)⟩
  obtain ⟨H, rfl, rfl, hH, -⟩ := e.exists_invertibleTransformation
  rw [← h, Category.assoc, hH, ι₁_fst_assoc, Category.assoc, hH, ι₀_fst_assoc]

variable {A R K : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {cA : A ⟶ R}
  {hc : cA ≫ r = Q ≫ nerveMap algebraPart}

variable {T : LabelledOperator.{u + 1}} {v : K ⟶ newColours r}
  (hT : v ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm T))
  {y : K ⟶ (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1}))
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
  {z : K ⟶ relabelled (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1}))}
  (h : ActsWithValues _ r (pullback.fst _ _ ≫ cA) v (y ≫ (fibre _ _).ι) z)
  {y₀ : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1})}
  (hy : y₀ ≫ (fibre _ _).ι = y ≫ (fibre _ _).ι ≫ pullback.fst _ _)

include h hT hy in
/-- Values of colours on modules are the transport of pairs. -/
theorem ActsWithValues.exists_isPair (hQ : IsCoCartesianFibration Q)
    {c : K ⟶ (fibre r (nerveEquiv.symm (withModule T.operator.points T.card)) : SSet.{u + 1})}
    (hv : v ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι) :
    ∃ (x : K ⟶ (fibre Q (nerveEquiv.symm
        ⟨withModule T.operator.points T.card, MarkedFin.of 0, 0⟩) : SSet.{u + 1}))
      (a : K ⟶ (fibre Q (nerveEquiv.symm ⟨T.operator.points, MarkedFin.of 0, T.card + 1⟩) :
        SSet.{u + 1})),
      IsPair hc (ModuleFibre.forgetColours (withModule T.operator.points T.card) 0) c y₀ x ∧
        Carries Q (actFirst T.operator.points T.card) x a ∧
          a ≫ (fibre _ _).ι = z ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
  have sq := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke.{u + 1})
  have hF {D D' : Type (u + 1)} [Category.{0} D] [Category.{0} D'] (F : D ⥤ D') (X : D) :
      (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) = nerveEquiv.symm (F.obj X) :=
    ComposableArrows.ext₀ rfl
  -- maps into the fibres over an operator
  have hlift {g : K ⟶ pullback Q (nerveMap PlainOperator.toHecke.{u + 1})}
      {X : PlainOperator.{u + 1}} (hg : g ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm X)) :
      ∃ g' : K ⟶ (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1}))
        (nerveEquiv.symm X) : SSet.{u + 1}), g' ≫ (fibre _ _).ι = g :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hg), Subcomplex.lift_ι _ _⟩
  have hT' : v ≫ pullback.fst _ _ ≫ r =
      SSet.const (nerveEquiv.symm (LabelledOperator.colours.obj T)) := by
    rw [pullback.condition, reassoc_of% hT]
    exact (const_comp _ _).trans (congrArg SSet.const (hF _ _))
  obtain ⟨h₀, b, hm, hbc, hz⟩ := h
  obtain ⟨x₁, rfl⟩ := hlift (g := b) (X := LabelledOperator.free.obj T) (by
    obtain ⟨H, hH, hb, -⟩ := hz
    rw [← hb, Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy, hT]
    exact (const_comp _ _).trans (congrArg SSet.const (hF _ _)))
  obtain ⟨b₁, hb₁⟩ := hlift (g := z ≫ pullback.fst _ _) (X := LabelledOperator.relabel.obj T) (by
      rw [Category.assoc, pullback.condition, reassoc_of% h₀, reassoc_of% hT]
      exact (const_comp _ _).trans (congrArg SSet.const (hF _ _)))
  have hact : Carries _ (LabelledOperator.act.app T) x₁ b₁ := (hz.of_eq hT rfl hb₁.symm).carries
  have hmod : Carries _ (PlainOperator.forgetColours.app (LabelledOperator.colours.obj T)) x₁ y :=
    (hm.of_eq hT' rfl rfl).carries
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (LabelledOperator.free.obj T))
  obtain ⟨η, hη⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (LabelledOperator.relabel.obj T))
  obtain ⟨μ, hμ⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (PlainOperator.moduleObject 0))
  refine ⟨x₁ ≫ θ.hom, b₁ ≫ η.hom, ⟨DerivedGeometry.areNaturallyEquivalent_of_ι ?_, ?_⟩, ?_, ?_⟩
  · refine (congrArg₂ (AreNaturallyEquivalentOver r) ?_ hv).mp hbc
    refine (Category.assoc _ _ _).trans (((congrArg (x₁ ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    rw [coloursAt_ι]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cA) hθ.symm).trans
      (Category.assoc _ _ _))
  · have h := hmod.comp_nerveMap sq.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq) hθ hμ
    refine (congrArg (Carries _ _ _) ((cancel_mono (fibre _ _).ι).1 ?_)).mp h
    exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hμ).trans hy.symm)
  · exact hact.comp_nerveMap sq.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq) hθ hη
  · exact (Category.assoc _ _ _).trans ((congrArg (b₁ ≫ ·) hη).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb₁).trans (Category.assoc _ _ _))))

omit hT in
include h hy in
/-- **One Hecke colour acts on modules without labels**: the values are those of its action. -/
theorem ActsWithValues.carries_heckeMap (hQ : IsCoCartesianFibration Q) (hr : InnerFibration r)
    {m s : ℕ} {l : Fin s → Fin (m + 1)}
    (hT : v ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩))
    (hid : IdentifiesFibre hc (ModuleFibre.forgetColours (heckeObject m).points 0))
    {c : K ⟶ (fibre r (nerveEquiv.symm (heckeObject m).points) : SSet.{u + 1})}
    (hv : v ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι)
    {x : K ⟶ (fibre Q (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1})}
    (hx : IsPair hc (ModuleFibre.forgetColours (heckeObject m).points 0) c y₀ x)
    {a : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject (m + 1))) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι = z ≫ pullback.fst _ _ ≫ pullback.fst _ _) :
    Carries Q (heckeMap m) x a := by
  have := hQ.1
  have key : ∀ (P : FactorisationOperad.{u + 1}) (_ : P = (heckeObject m).points)
      (f : (⟨P, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{u + 1}) ⟶ moduleObject (m + 1))
      (_ : ∀ a, ∃ l, f.act a = some l ∧ ∀ i, (l i).val = i.val)
      (_ : ∀ c' : K ⟶ (fibre r (nerveEquiv.symm P) : SSet.{u + 1}),
        v ≫ pullback.fst _ _ = c' ≫ (fibre _ _).ι →
          ∃ x' a', IsPair hc (ModuleFibre.forgetColours P 0) c' y₀ x' ∧ Carries Q f x' a' ∧
            a' ≫ (fibre _ _).ι = z ≫ pullback.fst _ _ ≫ pullback.fst _ _),
      Carries Q (heckeMap m) x a := by
    rintro P rfl f hf h
    obtain rfl : f = heckeMap m := hom_moduleObject_ext rfl (fun a => by
      obtain ⟨l, hl, h⟩ := hf a
      exact hl.trans (congrArg some (funext fun i => Fin.ext (h i))))
      (funext fun i => Fin.elim0 i) fun a a' _ _ => Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨x', a', hx', ha', h'⟩ := h c hv
    obtain rfl := (cancel_mono _).1 (h'.trans ha.symm)
    exact ha'.of_source (hx.unique hQ hr hid hx')
  have h₁ : withModule ⟨FinPtd.of 0, Fin.elim0⟩ m = (heckeObject.{u + 1} m).points :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  refine key _ h₁ (actFirst ⟨FinPtd.of 0, Fin.elim0⟩ m) (fun a => ?_) fun c' hc' =>
    ActsWithValues.exists_isPair hT h hy hQ hc'
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun i => i, rfl, fun _ => rfl⟩

end SatakeTheory.CoarseFunctor

end
