import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Values of an orbit at one colour

The embedding of a family of modules by the orbit of a module `y` is made of the values of colours
on `y`: one Hecke colour goes to the module on which it has acted.

## Main results

* `SatakeTheory.OrbitEmbedding.exists_isPair`: the transport that gives a value.
* `SatakeTheory.OrbitEmbedding.carries_heckeMap`: one Hecke colour.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {A R K : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : R ⟶ nerve FactorisationOperad.{u + 1}} {cA : A ⟶ R}
  {hc : cA ≫ r = Q ≫ nerveMap algebraPart}

/-- Maps into a fibre that are equivalent over the base are equivalent. -/
private theorem areNaturallyEquivalent_of_ι {E S : SSet.{u + 1}} {p : E ⟶ S} {t : S _⦋0⦌}
    {f g : K ⟶ (fibre p t : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver p (f ≫ (fibre p t).ι) (g ≫ (fibre p t).ι)) :
    AreNaturallyEquivalent f g := by
  have := h.innerFibration
  obtain ⟨v, h₀, h₁, hv, hi⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalent_fibre v h₀ h₁ (hv.trans ?_) hi
  rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]

variable {y : (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1}))
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1})) r
    (pullback.fst _ _ ≫ cA) y)
  {y₀ : (fibre Q (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  (hy : y₀.1 = (pullback.fst Q (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1)
  {T : LabelledOperator.{u + 1}}
  {v : K ⟶ (fibre (pullback.snd r (nerveMap LabelledOperator.colours)) (nerveEquiv.symm T) :
    SSet.{u + 1})}

include hy in
/-- The orbit consists of values on the module: at an operator, colours go to the transport of a
pair of these colours and the module. -/
theorem OrbitEmbedding.exists_isPair (hQ : IsCoCartesianFibration Q)
    {c : K ⟶ (fibre r (nerveEquiv.symm (withModule T.operator.points T.card)) : SSet.{u + 1})}
    (hv : v ≫ (fibre _ _).ι ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι) :
    ∃ (x : K ⟶ (fibre Q (nerveEquiv.symm
        ⟨withModule T.operator.points T.card, MarkedFin.of 0, 0⟩) : SSet.{u + 1}))
      (a : K ⟶ (fibre Q (nerveEquiv.symm ⟨T.operator.points, MarkedFin.of 0, T.card + 1⟩) :
        SSet.{u + 1})),
      IsPair hc (ModuleFibre.forgetColours (withModule T.operator.points T.card) 0) c
        (SSet.const y₀) x ∧ Carries Q (actFirst T.operator.points T.card) x a ∧
      a ≫ (fibre _ _).ι = v ≫ (fibre _ _).ι ≫ Y.orbit ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
  have sq := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke.{u + 1})
  have hq := hQ.of_isPullback sq
  have := hq.1
  have := hQ.1
  have hF {D D' : Type (u + 1)} [Category.{0} D] [Category.{0} D'] (F : D ⥤ D') (X : D) :
      (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) = nerveEquiv.symm (F.obj X) :=
    ComposableArrows.ext₀ rfl
  -- maps into the fibres over an operator
  have hlift {g : K ⟶ pullback Q (nerveMap PlainOperator.toHecke.{u + 1})}
      {X : PlainOperator.{u + 1}} (hg : g ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm X)) :
      ∃ g' : K ⟶ (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke.{u + 1}))
        (nerveEquiv.symm X) : SSet.{u + 1}), g' ≫ (fibre _ _).ι = g :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hg), Subcomplex.lift_ι _ _⟩
  obtain ⟨w, hw⟩ : ∃ w : K ⟶ newColours r, w = v ≫ (fibre _ _).ι := ⟨_, rfl⟩
  have hT : w ≫ pullback.snd r (nerveMap LabelledOperator.colours) =
      SSet.const (nerveEquiv.symm T) :=
    (congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans
      ((congrArg (v ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
  have hwc : w ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι :=
    (congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans hv)
  have hT' : (w ≫ pullback.fst _ _) ≫ r =
      SSet.const (nerveEquiv.symm (LabelledOperator.colours.obj T)) :=
    (congrArg (· ≫ r) hwc).trans ((Category.assoc _ _ _).trans
      ((congrArg (c ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
  obtain ⟨x₁, hx₁⟩ := hlift (g := w ≫ pullback.fst _ _ ≫ Y.beside)
    (X := LabelledOperator.free.obj T) (by
      rw [Category.assoc, Category.assoc, Y.beside_comp, ← Category.assoc, ← Category.assoc, hT']
      exact (const_comp _ _).trans (congrArg SSet.const (hF _ _)))
  obtain ⟨b₁, hb₁⟩ := hlift (g := w ≫ Y.orbit ≫ pullback.fst _ _)
    (X := LabelledOperator.relabel.obj T) (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% Y.orbit_comp,
        reassoc_of% hT]
      exact (const_comp _ _).trans (congrArg SSet.const (hF _ _)))
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : K ⟶ _, m₁ = w ≫ pullback.fst _ _ ≫ Y.module := ⟨_, rfl⟩
  have hact : Carries _ (LabelledOperator.act.app T) x₁ b₁ :=
    ((Y.isTransportOf_orbit.comp_left w).of_eq hT hx₁.symm hb₁.symm).carries
  have hmod : Carries _ (PlainOperator.forgetColours.app (LabelledOperator.colours.obj T)) x₁ m₁ :=
    ((Y.isTransportOf_module.comp_left (w ≫ pullback.fst _ _)).of_eq hT'
      ((Category.assoc _ _ _).trans hx₁.symm)
      (by rw [hm₁]; simp only [Category.assoc]; rfl)).carries
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (LabelledOperator.free.obj T))
  obtain ⟨η, hη⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (LabelledOperator.relabel.obj T))
  obtain ⟨μ, hμ⟩ := exists_fibre_iso_of_isPullback sq
    (hF PlainOperator.toHecke (PlainOperator.moduleObject 0))
  refine ⟨x₁ ≫ θ.hom, b₁ ≫ η.hom, ⟨areNaturallyEquivalent_of_ι ?_, ?_⟩, ?_, ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (w ≫ pullback.fst _ _)
      Y.beside_colours
    have e : ((x₁ ≫ θ.hom) ≫ coloursAt hc _) ≫ (fibre r _).ι =
        (w ≫ pullback.fst _ _) ≫ Y.beside ≫ pullback.fst _ _ ≫ cA := by
      rw [Category.assoc, coloursAt_ι, ← Category.assoc, Category.assoc x₁]
      refine (congrArg (fun z => (x₁ ≫ z) ≫ cA) hθ).trans ?_
      rw [← Category.assoc x₁, hx₁]
      simp only [Category.assoc]
    rw [Category.comp_id, hwc, ← hwc, ← e] at h
    rwa [hwc] at h
  · have h := hmod.comp_nerveMap sq.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq) hθ hμ
    have h₁ := (Y.module_equivalent.comp_left (w ≫ pullback.fst _ _)).comp_right μ.hom
    have e : (SSet.const y : R ⟶ _) ≫ μ.hom = SSet.const y₀ :=
      (const_comp _ _).trans (congrArg SSet.const (Subtype.ext
        ((congrArg (fun z => z.app (op ⦋0⦌) y) hμ).trans hy.symm)))
    exact h.of_target ((congrArg₂ AreNaturallyEquivalent
      (congrArg (· ≫ μ.hom) ((Category.assoc _ _ _).trans hm₁.symm)) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e).trans (comp_const _ _)))).mp h₁)
  · exact hact.comp_nerveMap sq.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq) hθ hη
  · refine (Category.assoc _ _ _).trans ((congrArg (b₁ ≫ ·) hη).trans ?_)
    rw [← Category.assoc b₁, hb₁, hw]
    simp only [Category.assoc]

include hy in
/-- **The orbit of a module sends one Hecke colour to its value on the module.** -/
theorem OrbitEmbedding.carries_heckeMap (hQ : IsCoCartesianFibration Q) (hr : InnerFibration r)
    {m s : ℕ} {l : Fin s → Fin (m + 1)} (hT : T = ⟨PlainOperator.moduleObject s, m, l⟩)
    (hid : IdentifiesFibre hc (ModuleFibre.forgetColours (heckeObject m).points 0))
    {c : K ⟶ (fibre r (nerveEquiv.symm (heckeObject m).points) : SSet.{u + 1})}
    (hv : v ≫ (fibre _ _).ι ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι)
    {x : K ⟶ (fibre Q (nerveEquiv.symm (heckeObject m)) : SSet.{u + 1})}
    (hx : IsPair hc (ModuleFibre.forgetColours (heckeObject m).points 0) c (SSet.const y₀) x)
    {a : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject (m + 1))) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι =
      v ≫ (fibre _ _).ι ≫ Y.orbit ≫ pullback.fst _ _ ≫ pullback.fst _ _) :
    Carries Q (heckeMap m) x a := by
  subst hT
  have := hQ.1
  have key : ∀ (P : FactorisationOperad.{u + 1}) (_ : P = (heckeObject m).points)
      (f : (⟨P, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{u + 1}) ⟶ moduleObject (m + 1))
      (_ : ∀ a, ∃ l, f.act a = some l ∧ ∀ i, (l i).val = i.val)
      (_ : ∀ c' : K ⟶ (fibre r (nerveEquiv.symm P) : SSet.{u + 1}),
        v ≫ (fibre _ _).ι ≫ pullback.fst _ _ = c' ≫ (fibre _ _).ι →
          ∃ x' a', IsPair hc (ModuleFibre.forgetColours P 0) c' (SSet.const y₀) x' ∧
            Carries Q f x' a' ∧ a' ≫ (fibre _ _).ι =
              v ≫ (fibre _ _).ι ≫ Y.orbit ≫ pullback.fst _ _ ≫ pullback.fst _ _),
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
    Y.exists_isPair (hc := hc) (v := v) (c := c') hy hQ hc'
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun i => i, rfl, fun _ => rfl⟩

end SatakeTheory

end
