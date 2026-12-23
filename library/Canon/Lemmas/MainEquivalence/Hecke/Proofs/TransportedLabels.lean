import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ThreeInTurn

/-!
# Comparisons of labels with isomorphic sheaves

Comparisons of the colours of labels, where the first family has the sheaves `V₁`, give comparisons
for all monoidal functors that are isomorphic to `V₁`.

## Main definitions and results

* `MainEquivalence.LabelWord.pointColoursMap`: the map of the colours of a label.
* `MainEquivalence.LabelWord.join_joinedPoint_comp`: products of two labels are natural.
* `MainEquivalence.LabelWord.ComparedLabels.exists_of_iso`: comparisons for isomorphic sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence.LabelWord

open NewLabels (withFirst keepLabels keepFurther allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {𝒱 : Type*} [Category* 𝒱] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)} {V₁ V₁' : 𝒱ᵒᵖ ⥤ sheafColours B₁}

variable (K₁) in
/-- The maps of the colours of labels for a map of their sheaves. -/
def pointColoursMap (i : V₁' ⟶ V₁) : pointColours V₁' K₁ ⟶ pointColours V₁ K₁ :=
  Functor.whiskerRight (Functor.whiskerRight i
    (colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))) (K₁.colour ⟨0, Fin.elim0⟩)

/-- These maps do not change the colour. -/
theorem isHomLift_pointColoursMap (i : V₁' ⟶ V₁) (p : 𝒱ᵒᵖ) :
    P₁.IsHomLift (𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩)) ((pointColoursMap K₁ i).app p) := by
  exact K₁.isHomLift_map (Q := ⟨0, Fin.elim0⟩) ((Functor.whiskerRight i
    (colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))).app p)

variable [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [V₁.Braided] [V₁'.Braided]

/-- **Products of two labels** are natural for maps of their sheaves. -/
theorem join_joinedPoint_comp (i : V₁' ⟶ V₁) [NatTrans.IsMonoidal i] {V p : 𝒱} {T : 𝒳₁}
    {a : T ⟶ (K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁' V)}
    {b : T ⟶ (K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁' p)}
    (ha : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a)
    (hb : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b)
    (ha' : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0)))
      (a ≫ (pointColoursMap K₁ i).app (op V)))
    (hb' : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0)))
      (b ≫ (pointColoursMap K₁ i).app (op p))) :
    K₁.join (joinedPoint V₁' V p) ha hb ≫ (pointColoursMap K₁ i).app (op (V ⊗ p)) =
      K₁.join (joinedPoint V₁ V p) ha' hb' := by
  let E := colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))
  have h₁ := K₁.inTurn_naturality ha hb ha' hb' (t := 𝟙 T) (f := E.map (i.app (op V)))
    (g := E.map (i.app (op p))) (Category.id_comp _).symm (Category.id_comp _).symm
  have h₂ : (pointProduct V₁' V p).hom ≫ E.map (i.app (op (V ⊗ p))) =
      (E.map (i.app (op V)) ⊗ₘ E.map (i.app (op p))) ≫ (pointProduct V₁ V p).hom := by
    change (μ E _ _ ≫ E.map (μ V₁' _ _)) ≫ E.map (i.app (op V ⊗ op p)) = _ ≫ μ E _ _ ≫
      E.map (μ V₁ _ _)
    rw [μ_natural_assoc, Category.assoc, ← E.map_comp, ← E.map_comp, NatTrans.IsMonoidal.tensor]
  have h₃ := ((K₁.colour ⟨0, Fin.elim0⟩).map_comp _ _).symm.trans
    ((congrArg (K₁.colour ⟨0, Fin.elim0⟩).map h₂).trans ((K₁.colour ⟨0, Fin.elim0⟩).map_comp _ _))
  refine (congrArg (· ≫ _) (K₁.join_trans _ _ ha hb)).trans ((Category.assoc _ _ _).trans
    ((congrArg (K₁.inTurn ha hb ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans ?_)))
  refine (congrArg (· ≫ _) (h₁.trans (Category.id_comp _))).trans ?_
  exact (K₁.join_trans _ _ ha' hb').symm

/-- Comparisons commute with the products of two labels with the sheaves `V₁'` if this is so for the
isomorphic sheaves `V₁`. -/
private theorem commutes_join_precomp (i : V₁' ≅ V₁) [NatTrans.IsMonoidal i.hom] {V p : 𝒱} {T₁ : 𝒳₁}
    {a₁ : T₁ ⟶ (K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁' V)}
    {b₁ : T₁ ⟶ (K₁.colour ⟨0, Fin.elim0⟩).obj (pointValue V₁' p)}
    (ha₁ : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a₁)
    (hb₁ : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b₁)
    {A₂ B₂ C₂ T₂ : 𝒳₂} {a₂ : T₂ ⟶ A₂} {b₂ : T₂ ⟶ B₂} {r : T₂ ⟶ C₂}
    {c : ColourComparison R₁ R₂ T₁ T₂}
    {x : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op V)) A₂}
    {y : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op p)) B₂}
    {z : ColourComparison R₁ R₂ ((pointColours V₁ K₁).obj (op (V ⊗ p))) C₂}
    (hx : c.Commutes (x.precomp _ (isHomLift_pointColoursMap i.hom (op V))) a₁ a₂)
    (hy : c.Commutes (y.precomp _ (isHomLift_pointColoursMap i.hom (op p))) b₁ b₂)
    (H : ∀ {a b}
      (ha : P₁.IsStronglyCocartesian (keepLabels.app ((withFirst 0).obj (allMarked 0))) a)
      (hb : P₁.IsStronglyCocartesian (keepFurther.app ((withFirst 0).obj (allMarked 0))) b),
      c.Commutes x a a₂ → c.Commutes y b b₂ →
        c.Commutes z (K₁.join (joinedPoint V₁ V p) ha hb) r) :
    c.Commutes (z.precomp _ (isHomLift_pointColoursMap i.hom (op (V ⊗ p))))
      (K₁.join (joinedPoint V₁' V p) ha₁ hb₁) r := by
  have hφ (p : 𝒱ᵒᵖ) := isHomLift_pointColoursMap (K₁ := K₁) i.hom p
  have hi (p : 𝒱ᵒᵖ) : P₁.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩))
      ((pointColoursMap K₁ i.hom).app p) := by
    have := hφ p
    have : IsIso ((pointColoursMap K₁ i.hom).app p) := ((K₁.colour ⟨0, Fin.elim0⟩).mapIso
      ((colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).mapIso (i.app p))).isIso_hom
    infer_instance
  have e := join_joinedPoint_comp i.hom ha₁ hb₁ (ha₁.comp_right_id (hi _))
    (hb₁.comp_right_id (hi _))
  refine @Iff.mpr _ _ (ColourComparison.commutes_precomp_iff (hφ _))
    (@Eq.mpr _ _ (congrArg (c.Commutes z · r) e) ?_)
  exact H _ _ ((ColourComparison.commutes_precomp_iff (hφ _)).1 hx)
    ((ColourComparison.commutes_precomp_iff (hφ _)).1 hy)

variable {V₂ : 𝒱ᵒᵖ ⥤ sheafColours B₂} [V₂.Braided] {J : Discrete ℕ ⥤ sheafColours (point k)}
  [J.Monoidal] {𝒢 : ℕ → 𝒱 → Prop} {U : 𝒱} {m : ℕ} {hU : 𝒢 m U}

/-- **Comparisons of labels with isomorphic sheaves.** -/
theorem ComparedLabels.exists_of_iso (κ : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J 𝒢 hU) (i : V₁' ≅ V₁)
    [NatTrans.IsMonoidal i.hom] :
    ∃ κ' : ComparedLabels R₁ R₂ K₁ K₂ V₁' V₂ J 𝒢 hU,
      (∀ {w p} (h : 𝒢 w p), κ'.label h =
        (κ.label h).precomp _ (isHomLift_pointColoursMap i.hom (op p))) ∧
      ∀ {V p : 𝒱} {d w : ℕ} {x} {h : 𝒢 w p} {h' : 𝒢 (w + d) (V ⊗ p)}, κ.Multiplies x h h' →
        κ'.Multiplies (x.precomp _ (isHomLift_pointColoursMap i.hom (op V))) h h' := by
  refine ⟨{
    label h := (κ.label h).precomp _ (isHomLift_pointColoursMap i.hom (op _))
    commutes h h' f := ?_
    step h h' _ _ _ ha₁ hb₁ _ _ _ ha₂ hb₂ c hc hc' :=
      commutes_join_precomp i ha₁ hb₁ hc hc' fun ha hb => κ.step h h' ha hb ha₂ hb₂ },
    fun h => rfl, fun H _ _ _ ha₁ hb₁ _ _ _ ha₂ hb₂ c hc hc' =>
      commutes_join_precomp i ha₁ hb₁ hc hc' fun ha hb => H ha hb ha₂ hb₂⟩
  have hφ (p : 𝒱) := isHomLift_pointColoursMap (K₁ := K₁) i.hom (op p)
  have h₁ : ((κ.label h').precomp _ (hφ _)).Commutes ((κ.label h').precomp _ (hφ _)) (𝟙 _) (𝟙 _) :=
    fun g => ((κ.label h').precomp _ (hφ _)).commutes g
  rw [ColourComparison.commutes_precomp_iff] at h₁ ⊢
  refine @Eq.mpr _ _ (congrArg₂ (ColourComparison.Commutes _ (κ.label h))
    (((pointColoursMap K₁ i.hom).naturality f.op).trans (congrArg (· ≫ _)
      (Category.id_comp _).symm)) (Category.id_comp _).symm) ?_
  refine h₁.comp (κ.commutes h h' f) (s := 𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩))
    (t := 𝟙 (NewLabels.colour.obj ⟨0, Fin.elim0⟩)) ?_ (IsHomLift.id (K₂.obj_colour _)) ?_ ?_
      fun i => rfl
  · exact (Category.id_comp ((pointColoursMap K₁ i.hom).app _)).symm ▸ hφ _
  · exact K₁.isHomLift_map (Q := ⟨0, Fin.elim0⟩) _
  · exact K₂.isHomLift_map (Q := ⟨0, Fin.elim0⟩) _

end MainEquivalence.LabelWord

end
