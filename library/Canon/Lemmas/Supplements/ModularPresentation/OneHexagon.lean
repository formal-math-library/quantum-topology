/-
The relations of the anomaly-free modular presentation without the second hexagon do not present
a bicategory whose circle is braided.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.HexagonWitness.Witness

/-!
# The second hexagon is needed in the anomaly-free modular presentation

The anomaly-free modular presentation `O` consists of the relations of the modular presentation,
which has one hexagon equation, of Anomaly-freeness and of the second hexagon equation.  The
list `anomalyFreeModularPresentation false` leaves the second hexagon out.
It does not follow from the others, so the free bicategory on that list is not equivalent,
by its generators, to any bicategory in which these satisfy the second hexagon, such as the oriented
bordism bicategory.

* `Supplements.exists_oneHexagon_model_secondHexagon_ne`: a model of that list in which
  the second hexagon fails.
* `Supplements.not_isBiequivalence_of_secondHexagon`: no model of it that satisfies the second
  hexagon fulfils the biequivalence criterion.
* `Supplements.not_isBiequivalence_oneHexagonModel`: so no model of `O` does, when it is read as
  a model of that list.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace Supplements

open RibbonGen₁ RibbonGen₂ ParagraphCalculus BordismPresentation

/-- Every relation of the ribbon presentation, with its one hexagon, holds for data which satisfy
the equations of a ribbon object other than the second hexagon. -/
theorem forall_relations_false {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    (h₁ : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)
    (h₂ : Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
      D.rightUnit)
    (h₃ : BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid)
    (h₄ : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (h₅ : D.unit ◁ D.twist.hom = 𝟙 _) (h₆ : D.RigidityLaw) (h₇ : D.RibbonLaw)
    (h₈ : D.BiadjointLaw) (h₉ : D.PivotalityLaw) :
    (relations.{u} false).Forall (HoldsFor D) := by
  have hrel : relations.{u} false =
      inversePair alpha alphaInv ++ inversePair lam lamInv ++ inversePair rho rhoInv ++
        inversePair beta betaInv ++ inversePair theta thetaInv ++
        [⟨_, _, _, _, pentagonLeftPara, pentagonRightPara⟩,
          ⟨_, _, _, _, triangleLeftPara, triangleRightPara⟩,
          ⟨_, _, _, _, hexagonLeftPara, hexagonRightPara⟩,
          ⟨_, _, _, _, balanceLeftPara, balanceRightPara⟩,
          ⟨_, _, _, _, Paragraph.whiskerRight (.ofGen theta) RibbonGen₁.u, .idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorLeftPara frobeniusatorLeftInvPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorLeftInvPara frobeniusatorLeftPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorRightPara frobeniusatorRightInvPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorRightInvPara frobeniusatorRightPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _,
            Paragraph.whiskerLeft (e.comp m) (Paragraph.tensor (.ofGen theta) (.idCell (one A))),
            Paragraph.whiskerLeft (e.comp m)
              (Paragraph.tensor (.idCell (one A)) (.ofGen theta))⟩] ++
        zigzags m Δ eta epsilon ++ zigzags RibbonGen₁.u e nu mu ++
        zigzags Δ m epsilonDagger etaDagger ++ zigzags e RibbonGen₁.u muDagger nuDagger ++
        [⟨A, A, one A, one A, bubble muLoop (.idCell (one A)), .idCell (one A)⟩,
          ⟨A, A, one A, one A, bubble (.idCell (one A)) muLoop, .idCell (one A)⟩] :=
    rfl
  rw [hrel]
  simp only [List.forall_append, forall_zigzags_iff]
  simp only [inversePair, List.Forall, HoldsFor]
  have hw := dataValue_twistUnit.{w, v, u₁, u} D
  have hfl := dataValue_frobeniusatorLeft.{w, v, u₁, u} D
  have hfr := dataValue_frobeniusatorRight.{w, v, u₁, u} D
  have hr := dataValue_ribbon.{w, v, u₁, u} D
  have hmu : dataValue D RibbonGen₂.muLoop.{u} = D.muDagger ≫ D.mu := rfl
  unfold ModularObjectData.RigidityLaw at h₆
  unfold ModularObjectData.RibbonLaw at h₇
  unfold ModularObjectData.BiadjointLaw at h₈
  unfold ModularObjectData.PivotalityLaw at h₉
  simp only [dataValue_pentagon_iff, dataValue_triangle_iff, dataValue_hexagon_iff,
    dataValue_balance_iff, dataValue_bubble, hmu, evalParagraph_seq, hw,
    hfl.1, hfl.2, hfr.1, hfr.2, hr.1, hr.2, evalParagraph_idCell]
  have inv : ∀ {a b : N.carrier} {f g : a ⟶ b} (e : f ≅ g),
      e.hom ≫ e.inv = 𝟙 f ∧ e.inv ≫ e.hom = 𝟙 g := fun e => ⟨e.hom_inv_id, e.inv_hom_id⟩
  have := inv D.assoc
  have := inv D.leftUnit
  have := inv D.rightUnit
  have := inv D.braid
  have := inv D.twist
  tauto

/-- The other relations do not give the second hexagon: it fails in a model in which all of them
hold. -/
theorem exists_oneHexagon_model_secondHexagon_ne :
    ∃ (N : SymMonBicat.{1, 1, 2}) (φ : (anomalyFreeModularPresentation.{u} false).Model N),
      φ.paragraph secondHexagonLeftPara ≠ φ.paragraph secondHexagonRightPara := by
  obtain ⟨N, D, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h⟩ :=
    HexagonWitness.exists_laws_and_not_hexagonLaw'
  refine ⟨N, { obj := fun _ => D.obj, hom := dataHom D, hom₂ := dataHom₂ D, rel_eq := ?_ },
    fun e => h ((dataValue_hexagon'_iff D).1 e)⟩
  have hrel := List.forall_iff_forall_mem.1
    (forall_relations_false D h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉)
  rintro a b f g p q (hx | ⟨⟨⟩, -⟩ | (hx | hx) | hx)
  · exact hrel _ hx
  · cases hx
    exact (dataValue_bubble D _ _).trans h₁₀.1
  · cases hx
    exact (dataValue_bubble D _ _).trans h₁₀.2
  · cases hx
    exact (dataValue_anomaly D).trans h₁₁

/-- A model of the relations with one hexagon which satisfies the second hexagon as well does not
fulfil the biequivalence criterion: its comparison homomorphism from the free bicategory takes two
different 2-morphisms to one.  So the relations with one hexagon do not present, by the bordisms
which the generators stand for, the oriented bordism bicategory. -/
theorem not_isBiequivalence_of_secondHexagon {N : SymMonBicat.{w, v, u₁}}
    (φ : (anomalyFreeModularPresentation.{u} false).Model N)
    (h : φ.paragraph secondHexagonLeftPara = φ.paragraph secondHexagonRightPara) :
    ¬ φ.IsBiequivalence := by
  intro hφ
  obtain ⟨N', ψ, hψ⟩ := exists_oneHexagon_model_secondHexagon_ne.{u}
  exact hψ (ψ.eq_of_freeRel
    (((anomalyFreeModularPresentation false).tautModel_paragraph_eq_iff _ _ _ _).1
      (hφ.2.2.2 _ _ |>.1 h _ (anomalyFreeModularPresentation false).freeModel)))

/-- A model of the anomaly-free modular presentation, read as a model of its relations other than
the second hexagon. -/
def oneHexagonModel {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{u}.Model N) :
    (anomalyFreeModularPresentation.{u} false).Model N where
  obj := φ.obj
  hom := φ.hom
  hom₂ := φ.hom₂
  rel_eq p q h := φ.rel_eq p q (h.imp_right (.imp_left fun h => absurd h.1 Bool.false_ne_true))

/-- With only one hexagon, the presentation of the oriented bordism bicategory fails: no
model of the anomaly-free modular presentation, and so not the one by standard bordisms, makes its
bicategory the free one on the relations with one hexagon. -/
theorem not_isBiequivalence_oneHexagonModel {N : SymMonBicat.{w, v, u₁}}
    (φ : anomalyFreeModularPresentation.{u}.Model N) : ¬ (oneHexagonModel φ).IsBiequivalence :=
  not_isBiequivalence_of_secondHexagon _ (φ.rel_eq _ _ (.inr (.inl ⟨rfl, rfl⟩)))

end Supplements
