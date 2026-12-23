import Canon.Lemmas.SatakeTheory.Existence.FamilyTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves

/-!
# Transport to one colour of a tuple

In a family of all sheaves on spaces over the operations, transport along an operator that selects
one colour of a tuple forgets the sheaves at the others.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.exists_valueAt_comp`: sections that descend to those at a position.
* `SatakeTheory.SelectsPosition.exists_colourSheaf_comp`: transport to one colour.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.MarkedPair LanglandsSpectral LanglandsStatement
  LanglandsTheory
open LanglandsTheory.Sections (positionBase toParts)

noncomputable section

namespace SatakeTheory

section Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}
  {r : Fin (π.obj (σ₀.obj 0)).card}

variable (ω σ₀ r) in
/-- The points at one position are those at the positions of a family with one member. -/
theorem isIso_toRegion : IsIso (toRegion ω σ₀ (fun _ : PUnit.{1} => r) ⟨⟩) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ?_
  obtain ⟨h₁, h₂⟩ := toRegion_bijective ω σ₀ (Function.injective_of_subsingleton
    fun _ : PUnit.{1} => r) d
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (h₁ (a₁ := ⟨⟨⟨⟩⟩, x⟩) (a₂ := ⟨⟨⟨⟩⟩, y⟩) hxy)).2
  · obtain ⟨⟨_, x⟩, hx⟩ := h₂ z
    exact ⟨x, hx⟩

/-- **Sections that descend to those at a position** are the values at this position. -/
theorem exists_valueAt_comp (hp : InnerFibration p) {u : K ⟶ B ⊗ NFin.{w}}
    {g : K ⟶ (positionRegion ω σ₀ fun _ : PUnit.{1} => r : SSet.{w})}
    (hd : Descends p ((positionRegion ω σ₀ fun _ : PUnit.{1} => r).ι ≫ vertexBase ω β σ₀) g)
    (hg : (g ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r).ι) ≫ vertexBase ω β σ₀ = u) :
    ∃ G : sectionsOver p (positionBase ω β σ₀ r) ⟶ sectionsOver p u,
      InfinityCat.IsEquivalence G ∧ valueAt ω β p σ₀ r ≫ G = restriction p _ hg := by
  have := isIso_toRegion ω σ₀ r
  let j := inv (toRegion ω σ₀ (fun _ : PUnit.{1} => r) ⟨⟩)
  have hj : j ≫ toParts ω σ₀ r = Subcomplex.ι _ :=
    (IsIso.inv_comp_eq _).2 (toRegion_ι ω σ₀ (fun _ : PUnit.{1} => r) ⟨⟩).symm
  have hb : j ≫ positionBase ω β σ₀ r = Subcomplex.ι _ ≫ vertexBase ω β σ₀ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ vertexBase ω β σ₀) hj)
  subst hg
  have hi : (g ≫ j) ≫ toParts ω σ₀ r = g ≫ Subcomplex.ι _ := by rw [Category.assoc, hj]
  have hu : (g ≫ j) ≫ positionBase ω β σ₀ r = (g ≫ Subcomplex.ι _) ≫ vertexBase ω β σ₀ := by
    rw [Category.assoc, hb, Category.assoc]
  refine ⟨restriction p (g ≫ j) hu, (descends_iff_isEquivalence hu).1
    ((descends_of_isIso hp j).comp (hb ▸ hd)), ?_⟩
  rw [valueAt, restriction_comp]
  simp only [hi]

end Sections

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : leftFibrations (lift ω a)) {σ₀ : ComposableArrows O 0}
  {r : Fin (π.obj (σ₀.obj 0)).card} {u : K ⟶ DGAlgebra k ⊗ NFin.{u + 1}}

/-- Sheaves that descend to those at a position are the sheaves at this position. -/
theorem exists_positionSheaf_comp
    {g : K ⟶ (positionRegion (pullback.fst a (toAnimated k) ≫ ω) σ₀ fun _ : PUnit.{1} => r :
      SSet.{u + 1})}
    (hd : Descends (moduleFamilyProj k) ((positionRegion _ σ₀ fun _ : PUnit.{1} => r).ι ≫
      vertexBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) σ₀) g)
    (hg : (g ≫ (positionRegion _ σ₀ fun _ : PUnit.{1} => r).ι) ≫
      vertexBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) σ₀ = u) :
    ∃ G : (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}) ⟶
        sectionsOver (moduleFamilyProj k) u,
      InfinityCat.IsEquivalence G ∧
        positionSheaf hW σ₀ r ≫ G = restriction (moduleFamilyProj k) _ hg := by
  have hm := innerFibration_moduleFamilyProj k
  obtain ⟨G, hG, hv⟩ := exists_valueAt_comp hm hd hg
  have := Prestack.quasicategory_qcoh (positionPrestack hW σ₀ r)
  have := hG.1
  exact ⟨ofPositionSheaf hW r ≫ G, (InfinityCat.isEquivalence_of_isIso _).comp hG, by
    rw [positionSheaf_ofPositionSheaf_assoc, hv]⟩

end Sheaves

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Y.index.card}

/-- **Transport along an operator that selects a colour** is the sheaf at this colour, up to an
equivalence. -/
theorem SelectsPosition.exists_colourSheaf_comp
    (h : SelectsPosition FactorisationOperad.toFinPtd f r)
    (hlow : LiftsAlongParts (π := FactorisationOperad.toFinPtd) (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (ComposableArrows.mk₁ f))
    (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    {T : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z)}
    (hT : IsAssociatedFunctor (sheafFamily.proj ω a) (nerve.edgeMk f) T) :
    ∃ E : (Prestack.QCoh (colourPrestack hV Y r) : SSet.{u + 1}) ⟶
        fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z),
      InfinityCat.IsEquivalence E ∧ AreNaturallyEquivalent T (colourSheaf hV Y r ≫ E) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : InnerFibration (correspondenceFamily.proj (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
      inferInstanceAs (InnerFibration (sheafFamily.proj ω a))
  obtain ⟨g, hg, hd, ht⟩ := h.exists_restriction (leftFibrations_dgLift hV) hlow hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) hq
  obtain ⟨G, hG, hv⟩ := exists_positionSheaf_comp (π := FactorisationOperad.toFinPtd) hV
    (σ₀ := .mk₀ Y) (r := r) hd hg
  have hj := isEquivalence_toFibre_sheafFamily ω a Z
  have hQ : ∀ σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0,
      Quasicategory (tupleFibre (π := FactorisationOperad.toFinPtd)
        (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
          σ₀) := quasicategory_fibre (sheafFamily.proj ω a)
  have : Quasicategory (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z) : SSet.{u + 1}) := hQ _
  refine ⟨G ≫ toFibre _ _ _ _, hG.comp hj, ?_⟩
  have e : colourSheaf hV Y r ≫ G ≫ toFibre _ _ _ (nerveEquiv.symm Z) =
      fromFibre Y ≫ restriction (moduleFamilyProj k) _ hg ≫ toFibre _ _ _ _ :=
    (Category.assoc _ _ _).trans (congrArg (fromFibre Y ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toFibre _ _ _ _) hv)))
  exact e ▸ ((fromFibre_toFibre (ω := ω) (a := a) Y).symm.comp_right T).trans
    ((ht T hT).comp_left (fromFibre Y))

end SatakeTheory

end
