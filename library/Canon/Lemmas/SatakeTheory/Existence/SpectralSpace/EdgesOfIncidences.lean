import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.LanglandsTheory.RepresentationObject.MarkedDetermined
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.IncidenceSpectrum

/-!
# Edges of incidences over a constant operation

Every edge of incidences is coCartesian over the operations and algebras.  Over a constant operation
an incidence moves along every map of algebras, and this edge is coCartesian over the algebras.

## Main results

* `SatakeTheory.isCoCartesianEdge_incidence`: edges of incidences.
* `SatakeTheory.exists_edge_of_algebra`: incidences move along maps of algebras.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Every edge of incidences is coCartesian over the operations and algebras. -/
theorem isCoCartesianEdge_incidence (e : (operationIncidence X).left _⦋1⦌) :
    IsCoCartesianEdge ((operationIncidence X).hom ≫ (operationTuples X).hom) e := by
  have h : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [h]
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _).flip ?_
  have : IsIso (nerveToFull.{u, u + 1} (operationIncidenceProperty X)) :=
    ⟨fullToNerve.{u, u + 1} _, nerveToFull_fullToNerve _, fullToNerve_nerveToFull _⟩
  refine IsCoCartesianEdge.comp_of_app (p := nerveToFull.{u, u + 1} (operationIncidenceProperty X))
    (isCoCartesianEdge_of_isIso _ _) (isCoCartesianEdge_fullSubcomplex_ι_comp
      (nerveMap (CategoryOfElements.π (operationPairFunctor X))) _ _ ?_)
  exact CatTransfer.isCoCartesianEdge_of_leftFibrations (leftFibrations_nerveMap_π _) _

/-- An edge of a product that is constant in the first factor is coCartesian over the second. -/
theorem isCoCartesianEdge_snd_comp {A B C : SSet.{u}} [SSet.Quasicategory A] {r : B ⟶ C}
    {x : (A ⊗ B : SSet.{u}) _⦋1⦌} {a : A _⦋0⦌} (h₁ : x.1 = A.σ 0 a) (h₂ : IsCoCartesianEdge r x.2) :
    IsCoCartesianEdge (snd A B ≫ r) x := by
  have hA : SSet.InnerFibration (SSet.stdSimplex.isTerminalObj₀.from A) :=
    (SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 inferInstance
  intro n σ₀ τ w hσ
  obtain ⟨σ, hσ₁, -⟩ := isCoCartesianEdge_σ hA a n (σ₀ ≫ fst _ _)
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((congrArg Prod.fst hσ).trans h₁)
  obtain ⟨σ', hσ₂, hσr⟩ := h₂ n (σ₀ ≫ snd _ _) τ ((Category.assoc _ _ _).trans w)
    (congrArg Prod.snd hσ)
  refine ⟨lift σ σ', CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, ?_⟩
  · rw [Category.assoc, lift_fst, hσ₁]
  · rw [Category.assoc, lift_snd, hσ₂]
  · rw [lift_snd_assoc, hσr]

/-- An edge of incidences over a constant operation is coCartesian wherever its edge of algebras
is. -/
theorem isCoCartesianEdge_of_constant {e : (operationIncidence X).left _⦋1⦌}
    {ρ : (nerve FactorisationOperation.{u + 1} : SSet.{u + 1}) _⦋0⦌}
    (hρ : ((operationTuples X).hom ≫ fst _ _).app _ ((operationIncidence X).hom.app _ e) =
      (nerve FactorisationOperation.{u + 1}).σ 0 ρ) {C : SSet.{u + 1}} {r : animatedAlgebras k ⟶ C}
    (hr : IsCoCartesianEdge r ((incidenceAlgebras X).app _ e)) :
    IsCoCartesianEdge (incidenceAlgebras X ≫ r) e := by
  have h := (isCoCartesianEdge_incidence e).comp_of_app
    (q := snd (nerve FactorisationOperation.{u + 1}) (animatedAlgebras k) ≫ r)
    (isCoCartesianEdge_snd_comp hρ hr)
  simpa only [Category.assoc] using h

/-- **Incidences move along maps of algebras** over a constant operation. -/
theorem exists_edge_of_algebra (z : (operationIncidence X).left _⦋0⦌)
    {t : (animatedAlgebras k) _⦋0⦌} (ε : SSet.Edge ((incidenceAlgebras X).app _ z) t) :
    ∃ (z' : (operationIncidence X).left _⦋0⦌) (e : SSet.Edge z z'),
      (incidenceAlgebras X).app _ e.edge = ε.edge ∧
        ∃ ρ, ((operationTuples X).hom ≫ fst _ _).app _ ((operationIncidence X).hom.app _ e.edge) =
          (nerve FactorisationOperation.{u + 1}).σ 0 ρ := by
  let s := (operationIncidence X).hom.app _ z
  let ρ := ((operationTuples X).hom ≫ fst _ _).app _ s
  let q : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}) _⦋1⦌ :=
    ((nerve FactorisationOperation.{u + 1}).σ 0 ρ, ε.edge)
  have h₁ : ρ = (nerve FactorisationOperation.{u + 1}).δ 1
      ((nerve FactorisationOperation.{u + 1}).σ 0 ρ) :=
    (SSet.δ_comp_σ_succ_apply (i := 0) ρ).symm
  have h₂ : (operationTuples X).hom.app _ s =
      (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1}).δ 1 q :=
    Prod.ext h₁ ε.src_eq.symm
  have hq : (operationTuples X).hom.app _ s = vertexOf q 0 := h₂.trans (vertexOf_zero_one q).symm
  obtain ⟨b, ⟨hb, hb₀⟩, -⟩ := isDiscreteLeftFibration_nerveElements (reducedChains (k := k))
    (operationTupleFunctor X) 1 q s hq
  rw [vertexOf_zero_one] at hb₀
  obtain ⟨e, he, he₁⟩ := LanglandsTheory.MarkedDetermined.exists_incidenceEdge_of_degenerate b ρ
    (congrArg Prod.fst hb) z hb₀.symm
  refine ⟨_, SSet.Edge.mk e he₁ rfl, ?_, ρ, ?_⟩
  · exact (congrArg ((operationTuples.toAlgebras X).app _) he).trans (congrArg Prod.snd hb)
  · exact (congrArg (((operationTuples X).hom ≫ fst _ _).app _) he).trans (congrArg Prod.fst hb)

/-- An edge of a nerve with degenerate image is mapped to an identification. -/
theorem exists_map_homEquiv_eq_eqToHom {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {a b : (nerve C) _⦋0⦌} (ε : SSet.Edge a b) {ρ : (nerve D) _⦋0⦌}
    (h : (ε.edge : ComposableArrows C 1) ⋙ G = ((nerve D).σ 0 ρ : ComposableArrows D 1)) :
    ∃ h, G.map (nerve.homEquiv ε) = eqToHom h := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective ε
  obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective ρ
  rw [nerve.homEquiv_edgeMk]
  have e : ComposableArrows.mk₁ (G.map f) = ComposableArrows.mk₁ (𝟙 d) := by
    refine Eq.trans ?_ (h.trans (nerve.σ₀_mk₀_eq d))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨h₀, h₁, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 e
  exact ⟨h₀.trans h₁.symm, e.trans ((congrArg (eqToHom h₀ ≫ ·) (Category.id_comp _)).trans
    (eqToHom_trans _ _))⟩

/-- An edge over a constant operation keeps all labels. -/
theorem bijective_labelMap_of_constant {z z' : (operationIncidence X).left _⦋0⦌}
    (e : SSet.Edge z z') {ρ : (nerve FactorisationOperation.{u + 1} : SSet.{u + 1}) _⦋0⦌}
    (hρ : ((operationTuples X).hom ≫ fst _ _).app _ ((operationIncidence X).hom.app _ e.edge) =
      (nerve FactorisationOperation.{u + 1}).σ 0 ρ) :
    Function.Bijective (FactorisationOperation.labelMap (incidentMap e).1.1) := by
  have key : ∀ {ρ₀ ρ' : FactorisationOperation.{u + 1}} (h : ρ₀ = ρ'),
      Function.Bijective (FactorisationOperation.labelMap (eqToHom h)) := by
    rintro ρ _ rfl
    exact (Function.bijective_iff_has_inverse.2 ⟨id, fun i =>
      FactorisationOperation.labelMap_id i, fun i => FactorisationOperation.labelMap_id i⟩)
  obtain ⟨h, he⟩ := exists_map_homEquiv_eq_eqToHom ((operationIncidenceProperty X).ι ⋙
    CategoryOfElements.π (operationPairFunctor X) ⋙ CategoryTheory.Prod.fst _ _)
      (e.map (incidentChains X)) (ρ := ρ) (by
        refine Eq.trans ?_ hρ
        have h : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
          pullback.lift_fst _ _ _
        have hp := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 =>
          c ⋙ CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
            (ConcreteCategory.congr_hom (NatTrans.congr_app
            (pullback.condition (f := reducedChains (k := k))
              (g := nerveMap ((operationIncidenceProperty X).ι ⋙
                CategoryOfElements.π (operationPairFunctor X)))) (op ⦋1⦌)) e.edge)
        rw [← h] at hp
        exact hp.symm)
  exact (congrArg (fun f => Function.Bijective (FactorisationOperation.labelMap f)) he).mpr (key h)

end SatakeTheory
