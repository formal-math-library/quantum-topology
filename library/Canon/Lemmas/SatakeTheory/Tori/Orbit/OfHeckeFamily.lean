import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PlainFibres

/-!
# The embeddings of a family of modules by an orbit

A family over the operad of Hecke actions gives a family of plain modules, without scalars.  The
embedding of this part by the orbit of a module exists as soon as its fibres are products of colours
and modules and, over the objects of the Hecke operators, acting on the module has a right adjoint.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.nonempty_orbitEmbedding_plainPart`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {A R : SSet.{w + 1}} {Q : A ⟶ nerve HeckeActionOperad.{w + 1}}
  {r : R ⟶ nerve FactorisationOperad.{w + 1}} {cA : A ⟶ R}

/-- **The orbits of a module of a family over the operad of Hecke actions**: an embedding exists
when the fibres are products and each functor `V ↦ V · y` has a right adjoint. -/
theorem nonempty_orbitEmbedding_plainPart (hQ : IsCoCartesianFibration Q)
    (hr : IsCoCartesianFibration r) (hc : cA ≫ r = Q ≫ nerveMap algebraPart)
    (hcc : ∀ e, IsCoCartesianEdge Q e → IsCoCartesianEdge r (cA.app _ e))
    (hid : ∀ {Y : HeckeActionOperad.{w + 1}} {n : ℕ} (f : Y ⟶ moduleObject n),
      Y.scalars.card = 0 → (∀ a, f.act a = none) → Function.Bijective f.label →
        IdentifiesFibre hc f)
    (hR : ∀ X : LabelledOperator.{w + 1},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w + 1}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w + 1}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    (hadj : ∀ (m : ℕ) (y : (fibre Q (nerveEquiv.symm (moduleObject 0)) : SSet.{w + 1}) _⦋0⦌)
      (s : (fibre r (nerveEquiv.symm (heckeObject m).points) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm (heckeObject m)))
      (F : (fibre Q (nerveEquiv.symm (heckeObject m)) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm (moduleObject 0)))
      (T : (fibre Q (nerveEquiv.symm (heckeObject m)) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm (moduleObject (m + 1)))),
      IsAssociatedFunctor Q (nerve.edgeMk (ModuleFibre.forgetColours (heckeObject m).points 0)) F →
      IsAssociatedFunctor Q (nerve.edgeMk (heckeMap m)) T →
      AreNaturallyEquivalentOver r (s ≫ (fibre Q _).ι ≫ cA) (fibre r _).ι →
      AreNaturallyEquivalent (s ≫ F) (SSet.const y) →
      ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _) (G : (⟨_, h₂⟩ : SSet.QCat.{w + 1}) ⟶ ⟨_, h₁⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (s ≫ T)) G))
    (y : (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke.{w + 1}))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w + 1}) _⦋0⦌) :
    Nonempty (OrbitEmbedding (pullback.snd Q (nerveMap PlainOperator.toHecke.{w + 1})) r
      (pullback.fst _ _ ≫ cA) y) := by
  have sq := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke.{w + 1})
  have hv : ∀ X : PlainOperator.{w + 1}, (nerveMap PlainOperator.toHecke).app (op ⦋0⦌)
    (nerveEquiv.symm X) = nerveEquiv.symm (PlainOperator.toHecke.obj X) :=
    fun X => ComposableArrows.ext₀ rfl
  have hcol : (pullback.fst Q (nerveMap PlainOperator.toHecke.{w + 1}) ≫ cA) ≫ r =
      pullback.snd Q (nerveMap PlainOperator.toHecke.{w + 1}) ≫ nerveMap PlainOperator.colours := by
    rw [Category.assoc, hc, sq.w_assoc]
    rfl
  refine nonempty_orbitEmbedding (.of_isPullback sq hQ) hr hcol
    (fun e he => hcc _ (hQ.isCoCartesianEdge_app_of_isPullback sq he))
    (fun f hact hl => exists_value_of_identifiesFibre f (hid _ rfl hact hl) hcol)
    hR y fun m s F T hF hT hs hsF => ?_
  have key : ∀ (P : FactorisationOperad.{w + 1}) (_ : P = (heckeObject m).points)
      (f : (⟨P, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w + 1}) ⟶ moduleObject (m + 1))
      (_ : ∀ a, ∃ l, f.act a = some l ∧ ∀ i, (l i).val = i.val)
      (y : (fibre Q (nerveEquiv.symm (moduleObject 0)) : SSet.{w + 1}) _⦋0⦌)
      (s : (fibre r (nerveEquiv.symm P) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm ⟨P, MarkedFin.of 0, 0⟩))
      (F : (fibre Q (nerveEquiv.symm ⟨P, MarkedFin.of 0, 0⟩) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm (moduleObject 0)))
      (T : (fibre Q (nerveEquiv.symm ⟨P, MarkedFin.of 0, 0⟩) : SSet.{w + 1}) ⟶
        fibre Q (nerveEquiv.symm (moduleObject (m + 1)))),
      IsAssociatedFunctor Q (nerve.edgeMk (ModuleFibre.forgetColours P 0)) F →
      IsAssociatedFunctor Q (nerve.edgeMk f) T →
      AreNaturallyEquivalentOver r (s ≫ (fibre Q _).ι ≫ cA) (fibre r _).ι →
      AreNaturallyEquivalent (s ≫ F) (SSet.const y) →
      ∃ (h₁ : Quasicategory _) (h₂ : Quasicategory _)
        (G : (⟨_, h₂⟩ : SSet.QCat.{w + 1}) ⟶ ⟨_, h₁⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (s ≫ T)) G) := by
    rintro P rfl f hf
    obtain rfl : f = heckeMap m := hom_moduleObject_ext rfl (fun a => by
      obtain ⟨l, hl, h⟩ := hf a
      exact hl.trans (congrArg some (funext fun i => Fin.ext (h i))))
      (funext fun i => Fin.elim0 i) fun a a' _ _ => Subsingleton.elim (α := Fin 1) _ _
    exact hadj m
  let X : PlainOperator.{w + 1} := ⟨withModule ⟨FinPtd.of 0, Fin.elim0⟩ m, 0⟩
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq (hv X)
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq (hv (PlainOperator.moduleObject 0))
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq (hv (PlainOperator.moduleObject (m + 1)))
  obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hQ
    (nerve.edgeMk (ModuleFibre.forgetColours (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) 0))
  obtain ⟨T', hT'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hQ
    (nerve.edgeMk (actFirst ⟨FinPtd.of 0, Fin.elim0⟩ m))
  have := hQ.1
  have := quasicategory_fibre Q (nerveEquiv.symm (PlainOperator.toHecke.obj
    (PlainOperator.moduleObject.{w + 1} 0)))
  have := quasicategory_fibre Q (nerveEquiv.symm (PlainOperator.toHecke.obj
    (PlainOperator.moduleObject.{w + 1} (m + 1))))
  have hFF : AreNaturallyEquivalent (F ≫ e₁.hom) (e₀.hom ≫ F') :=
    areNaturallyEquivalent_baseChange hQ sq
      (PlainOperator.forgetColours.app (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) hF' hF he₀ he₁
  have hTT : AreNaturallyEquivalent (T ≫ e₂.hom) (e₀.hom ≫ T') :=
    areNaturallyEquivalent_baseChange hQ sq
      (show X ⟶ PlainOperator.moduleObject (m + 1) from actFirst ⟨FinPtd.of 0, Fin.elim0⟩ m)
      hT' hT he₀ he₂
  have hs' : (s ≫ e₀.hom) ≫ (fibre Q _).ι ≫ cA =
      s ≫ (fibre _ _).ι ≫ pullback.fst Q (nerveMap PlainOperator.toHecke.{w + 1}) ≫ cA := by
    rw [Category.assoc, ← Category.assoc e₀.hom, he₀, Category.assoc]
  have hy : AreNaturallyEquivalent ((s ≫ e₀.hom) ≫ F') (SSet.const (e₁.hom.app _ y)) := by
    have h := (hFF.symm.comp_left s).trans (hsF.comp_right e₁.hom)
    rw [const_comp] at h
    exact (Category.assoc s e₀.hom F').symm ▸ h
  obtain ⟨h₁, h₂, G, ⟨adj⟩⟩ := key _
    (congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl))
    (actFirst ⟨FinPtd.of 0, Fin.elim0⟩ m) (fun a => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨fun i => i, rfl, fun _ => rfl⟩)
    (e₁.hom.app _ y) (s ≫ e₀.hom) F' T' hF' hT' (hs' ▸ hs) hy
  have : Quasicategory (fibre r (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) :
    SSet.{w + 1}) := h₁
  have hN := quasicategory_of_iso e₂.symm
  exact ⟨h₁, hN, exists_rightAdjoint_of_equivalence (C := ⟨_, h₁⟩) (D := ⟨_, hN⟩)
    (C' := ⟨_, h₁⟩) (D' := ⟨_, h₂⟩) (ObjectProperty.homMk (s ≫ T)) adj
    (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk e₂.hom)
    (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso e₂.hom) (by
      have h : AreNaturallyEquivalent (s ≫ T ≫ e₂.hom) (s ≫ e₀.hom ≫ T') := hTT.comp_left s
      have h' : AreNaturallyEquivalent ((s ≫ T) ≫ e₂.hom) ((s ≫ e₀.hom) ≫ T') :=
        (Category.assoc s T e₂.hom).symm ▸ (Category.assoc s e₀.hom T').symm ▸ h
      exact (Category.id_comp ((s ≫ e₀.hom) ≫ T')).symm ▸ h')⟩

end SatakeTheory
