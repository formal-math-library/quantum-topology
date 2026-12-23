import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimCells

/-!
# Maps of homotopy colimits induced by strictly natural maps of diagrams

A family of based maps that commutes with the maps of all chains of two homotopy coherent
diagrams on a poset gives a based map of their homotopy colimits.
-/

noncomputable section

namespace Canon.LinkHomology.HomotopyCoherentDiagram

open scoped unitInterval

variable {P : Type} [PartialOrder P]

/-- A strictly natural family of based maps between homotopy coherent diagrams. -/
structure Hom (D E : HomotopyCoherentDiagram P) where
  /-- The map at an object. -/
  app : ∀ x, C(D.space x, E.space x)
  app_base : ∀ x, app x (D.base x) = E.base x
  natural : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I) p,
    E.map hc (t, app x p) = app y (D.map hc (t, p))

namespace Hom

variable {D E : HomotopyCoherentDiagram P} (f : Hom D E)

/-- The map of homotopy colimits. -/
def hocolimMap : C(D.Hocolim, E.Hocolim) where
  toFun := Quot.lift
    (Sum.elim (fun z => E.cellClass z.1 (z.2.1, f.app _ z.2.2))
      fun _ => Hocolim.basePoint E) (by
    rintro _ _ (⟨x, m, c, h₁, h₂, i, t, p, ht, rfl, rfl⟩ | ⟨C, i, t, p, ht, rfl, rfl⟩ |
      ⟨C, t, rfl, rfl⟩)
    · exact Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, f.app x p, ht, rfl, rfl⟩)
    · refine Eq.trans ?_ (congrArg (fun q => E.cellClass (C.drop i) (_, q)) (f.natural _ _ p))
      exact Quot.sound (.inr (.inl ⟨C, i, t, f.app _ p, ht, rfl, rfl⟩))
    · simp only [Sum.elim_inl, Sum.elim_inr, f.app_base]
      exact Quot.sound (.inr (.inr ⟨C, t, rfl, rfl⟩)))
  continuous_toFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨continuous_sigma fun C => (E.cellClass C).continuous.comp
      (continuous_fst.prodMk ((f.app _).continuous.comp continuous_snd)), continuous_const⟩)

/-- The induced map on a cell. -/
theorem hocolimMap_cellClass (C : ChainBelow P) (z : (Fin C.length → I) × D.space C.top) :
    f.hocolimMap (D.cellClass C z) = E.cellClass C (z.1, f.app _ z.2) :=
  rfl

end Hom

/-- A map out of a homotopy colimit is determined by its values on the cells and at the base
point. -/
theorem ext_cellClass {D : HomotopyCoherentDiagram P} {V : Sort*} {f g : D.Hocolim → V}
    (h : ∀ C z, f (D.cellClass C z) = g (D.cellClass C z))
    (h₀ : f (Hocolim.basePoint D) = g (Hocolim.basePoint D)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk w =>
    rcases w with ⟨C, z⟩ | u
    · exact h C z
    · exact h₀

end Canon.LinkHomology.HomotopyCoherentDiagram

end
