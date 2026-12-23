import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainRoots

/-!
# Maps of chains of one step with roots

A map of chains of bundles with roots in which one colour acts is a map of the modifications with
maps of the roots at both ends, and it is determined by the map of operations and the maps of roots.

## Main results

* `SatakeTheory.MainEquivalence.exists_rootedHom_of_pointHom`: maps from those of the modifications.
* `SatakeTheory.MainEquivalence.rootedHom_ext`: they are determined by the maps of roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι] {L : StackLine (bunStack X (hopfGroup k H))}
  {A B : RootedGlobalChain.{u, u + 1} L}
  {l : ι → Fin B.chain.operation.tgt.size}
  {l' : ι → Fin A.chain.operation.tgt.size} {D E : GlobalCut A.chain.operation}
  {M : GlobalNode A.chain.operation}
  {d e : GlobalCut B.chain.operation} {N : GlobalNode B.chain.operation}

/-- **Maps of chains with roots** by which one colour acts, from maps of their modifications and of
the roots at both ends. -/
theorem exists_rootedHom_of_pointHom (h : IsStep l) (o : A.chain.operation ⟶ B.chain.operation)
    (hd : d = GlobalCut.start B.chain.operation) (he : e = finish B.chain.operation)
    (hN : N = offNode l) (hD : D = d.lift o) (hE : E = e.lift o) (hM : M = N.lift o)
    {hDM : D.1 ≤ M} {hEM : E.1 ≤ M} {hlM : M.punctured ⊆ Set.range l'} {hdN : d.1 ≤ N}
    {heN : e.1 ≤ N} {hlN : N.punctured ⊆ Set.range l}
    (m : chainPoint hDM hEM hlM ⟶ chainPoint hdN heN hlN)
    (hp : ∀ i, B.chain.points i =
      testHom (HeckePoint.Hom.map m) ≫ A.chain.points (ModuleOperation.labelMap o i))
    (hl : ∀ i, l' i = ModuleOperation.labelMap o (l i))
    {u₀ : A.rootPoint D ⟶ B.rootPoint d} {u₁ : A.rootPoint E ⟶ B.rootPoint e}
    (h₀ : u₀.point = (heckeSource X (hopfGroup k H) ι).map m)
    (h₁ : u₁.point = (heckeModified X (hopfGroup k H) ι).map m) :
    ∃ f : RootedGlobalChain.Hom A B, f.chain.operation = o ∧
      (∀ e, f.root (D := D) (c := d) e = u₀) ∧ ∀ e', f.root (D := E) (c := e) e' = u₁ := by
  obtain ⟨f, rfl, hf⟩ := exists_chainHom_of_pointHom h o hd he hN hD hE hM m hp
  have hm := hf hD.le hE.le hM.le hl
  subst hd he hD hE
  obtain ⟨u, rfl, rfl⟩ := exists_family_of_two (α := GlobalCut B.chain.operation)
    (s := GlobalCut.start B.chain.operation) (f := finish B.chain.operation)
    (P := fun c => A.rootPoint (c.lift f.operation) ⟶ B.rootPoint c) h.eq_start_or_eq_finish
    h.finish_ne_start u₀ u₁
  have hu : ∀ c, (u c).point = GlobalChain.cutMap f le_rfl := fun c => by
    rcases h.eq_start_or_eq_finish c with rfl | rfl
    · rw [h₀, ← hm]
      rfl
    · rw [h₁, ← hm]
      rfl
  refine ⟨⟨f, fun {D c} hc => Eq.rec (motive := fun D _ => A.rootPoint D ⟶ B.rootPoint c) (u c)
    hc.symm, fun {D c} hc => ?_⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  subst hc
  exact hu c

omit [Fintype ι] in
/-- They are determined by those of the roots at one end. -/
theorem rootedHom_ext {f g : RootedGlobalChain.Hom A B} (h : IsStep l)
    (ho : f.chain.operation = g.chain.operation)
    (hd : d = GlobalCut.start B.chain.operation) (he : e = finish B.chain.operation)
    (hD : D = d.lift f.chain.operation) (hD' : D = d.lift g.chain.operation)
    (hE : E = e.lift f.chain.operation) (hE' : E = e.lift g.chain.operation)
    (h₀ : f.root hD = g.root hD') (h₁ : f.root hE = g.root hE') : f = g := by
  have hc : f.chain = g.chain := chainHom_ext_cut ho (congrArg Subtype.val hD).le
    (congrArg Subtype.val hD').le ((f.root_point hD).symm.trans
      ((congrArg SquareRootPoint.Hom.point h₀).trans (g.root_point hD')))
  refine RootedGlobalChain.Hom.ext' hc fun {D' c} e₁ e₂ => ?_
  subst hd he
  rcases h.eq_start_or_eq_finish c with rfl | rfl
  · obtain rfl := e₁.trans hD.symm
    exact congrArg SquareRootPoint.Hom.root h₀
  · obtain rfl := e₁.trans hE.symm
    exact congrArg SquareRootPoint.Hom.root h₁

end SatakeTheory.MainEquivalence

end
