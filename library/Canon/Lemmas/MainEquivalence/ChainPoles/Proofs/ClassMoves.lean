import Canon.Lemmas.MainEquivalence.ChainPoles.ChainMoves
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SectionMoves
import Canon.Lemmas.MainEquivalence.Hecke.RelativeClasses

/-!
# The moves of a chain and the class of its modification

A chain of bundles on a curve gives a modification of its last bundle.  If this has the class of a
loop at a moving point, then near this point the loop moves the last bundle of the chain to the
first.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.isChainMove`: the loop is a move.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.ChainPoint
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture allPunctured)
open MainEquivalence (IsChainMove start_le_off functionsTestHom_comp_eq)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

section Frames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {W : GlobalChain.{u, u + 1} X G} {C : ChainPoint.{u, u + 1} X G} {o : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj o} (y : CrossChain W ⟨o, C, e⟩)
  {d : GlobalCut W.operation} {n m : ChainNode C.operation} (hn : n ≤ m)
  (hm : m.support.Nonempty) (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ n))
  (hd' : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ m))

include hm in
/-- The bundles on discs map to those on the curve compatibly. -/
theorem restrict_comp_discToCut : (C.restrict hn).hom ≫ (discToCut y n hd).hom =
    (discToCut y m hd').hom := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (nodeToCut hd).hom)
    (y.naturality hn hm)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (restrict_nodeToCut hd _)

/-- **Points of a bundle on a disc** restrict to the punctured disc. -/
theorem exists_restricted {D : PuncturedDiscData X} {f : n.disc C.points ⟶ D}
    {f' : m.disc C.points ⟶ allPunctured D} (h : f'.map = f.map)
    {s : testScheme (functionsFunctor.obj D) ⟶ (C.torsor n).tot}
    (hs : s ≫ (C.torsor n).proj = functionsTestHom X f) :
    ∃ t : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ (C.torsor m).tot,
      t ≫ (C.torsor m).proj = functionsTestHom X f' ∧
        t ≫ (C.restrict hn).hom = functionsTestHom X (puncture D) ≫ s :=
  ⟨(C.restrict hn).isPullback.lift (functionsTestHom X (puncture D) ≫ s) (functionsTestHom X f')
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (functionsTestHom_comp_eq _ _
      (ChainNode.discHom C.disjoint hn) _ ((Category.comp_id _).trans
        (h.symm.trans (Category.id_comp _).symm))))),
    (C.restrict hn).isPullback.lift_snd _ _ _, (C.restrict hn).isPullback.lift_fst _ _ _⟩

/-- **Sections of a bundle on the curve over the disc at a point** are those of the bundles of the
chain on discs. -/
theorem exists_nodeFrames [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve Y.hom] {W : GlobalChain.{u, u + 1} Y G} {C : ChainPoint.{u, u + 1} Y G}
    {e : C.operation = ColourOperation.toFactorisation.obj o} (y : CrossChain W ⟨o, C, e⟩)
    {d : GlobalCut W.operation} {n m : ChainNode C.operation} (hn : n ≤ m)
    (hm : m.support.Nonempty) (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ n))
    (hd' : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ m))
    {x : testScheme W.algebra ⟶ Y} (σ : PointSection (W.cutBundle d.1 d.2) x)
    {f : n.disc C.points ⟶ pointDisc x} (hf : y.map ≫ f.map = 𝟙 _)
    {f' : m.disc C.points ⟶ allPunctured (pointDisc x)} (h : f'.map = f.map) :
    ∃ (s : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ (C.torsor n).tot)
      (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ (C.torsor m).tot)
      (u : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶
        (W.cutBundle d.1 d.2).torsor.tot),
      s ≫ (C.torsor n).proj = functionsTestHom Y f ∧ t ≫ (C.torsor m).proj = functionsTestHom Y f' ∧
        t ≫ (C.restrict hn).hom = functionsTestHom Y (puncture (pointDisc x)) ≫ s ∧
          t ≫ (discToCut y m hd').hom = u ∧
            u = functionsTestHom Y (puncture (pointDisc x)) ≫ σ.hom := by
  have h' : IsDiscToCurve (pointDisc x) (𝟙 _)
      (functionsTestHom Y f ≫ (y.restriction n).base ≫ nodeι W.points _) :=
    hf ▸ (y.restriction n).isDiscToCurve.functionsTestHom_comp f
  let s := (discToCut y n hd).isPullback.lift σ.hom (functionsTestHom Y f)
    (discToCurve_eq σ.isDiscToCurve h')
  have hs : s ≫ (C.torsor n).proj = functionsTestHom Y f := IsPullback.lift_snd _ _ _ _
  obtain ⟨t, ht, ht'⟩ := exists_restricted hn h hs
  refine ⟨s, t, _, hs, ht, ht', rfl, ?_⟩
  rw [← restrict_comp_discToCut y hn hm hd hd', ← Category.assoc, ht', Category.assoc]
  exact congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)

end Frames

/-- **The frame of the modified bundle** that a loop moves to that of the given one. -/
theorem FramedPoint.HasClass.exists_frame {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {P : BunPoint X (hopfGroup k H)} {F : FramedPoint P}
    {I : Type u} [Fintype I] {y : I → (testScheme P.algebra ⟶ X)} {A : CommAlgCat.{u} k}
    {M : Modification A y P.torsor} {l : LoopGroup k H A}
    (hM : F.HasClass M (loopTorsorClass k H A l)) :
    ∃ (τ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) (movedPoint F.point M.map))
      (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
        (P.torsor.pullback (offToBase y M.map)).tot),
      t ≫ P.torsor.pullbackFst (offToBase y M.map) = F.band M.map ∧
      t ≫ M.off.hom = lift (functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫
        τ.hom) (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) l⁻¹) ≫ M.source.act := by
  obtain ⟨τ, t, ht, h⟩ := FramedPoint.hasClass_loopTorsorClass_iff_isMoved.1 hM
  refine ⟨τ, t, ht, Eq.symm ((congrArg (lift · _ ≫ M.source.act) h).trans ?_)⟩
  refine (lift_discLoop_mul F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) _ l l⁻¹).trans ?_
  rw [mul_inv_cancel]
  exact lift_discLoop_one F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) _

/-- The frame of a bundle that is the last one of a chain, on the discs of the chain. -/
theorem FramedPoint.exists_lastFrames {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {W : GlobalChain.{u, u + 1} X (hopfGroup k H)} {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {o : ColourOperation.{u + 1}} {e : C.operation = ColourOperation.toFactorisation.obj o}
    (y : CrossChain W ⟨o, C, e⟩) {d : GlobalCut W.operation} {n m : ChainNode C.operation}
    (hn : n ≤ m) (hm : m.support.Nonempty)
    (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ n))
    (hd' : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ m)) {P : BunPoint X (hopfGroup k H)}
    (F : FramedPoint P) (q : P ⟶ W.cutBundle d.1 d.2) {φ : P.algebra ⟶ W.algebra}
    (hφ : BunPoint.Hom.map q = φ)
    {f : n.disc C.points ⟶ pointDisc (movedPoint F.point φ.hom)} (hf : y.map ≫ f.map = 𝟙 _)
    {f' : m.disc C.points ⟶ allPunctured (pointDisc (movedPoint F.point φ.hom))}
    (h : f'.map = f.map) :
    ∃ (s : testScheme (functionsFunctor.obj (pointDisc (movedPoint F.point φ.hom))) ⟶
        (C.torsor n).tot)
      (t : testScheme (functionsFunctor.obj
        (allPunctured (pointDisc (movedPoint F.point φ.hom)))) ⟶ (C.torsor m).tot)
      (u : testScheme (functionsFunctor.obj
        (allPunctured (pointDisc (movedPoint F.point φ.hom)))) ⟶ (W.cutBundle d.1 d.2).torsor.tot),
      s ≫ (C.torsor n).proj = functionsTestHom X f ∧ t ≫ (C.torsor m).proj = functionsTestHom X f' ∧
        t ≫ (C.restrict hn).hom =
          functionsTestHom X (puncture (pointDisc (movedPoint F.point φ.hom))) ≫ s ∧
        t ≫ (discToCut y m hd').hom = u ∧ u ≫ q.torsor.hom = F.band φ.hom := by
  subst hφ
  obtain ⟨s, t, u, hs, ht, h₁, h₂, rfl⟩ := exists_nodeFrames y hn hm hd hd'
    (F.frame.map q rfl) hf h
  exact ⟨s, t, _, hs, ht, h₁, h₂, (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (F.frame.map_hom q rfl))⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V W U : GlobalChain.{u, u + 1} X (hopfGroup k H)} {I : Type u} [Fintype I]
  {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U} [IsIso f.map]
  {d d' : GlobalCut W.operation} {c : GlobalCut V.operation} {N : GlobalNode U.operation}
  {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {φ : (V.cutBundle c.1 c.2).algebra ⟶ W.algebra} {hφ : φ ≫ f.map = g.map}
  {x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x φ.hom j}
  {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {o : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj o} (y : CrossChain W ⟨o, C, e⟩)
  (hC : (colour C.operation).isHecke = true)
  (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ ((startNode hC).around Set.univ)))
  (hd' : d'.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ ((endNode hC).around Set.univ)))
  (hU : N.lift f.operation ≤
    y.operation.lift (ColourChain.node ⟨o, C, e⟩ ((endNode hC).offPoints Set.univ)))
  (hl : (Set.univ : Set (FactorisationOperation.Label C.operation)).Nonempty)

include hd hd' hU hl in
/-- **The loop of the class of a modification moves the last bundle of the chain to the first** near
the point. -/
theorem FramedPoint.HasClass.isChainMove {F : FramedPoint (V.cutBundle c.1 c.2)}
    {l : LoopGroup k H W.algebra}
    (hM : F.HasClass (bottomModification f g d c N h₁ h₂ φ hφ x hN) (loopTorsorClass k H _ l))
    {c₁ : GlobalCut U.operation} {hf : d'.1 ≤ c₁.1.lift f.operation}
    {hg : c.1 ≤ c₁.1.lift g.operation} (hc₁ : c₁.1 ≤ N)
    {q : V.cutBundle c.1 c.2 ⟶ W.cutBundle d'.1 d'.2}
    (hq : q ≫ GlobalChain.cutMap f hf = GlobalChain.cutMap g hg) (hqφ : BunPoint.Hom.map q = φ)
    {ψ : C.algebra ⟶ W.algebra} (hψ : y.map ≫ ψ = 𝟙 _)
    {D : ((startNode hC).around Set.univ).disc C.points ⟶ pointDisc (movedPoint F.point φ.hom)}
    (hD : D.map = ψ)
    {D' : ((endNode hC).offPoints Set.univ).disc C.points ⟶
      allPunctured (pointDisc (movedPoint F.point φ.hom))} (hD' : D'.map = ψ) :
    IsChainMove C (D := pointDisc (movedPoint F.point φ.hom)) ψ
      (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) l) := by
  have h₃ : d'.1 ≤ N.lift f.operation := hf.trans (GlobalNode.lift_monotone _ hc₁)
  obtain ⟨τ, t, ht, hτ⟩ : ∃ (τ : PointSection (W.cutBundle d.1 d.2)
        (movedPoint (A := W.algebra) F.point φ.hom))
      (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc
        (movedPoint (A := W.algebra) F.point φ.hom)))) ⟶
          ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x φ.hom)).tot),
      t ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst (offToBase x φ.hom) = F.band φ.hom ∧
      t ≫ (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom =
        lift (functionsTestHom X (puncture (pointDisc
          (movedPoint (A := W.algebra) F.point φ.hom))) ≫ τ.hom)
            (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) l⁻¹) ≫
              (W.cutBundle d.1 d.2).torsor.act := hM.exists_frame
  have hm : ((endNode hC).offPoints Set.univ).support.Nonempty := hl
  have hψ' : y.map ≫ D.map = 𝟙 _ := hD.symm ▸ hψ
  obtain ⟨s₀, t₀, u₀, hs₀, ht₀, h₀, hu₀, hu₀'⟩ := exists_nodeFrames y (start_le_off hC) hm hd
    (h₂.trans hU) τ hψ' (hD'.trans hD.symm)
  obtain ⟨s₁, t₁, u₁, hs₁, ht₁, h₁', hu₁, hu₁'⟩ := F.exists_lastFrames y
    ((endNode hC).around_le_offPoints Set.univ) hm hd' (h₃.trans hU) q hqφ (f := D) hψ'
    (hD'.trans hD.symm)
  have key := lift_act_of_off (h₁ := h₁) (h₂ := h₂) (hφ := hφ) h₃ y hU
    (sourceMap_comp_torsor hq hc₁ h₁ h₃) ht₀ ht₁ t hu₀
    (hτ.trans (congrArg (lift · _ ≫ _) hu₀'.symm)) hu₁ (ht.trans hu₁'.symm)
  refine ⟨hC, D, D', hD, hD', s₀, s₁, t₀, t₁, ⟨hs₀, hs₁, ht₀, ht₁⟩, h₀, h₁', ?_⟩
  refine (congrArg (lift · _ ≫ _) key.symm).trans
    ((lift_discLoop_mul F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) t₀ l⁻¹ l).trans ?_)
  rw [inv_mul_cancel]
  exact lift_discLoop_one F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) t₀

end SatakeTheory.MainEquivalence

end
