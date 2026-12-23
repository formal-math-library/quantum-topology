import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.Lemmas.MainEquivalence.Hecke.PointFrames
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepOff
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc

/-!
# Sections of the two bundles of a modification on the disc

The first modification of a chain compares its first bundle with that of a part.  Let sections of
the two bundles on the disc at the moving point correspond under the modification up to a loop.
Then on each disc of the chain at this point the loop moves the one to the other.

## Main results

* `SatakeTheory.MainEquivalence.sourceMap_comp_torsor`: the map between the bundles of two parts.
* `SatakeTheory.MainEquivalence.exists_cutFrame`: sections at the point give sections on the discs.
* `SatakeTheory.MainEquivalence.exists_isMove_of_sections`: the move.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

section Parts

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V W U : GlobalChain.{u, u + 1} X G}

omit [IsProper X.hom] in
/-- Maps of bundles through a composite. -/
theorem comp_torsor_of_comp {P Q R : BunPoint X G} {q : P ⟶ Q} {t : Q ⟶ R} {p : P ⟶ R}
    (hq : q ≫ t = p) {Z : Over (Spec (CommRingCat.of k))} {z : Z ⟶ R.torsor.tot}
    {z' : Z ⟶ Q.torsor.tot} (h : z ≫ (BunPoint.Hom.torsor t).hom = z') {w : Z ⟶ P.torsor.tot}
    (h' : z ≫ (BunPoint.Hom.torsor p).hom = w) : z' ≫ (BunPoint.Hom.torsor q).hom = w := by
  subst hq
  exact (congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans h')

variable {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U}
  {d : GlobalCut W.operation} {c : GlobalCut V.operation} {c₁ : GlobalCut U.operation}
  {hd : d.1 ≤ c₁.1.lift f.operation} {hc : c.1 ≤ c₁.1.lift g.operation}

/-- **The map from the bundle of another part to that of the whole** is that at each node. -/
theorem sourceMap_comp_torsor {q : V.cutBundle c.1 c.2 ⟶ W.cutBundle d.1 d.2}
    (hq : q ≫ GlobalChain.cutMap f hd = GlobalChain.cutMap g hc)
    {N : GlobalNode U.operation} (h : c₁.1 ≤ N)
    (h₁ : c.1 ≤ N.lift g.operation) (h₂ : d.1 ≤ N.lift f.operation) :
    (sourceMap f d N h₂).hom ≫ (BunPoint.Hom.torsor q).hom = (sourceMap g c N h₁).hom := by
  have h₀ : c₁.1 ≤ N.lift (GlobalChain.Hom.id U).operation := h.trans N.lift_id.ge
  have key {W' : GlobalChain.{u, u + 1} X G} (e : GlobalChain.Hom W' U) {b : GlobalCut W'.operation}
      (hb : b.1 ≤ c₁.1.lift e.operation) (h' : b.1 ≤ N.lift e.operation) :
      (sourceMap (GlobalChain.Hom.id U) c₁ N h₀).hom ≫
        (BunPoint.Hom.torsor (GlobalChain.cutMap e hb)).hom = (sourceMap e b N h').hom :=
    (sourceMap_cutMap e (GlobalChain.Hom.id U) b c₁ hb N h₀
      (h'.trans_eq (congrArg (GlobalNode.lift · N) (Category.comp_id e.operation).symm))).trans
        (sourceMap_congr (Category.comp_id (X := W') (Y := U) e) _ _ _ _)
  exact comp_torsor_of_comp hq (key f hd h₂) (key g hc h₁)

end Parts

section Frames

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {W : GlobalChain.{u, u + 1} X G} {C : ChainPoint.{u, u + 1} X G} {τ : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj τ} (y : CrossChain W ⟨τ, C, e⟩)
  {d : GlobalCut W.operation} {x : testScheme W.algebra ⟶ X}
  (σ : PointSection (W.cutBundle d.1 d.2) x) {n : ChainNode C.operation}
  (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ n))

/-- A section of a bundle of a chain at a moving point gives one on each disc at the point. -/
theorem exists_cutFrame (h : ∀ q ∈ (n.disc C.points).points, q = testHom y.map ≫ x) :
    ∃ r : ChainMoves.Disc C n ⟶ (C.torsor n).tot,
      r ≫ (C.torsor n).proj = 𝟙 _ ∧ r ≫ (discToCut y n hd).hom =
        functionsTestHom X (pointDiscHom (D := n.disc C.points) y.map h) ≫ σ.hom := by
  have hb : IsDiscToCurve (n.disc C.points) y.map
      ((y.restriction n).base ≫ nodeι W.points _) := (y.restriction n).isDiscToCurve
  exact ⟨_, σ.frame_proj (D := n.disc C.points) h (discToCut y n hd) hb,
    σ.frame_hom (D := n.disc C.points) h (discToCut y n hd) hb⟩

/-- So does a section of a bundle that maps to it. -/
theorem exists_cutFrame_of_map {P : BunPoint X G} {x₀ : testScheme P.algebra ⟶ X}
    (σ : PointSection P x₀) (q : P ⟶ W.cutBundle d.1 d.2) (hx : x = testHom q.map ≫ x₀)
    (h : ∀ p ∈ (n.disc C.points).points, p = testHom y.map ≫ x) :
    ∃ (r : ChainMoves.Disc C n ⟶ (C.torsor n).tot)
      (t : ChainMoves.Disc C n ⟶ (W.cutBundle d.1 d.2).torsor.tot)
      (w : ChainMoves.Disc C n ⟶ P.torsor.tot),
      r ≫ (C.torsor n).proj = 𝟙 _ ∧ r ≫ (discToCut y n hd).hom = t ∧
        t ≫ q.torsor.hom = w ∧
          w = functionsTestHom X (pointDiscHom (D := n.disc C.points) y.map h) ≫
            functionsTestHom X (PointSection.discMap q.map hx) ≫ σ.hom := by
  obtain ⟨r, hr, h'⟩ := exists_cutFrame y (σ.map q hx) hd h
  exact ⟨r, _, _, hr, h', rfl, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (σ.map_hom q hx))⟩

end Frames

/-- Restriction to a punctured disc through a disc. -/
theorem functionsTestHom_puncture {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {D E F : PuncturedDiscData X} {J : allPunctured D ⟶ F} {j : E ⟶ F} {f : D ⟶ E}
    (h : f.map ≫ j.map = J.map) : functionsTestHom X J ≫ functionsTestHom X (puncture D) =
      functionsTestHom X j ≫ functionsTestHom X f :=
  (ChainPoint.functionsTestHom_comp (puncture D) J (f ≫ j)
    ((Category.id_comp _).trans h.symm)).trans
    (ChainPoint.functionsTestHom_comp f j (f ≫ j) rfl).symm

/-- The section of a bundle off a point, on a disc. -/
theorem PointSection.comp_bandSection {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
    (σ : PointSection P x) {I : Type u} [Fintype I] [Nonempty I]
    {y : I → (testScheme P.algebra ⟶ X)} (hy : ∀ i, y i = x) {A : CommAlgCat.{u} k}
    (φ : P.algebra ⟶ A) {Z Z' : Over (Spec (CommRingCat.of k))}
    {J : Z ⟶ testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint x φ.hom))))}
    {j : Z ⟶ Z'} {a : Z' ⟶ testScheme (functionsFunctor.obj (pointDisc (movedPoint x φ.hom)))}
    (h : J ≫ functionsTestHom X (puncture (pointDisc (movedPoint x φ.hom))) = j ≫ a)
    {t : Z' ⟶ P.torsor.tot}
    (ht : t = a ≫ functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ.hom) rfl) ≫ σ.hom) :
    (J ≫ σ.bandSection hy φ.hom) ≫ P.torsor.pullbackFst (offToBase y φ.hom) = j ≫ t := by
  rw [Category.assoc, σ.bandSection_fst, ← Category.assoc, h, Category.assoc, ht]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V W U : GlobalChain.{u, u + 1} X (hopfGroup k H)} {I : Type u} [Fintype I] [Nonempty I]
  {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U} [IsIso f.map]
  {d d' : GlobalCut W.operation} {c : GlobalCut V.operation} {N : GlobalNode U.operation}
  {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {φ : (V.cutBundle c.1 c.2).algebra ⟶ (W.cutBundle d.1 d.2).algebra} {hφ : φ ≫ f.map = g.map}
  {x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x φ.hom j}
  {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {o : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj o} (y : CrossChain W ⟨o, C, e⟩)
  {n n' m : ChainNode C.operation} (hn : n ≤ m) (hn' : n' ≤ m) (hm : m.support.Nonempty)
  (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ n))
  (hd' : d'.1 ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ n'))
  (hU : N.lift f.operation ≤ y.operation.lift (ColourChain.node ⟨o, C, e⟩ m))
  {r : ChainMoves.Disc C n ⟶ (C.torsor n).tot} (hr : r ≫ (C.torsor n).proj = 𝟙 _)
  {x₀ : testScheme (V.cutBundle c.1 c.2).algebra ⟶ X} (hx : ∀ i, x i = x₀)
  (σ : PointSection (V.cutBundle c.1 c.2) x₀)
  {b : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint x₀ φ.hom)))) ⟶
    hopfGroup k H}

include hU hm in
/-- **The move on the disc** of a chain between two sections that the modification takes to each
other. -/
theorem isMove_of_sections (h₃ : d'.1 ≤ N.lift f.operation)
    {q : BunPoint.Hom (V.cutBundle c.1 c.2) (W.cutBundle d'.1 d'.2)}
    (hq : (sourceMap f d' N h₃).hom ≫ q.torsor.hom = (sourceMap g c N h₁).hom)
    {r' : ChainMoves.Disc C n' ⟶ (C.torsor n').tot} (hr' : r' ≫ (C.torsor n').proj = 𝟙 _)
    {ρ : testScheme (functionsFunctor.obj (pointDisc (movedPoint x₀ φ.hom))) ⟶
      (W.cutBundle d.1 d.2).torsor.tot}
    (h : lift (functionsTestHom X (puncture (pointDisc (movedPoint x₀ φ.hom))) ≫ ρ) b ≫
      (W.cutBundle d.1 d.2).torsor.act = σ.bandSection hx φ.hom ≫
        (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom)
    (A : pointDisc (movedPoint x₀ φ.hom) ⟶ n.disc C.points)
    (A' : pointDisc (movedPoint x₀ φ.hom) ⟶ n'.disc C.points)
    (J : allPunctured (pointDisc (movedPoint x₀ φ.hom)) ⟶ m.disc C.points)
    (hA : A.map = J.map) (hA' : A'.map = J.map)
    (hρ : r ≫ (discToCut y n hd).hom = functionsTestHom X A ≫ ρ)
    {t : ChainMoves.Disc C n' ⟶ (W.cutBundle d'.1 d'.2).torsor.tot}
    (ht : r' ≫ (discToCut y n' hd').hom = t)
    {w : ChainMoves.Disc C n' ⟶ (V.cutBundle c.1 c.2).torsor.tot} (hw : t ≫ q.torsor.hom = w)
    (hσ : w = functionsTestHom X A' ≫
      functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ.hom) rfl) ≫ σ.hom) :
    ChainMoves.IsMove hn hn' hr hr' (functionsTestHom X J ≫ b) := by
  have hp (D : ChainNode C.operation) (hD : D ≤ m)
      (B : pointDisc (movedPoint x₀ φ.hom) ⟶ D.disc C.points) (hB : B.map = J.map) :
      functionsTestHom X J ≫ functionsTestHom X (puncture (pointDisc (movedPoint x₀ φ.hom))) =
        ChainMoves.discMap hD ≫ functionsTestHom X B :=
    functionsTestHom_puncture ((Category.comp_id B.map).trans hB)
  refine isMove_of_off (f := f) (g := g) (hφ := hφ) (hN := hN) (h₁ := h₁) (h₂ := h₂) h₃ y hn hn' hm
    hd hd' hU hq hr hr' (functionsTestHom X J ≫ σ.bandSection hx φ.hom)
    (s₀ := functionsTestHom X J ≫
      functionsTestHom X (puncture (pointDisc (movedPoint x₀ φ.hom))) ≫ ρ)
    (t₀ := ChainMoves.discMap hn' ≫ t) ?_ ?_ (congrArg (_ ≫ ·) ht) ?_
  · refine (congrArg (_ ≫ ·) hρ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ρ) (hp n hn A hA).symm).trans (Category.assoc _ _ _)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_lift _ _ _))
  · exact (σ.comp_bandSection hx φ (hp n' hn' A' hA') hσ).trans
      ((congrArg (ChainMoves.discMap hn' ≫ ·) hw.symm).trans (Category.assoc _ _ _).symm)

include hU hm hd' in
/-- **The move on the disc** of a chain from a section of the first bundle to one of the last, which
the modification takes to each other. -/
theorem exists_isMove_of_sections {c₁ : GlobalCut U.operation} {hf : d'.1 ≤ c₁.1.lift f.operation}
    {hg : c.1 ≤ c₁.1.lift g.operation} (hc₁ : c₁.1 ≤ N)
    {q : V.cutBundle c.1 c.2 ⟶ W.cutBundle d'.1 d'.2}
    (hq : q ≫ GlobalChain.cutMap f hf = GlobalChain.cutMap g hg) (hqφ : BunPoint.Hom.map q = φ)
    (τ : PointSection (W.cutBundle d.1 d.2) (movedPoint x₀ φ.hom))
    (h : lift (functionsTestHom X (puncture (pointDisc (movedPoint x₀ φ.hom))) ≫ τ.hom) b ≫
      (W.cutBundle d.1 d.2).torsor.act = σ.bandSection hx φ.hom ≫
        (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom)
    (hp : ∀ p ∈ (n.disc C.points).points, p = testHom y.map ≫ movedPoint x₀ φ.hom)
    (hp' : ∀ p ∈ (n'.disc C.points).points, p = testHom y.map ≫ movedPoint x₀ φ.hom)
    (J : allPunctured (pointDisc (movedPoint x₀ φ.hom)) ⟶ m.disc C.points) (hJ : J.map = y.map)
    (hρ : r ≫ (discToCut y n hd).hom =
      functionsTestHom X (pointDiscHom (D := n.disc C.points) y.map hp) ≫ τ.hom) :
    ∃ (r' : ChainMoves.Disc C n' ⟶ (C.torsor n').tot)
      (hr' : r' ≫ (C.torsor n').proj = 𝟙 _),
      ChainMoves.IsMove hn hn' hr hr' (functionsTestHom X J ≫ b) := by
  have h₃ : d'.1 ≤ N.lift f.operation := hf.trans (GlobalNode.lift_monotone _ hc₁)
  have hx' : movedPoint x₀ φ.hom = testHom (BunPoint.Hom.map q) ≫ x₀ :=
    congrArg (testHom · ≫ x₀) hqφ.symm
  obtain ⟨r', t, w, hr', ht, hw, hσ⟩ := exists_cutFrame_of_map y hd' σ q hx' hp'
  refine ⟨r', hr', isMove_of_sections (h₁ := h₁) (h₂ := h₂) (hφ := hφ) (hN := hN) y hn hn' hm hd
    hd' hU hr hx σ h₃ (sourceMap_comp_torsor hq hc₁ h₁ h₃) hr' h
    (pointDiscHom (D := n.disc C.points) y.map hp)
    (pointDiscHom (D := n'.disc C.points) y.map hp') J hJ.symm hJ.symm hρ ht hw (hσ.trans ?_)⟩
  refine congrArg (_ ≫ ·) (congrArg (· ≫ σ.hom) ?_)
  exact ChainPoint.functionsTestHom_congr hqφ

end SatakeTheory.MainEquivalence

end
