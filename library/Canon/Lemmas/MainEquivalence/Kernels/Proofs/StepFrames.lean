import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SlicePoint
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.FramedCharts

/-!
# Sections on the discs of a chain

The first bundle of a chain on the curve may have a section over the disc at a rational point.  It
gives a section of the bundle at every node of the discs to which no modification leads,
natural in the chain.

## Main definitions

* `SatakeTheory.MainEquivalence.nodeFrame`: the section at a node.

## Main results

* `SatakeTheory.MainEquivalence.nodeFrame_naturality`
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Frame

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {P : BunPoint X G} (σ : DiscSection x P)
  {A A' : GlobalChain.{u, u + 1} X G} {B B' : ColourChain.{u, u + 1} X G}

section One

variable (w : CrossChain A B) {c : GlobalCut A.operation} (m : P ⟶ A.cutBundle c.1 c.2)
  {n : ChainNode B.chain.operation} (h : c.1 ≤ w.operation.lift (B.node n))
  (hx : ∀ i, B.chain.points i = constPoint x B.chain.algebra)

/-- The bundle at a node in a bundle on the curve that maps to that at a cut. -/
def nodeOver : MapOver ((w.restriction n).base ≫ nodeι A.points _ ≫
    X ◁ testHom (BunPoint.Hom.map m)) (B.chain.torsor n) P.torsor :=
  (discToCut w n h).compOver (BunPoint.Hom.torsor m) (Category.assoc _ _ _)

omit [IsAlgClosed k] in
theorem isDiscToCurve_nodeOver : IsDiscToCurve (n.disc B.chain.points)
    (BunPoint.Hom.map m ≫ w.map) ((w.restriction n).base ≫ nodeι A.points _ ≫
      X ◁ testHom (BunPoint.Hom.map m)) := by
  have h := (w.restriction n).isDiscToCurve.comp_testHom (BunPoint.Hom.map m)
  rw [Category.assoc] at h
  exact h

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem eq_constPoint_of_mem_disc [IsProper X.hom] {C : ChainPoint.{u, u + 1} X G}
    (hx : ∀ i, C.points i = constPoint x C.algebra) (n : ChainNode C.operation)
    {q : testScheme C.algebra ⟶ X} (hq : q ∈ (n.disc C.points).points) :
    q = constPoint x C.algebra := by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact hx i

/-- **The section of the bundle at a node** that a section over the disc at a rational point
gives. -/
def nodeFrame : Disc B.chain n ⟶ (B.chain.torsor n).tot :=
  σ.frame (D := n.disc B.chain.points) (fun _ hq => eq_constPoint_of_mem_disc hx n hq)
    (nodeOver w m h) (isDiscToCurve_nodeOver w m)

theorem nodeFrame_proj : nodeFrame σ w m h hx ≫ (B.chain.torsor n).proj = 𝟙 _ :=
  σ.frame_proj (D := n.disc B.chain.points) (fun _ hq => eq_constPoint_of_mem_disc hx n hq)
    (nodeOver w m h) (isDiscToCurve_nodeOver w m)

omit [IsAlgClosed k] in
theorem restrict_nodeOver {N : ChainNode B.chain.operation} (hN : n ≤ N)
    (hs : N.support.Nonempty) (h' : c.1 ≤ w.operation.lift (B.node N)) :
    (B.chain.restrict hN).hom ≫ (nodeOver w m h).hom = (nodeOver w m h').hom := by
  have key : (B.chain.restrict hN).hom ≫ (discToCut w n h).hom = (discToCut w N h').hom := by
    rw [discToCut_hom, discToCut_hom, ← Category.assoc, w.naturality hN hs, Category.assoc,
      SatakeTheory.Tori.restrict_nodeToCut]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (BunPoint.Hom.torsor m).hom) key)

/-- Sections at nodes restrict to each other. -/
theorem sectionAt_nodeFrame {N : ChainNode B.chain.operation} (hN : n ≤ N)
    (hs : N.support.Nonempty) (h' : c.1 ≤ w.operation.lift (B.node N)) :
    sectionAt hN (nodeFrame σ w m h hx) (nodeFrame_proj σ w m h hx) = nodeFrame σ w m h' hx := by
  refine σ.eq_frame _ _ _ (sectionAt_proj hN _ (nodeFrame_proj σ w m h hx)) ?_
  rw [← restrict_nodeOver w m h hN hs h', ← Category.assoc, sectionAt_restrict, Category.assoc]
  refine (congrArg (discMap hN ≫ ·) (σ.frame_hom _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ.hom) ?_))
  exact ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _)

end One

section Two

variable {f : A ⟶ A'} {ψ : B ⟶ B'} {w : CrossChain A B} {w' : CrossChain A' B'}
  {c : GlobalCut A.operation} {c' : GlobalCut A'.operation} {m : P ⟶ A.cutBundle c.1 c.2}
  {m' : P ⟶ A'.cutBundle c'.1 c'.2} {n : ChainNode B.chain.operation}
  {n' : ChainNode B'.chain.operation} {h : c.1 ≤ w.operation.lift (B.node n)}
  {h' : c'.1 ≤ w'.operation.lift (B'.node n')}
  {hx : ∀ i, B.chain.points i = constPoint x B.chain.algebra}
  {hx' : ∀ i, B'.chain.points i = constPoint x B'.chain.algebra}

omit [IsAlgClosed k] in
theorem discToCut_comp_torsor (e : w'.precomp f = w.postcomp ψ)
    (hf : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation f))
    (hm : (BunPoint.Hom.torsor m').hom = (cutTorsor f hf).hom ≫ (BunPoint.Hom.torsor m).hom)
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) :
    ((ChainPoint.Hom.torsor (ColourChain.Hom.chain ψ) n').hom ≫ (B.chain.restrict hn).hom) ≫
      (discToCut w n h).hom ≫ (BunPoint.Hom.torsor m).hom =
        (discToCut w' n' h').hom ≫ (BunPoint.Hom.torsor m').hom := by
  have key := discToCut_naturality e hn hs h h' hf
  rw [← Category.assoc, key, Category.assoc]
  exact congrArg ((discToCut w' n' h').hom ≫ ·) hm.symm

omit [IsAlgClosed k] in
/-- The bundle at a node in the bundle on the curve is natural in both chains. -/
theorem nodeOver_naturality (e : w'.precomp f = w.postcomp ψ)
    (hf : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation f))
    (hm : (BunPoint.Hom.torsor m').hom = (cutTorsor f hf).hom ≫ (BunPoint.Hom.torsor m).hom)
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) :
    ((ChainPoint.Hom.torsor (ColourChain.Hom.chain ψ) n').hom ≫ (B.chain.restrict hn).hom) ≫
      (nodeOver w m h).hom = (nodeOver w' m' h').hom :=
  discToCut_comp_torsor e hf hm hn hs

/-- **These sections are natural** in both chains. -/
theorem nodeFrame_naturality (e : w'.precomp f = w.postcomp ψ)
    (hf : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation f))
    (hm : (BunPoint.Hom.torsor m').hom = (cutTorsor f hf).hom ≫ (BunPoint.Hom.torsor m).hom)
    (hm' : BunPoint.Hom.map m ≫ GlobalChain.Hom.map f = BunPoint.Hom.map m')
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) : nodeFrame σ w' m' h' hx' =
      imageSection (ColourChain.Hom.chain ψ) hn (nodeFrame σ w m h hx)
        (nodeFrame_proj σ w m h hx) := by
  have hφ : (BunPoint.Hom.map m ≫ w.map) ≫ (imageHom (ColourChain.Hom.chain ψ) hn).map =
      BunPoint.Hom.map m' ≫ w'.map := by
    have h : GlobalChain.Hom.map f ≫ w'.map =
        w.map ≫ ChainPoint.Hom.map (ColourChain.Hom.chain ψ) := congrArg (fun x => x.map) e
    rw [imageHom_map, Category.assoc, ← h, ← Category.assoc, hm']
  exact eq_imageSection _ (nodeFrame_proj σ w' m' h' hx')
    (σ.frame_naturality (D := n.disc B.chain.points)
      (fun _ hq => eq_constPoint_of_mem_disc hx n hq) (nodeOver w m h) (isDiscToCurve_nodeOver w m)
      (D' := n'.disc B'.chain.points) (fun _ hq => eq_constPoint_of_mem_disc hx' n' hq)
      (nodeOver w' m' h') (isDiscToCurve_nodeOver w' m')
      (imageOver (ColourChain.Hom.chain ψ) hn) hφ (nodeOver_naturality e hf hm hn hs))

end Two

end Frame

end SatakeTheory.MainEquivalence
