import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadChains

/-!
# Frames of chains read over another operation

Let a chain of modifications be read over another operation with the same output, such that no step
is made at a node where none was.  The chain read has the first bundle of the chain, so a frame of
the chain is one of the chain read.  Images of frames are read as images.

## Main definitions and results

* `SatakeTheory.readFrame`: the frame of the chain read.
* `SatakeTheory.pushFrame_readMap`: images of frames.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open FactorisationOperation ChainPoint

noncomputable section

namespace SatakeTheory

namespace NodeReading

variable {ρ ρ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h}

/-- No step is made at a node read where none was. -/
def KeepsStarts (r : NodeReading ρ h) : Prop :=
  ∀ n, n.inputs = ∅ → r.inputs n = ∅

theorem keepsStarts_self : (NodeReading.self ρ).KeepsStarts :=
  fun _ hn => hn

theorem KeepsStarts.cast (hr : r.KeepsStarts) (e : ρ = ρ') : (r.cast e).KeepsStarts := by
  subst e
  exact hr

/-- The start is read as the start. -/
theorem KeepsStarts.node_start (hr : r.KeepsStarts) (hρ : (colour ρ).isHecke = true) :
    r.node ((startNode (ρ := otherOperation ρ h) hρ).around Set.univ) =
      (startNode hρ).around Set.univ :=
  ChainNode.ext rfl rfl (hr _ rfl)

end NodeReading

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}

section

variable {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ A.operation.tgt} {r : NodeReading A.operation h}

/-- **The frame of a chain read over another operation.** -/
def readFrame (s : StartFrame A) (hr : r.KeepsStarts) : StartFrame (readChain A r) where
  isConnected := ⟨s.isConnected.isHecke, s.isConnected.cluster⟩
  hom := s.hom ≫ (A.restrict (hr.node_start s.isConnected.isHecke).le).hom
  hom_proj := by
    refine (Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·)
      (A.restrict (hr.node_start s.isConnected.isHecke).le).isPullback.w).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) s.hom_proj).trans
      ((Category.id_comp _).trans ?_))
    refine (functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _

end

/-- A chain read as it is has its own frames. -/
theorem readFrame_self (s : StartFrame A) :
    readFrame (r := .self A.operation) s NodeReading.keepsStarts_self = s :=
  StartFrame.ext (comp_restrict_self s.hom _)

variable {YA YB : FactorisationOperad.{u + 1}} {hA : YA ⟶ A.operation.tgt}
  {hB : YB ⟶ B.operation.tgt} {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}
  {f : otherOperation A.operation hA ⟶ otherOperation B.operation hB} {g : ChainPoint.Hom A B}
  (hf : rA.Follows rB f g.operation) (hrA : rA.KeepsStarts) (hrB : rB.KeepsStarts)

/-- Images of frames under a map that keeps the start are read as images. -/
theorem push_readFrame (s : StartFrame A) (hg : KeepsStart g.operation)
    (hf' : KeepsStart (readMap g hf).operation) :
    (readFrame s hrA).push (readMap g hf) hf' = readFrame (s.push g hg) hrB := by
  refine (StartFrame.eq_push ?_).symm
  let t := (s.push g hg).hom
  let b := (hrB.node_start hg.isHecke).le
  have e₁ : (t ≫ (B.restrict b).hom) ≫ (g.torsor _).hom =
      (t ≫ (g.torsor _).hom) ≫ (A.restrict (ChainNode.lift_monotone g.operation b)).hom := by
    rw [Category.assoc, g.naturality b, Category.assoc]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (A.restrict (hf.node_lift_le _)).hom) e₁)))).trans ?_
  refine (congrArg (· ≫ _) (comp_restrict _ _ _)).trans ((comp_restrict _ _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ (A.restrict (hrA.node_start s.isConnected.isHecke).le).hom)
    (s.push_hom g hg))
  exact ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans (comp_restrict _ _ _)).symm

/-- **Images of frames are read as images of frames.** -/
theorem pushFrame_readMap (h : KeepsStart f ↔ KeepsStart g.operation) (s : Option (StartFrame A)) :
    pushFrame (readMap g hf) (s.map fun s => readFrame s hrA) =
      (pushFrame g s).map fun s => readFrame s hrB := by
  obtain _ | s := s
  · rfl
  by_cases hg : KeepsStart g.operation
  · have hf' : KeepsStart (readMap g hf).operation := h.2 hg
    simp [pushFrame, hg, hf', push_readFrame hf hrA hrB s hg hf']
  · have hf' : ¬ KeepsStart (readMap g hf).operation := fun hf' => hg (h.1 hf')
    simp [pushFrame, hg, hf']

end SatakeTheory
