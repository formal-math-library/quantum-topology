import Canon.Lemmas.MainEquivalence.MovingDivisors.OffPoints
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification

/-!
# Chains that are modifications at other points

If a modification of two bundles with a common restriction is that of a step of a chain of bundles,
then the same holds at all other points with the same complement of the part in the chain.

## Main results

* `SatakeTheory.MainEquivalence.exists_relabelled_chainPoint`: chains at other points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι ι₂ : Type u} [Fintype ι] [Fintype ι₂]
  {R : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)} {x₂ : ι₂ → (testScheme R ⟶ X)}
  {D : Over (Spec (CommRingCat.of k))}
  {T : SchemeTorsor G D} {P Q : SchemeTorsor G (X ⊗ testScheme R)} {b c : D ⟶ X ⊗ testScheme R}
  {s : MapOver b T P} {t : MapOver c T Q} {v : graphsComplement x ⟶ D}
  {hs : v ≫ b = graphsComplementι x} {ht : v ≫ c = graphsComplementι x}
  {v₂ : graphsComplement x₂ ⟶ D} {hs₂ : v₂ ≫ b = graphsComplementι x₂}
  {ht₂ : v₂ ≫ c = graphsComplementι x₂}
  {A : GlobalChain.{u, u + 1} X G} {d e : GlobalCut A.operation} {N : GlobalNode A.operation}
  {l : ι → Fin A.operation.tgt.size} {l' : ι₂ → Fin A.operation.tgt.size}

/-- **The modification of a chain is one at other points, too.** -/
theorem exists_relabelled_chainPoint [Mono b] {hd : d.1 ≤ N} {he : e.1 ≤ N}
    {hl : N.punctured ⊆ Set.range l} (hl' : N.punctured ⊆ Set.range l')
    (hr : Set.range l ⊆ N.punctured) (m : commonPoint s t v hs ht ⟶ chainPoint hd he hl)
    {φ : R ⟶ A.algebra} (hφ : HeckePoint.Hom.map m = φ)
    {f : (⟨R, P⟩ : BunPoint X G) ⟶ A.cutBundle d.1 d.2} (hf : f = (heckeSource X G ι).map m)
    {g : (⟨R, Q⟩ : BunPoint X G) ⟶ A.cutBundle e.1 e.2} (hg : g = (heckeModified X G ι).map m)
    (hx : ∀ i, A.points (l' i) = testHom φ ≫ x₂ i) :
    ∃ m₂ : commonPoint s t v₂ hs₂ ht₂ ⟶ chainPoint hd he hl', HeckePoint.Hom.map m₂ = φ ∧
      f = (heckeSource X G ι₂).map m₂ ∧ g = (heckeModified X G ι₂).map m₂ := by
  have := isIso_complementToNode A.points hl hr
  obtain ⟨φ', p, q, h₁, h₂, h₃⟩ := exists_relabelled m (hs₂ := hs₂) (ht₂ := ht₂)
    (hs₂' := complementToNode_ι A.points hl') (ht₂' := complementToNode_ι A.points hl')
  have h₄ : φ' = φ := (congrArg BunPoint.Hom.map h₁).symm.trans hφ
  obtain ⟨m₂, hm₁, hm₂⟩ := h₃ fun i => (hx i).trans (congrArg (fun z => testHom z ≫ x₂ i) h₄.symm)
  exact ⟨m₂, (congrArg BunPoint.Hom.map hm₁).trans h₄, (hf.trans h₁).trans hm₁.symm,
    (hg.trans h₂).trans hm₂.symm⟩

end SatakeTheory.MainEquivalence

end
