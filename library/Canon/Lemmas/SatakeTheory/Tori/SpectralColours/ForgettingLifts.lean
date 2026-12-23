import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective
import Canon.Lemmas.LanglandsTheory.SpectralFibration.ModuleTransport

/-!
# The spectral spaces lift backwards along operations that forget colours

An arrow of operations between module outputs whose labels correspond keeps the tuples.  So do the
maps between parts of an operation that forgets colours and keeps the labels of the module, and the
spectral points over dg algebras lift backwards along them.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `SatakeTheory.keepsTuples_of_bijective_label`
* `SatakeTheory.liftsAlongParts_spectralPoints_forgetting`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad SSet LanglandsTheory
  LanglandsTheory.SpectralFibration

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An arrow between module outputs whose labels correspond keeps the tuples. -/
theorem keepsTuples_of_bijective_label {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ')
    (h : outputSlot ρ = .module) (h' : outputSlot ρ' = .module)
    (hf : Function.Bijective f.post.label) : KeepsTuples X f := by
  have hb : Function.Bijective (outputSlotLabel f) := by
    have key : ∀ {s : Slot ρ'.tgt} {t : Slot ρ.tgt} (hst : slotMap f.post s = some t),
        s = .module → t = .module → Function.Bijective (slotLabel f.post s t hst) := by
      rintro _ _ hst rfl rfl
      exact hf
    exact key _ h' h
  refine ⟨⟨hb.2, fun _ => h', fun hg => ?_⟩, fun A => ?_⟩
  · rw [h] at hg
    obtain ⟨a, ha, -⟩ := hg
    cases ha
  · have hA : (algSpec (CommRingCat.of k)).map (𝟙 A).op = 𝟙 _ := by
      rw [op_id, CategoryTheory.Functor.map_id]
    have hv : ∀ (x : (heckeTupleFunctor X).obj (ρ, A)) i,
        ((heckeTupleFunctor X).map
          ((f, 𝟙 A) : ((ρ, A) : HeckeOperationWithAlgebra k) ⟶ (ρ', A)) x).down.1 i =
            x.down.1 (outputSlotLabel f i) := fun x i =>
      (congrArg (· ≫ _) hA).trans (Category.id_comp _)
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
      obtain ⟨i, rfl⟩ := hb.2 i
      exact (hv x i).symm.trans ((congrArg (fun z : (heckeTupleFunctor X).obj (ρ', A) =>
        z.down.1 i) hxy).trans (hv y i))
    · let e := Equiv.ofBijective _ hb
      have hc : ∀ {Y : HeckeActionOperad.{u + 1}} {s : Slot Y}, s = .module → ∀ i j,
          s.SameCluster i j := by
        rintro _ _ rfl _ _
        trivial
      refine ⟨⟨fun i => y.down.1 (e.symm i), fun i j hij => (hij (hc h i j)).elim⟩, ?_⟩
      refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
      exact (hv _ i).trans (congrArg y.down.1 (e.symm_apply_apply i))

/-- The output of an operation with the module as output. -/
theorem outputSlot_toOperation (ρ : ModuleOperation.{u + 1}) :
    outputSlot (ModuleOperation.toOperation.obj ρ) = .module :=
  (slot_natAdd _).trans Fin.lastCases_last

/-- Arrows that keep the nodes keep the tuples. -/
theorem keepsTuples_of_keepsNodes {a : Arrow HeckeOperation.{u}} (ha : KeepsNodes a) :
    KeepsTuples X a.hom := by
  obtain ⟨σ, rfl⟩ | ⟨σ, σ', o, ho, rfl⟩ := ha
  · exact KeepsOutput.keepsTuples ⟨rfl, rfl⟩
  · exact keepsTuples_of_bijective_label _ (outputSlot_toOperation σ) (outputSlot_toOperation σ')
      ho.bijective_labelMap

/-- **The spectral points lift backwards along the parts of an operation that forgets colours** and
keeps the labels of the module. -/
theorem liftsAlongParts_spectralPoints_forgetting (X : Over (Spec (CommRingCat.of k)))
    (W : Prestack k) {Y : HeckeActionOperad.{u + 1}} {t : ℕ} (f : Y ⟶ moduleObject t)
    (hact : ∀ a, f.act a = none) (hscalars : ∀ i, f.scalars i ≠ MarkedPos.marked ())
    (hlabel : Function.Bijective f.label) :
    LiftsAlongParts (dgOperations X W) (dgAlgebrasOf X W) (ComposableArrows.mk₁ f) := by
  have h : LiftsBackwardsAlong (dgOperations X W) (dgAlgebrasOf X W) KeepsNodes :=
    fun _ θ hθ A w hw hA =>
      exists_dgPoints_lift X W θ (fun c => keepsTuples_of_keepsNodes (hθ c)) A w hw hA
  exact h.mono fun _ ⟨_, _, g, e⟩ => e ▸ keepsNodes_subOperation f hact hscalars hlabel g

end SatakeTheory

end
