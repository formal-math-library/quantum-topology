/-
Maps into the coherent nerve of basics.
-/
import Canon.Topology.Stratified.Conical.BasicsNerve

/-!
# Maps into the nerve of basics

The nerve of basics is the simplicial subset of the nerve of singular manifolds whose vertices are
basics.

## Main results

* `Topology.bscNerveι_injective`, `Topology.bscNerve.hom_ext`: the inclusion is a monomorphism.
* `Topology.liftBsc`: a map to singular manifolds whose vertices are basics factors through it.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Topology

/-- The inclusion of basics in singular manifolds is injective on simplices. -/
theorem bscNerveι_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (bscNerveι.app n) := by
  intro S T h
  have h' : S.comp SSet BscInfty.ι = T.comp SSet BscInfty.ι := h
  obtain ⟨o, m, _, _⟩ := S
  obtain ⟨o', m', _, _⟩ := T
  have ho : o = o' := funext fun i =>
    Subtype.ext (congrArg (fun S : EnrichedFunctor SSet _ SnglrInfty => S.obj i) h')
  subst ho
  have hm : m = m' := by
    funext i j
    unfold EnrichedFunctor.comp at h'
    injection h' with _ h₂
    have := congr_fun (congr_fun h₂ i) j
    simpa [BscInfty.ι] using this
  subst hm
  rfl

/-- A map to singular manifolds whose vertices are basics is a map to basics. -/
def liftBsc {A : SSet.{1}} (f : A ⟶ snglrNerve)
    (h : ∀ x, (snglrNerve.space (f.app (op ⦋0⦌) x)).IsBasic) : A ⟶ bscNerve where
  app n := ↾fun a =>
    { obj := fun i => ⟨(f.app n a).obj i, by
        have := h (A.map (SimplexCategory.const ⦋0⦌ n.unop i.as.down).op a)
        rw [NatTrans.naturality_apply] at this
        exact this⟩
      map := (f.app n a).map
      map_id := fun i => (f.app n a).map_id i
      map_comp := fun i j k => (f.app n a).map_comp i j k }
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun a => bscNerveι_injective m (by
    change f.app m (A.map φ a) = snglrNerve.map φ (f.app n a)
    exact NatTrans.naturality_apply f φ a)

/-- Two lifts to the basics of the same map agree. -/
theorem bscNerve.hom_ext {A : SSet.{1}} {f g : A ⟶ bscNerve} (h : f ≫ bscNerveι = g ≫ bscNerveι) :
    f = g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a =>
    bscNerveι_injective n (ConcreteCategory.congr_hom (congr_app h n) a))

end Topology
