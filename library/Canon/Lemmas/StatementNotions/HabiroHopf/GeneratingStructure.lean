/-
The choice of the generating BP Hopf algebra plays no role for the functor from the free category on
a Habiro Hopf algebra.
-/
import Canon.Lemmas.StatementNotions.HabiroHopf.MappedToBP

/-!
# The generating BP Hopf algebra in the notion of the functor `Γ`

The quotient of the free category on a BP Hopf algebra by factorizability and anomaly-freeness has
one generating BP Hopf algebra up to the automorphisms of its generator.

## Main result

* `StatementNotions.HabiroHopfObj.isMappedToBP_congr`: the functor carries the generating Habiro Hopf
  algebra to one of these structures exactly if it carries it to another.
-/

open CategoryTheory BPHopfObj.Transfer

namespace StatementNotions.HabiroHopfObj

/-- **The generating BP Hopf algebra is meant up to automorphisms of the generator.**  If the
quotient functor carries the generating BP Hopf algebra to `K` and to `L`, then the functor `Γ`
carries the generating Habiro Hopf algebra to `K`, in the sense of
`StatementNotions.HabiroHopfObj.IsMappedToBP`, exactly if it carries it to `L`. -/
theorem isMappedToBP_congr {Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat} [Γ.Braided]
    {A : HabiroHopfObj FreeHabiroHopfCat.gen} {K L : BPHopfObj FreeFactorizableBPHopfCat.gen}
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K)
    (hL : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor L) :
    A.IsMappedToBP Γ K ↔ A.IsMappedToBP Γ L := by
  obtain ⟨_, h₁⟩ := (isMappedTo_iff _).1 hK
  obtain ⟨_, h₂⟩ := (isMappedTo_iff _).1 hL
  simp only [isMappedToBP_iff, hK, hL, true_and]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_, k⟩ => ⟨_, k.change h₁ h₂⟩, fun ⟨_, k⟩ => ⟨_, k.change h₂ h₁⟩⟩

end StatementNotions.HabiroHopfObj
