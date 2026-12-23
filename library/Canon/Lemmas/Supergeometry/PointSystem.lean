import Canon.Lemmas.Supergeometry.FlatTensor
import Canon.Lemmas.Supergeometry.Line.FermionPointAlgebra

/-!
# Locally constant families over a point

## Main definitions

* `Supermanifold.LocalSystem.global F hS s`: over a point the sections of a locally constant family
  are the vectors in its fibre.
-/

open TopologicalSpace Filter Topology
open scoped TensorProduct

noncomputable section

namespace Supermanifold

variable {S T : Supermanifold.{0}}

theorem IsPoint.of_eventually (hS : S.IsPoint) {p : S.space → Prop} {s : S.space}
    (h : ∀ᶠ t in 𝓝 s, p t) (t : S.space) : p t :=
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  Subsingleton.elim s t ▸ h.self_of_nhds

namespace LocalSystem

variable {f : Supermanifold.Hom T S} {F G H : LocalSystem S.space} {F' : LocalSystem T.space}
  (hS : S.IsPoint) (s : S.space)

include hS in
theorem isRegular_of_isPoint (F : LocalSystem S.space) (t : S.space) : F.IsRegular s t :=
  hS.of_eventually (F.eventually_isRegular s) t

variable (F) in
/-- Over a point the sections are the vectors in the fibre. -/
def global : F.fibre s ≃ₗ[ℝ] F.sheaf.sections ⊤ :=
  let L := extend (U := ⊤) fun t _ => isRegular_of_isPoint hS s F t
  .ofBijective L <| by
    let b := Module.finBasis ℝ (F.fibre s)
    have e : Fintype.linearCombination ℝ (fun i => L (b i)) ∘ₗ b.equivFun.toLinearMap = L :=
      b.ext fun i => by simp [Fintype.linearCombination_apply, Finsupp.single_apply]
    exact e ▸ ((isBasis_extend _ b).bijective_real hS).comp b.equivFun.bijective

variable {s}

theorem parity_global (v : F.fibre s) :
    F.sheaf.parity ⊤ (F.global hS s v) = F.global hS s (F.parity s v) :=
  parity_extend (fun t _ => isRegular_of_isPoint hS s F t) v

theorem Product.mul_global (β : Product F G H) (v : F.fibre s) (w : G.fibre s) :
    β.onSections.app ⊤ (F.global hS s v) (G.global hS s w) = H.global hS s (β.app s v w) :=
  mul_extend (fun t _ => hS.of_eventually (β.eventually_isRegular s) t) v w

/-- Over a point a locally constant family of vectors belongs to its value. -/
theorem toSection_eq_global {v : ∀ s : (⊤ : Opens S.space), F.fibre s.1} (hv : F.IsFlat v) :
    hv.toSection = F.global hS s (v ⟨s, trivial⟩) :=
  Subtype.ext (funext fun t => congrArg (1 ⊗ₜ ·)
    (hS.of_eventually (hv ⟨s, trivial⟩) t.1 trivial).symm)

theorem Map.pullback_global (φ : Map f F F') (hT : T.IsPoint) (t : T.space) (v : F.fibre (f t)) :
    φ.onSections.app ⊤ (F.global hS (f t) v) = F'.global hT t (φ.app t v) := by
  refine (φ.pullback_toSection (isFlat_transport (fun t _ => isRegular_of_isPoint hS _ F t) v)).trans
    (Subtype.ext (funext fun u => congrArg (1 ⊗ₜ ·) ?_))
  exact hT.of_eventually (φ.isFlat_app t) u.1 v

end LocalSystem

end Supermanifold

end
