import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Maps of simplicial sets whose simplices are given by their edges

Let `p` be a map of simplicial sets with a section, injective on vertices, such that the simplices
over a given one are exactly the choices of a lift of each of its edges. Then `p` is a trivial
fibration.

## Main results

* `BraidedDualizability.BrTensModel.rlp_monomorphisms_of_edges`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

/-- A map of simplicial sets with a section, injective on vertices, lifts against monomorphisms if
the simplices over a given one are the choices of lifts of its edges. -/
theorem rlp_monomorphisms_of_edges {E H : SSet.{u}} (p : E ⟶ H) (s : H ⟶ E) (hs : s ≫ p = 𝟙 H)
    (h₀ : Function.Injective (p.app (op ⦋0⦌)))
    (h : ∀ (b : SimplexCategory) (x : H.obj (op b))
      (ε : ∀ β γ : Fin (b.len + 1), β < γ → E _⦋1⦌),
      (∀ β γ hβγ, p.app _ (ε β γ hβγ) =
        H.map (SimplexCategory.mkOfLe (n := b.len) β γ hβγ.le).op x) →
      ∃! z : E.obj (op b), p.app _ z = x ∧
        ∀ β γ hβγ, E.map (SimplexCategory.mkOfLe (n := b.len) β γ hβγ.le).op z = ε β γ hβγ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  intro K L c hc
  refine ⟨fun {e x} sq ↦ ?_⟩
  have hc' : ∀ b, Function.Injective (c.app b) := fun b ↦ by
    have : Mono c := hc
    exact (mono_iff_injective _).1 inferInstance
  have hps : ∀ {b} (y : H.obj b), p.app b (s.app b y) = y := fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y
  have hsq : ∀ {b} (k : K.obj b), p.app b (e.app b k) = x.app b (c.app b k) := fun k ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) k
  let r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := ⦋1⦌.const ⦋0⦌ 0
  let i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := ⦋0⦌.const ⦋1⦌ 0
  classical
  -- the given lift of an edge, or else the one in the section
  let ε (a : L _⦋1⦌) : E _⦋1⦌ :=
    if h : ∃ k, c.app _ k = a then e.app _ h.choose else s.app _ (x.app _ a)
  have hε₁ : ∀ k, ε (c.app _ k) = e.app _ k := fun k ↦ by
    have hk : ∃ k', c.app _ k' = c.app _ k := ⟨k, rfl⟩
    exact (dif_pos hk).trans (congrArg _ (hc' _ hk.choose_spec))
  have hε₂ : ∀ a, p.app _ (ε a) = x.app _ a := fun a ↦ by
    by_cases ha : ∃ k, c.app _ k = a
    · obtain ⟨k, rfl⟩ := ha
      rw [hε₁, hsq]
    · rw [show ε a = _ from dif_neg ha, hps]
  have hε₃ : ∀ v : L _⦋0⦌, ε (L.map r.op v) = E.map r.op (s.app _ (x.app _ v)) := fun v ↦ by
    by_cases ha : ∃ k, c.app _ k = L.map r.op v
    · obtain ⟨k, hk⟩ := ha
      have hv : c.app _ (K.map i.op k) = v := by
        rw [NatTrans.naturality_apply, hk, ← Functor.map_comp_apply, ← op_comp,
          Subsingleton.elim (i ≫ r) (𝟙 _)]
        simp
      have hk' : k = K.map r.op (K.map i.op k) :=
        hc' _ (by rw [NatTrans.naturality_apply, hv, hk])
      rw [← hk, hε₁, hk', NatTrans.naturality_apply]
      refine congrArg _ (h₀ ?_)
      rw [hsq, hv, hps]
    · rw [show ε _ = _ from dif_neg ha, NatTrans.naturality_apply, NatTrans.naturality_apply]
  choose z hz hz' using fun (b : SimplexCategory) (l : L.obj (op b)) ↦ h b (x.app _ l)
    (fun β γ hβγ ↦ ε (L.map (SimplexCategory.mkOfLe (n := b.len) β γ hβγ.le).op l))
    fun β γ hβγ ↦ by rw [hε₂, NatTrans.naturality_apply]
  have hedge : ∀ {b' b : SimplexCategory} (f : b' ⟶ b) (l : L.obj (op b)),
      E.map f.op (z b l) = z b' (L.map f.op l) := fun {b' b} f l ↦ by
    refine hz' b' _ _ ⟨?_, fun β γ hβγ ↦ ?_⟩
    · rw [NatTrans.naturality_apply, (hz b l).1, NatTrans.naturality_apply]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
    rcases (f.toOrderHom.monotone hβγ.le).lt_or_eq with hlt | heq
    · rw [show SimplexCategory.mkOfLe (n := b'.len) β γ hβγ.le ≫ f =
        SimplexCategory.mkOfLe (n := b.len) _ _ hlt.le from SimplexCategory.Hom.ext_one_left _ _]
      exact (hz b l).2 _ _ hlt
    · let v : (⦋0⦌ : SimplexCategory) ⟶ b := ⦋0⦌.const b (f.toOrderHom β)
      rw [show SimplexCategory.mkOfLe (n := b'.len) β γ hβγ.le ≫ f = r ≫ v from
        SimplexCategory.Hom.ext_one_left _ _ rfl heq.symm, op_comp, Functor.map_comp_apply,
        Functor.map_comp_apply, hε₃]
      refine congrArg _ (h₀ ?_)
      rw [hps, NatTrans.naturality_apply, (hz b l).1, NatTrans.naturality_apply]
  refine CommSq.HasLift.mk' ⟨{ app := fun b ↦ ↾z b.unop, naturality := fun _ _ f ↦ ?_ }, ?_, ?_⟩
  · ext l
    exact (hedge f.unop l).symm
  · ext b k
    refine (hz' b.unop _ _ ⟨hsq k, fun β γ hβγ ↦ ?_⟩).symm
    exact (NatTrans.naturality_apply e _ k).symm.trans
      ((hε₁ _).symm.trans (congrArg ε (NatTrans.naturality_apply c _ k)))
  · ext b l
    exact (hz b.unop l).1

end BraidedDualizability.BrTensModel
