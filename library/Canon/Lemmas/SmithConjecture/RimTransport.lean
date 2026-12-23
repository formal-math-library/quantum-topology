/-
Generation of a fundamental group by a subset, seen by path transports.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A group generated normally by a subset

If every path transport on a path-connected space which is trivial on the loops of a
path-connected subset is trivial on all loops, then the fundamental group is the normal closure of
the classes of the loops of the subset.

## Main results

* `SmithConjecture.normalClosure_eq_top_of_transport`.
-/

open Set

universe u

namespace SmithConjecture

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- If every path transport trivial on the loops of a path-connected subset is trivial, the group
is the normal closure of those loops. -/
theorem normalClosure_eq_top_of_transport {R : Set X} (hR : IsPathConnected R) (x : R)
    (h : ∀ (G : Type u) [Group G] (τ : PathTransport X G),
      (∀ (a : X) (p : Path a a), (∀ t, p t ∈ R) → τ.toFun p = 1) →
      ∀ (a : X) (p : Path a a), τ.toFun p = 1) :
    Subgroup.normalClosure ((FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)) x).range :
        Set (FundamentalGroup X (x : X))) = ⊤ := by
  let N : Subgroup (FundamentalGroup X (x : X)) := Subgroup.normalClosure
    ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)) x).range :
        Set (FundamentalGroup X (x : X)))
  let β : FundamentalGroup X (x : X) →* (FundamentalGroup X (x : X) ⧸ N)ᵐᵒᵖᵐᵒᵖ :=
    (MulEquiv.opOp _).toMonoidHom.comp (QuotientGroup.mk' N)
  let τ : PathTransport X (FundamentalGroup X (x : X) ⧸ N)ᵐᵒᵖ := PathTransport.ofMonoidHom β
  have hv : ∀ q : Path.Homotopic.Quotient (x : X) x, PathTransport.loopValue β q = 1 ↔
      FundamentalGroup.fromPath q ∈ N := fun q ↦ by
    show MulOpposite.op (QuotientGroup.mk' N (FundamentalGroup.fromPath q)) = 1 ↔ _
    rw [MulOpposite.op_eq_one_iff]
    exact QuotientGroup.eq_one_iff _
  have hval : ∀ {a : X} (p : Path a a), τ.toFun p = PathTransport.loopValue β
      ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (x : X) a)).trans
        ((Path.Homotopic.Quotient.mk p).trans
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (x : X) a)).symm)) :=
    fun p ↦ rfl
  have hall := h _ τ fun a p hp ↦ by
    have ha : a ∈ R := by simpa using hp 0
    obtain ⟨δ, hδ⟩ := hR.joinedIn x x.2 a ha
    rw [hval]
    set A := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (x : X) a) with hA
    set d := Path.Homotopic.Quotient.mk δ with hd
    set c := Path.Homotopic.Quotient.mk p with hc
    have e : A.trans (c.trans A.symm) =
        (A.trans d.symm).trans ((d.trans (c.trans d.symm)).trans (d.trans A.symm)) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
      congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc d.symm d,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc d.symm d,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    have hinv : (A.trans d.symm).trans (d.trans A.symm) =
        Path.Homotopic.Quotient.refl (x : X) := by
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc d.symm d,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
    have hmid : PathTransport.loopValue β (d.trans (c.trans d.symm)) = 1 := by
      refine (hv _).2 (Subgroup.subset_normalClosure ?_)
      have hq : ∀ t, (δ.trans (p.trans δ.symm)) t ∈ R := Path.trans_mem hδ
        (Path.trans_mem hp (Path.symm_mem hδ))
      refine ⟨FundamentalGroup.fromPath (.mk ((δ.trans (p.trans δ.symm)).subtypeMk hq)), ?_⟩
      show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.map _ _)) = _
      rw [hd, hc, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      congr 2
    rw [e, PathTransport.loopValue_trans, PathTransport.loopValue_trans, hmid, one_mul,
      ← PathTransport.loopValue_trans, hinv, PathTransport.loopValue_refl]
  refine eq_top_iff.2 fun q _ ↦ ?_
  obtain ⟨γ, rfl⟩ :
      ∃ γ : Path (x : X) x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
    Path.Homotopic.Quotient.mk_surjective q
  have := hall x γ
  rw [hval, PathTransport.loopValue_trans, PathTransport.loopValue_trans,
    PathTransport.loopValue_symm, ← mul_assoc, conj_eq_one_iff] at this
  exact (hv _).1 this

end SmithConjecture
