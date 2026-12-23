import Canon.Other.Proofs.FiniteType.ThreeManifold.GraphFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgerySplit
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans

/-!
# Finite type invariants and `Y_n`-equivalence: proofs

Cutting a graph clasper of degree `n` at its edges leaves `n` claspers of degree one with the same
surgery, of which every proper subfamily changes nothing.

## Main results

* `Canon.IsYEquivalent.finiteType_invariant_eq_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A manifold that is `Y_n`-equivalent to `M` is `Y_1`-equivalent to it, and no invariant of type
less than `n` tells the two apart.

Route: along `EqvGen` it suffices to treat one surgery on a clasper with `n` nodes. All edges
between nodes are cut by Hopf pairs of leaves (`GraphClasper.exists_split_of_model` with the model
`Clasper.exists_edgeSplit`); in a proper family of the pieces one piece may get a disk-leaf, so
is tame (`GraphClasper.exists_isTamingMap_of_isAdmissible`), and surgery on the family gives
the manifold back (`isFramedSurgery_self_of_split`). So the whole surgery is one of degree one
(`isYSurgery_one_of_split`), and the alternating sum over the pieces, a difference of the two
classes up to sign, lies in every step up to `n`
(`single_sub_single_mem_graphSchemeFiltration_of_split`); departure: where the source reads the
result off the one-member scheme and the descent of the filtration, descent is proved only for
these schemes of degree-one claspers (`schemeSum_mem_graphSchemeFiltration`). -/
theorem IsYEquivalent.finiteType_invariant_eq_proved {n : ℕ} (hn : 1 ≤ n)
    {M M' : ClosedOrientedManifold 3} (h : IsYEquivalent n M M') :
    ∃ h' : IsYEquivalent 1 M M', ∀ (A : Type*) [AddCommGroup A] (d : ℕ)
      (v : (YClass M →₀ ℤ) →+ A), d < n → IsYFiniteTypeInvariant M d v →
        v (Finsupp.single (Quot.mk _ ⟨M, Relation.EqvGen.refl M⟩) 1) =
          v (Finsupp.single (Quot.mk _ ⟨M', h'⟩) 1) := by
  let c : ∀ N, IsYEquivalent 1 M N → YClass M := fun N hN => Quot.mk _ ⟨N, hN⟩
  have key : ∀ N N', IsYEquivalent n N N' → IsYEquivalent 1 N N' ∧
      ∀ (h₁ : IsYEquivalent 1 M N) (h₂ : IsYEquivalent 1 M N') (m : ℕ), m ≤ n →
        Finsupp.single (c N' h₂) (1 : ℤ) - Finsupp.single (c N h₁) 1 ∈
          graphSchemeFiltration M m := by
    intro N N' hNN'
    induction hNN' with
    | rel N N' hr =>
      rcases hr with hs | hhom
      · exact ⟨IsYEquivalent.isYEquivalent_one hn (.rel _ _ (.inl hs)),
          fun h₁ h₂ m hm => hs.single_sub_single_mem hn h₁ h₂ hm⟩
      · refine ⟨.rel _ _ (.inr hhom), fun h₁ h₂ m _ => ?_⟩
        rw [show c N' h₂ = c N h₁ from (Quot.sound hhom).symm, sub_self]
        exact zero_mem _
    | refl N => exact ⟨.refl N, fun h₁ h₂ m _ => by simp [c, zero_mem]⟩
    | symm N N' _ ih =>
      exact ⟨ih.1.symm, fun h₁ h₂ m hm => by simpa using neg_mem (ih.2 h₂ h₁ m hm)⟩
    | trans N N' N'' _ _ ih ih' =>
      refine ⟨ih.1.trans _ _ _ ih'.1, fun h₁ h₃ m hm => ?_⟩
      have h₂ : IsYEquivalent 1 M N' := h₁.trans _ _ _ ih.1
      simpa using add_mem (ih'.2 h₂ h₃ m hm) (ih.2 h₁ h₂ m hm)
  obtain ⟨h', hmem⟩ := key M M' h
  refine ⟨h', fun A _ d v hd hv => ?_⟩
  have := hv (hmem (.refl M) h' (d + 1) hd)
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

end Canon
