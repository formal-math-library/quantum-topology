/-
The cusps of a cusped hyperbolic 3-manifold.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.ThreeDIndex.Invariance

/-!
# The cusps of a cusped hyperbolic 3-manifold

By the thick–thin decomposition an oriented hyperbolic 3-manifold of finite volume consists of a
compact part and finitely many cusps, each of them the product of a torus and a half-line.  So the
manifold is compact only if it has no cusps, and the cusped hyperbolic 3-manifolds are the oriented
hyperbolic 3-manifolds that have a cusp basis with at least one cusp.

## Main result

* `Hyperbolic.CompleteStructure.isCuspedManifold_iff_exists_cuspBasis`: an oriented structure is
  that of a cusped hyperbolic 3-manifold exactly when it has a cusp basis with at least one cusp.
-/

namespace Hyperbolic.CompleteStructure

/-- **The cusps of a cusped hyperbolic 3-manifold.**  An oriented complete hyperbolic structure has
finite volume on a space that is not compact exactly when the space consists of a compact part and
of `k ≠ 0` cusps, each of them the product of a torus and a half-line. -/
theorem isCuspedManifold_iff_exists_cuspBasis {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) :
    S.IsCuspedManifold ↔ S.IsOriented ∧ ∃ k, k ≠ 0 ∧ Nonempty (S.CuspBasis k) := by
  constructor
  · rintro ⟨ho, hv, hc⟩
    obtain ⟨k, ⟨c⟩⟩ := S.exists_cuspBasis_of_le ho hv
    refine ⟨ho, k, ?_, ⟨c⟩⟩
    rintro rfl
    obtain ⟨g, a, b, -, -, -, -, K, hK, hcov⟩ := c.isCuspBasis
    exact hc (S.compactSpace_of_forall_exists_mem hK fun p => by simpa using hcov p)
  · rintro ⟨ho, k, hk, ⟨c⟩⟩
    obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := c.isCuspBasis
    refine ⟨ho, S.volume_lt_top_of_cusps g a b c.meridian c.longitude hab hm hl hK hcov,
      fun _ => hk ?_⟩
    obtain ⟨L, hL, hL'⟩ := S.exists_isCompact_forall_exists_mem
    exact S.eq_of_cusps g a b c.meridian c.longitude hab hm hl hsep hK hcov
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) hL fun p => (hL' p).imp fun γ h => ⟨h.1, Or.inl h.2⟩

end Hyperbolic.CompleteStructure
