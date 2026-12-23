import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimpleLoopRoot
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height

/-!
# The lifts of an essential circle

An essential circle is no proper power, so, when the elements that fix an edge lie in a cyclic
group, two classes at one circle with one edge differ by a path in the circle: a lift of the
circle is determined by its edge.

## Main results

* `Canon.DualCurves.injective_lift_edge`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon.DualCurves

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [ConnectedSpace M]
  {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

/-- An essential circle is a simple closed curve of a class that is no proper power. -/
theorem natAbs_eq_one_of_zpow_eq_coreLoop (o : ManifoldOrientation (𝓡 2) M) (c : Fin C.card)
    (hess : ¬ (C.coreLoop c).Homotopic (Path.refl _))
    {d : FundamentalGroup M (C.band c (0, 0))} {n : ℤ}
    (hn : d ^ n = FundamentalGroup.fromPath (.mk (C.coreLoop c))) : n.natAbs = 1 :=
  ((C.isAnnularBand c).parallel 0).natAbs_eq_one_of_zpow_eq o (C.coreLoop c) (fun _ => rfl)
    (fun h => hess (Path.Homotopic.Quotient.exact h)) hn

/-- The pieces over an essential circle are told apart by their edges. -/
theorem injective_lift_edge (o : ManifoldOrientation (𝓡 2) M) (c : Fin C.card)
    (hess : ¬ (C.coreLoop c).Homotopic (Path.refl _))
    (hcyc : ∀ u v, T.Adj u v → ∃ d : FundamentalGroup M x₀,
      ∀ g : FundamentalGroup M x₀, g • (u, v) = (u, v) → g ∈ Subgroup.zpowers d) :
    Injective (Piece.lift (C.edge.restrict (C.core_subset_bandCores c))) := by
  set b := C.band c (0, 0)
  have hb : b ∈ C.core c := C.apply_zero_mem_core c 0
  set L := C.edge.restrict (C.core_subset_bandCores c)
  have hrep : ∀ P : Piece x₀ (C.core c), ∃ p, Piece.of hb p = P := fun P => by
    obtain ⟨x, hx, p, rfl⟩ := P.exists_of
    obtain ⟨η, hη⟩ := C.joinedIn_core c hx hb
    exact ⟨p.trans (.mk η), Piece.of_trans hx hb p η hη⟩
  intro P Q h
  obtain ⟨p, rfl⟩ := hrep P
  obtain ⟨q, rfl⟩ := hrep Q
  set g : FundamentalGroup M x₀ := FundamentalGroup.fromPath (q.trans p.symm)
  have hq : Piece.of hb q = g⁻¹ • Piece.of hb p := by
    rw [Piece.smul_of, inv_inv]
    show Piece.of hb q = Piece.of hb ((q.trans p.symm).trans p)
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [hq, Piece.lift_smul] at h
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set φ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  set ℓ := φ.symm (FundamentalGroup.fromPath (.mk (C.coreLoop c)))
  have hℓ : ℓ • Piece.of hb (.mk γ) = Piece.of hb (.mk γ) :=
    (Piece.smul_mk_eq_iff ℓ hb γ).2 ⟨FundamentalGroup.fromPath (.mk
      ⟨⟨fun t => ⟨C.coreLoop c t, C.coreLoop_mem_core c t⟩,
        (C.coreLoop c).continuous.subtype_mk _⟩, Subtype.ext (C.coreLoop c).source,
        Subtype.ext (C.coreLoop c).target⟩), rfl⟩
  obtain ⟨d, hd⟩ := hcyc _ _ (C.adj b (C.core_subset_bandCores c hb) (.mk γ))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (hd g⁻¹ (show g⁻¹ • L.toFun b hb (.mk γ) = L.toFun b hb (.mk γ) from h.symm))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hd ℓ (by
    show ℓ • L.toFun b hb (.mk γ) = L.toFun b hb (.mk γ)
    exact ((Piece.lift_smul L ℓ (Piece.of hb (.mk γ))).symm.trans (congrArg _ hℓ))))
  have h1 := C.natAbs_eq_one_of_zpow_eq_coreLoop o c hess (d := φ d) (n := n) (by
    rw [← map_zpow, hn, MulEquiv.apply_symm_apply])
  have hdfix : d • Piece.of hb (.mk γ) = Piece.of hb (.mk γ) := by
    rcases Int.natAbs_eq_iff.1 h1 with rfl | rfl
    · rwa [← hn, zpow_natCast, pow_one] at hℓ
    · rw [← hn, zpow_neg, zpow_natCast, pow_one, inv_smul_eq_iff] at hℓ
      exact hℓ.symm
  rw [hq, ← hk]
  exact (MulAction.mem_stabilizer_iff.1
    (zpow_mem (show d ∈ MulAction.stabilizer _ _ from hdfix) k)).symm

end Canon.DualCurves

end
