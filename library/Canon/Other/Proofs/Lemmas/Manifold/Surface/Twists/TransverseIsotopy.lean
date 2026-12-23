import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# Disjoint curves made transverse inside an open set

Finitely many disjoint curves in an open set of a surface become transverse to finitely many given
curves by an isotopy supported in the set: one after the other each is pushed to a generic parallel
away from the rest.

## Main results

* `exists_isIsotopicToIdIn_isTransverse`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- An isotopy inside an open set makes finitely many disjoint curves in it transverse to
finitely many given curves. -/
theorem exists_isIsotopicToIdIn_isTransverse (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {ι : Type*} [Finite ι] (c : ι → SimpleClosedCurve (𝓡 2) F)
    (y : Fin n → SimpleClosedCurve (𝓡 2) F)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range) {U : Set F} (hU : IsOpen U)
    (hyU : ∀ k, (y k).range ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsIsotopicToIdIn (𝓡 2) U φ ∧
      ∀ l k, (c l).IsTransverse ((y k).mapDiffeomorph φ) := by
  suffices h : ∀ m ≤ n, ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsIsotopicToIdIn (𝓡 2) U φ ∧
      ∀ l (k : Fin n), (k : ℕ) < m → (c l).IsTransverse ((y k).mapDiffeomorph φ) by
    obtain ⟨φ, hφ, ht⟩ := h n le_rfl
    exact ⟨φ, hφ, fun l k => ht l k k.2⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨Diffeomorph.refl _ _ _, IsIsotopicToIdIn.id, fun l k hk =>
      absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨φ, hφ, ht⟩ := ih (by omega)
    set j : Fin n := ⟨m, hm⟩
    set z := fun k => (y k).mapDiffeomorph φ with hz
    set V := U ∩ ⋂ k ∈ {k | k ≠ j}, (z k).rangeᶜ
    have hV : IsOpen V := hU.inter <| (toFinite _).isOpen_biInter fun k _ =>
      (z k).isCompact_range.isClosed.isOpen_compl
    have hjV : (z j).range ⊆ V := by
      rw [hz, SimpleClosedCurve.range_mapDiffeomorph]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hφ.mapsTo (hyU j hx), mem_iInter₂.2 fun k hk h => ?_⟩
      rw [SimpleClosedCurve.range_mapDiffeomorph] at h
      obtain ⟨x', hx', he⟩ := h
      exact disjoint_left.1 (hy hk) (φ.injective he ▸ hx') hx
    obtain ⟨e, he, hej, heV⟩ := exists_annularBand_subset o hV hjV
    obtain ⟨r, -, -, hr⟩ := he.exists_isTransverse_parallel c one_pos finite_empty
    obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hV he heV 0 r
    obtain ⟨ψ, rfl⟩ := hh.exists_diffeomorph
    refine ⟨φ.trans ψ, (hh.mono inter_subset_left).comp hφ, fun l k hk => ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | hk'
    · have hne : k ≠ j := fun h => by simp [h, j] at hk'
      convert ht l k hk' using 1
      refine SimpleClosedCurve.ext_toFun (funext fun t => hh.apply_of_notMem fun hm' => ?_)
      exact mem_iInter₂.1 hm'.2 k hne ⟨t, rfl⟩
    · obtain rfl : k = j := Fin.ext hk'
      refine ((hr l).of_range_eq (Eq.symm ?_) rfl).symm
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range]
      refine congrArg range (funext fun t => ?_)
      show he.parallel r t = ψ (φ (y j t))
      rw [← hmove t, hej]
      rfl

end Canon

end
