/-
The top generator of two families that meet in lenses and one more point.
-/
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.IntegralTriples

/-!
# The top generator of lenses and one more point

In an admissible triple let two families meet in pairs of points, at the ends of two lenses, and in
one more point.  One generator takes the upper corners of all lenses.  For generic paths it is the
only chain that represents the top generator, and near the complex structure it is a top generator
over the integers for some system of orientations.

## Main results

* `RefinedNotions.OpenBookClass.holdsForGenericPath_isTopGenerator_iff_upper`: modulo two.
* `RefinedNotions.OpenBookClass.exists_nhds_isSignedTop_upper`: over the integers.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FloerAnalysis.Orientation FloerAnalysis.Degeneration Supplements.ContactIndependence
  FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {n : ℕ} {N : MultiDiagram n} {i j l : Fin n} {hjl : j ≠ l} (hk : N.k = 1) {q : ℕ}
  {σ : Equiv.Perm (Fin N.d)} {μ : Fin N.d} {em : Fin q → Fin N.d} {H : Fin q → ℝ × ℝ → N.Surface}
  (hH : IsOnceCrossed (N.pair j l hjl) σ μ em H) {θ : N.Generator j l}
  (hθ : ∀ k, H k (0, 0) ∈ SymmetricProductSpace.points θ.1)
include hk hH hθ

/-- The lenses, with the generator of the upper corners. -/
private theorem exists_table : ∃ T : RegionTable (range ∘ N.curve j) (range ∘ N.curve l)
      (range N.w) (Fin q × Bool) ((Fin q × Bool) ⊕ Unit),
    (∀ c k, T.quarter (.inl c) k = (lensQuarter c.2 k).map (Prod.mk c.1)) ∧
      (∀ k, T.quarter (.inr ()) k = none) ∧ (Nonempty (Fin q) → 2 ≤ N.d) ∧
      (∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
      (∀ x : N.Generator j l, IsBandChoice T Sum.inl x.1) ∧ lowerCount T Sum.inl θ.1 = 0 ∧
      ∀ x : N.Generator j l, lowerCount T Sum.inl x.1 = 0 → x = θ := by
  classical
  obtain ⟨T, hT, hq, hq', hd, hcl, hch, -, top, -, huniq⟩ := hH.exists_lensTable hk
  have h0 : lowerCount T Sum.inl θ.1 = 0 := Finset.sum_eq_zero fun i _ => by
    have h : (T.crossing (.inl (i, true))).1 ∈ SymmetricProductSpace.points θ.1 := by
      rw [(hT _).2, show cornerAngle true = 0 from if_pos rfl]
      exact hθ i
    exact ((Nat.add_eq_one_iff.1 ((hch θ).2 i)).resolve_left fun h0 =>
      (Multiset.count_pos.2 h).ne' h0.1).2
  exact ⟨T, hq, hq', hd, hcl, hch, h0, fun x hx => (huniq x hx).trans (huniq θ h0).symm⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin N.k) (hadm : N.IsAdmissible)
  (htc : HasTopClass (N.pair j l hjl) m) (Δ : MultiAnalyticData N)
include hadm htc

/-- **The top generator modulo two** is the generator of the upper corners, for generic paths. -/
theorem holdsForGenericPath_isTopGenerator_iff_upper :
    (Δ.pairData j l hjl).HoldsForGenericPath fun J =>
      ∀ t, IsTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) J t ↔
        t = Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  obtain ⟨T, hq, hq', hd, hcl, hch, htop, huniq⟩ := exists_table hk hH hθ
  have hne : ∀ c ∉ range Sum.inl, ∀ k, T.quarter c k = none := by
    rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']
  obtain ⟨G, hG, hdense, hP⟩ := (Δ.holdsForGenericPath_isRegularPath (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top hjl).and_of_compactSpace
      (holdsForGenericPath_count_eq_zero Sum.inl_injective hq hne hk hch hd (fun c => hcl c)
        (Δ.pairData j l hjl) m)
  refine ⟨G, hG, hdense, fun J hJG t => ?_⟩
  obtain ⟨hJ, hc⟩ := hP J hJG
  have key := fun {t} => eq_single_of_isTopGenerator (D := N.pair j l hjl) (J := J.1) (θ := t)
    Sum.inl_injective hq hne hk hch m htop huniq (hc θ htop)
  obtain ⟨θ₀, hθ₀⟩ := htc.exists_isTopGenerator_of_isRegularPath hk hadm hJ
  exact ⟨key, fun h => h ▸ key hθ₀ ▸ hθ₀⟩

/-- **The top generator over the integers**: near the complex structure the generator of the upper
corners is one for generic paths, for some system of orientations and all that agree with it near
this generator. -/
theorem exists_nhds_isSignedTop_upper (hij : i ≠ j) (hil : i ≠ l) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      (Δ.pairData j l hjl).HoldsForGenericPath fun J => J ∈ V →
        Δ.IsRegularPath 3 j l hjl J ∧ ∃ o₂, IsSignedTop Δ hjl m J θ o₂ := by
  obtain ⟨T, hq, hq', hd, hcl, hch, htop, huniq⟩ := exists_table hk hH hθ
  exact exists_nhds_signedTop Δ hij hjl hil hk m hadm htc T hq hq' hd hcl hch htop huniq

end RefinedNotions.OpenBookClass

end
