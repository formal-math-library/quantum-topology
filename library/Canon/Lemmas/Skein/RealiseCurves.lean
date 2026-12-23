/-
Realisation of families of closed curves by framed links.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Homotopy.CarriedClasses

/-!
# Closed curves realised by framed links

In a three-manifold every finite family of closed curves is freely homotopic, one by one, to the
core curves of a framed link.

## Main results

* `Skein.Homotopy.exists_hasCores_homotopic`
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Homotopy

variable [IsManifold I ∞ M] [T2Space M]

/-- Every closed curve of a manifold is freely homotopic to one through interior points. -/
theorem exists_homotopic_isInteriorPoint [FiniteDimensional ℝ E] (γ : C(Circle, M)) :
    ∃ d : C(Circle, M), d.Homotopic γ ∧ ∀ z, I.IsInteriorPoint (d z) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent (γ 1), isOpen_connectedComponent⟩
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have : PathConnectedSpace U := ChartedSpace.pathConnectedSpace_of_modelWithCorners I U
  have hγ : ∀ z, γ z ∈ U := fun z =>
    (isConnected_range γ.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨z, rfl⟩
  let γ' : C(Circle, U) := ⟨fun z => ⟨γ z, hγ z⟩, γ.continuous.subtype_mk hγ⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (γ' 1) γ'
  obtain ⟨d, hd, hdi⟩ := exists_representsLoop_isInteriorPoint (I := I) g
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨ι.comp d, (ContinuousMap.Homotopic.refl ι).comp (hd.homotopic hg),
    fun z => (isInteriorPoint_opens_iff _).1 (hdi z)⟩

/-- **Realisation of closed curves.**  In a three-manifold every finite family of closed curves
is freely homotopic, one by one, to the core curves of a framed link. -/
theorem exists_hasCores_homotopic (hE : Module.finrank ℝ E = 3) {k : ℕ}
    (γ : Fin k → C(Circle, M)) :
    ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
      ∀ i, (c i).Homotopic (γ i) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  suffices h : ∃ c : Fin k → C(Circle, M), Fibred.IsCoreSystem I (fun i => loopCurve (c i)) ∧
      ∀ i, (c i).Homotopic (γ i) by
    obtain ⟨c, hc, hcγ⟩ := h
    obtain ⟨L, b, hb, hL, hbc⟩ := exists_isFraming hE hc
    exact ⟨L, c, ⟨b, hb, hL, fun i s => (hbc i s).symm⟩, hcγ⟩
  induction k with
  | zero =>
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨c, hc, hcγ⟩ := ih fun i => γ i.castSucc
    obtain ⟨d, hd, hdi⟩ := exists_homotopic_isInteriorPoint (I := I) (γ (Fin.last k))
    obtain ⟨N, hN, hdN, hNd⟩ := FundamentalGroup.exists_isOpen_forall_homotopic
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M) d
    obtain ⟨k₀, κ, hk₀, hκ, hκN, hmiss⟩ :=
      exists_knot_mem_forall_ne hE d hdi hN hdN (fun i => loopCurve (c i)) hc.1
    have hκk : loopCurve κ = k₀ := funext hκ
    refine ⟨Fin.snoc c κ, ?_, fun i => ?_⟩
    · have e : (fun i => loopCurve ((Fin.snoc c κ : Fin (k + 1) → C(Circle, M)) i)) =
          Fin.snoc (α := fun _ => ℝ → M) (fun i => loopCurve (c i)) k₀ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last, hκk]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [e]
      exact isCoreSystem_snoc hc hk₀ hmiss
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        exact (hNd κ hκN).trans hd
      · rw [Fin.snoc_castSucc]
        exact hcγ i

end Homotopy

end Skein
