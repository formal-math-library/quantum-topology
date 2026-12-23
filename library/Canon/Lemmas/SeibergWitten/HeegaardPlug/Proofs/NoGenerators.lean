/-
Without generators of a spin-c structure there are no monopoles of low energy.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegreesExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SpinGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildPath

/-!
# Spin-c structures without generators

If a Heegaard diagram has no generators of a spin-c structure, then the monopoles for large
multiples of the field of its plug have large energies.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.eventually_isClusterLabelling`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}

/-- **Without generators** there are no monopoles of low energy. -/
theorem IsThinning.eventually_isClusterLabelling [IsEmpty (E.spinGenerators s)] (hF : IsThinning F)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) (ht : (F 0).HasTime)
    (hcl : (F 0).HasClasses E.upperBody E.lowerBody) (hF0 : ∀ n, (F n).HasMildZeros)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hA : IsShrinking F A) {a : ℝ} (ha : a < L) :
    ∀ᶠ n in atTop, ∀ Q, IsFieldPath Q (F n).toExactField →
      (∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, (F n).IsZeroEnergy Q.direction b →
      ∀ᶠ r in atTop, ∃ (lab : GradedLabel (fun l : E.spinGenerators s × ℕ =>
        (F n).action l.1.1.1 + l.2) → Set (MonopoleFloer.Field Y)) (η C : ℝ),
          (Q.opposite.datum r).IsClusterLabelling lab (fun _ => r • (F n).field) (Real.pi * r)⁻¹
            (fun _ => b) a η C := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨ε, hε, hfine⟩ := exists_forall_isFine (F 0) hD.isCurveFamily_lower
    hD.isCurveFamily_upper hD.crosses hD.disjoint_lower hD.closedBall_subset
  replace hfine := hfine (ε / 2) (half_pos hε) (half_lt_self hε)
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := hfine.exists_forall_hasLogOn hD
  filter_upwards [hv, hF.eventually_isThin hD.lt, hA.eventually_disjoint_middle hF hD.lt,
    hF.eventually_mem_spinGenerators (s := s) hD hz ht hcl hA hfine 0] with
    n hv hthin hdis hgen Q hQ hQ1 hs b hb
  have hvar : (F n).IsVariant (A n) (F n).toExactField L 0 :=
    { hv with
      isClosed := hA.isClosed n
      handles_subset := (hA.handles_subset n).trans interior_subset
      disjoint := hdis
      frame_eq := fun _ _ _ => rfl
      form_eq := fun _ _ => rfl }
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  obtain ⟨W, τ, hW, -⟩ := (F n).exists_isVacuumData (n := fun _ => Q.direction)
    (Q.contMDiff_direction.comp contMDiff_snd) fun _ => Q.direction_ne_zero
  have hmild := (hF0 n).isMildPath_const
  obtain ⟨R, hR⟩ := hgen _ hmild (fun _ _ => hvar) (F n).toExactField (fun _ _ _ => rfl) Q hQ hQ1 hs
    _ _ fun _ => hW 0
  have h0 : 0 < min 1 (L - a) := lt_min one_pos (sub_pos.2 ha)
  filter_upwards [IsMildSegment.eventually_isClusterLabelling hD hthin ((hF.isFine_iff n).2 hfine)
    hQ1 hK hK1 hK2 (y := fun x : E.spinGenerators s => x.1.1) (fun x => isEmptyElim x)
    (fun x => isEmptyElim x) (hF0 n) (hF0 n).isMildSegment (fun _ _ => hvar) (μ := 0)
    (by rwa [mul_zero]) h0 (min_le_left _ _) hQ (fun _ => hW 0) continuousOn_const (fun _ _ => hb)
    (c₀ := a) (C := 0) (C' := 0) (by linarith [min_le_right 1 (L - a)]) (fun x => isEmptyElim x)
    (.of_forall fun r t _ _ _ _ _ x _ j => isEmptyElim j)
    ((eventually_ge_atTop R).mono fun r hr t ht z hz hzL y hy k hk =>
      isEmptyElim (⟨⟨y, hy.2, hy.1⟩, hR t ht r hr z hz hzL ⟨y, hy.2, hy.1⟩ k hk⟩ :
        E.spinGenerators s))] with r h
  obtain ⟨D, hD'⟩ := hthin.exists_hasLabelDegrees (Q := Q) (r := r) hK0 hQ1
    (fun γ hγ h z k hz hk => (F n).hasDegree_gaugeField hK1 hK3 hγ h hz hk)
    (y := fun x : E.spinGenerators s => x.1.1) (v := fun _ => 0) (ε := ε / 2)
    (fun x => isEmptyElim x) fun x => isEmptyElim x
  refine ⟨_, _, _, h hD' fun t _ B N => ⟨fun _ _ _ h => ?_, fun {_ _ l} => ?_⟩⟩
  · obtain ⟨l, -⟩ := h 0 1 one_pos
    exact isEmptyElim l.label.1
  · exact isEmptyElim l.label.1

end SeibergWitten.HeegaardPlug
