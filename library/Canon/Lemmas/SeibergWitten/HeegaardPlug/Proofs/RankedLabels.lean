/-
Degrees near the generators of a Heegaard diagram that fall with the actions, for fine fields.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RankedDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment

/-!
# Fine fields keep the labels

On the way from the field of a plug to a static field, the trajectories for large multiples of the
fields do not raise the labels, if the degrees fall fast enough with the actions.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_exists_keepsLabels`
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {m : Y → Fin 3 → ℝ} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Fine fields keep the labels**, on the way from the field of the plug to a static field. The
numbers `rank q` depend on the actions alone. -/
theorem IsAligning.exists_holds_exists_keepsLabels (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {a : ℝ}
    (ha : a < T) : ∃ rank : E.SymProduct × ℕ → ℤ, ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ →
      ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ρ)) →
      ∀ C : ℝ, ∀ x ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower), ∀ x₁,
      (∀ j, P j (x₁ j) ∈ SymmetricProductSpace.points x) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
        N.IsStill η x₁ G → G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ →
        Q.direction = m → ∀ {J : Type*} (x₀ : J → E.SymProduct) (v : J → Y → Fin 3 → ℝ),
        ∀ᶠ r in atTop, ∀ D : E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ,
          (F n).HasLabelDegrees Q x₀ v ρ r K D → ∃ k₀ : ℤ, ∀ k ≥ k₀, ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ (B : ℕ → ℝ) (N : ℕ),
              KeepsLabels (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                ((F n).gradedSet m ρ r a (fun q z => D q z + k * rank q)
                  fun x : E.spinGenerators s => x.1.1)
                (fun (_ : Unit) _ => (r • (G₀.field + t • (G.field - G₀.field)), 0)) B N 0
                  (C * r) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have hxT (x : E.spinGenerators s) :
      x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨n, hn⟩ := hv.exists
  have hk (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun hp =>
      (hD.nodup_points (hxT x)).2 _ hp (mem_image_of_mem _ (by simp))
    rw [hF.action_eq n] at h1
    linarith
  obtain ⟨rank, ε₀, hε₀, h⟩ := exists_forall_exists_keepsLabels hD hF hA.toIsShrinking hm hm1
    (fun y x u hu k hu' hk => (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu hu' hk)
    (q := fun x : E.spinGenerators s => x.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    hxT (fun y x u hu => by
      obtain ⟨hy, -⟩ := endpoints_mem hu
      exact ⟨⟨⟨y, hy.2, hy.1⟩, SpinClass.mem_spinGenerators_of_whitneyClass E (F 0).isFrame x.2
        (Duality.classEquiv (Quot.mk _ ⟨u, hu⟩))⟩, rfl⟩) hk
  refine ⟨rank, ε₀, hε₀, fun ρ hρ hfine K hK hK1 hK2 C x hx x₁ hx₁ => ?_⟩
  refine ((hA.holds_exists_isMildSegment hF hD ht hv hw hx hx₁ one_pos).and
    (HoldsForFineFields.of_eventually (Q := fun {n _ _ _ _} _ _ => _)
      ((h ρ hρ hfine K hK hK1 hK2 C).mono fun n hn _ => hn))).mono ?_
  rintro n _ H μ B η N - ⟨hseg, h⟩ G G₀ Q hG hfr hfo hQ hQm J x₀ v
  obtain ⟨G', hG', hGf, hvar, -⟩ := hseg G G₀ hG hfr hfo
  have hG0 : (G' 0).field = G₀.field := by rw [(hGf 0).2, zero_smul, add_zero]
  have hQ' : IsFieldPath Q (G' 0) := ⟨fun t => (hQ.frame_eq t).trans (hfr.trans (hGf 0).1.symm),
    fun t y => hG0 ▸ hQ.form_eq t y⟩
  simpa only [(hGf _).2] using h G' hG' 1 hvar Q hQ' hQm x₀ v

end SeibergWitten.HeegaardPlug
