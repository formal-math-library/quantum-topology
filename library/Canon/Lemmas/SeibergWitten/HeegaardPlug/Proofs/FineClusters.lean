/-
The monopoles of fine fields form clusters with labels.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeroEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SpinGenerators

/-!
# Clusters for fine fields

The monopoles for large multiples of a fine field form clusters, whose labels are the generators of
the Heegaard diagram, also on the way to a static field.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_isClusterLabelling`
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

/-- **The clusters of fine fields**, on the way from the field of the plug to a static field.  The
degrees `D` of the labels may belong to any references, as long as trajectories do not raise the
labels. -/
theorem IsAligning.exists_holds_isClusterLabelling (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    (hcl : (F 0).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (hLT : L ≤ T) :
    ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ρ)) →
      ∀ η > 0, η ≤ 1 → ∀ a, a + η ≤ L → (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + η < (F 0).action x.1.1 + k) →
      ∀ x ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower), ∀ x₁,
      (∀ j, P j (x₁ j) ∈ SymmetricProductSpace.points x) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η' N => ∀ (G G₀ : ExactField (-o)) Q,
        N.IsStill η' x₁ G → G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∃ (G' : ℝ → ExactField (-o)) (β : ℝ → ℝ), IsMildSegment G' ∧
          (∀ t, (G' t).frame = N.frame ∧ (G' t).field = G₀.field + t • (G.field - G₀.field)) ∧
          ContinuousOn β (Icc 0 1) ∧ (∀ b, G₀.IsZeroEnergy m b → β 0 = b) ∧
          ∀ C : ℝ, ∀ᶠ r in atTop, ∀ {J : Type} {x₀ : J → E.SymProduct} {v : J → Y → Fin 3 → ℝ}
            {D : E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ},
            (F n).HasLabelDegrees Q x₀ v ρ r K D →
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ (B : ℕ → ℝ) (N : ℕ),
              KeepsLabels (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                ((F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1)
                (fun (_ : Unit) _ => (r • (G₀.field + t • (G.field - G₀.field)), 0)) B N 0
                  (C * r)) →
            (Q.opposite.datum r).IsClusterLabelling
              ((F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1)
              (fun t => r • (G₀.field + t • (G.field - G₀.field))) (Real.pi * r)⁻¹ β a η
                (C * r) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hxT (x : E.spinGenerators s) :
      x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  have hinj : Function.Injective fun x : E.spinGenerators s => x.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  have hc0 (x : E.spinGenerators s) : c.symm 0 ∉ SymmetricProductSpace.points x.1.1 := fun hp =>
    (hD.nodup_points (hxT x)).2 _ hp (mem_image_of_mem _ (by simp))
  obtain ⟨ε₀, hε₀, hener⟩ := exists_forall_energy_le_of_mem_labelSet hD hF hA.toIsShrinking hm hm1
  refine ⟨ε₀, hε₀, fun ρ hρ hfine K hK hK1 hK2 η hη hη1 a haL hgap x hx x₁ hx₁ => ?_⟩
  set g := E.genus + 1 - 1
  set μ' := η / (2 * (g + 1))
  have hμ' : 0 < μ' := by positivity
  have hgμ : g * μ' < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  refine ((hA.holds_exists_isMildSegment hF hD ht hv hw hx hx₁ hμ').and
    (HoldsForFineFields.of_eventually
      (Q := fun {n _ _ _ _} _ _ => ((F n).IsThin ∧ (F n).HasMildZeros) ∧ _ ∧ _)
      ((((hF.eventually_isThin hD.lt).and (hv.mono fun _ h => h.hasMildZeros)).and
        ((hener ρ hρ hfine).and
          (hF.eventually_mem_spinGenerators (s := s) hD hz ht hcl hA.toIsShrinking hfine μ'))).mono
            fun n hn _ => hn))).mono ?_
  rintro n _ H μ B η' N - ⟨hseg, ⟨hthin, hF0⟩, hener, hgen⟩ G G₀ Q hG hfr hfo hQ rfl hs
  have hfine' := (hF.isFine_iff n).2 hfine
  have hact := hF.action_eq n
  have hgap' : ∀ (x : E.spinGenerators s) (k : ℕ),
      (F n).action x.1.1 + k ≤ a ∨ a + η < (F n).action x.1.1 + k := hact ▸ hgap
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F n).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    linarith [PlugField.action_nonneg hF0 (hc0 x)]
  obtain ⟨G', hG', hGf, hvar, hGb⟩ := hseg G G₀ hG hfr hfo
  have hG0 : (G' 0).field = G₀.field := by rw [(hGf 0).2, zero_smul, add_zero]
  have hQ' : IsFieldPath Q (G' 0) := ⟨fun t => (hQ.frame_eq t).trans (hfr.trans (hGf 0).1.symm),
    fun t y => hG0 ▸ hQ.form_eq t y⟩
  obtain ⟨β, hβ, hβE⟩ := hG'.exists_isZeroEnergy hm hm1
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  refine ⟨G', β, hG', hGf, hβ,
    fun b hb => (hβE 0 h0).eq (hG'.hasMildZeros 0 h0) hm hm0 (hGb _ hm hm1 b hb), fun C => ?_⟩
  choose W τ hW using fun t => (G' t).exists_isVacuumData (n := fun _ => Q.direction)
    (hm.comp contMDiff_snd) fun _ => hm0
  obtain ⟨C', hC'⟩ := hener G' hG'.toIsMildPath μ' hvar _ _ fun t => (hW t).1 0
  obtain ⟨R, hR⟩ := hgen G' hG'.toIsMildPath hvar (G' 0)
    (fun z hz k => (hvar 0 h0).frame_eq z hz k) Q hQ' hm1 hs _ _ fun t => (hW t).1 0
  have hGf' (t : ℝ) : G₀.field + t • (G.field - G₀.field) = (G' t).field := (hGf t).2.symm
  simp only [hGf']
  apply IsMildSegment.eventually_isClusterLabelling
  all_goals first
    | exact hD | exact hthin | exact hF0 | exact hfine' | exact hG' | exact hvar | exact hgμ
    | exact hη | exact hη1 | exact hQ' | exact hm1 | exact fun t => (hW t).1 0 | exact hβ
    | exact hβE | exact hK | exact hK1 | exact hK2 | exact hinj | exact hxT | exact haL
    | exact hgap' | skip
  · exact hC'.mono fun r h t ht P t' hP hd z hz x k hk hzl =>
      h t ht P t' hP hd z hz _ (hxT x) k (hkT x k hk) hzl
  · exact (eventually_ge_atTop R).mono fun r hr t ht z hz hzL y' hy' k hk =>
      ⟨⟨⟨y', hy'.2, hy'.1⟩, hR t ht r hr z hz hzL ⟨y', hy'.2, hy'.1⟩ k hk⟩, rfl⟩

end SeibergWitten.HeegaardPlug
