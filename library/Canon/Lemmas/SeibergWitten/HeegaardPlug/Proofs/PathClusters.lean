/-
Clusters of monopoles for all variants of the field of a plug along a path.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GenericDiagram
import Canon.Lemmas.SeibergWitten.HeegaardPlug.KeptLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SpinGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroDilation

/-!
# Clusters for a path of variants

The pairs near the generators of a Heegaard diagram have numbers that fall along holomorphic discs.
Then these numbers are the degrees of clusters of monopoles for all variants of the field of the
plug, also if the frames differ: the monopoles of low level are near the generators, and the labels
do not rise along trajectories.

## Main result

* `SeibergWitten.HeegaardPlug.exists_eventually_isClusterLabelling`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The clusters of a path of variants**, for numbers of the pairs near the generators that fall
along holomorphic discs. -/
theorem exists_eventually_isClusterLabelling {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : (F 0).HasClasses E.upperBody E.lowerBody)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {A : ℕ → Set Y}
    (hA : IsShrinking F A) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (hLT : L ≤ T) {a : ℝ} :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      ∀ η > 0, η ≤ 1 → a + η ≤ L → (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + η < (F 0).action x.1.1 + k) → ∀ μ : ℝ,
      (E.genus + 1 - 1 : ℕ) * μ < η → ∀ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Ref D e,
      HasDegrees (fun n => F (φ n)) m K (range fun x : E.spinGenerators s => x.1.1) Ref D e →
      ∀ᶠ n in atTop, ∀ G : ℝ → ExactField (-o), IsMildPath G →
        (∀ t ∈ Icc (0 : ℝ) 1, (F (φ n)).IsVariant (A (φ n)) (G t) L μ) → ∀ N : ExactField (-o),
        (∀ y ∉ A (φ n), ∀ k, N.frame k y = (F (φ n)).frame k y) → ∀ Q, IsFieldPath Q N →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ᶠ r in atTop, ∀ {J : Type*} {x₀ : J → E.SymProduct} {v},
          (F (φ n)).HasLabelDegrees Q x₀ v ε₁ r K (D n r) → ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ b, (G t).IsZeroEnergy m b → ∀ (P : DataPath Y) t',
            P.frame t' = (fun k y => -(G t).frame k y) → P.direction = m →
              (P.datum t').IsClusterLabelling
                ((F (φ n)).gradedSet m ε₁ r a (D n r) fun x : E.spinGenerators s => x.1.1)
                (fun _ => r • (G t).field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r) := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  borelize Y
  have hgen : Function.Injective fun x : E.spinGenerators s => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hgd (y : E.SymProduct) (x : E.spinGenerators s) u (hu : IsWhitneyDisk
      (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) y x.1.1 u) :
      y ∈ range fun x : E.spinGenerators s => x.1.1 := by
    have h1 := (endpoints_mem hu).1
    exact ⟨⟨⟨y, h1.2, h1.1⟩, (SpinClass.mem_spinGenerators_iff_joined E x.2).2
      ⟨Quot.mk _ ⟨_, Duality.isWhitneyDisk_halfTurn hu⟩⟩⟩, rfl⟩
  obtain ⟨ε₁, hε₁, hkeep⟩ := exists_forall_keepsLabels_of_isFrameFamily hD hF hA hm hm1 hgT
    (fun y x u hu h => hE.exists_hasMaslovIndex hu h)
    (fun y x u hu n h hn => (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu h hn) hgen hgd
  obtain ⟨ε₂, hε₂, hen⟩ := exists_forall_energy_le_of_mem_labelSet hD hF hA hm hm1
  refine ⟨min ε₁ ε₂, by positivity, fun ε' hε' hfine K hK hK1 hK2 η hη hη1 hηL hgap μ hμη C φ hφ
    Ref D e hdegs => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  filter_upwards [hkeep ε' hε'1 hfine K hK hK1 hK2 φ hφ Ref D e hdegs a C hkT,
    hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt),
    hφ.tendsto_atTop.eventually (hen ε' hε'2 hfine), hφ.tendsto_atTop.eventually
      (hF.eventually_mem_spinGenerators (s := s) hD hz ht hcl hA hfine μ),
    hφ.tendsto_atTop.eventually hv] with n hkeep hthin hen hspin hv G hG hvar N hN Q hQ hQm hs
  subst hQm
  obtain ⟨W, τ, hW⟩ := hG.exists_isVacuumData hm hm1
  obtain ⟨C', hC'⟩ := hen _ hG μ hvar W τ hW
  obtain ⟨R₀, hR₀⟩ := hspin _ hG hvar N hN Q hQ hm1 hs W τ hW
  obtain ⟨β, -, hβ⟩ := hG.exists_isZeroEnergy hm hm1
  have key := hG.eventually_isClusterLabelling hD hthin ((hF.isFine_iff _).2 hfine) hm1 hK hK1 hK2
    hgen hgT hv.hasMildZeros hvar hμη hη hη1 hQ hW hβ hηL (by rwa [hF.action_eq]) (C := C)
    (C' := C') ?_ ?_
  · filter_upwards [key, hkeep G hG.isFrameFamily hG.isSmoothFunctionFamily_field fun t ht y hy =>
      ⟨(hvar t ht).frame_eq y hy, (hvar t ht).field_eq hy⟩] with r key h1 J x₀ v hdeg t ht b hb P t'
        hP hPQ
    obtain rfl := hb.eq (hG.hasMildZeros t ht) hm Q.direction_ne_zero (hβ t ht)
    have h2 (f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (h : f = fun k y => -(G t).frame k y)
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (B : ℕ → ℝ) (N : ℕ) :
        KeepsLabels hf (fun y => ∑ k, Q.direction y k • f k y) ((F (φ n)).gradedSet Q.direction ε' r
          a (D n r) fun x : E.spinGenerators s => x.1.1) (fun (_ : Unit) _ => (r • (G t).field, 0))
            B N 0 (C * r) := by
      subst h
      exact h1 t ht hf B N
    have h3 : (P.datum t').field = fun y => ∑ k, Q.direction y k • P.frame t' k y := hPQ ▸ rfl
    exact key hdeg t ht P t' hP hPQ fun B N => h3 ▸ h2 _ hP (P.isLocalFrameOn t') B N
  · filter_upwards [hC'] with r hr t ht P t' hP hPQ x hx i k hk
    exact hr t ht P t' hP hPQ x hx _ (hgT i) k (hkT i k (by rwa [hF.action_eq] at hk))
  · filter_upwards [eventually_ge_atTop R₀] with r hr t ht x hx hxL y hy k hk
    exact ⟨⟨⟨y, hy.2, hy.1⟩, hR₀ t ht r hr x hx hxL ⟨y, hy.2, hy.1⟩ k hk⟩, rfl⟩

end SeibergWitten.HeegaardPlug
