/-
Clusters of monopoles for numbers that fall fast with the action.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.MonopoleFloer.Lines.BoundedDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.KeptLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LoweredActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SpinGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters

/-!
# Clusters for lowered numbers

The pairs near the generators of a plug have numbers that depend on their phases. If a trajectory
changes the label, the action falls, and the number changes by a bounded amount. So the numbers
become degrees of clusters if a function is added that falls fast enough with the action.

## Main result

* `SeibergWitten.HeegaardPlug.exists_eventually_isClusterLabelling_add`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Clusters for lowered numbers**: any numbers of the pairs near the generators become degrees of
clusters, if they are changed by a function that falls fast enough with the action. -/
theorem exists_eventually_isClusterLabelling_add {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {A : ℕ → Set Y}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hLT : L ≤ T) {a : ℝ} (hA : IsShrinking F A) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      ∀ η > 0, η ≤ 1 → a + η ≤ L → (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + η < (F 0).action x.1.1 + k) → ∀ μ : ℝ,
      (E.genus + 1 - 1 : ℕ) * μ < η → ∀ C : ℝ, ∀ᶠ n in atTop, ∀ G : ℝ → ExactField (-o),
        IsMildSegment G → (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G t) L μ) →
        ∀ Q, IsFieldPath Q (G 0) → Q.direction = m →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ β : ℝ → ℝ,
          ContinuousOn β (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, (G t).IsZeroEnergy m (β t)) →
          ∀ᶠ r in atTop, ∀ (J : Type) (x₀ : J → E.SymProduct) v D,
            (F n).HasLabelDegrees Q x₀ v ε₁ r K D → ∃ B : ℤ, ∀ f : E.SymProduct × ℕ → ℤ,
              (∀ (x y : E.spinGenerators s) (k l : ℕ),
                (F 0).action x.1.1 + k < (F 0).action y.1.1 + l → (F 0).action y.1.1 + l ≤ a →
                  B ≤ f (x.1.1, k) - f (y.1.1, l)) → (Q.opposite.datum r).IsClusterLabelling
                ((F n).gradedSet m ε₁ r a (fun q z => D q z + f q)
                  fun x : E.spinGenerators s => x.1.1)
                (fun t => r • (G t).field) (Real.pi * r)⁻¹ β a η (C * r) := by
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
  obtain ⟨ε₁, hε₁, hmem⟩ := exists_forall_exists_mem_gradedSet hD hF hA hm hm1 hgT
  obtain ⟨ε₂, hε₂, hen⟩ := exists_forall_energy_le_of_mem_labelSet hD hF hA hm hm1
  obtain ⟨ε₃, hε₃, hlt⟩ := exists_forall_exists_lt hD hF hA hm hm1
    (fun y x u hu n h hn => (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu h hn) hgT hgd
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε' hε' hfine K hK hK1 hK2 η hη hη1 hηL hgap μ hμη
    C => ?_⟩
  obtain ⟨hε'1, hε'⟩ := lt_min_iff.1 hε'
  obtain ⟨hε'2, hε'3⟩ := lt_min_iff.1 hε'
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  filter_upwards [hmem ε' hε'1 hfine K hK hK1 hK2 a hkT, hF.eventually_isThin hD.lt,
    hen ε' hε'2 hfine, hF.eventually_mem_spinGenerators (s := s) hD hz ht (hcl 0) hA hfine μ,
    hlt ε' hε'3 hfine K hK hK1 hK2 a C hkT, hv] with n hmem hthin hen hspin hlt hv G hG hvar Q hQ
    hQm hs β hβ hβ0
  subst hQm
  replace hfine := (hF.isFine_iff n).2 hfine
  obtain ⟨W, τ, hW⟩ := hG.exists_isVacuumData hm hm1
  obtain ⟨C', hC'⟩ := hen G hG.toIsMildPath μ hvar W τ hW
  obtain ⟨R₀, hR₀⟩ := hspin _ hG.toIsMildPath hvar (G 0)
    (hvar 0 (left_mem_Icc.2 zero_le_one)).frame_eq Q hQ hm1 hs W τ hW
  obtain ⟨κ, hκ⟩ := hG.exists_forall_isMotion hvar
  -- the frame does not depend on the strength
  have hfr (r : ℝ) : (Q.opposite.datum r).frame = fun k x => -(G 0).frame k x := by
    funext k x
    exact congrArg Neg.neg (congrFun₂ (hQ.frame_eq r) k x)
  have hev {Φ : (f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) →
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ → ℝ → Prop}
      (h : ∀ f hf, ∀ᶠ r in atTop, Φ f hf r) :
      ∀ᶠ r in atTop, Φ _ (Q.opposite.datum r).isLocalFrameOn r := by
    filter_upwards [h _ (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (G 0).isFrame)] with r h
    have h1 f hf (h0 : f = fun k x => -(G 0).frame k x) : Φ f hf r := by
      subst h0
      exact h
    exact h1 _ _ (hfr r)
  have key := hG.eventually_isClusterLabelling hD hthin hfine hm1 hK hK1 hK2 hgen hgT
    hv.hasMildZeros hvar hμη hη hη1 hQ hW hβ hβ0 hηL (by rwa [hF.action_eq]) (C := C) (C' := C') ?_
    ?_
  · have hsm {x : MonopoleFloer.Field Y} (r : ℝ) (hx : IsSmoothField x) :
        IsSmoothField (x.1, (√r)⁻¹ • x.2) :=
      ⟨hx.1, (contMDiff_const (c := (√r)⁻¹) (I' := 𝓘(ℝ, ℝ))).smul hx.2⟩
    filter_upwards [key, hev fun f hf => hmem f hf κ, hev fun f hf => hlt f hf κ,
      eventually_gt_atTop 0] with r key hmem hlt hr J x₀ v D hD'
    have hκ' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (F n).IsMotion (A n) (Q.opposite.datum r).frame κ
        fun _ => (G t).field := hfr r ▸ hκ t ht
    obtain ⟨hlab, hgauge⟩ := hD'.isLabelling hD hthin hfine hm1 hK hK1 hK2 hgen hgT hr a
    obtain ⟨k, e, he, hk, he', hD'⟩ := hD'
    -- the numbers depend on the phases only
    have h1 := const_mem_gaugeGroup (Y := Y) (z := 1) norm_one
    have hph (q z w) (hz : (F n).IsClear Q.direction K z) (hw : (F n).IsClear Q.direction K w)
        (h : (F n).phaseClass Q.direction K z w = 1) : D q z = D q w := by
      have h2 : logClass K (fun _ => 1) = 1 := logClass_eq_one ⟨0, continuousOn_const, by simp⟩
      have h3 := (he' 1).2 _ h1
      rw [h2, one_mul, right_eq_add] at h3
      rw [(hD' q z w hz hw).2 _ h1 (h.trans h2.symm), h3, add_zero]
    have hfield (t : ℝ) : r • (G t).field =
        r • (G 0).field + t • (r • ((G 1).field - (G 0).field)) := by
      funext y
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        ExactField.field_eq_of_segment hG.frame_eq hG.form_eq t y]
      module
    obtain ⟨B, hB⟩ := SliceDatum.exists_forall_abs_degree_sub_le (D := Q.opposite.datum r) hlab
      hgauge (w := r • (G 0).field) (w' := r • ((G 1).field - (G 0).field))
      (fun t => hfield t ▸ ExactField.isTame_opposite (Q.opposite.isLocalFrameOn r)
        (hG.frame_opposite hQ r t) (Q.opposite.datum r).field r)
      (fun t ht x => hfield t ▸ hmem _ (hκ' t ht) D hph x) (C * r)
    refine ⟨B + 1, fun f hf => key (x₀ := (Empty.elim : Empty → E.SymProduct)) (v := Empty.elim)
      ⟨k, e, he, hk, he', fun q z w hz hw => ⟨?_, fun γ hγ h => ?_⟩⟩ fun t ht B' N =>
        KeepsLabels.of_forall_exists_le (hmem _ (hκ' t ht) _ fun q z w hz hw h => ?_)
          (fun z hz hzC l hl => ?_) B' N⟩
    · rintro δ ⟨-, ⟨⟩, -⟩
    · exact (congrArg (· + f q) ((hD' q z w hz hw).2 γ hγ h)).trans (add_right_comm _ _ _)
    · rw [hph q z w hz hw h]
    obtain ⟨t₀, ht₀⟩ := hl.exists
    have hla : (F 0).action l.label.1.1.1 + l.label.2 ≤ a := hF.action_eq n ▸ ht₀.1
    obtain ⟨i, k', h2, h3⟩ := hlt _ (hκ' t ht) z hz hzC l.label.1 l.label.2 hla
      (hl.mono fun t h => h.2.1)
    obtain h3 | ⟨h3, rfl, h4⟩ := h3
    · -- the action falls, and the degrees are bounded
      obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 h2
      have h4 (t : ℝ) (ht : t₁ ≤ t) :
          (F n).IsClear Q.direction K ((z t).1, (√r)⁻¹ • (z t).2) := by
        obtain ⟨x', -, hx', hxx'⟩ := ht₁ t ht
        exact hx'.isClear hm hm1 hfine hK1 hK2 (hgT _) (hsm r (isSmoothField_slice hz.1 t))
          fun p => (hxx' p).le.trans (by norm_num)
      have h5 (t : ℝ) (ht : t₁ ≤ t) : D (i.1.1, k') ((z t).1, (√r)⁻¹ • (z t).2) =
          D (i.1.1, k') ((z t₁).1, (√r)⁻¹ • (z t₁).2) :=
        hph _ _ _ (h4 t ht) (h4 t₁ le_rfl) <| PlugField.phaseClass_eq_one hthin hK0 hm1
          hm.continuous hK.isCompact (v := fun t => ((z t).1, (√r)⁻¹ • (z t).2))
          (hz.1.2.continuous.const_smul (√r)⁻¹) fun t' ht' =>
            h4 t' (by rw [uIcc_of_le ht] at ht'; exact ht'.1)
      have hia : (F n).action i.1.1 + k' ≤ a := by
        rw [hF.action_eq]
        exact h3.le.trans hla
      have h6 := abs_le.1 (hB t ht z (hfield t ▸ hz) hzC
        ⟨l.label, l.degree + f (l.label.1.1.1, l.label.2)⟩
        ⟨(i, k'), -D (i.1.1, k') ((z t₁).1, (√r)⁻¹ • (z t₁).2)⟩
        (hl.mono fun t h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩)
        (eventually_atTop.2 ⟨t₁, fun t ht => ⟨hia, ht₁ t ht, by rw [neg_neg]; exact h5 t ht⟩⟩))
      have h7 := hf i l.label.1 k' l.label.2 h3 hla
      refine ⟨⟨(i, k'), -(D (i.1.1, k') ((z t₁).1, (√r)⁻¹ • (z t₁).2) + f (i.1.1, k'))⟩,
        .inr ⟨?_, ?_⟩, eventually_atTop.2 ⟨t₁, fun t ht => ⟨hia, ht₁ t ht, ?_⟩⟩⟩
      · rwa [← hF.action_eq n] at h3
      · dsimp only at h6 ⊢
        linarith [h6.1]
      · rw [neg_neg]
        exact congrArg (· + f (i.1.1, k')) (h5 t ht)
    · -- the label and the phase stay
      obtain rfl := hgen h3
      refine ⟨l, le_rfl, h2.mono fun t ht => ⟨ht₀.1, ht, ?_⟩⟩
      exact (congrArg (· + f _) (hph _ _ _ (h4 t t).1 (h4 t₀ t).1 (h4 t t₀).2)).trans ht₀.2.2
  · filter_upwards [hC'] with r hr s hs P t hP hPQ x hx i k hk
    exact hr s hs P t hP hPQ x hx _ (hgT i) k (hkT i k (by rwa [hF.action_eq] at hk))
  · filter_upwards [eventually_ge_atTop R₀] with r hr t ht x hx hxL y hy k hk
    exact ⟨⟨⟨y, hy.2, hy.1⟩, hR₀ t ht r hr x hx hxL ⟨y, hy.2, hy.1⟩ k hk⟩, rfl⟩

end SeibergWitten.HeegaardPlug
