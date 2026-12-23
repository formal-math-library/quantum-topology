/-
The labels of the monopoles for large multiples of fine fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ActionGap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PathClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedFine

/-!
# The labels of the monopoles of a plug

For large multiples of a fine field the monopoles of low level lie near the generators of the
Heegaard diagram, and trajectories between them do not raise the labels. This holds for the one-form
of the plug, for the still fields that lead the lines of the generators to the handles, and for all
fields between them. Near the still field of a generator there is one monopole for each label.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_forall_isClusterLabelling`: paths of variants.
* `SeibergWitten.HeegaardPlug.exists_holds_isClusterLabelling`: the still fields.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT

/-- **The labels of the monopoles** for all variants of the field of the plug along a path. -/
theorem exists_holds_forall_isClusterLabelling
    (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) {a : ℝ} {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) : ∃ ε₀ > 0, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ η > 0, η ≤ 1 → a + η ≤ L → (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + η < (F 0).action x.1.1 + k) → ∀ μ : ℝ,
      (E.genus + 1 - 1 : ℕ) * μ < η → ∀ C : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} ξ N =>
        ∀ G G₀ Q, N.IsStar ξ x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ G' : ℝ → ExactField (-o),
            IsMildPath G' → (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G' t) L μ) →
            ∀ᶠ r in atTop, (∃ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
                (fun x => (G x).field) ε₁ r K D) ∧
              ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
                (fun x => (G x).field) ε₁ r K D → ∀ t ∈ Icc (0 : ℝ) 1, ∀ b,
                  (G' t).IsZeroEnergy m b → ∀ (P : DataPath Y) t',
                    P.frame t' = (fun k y => -(G' t).frame k y) → P.direction = m →
                      (P.datum t').IsClusterLabelling
                        ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)
                        (fun _ => r • (G' t).field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r) := by
  obtain ⟨ε₂, hε₂, hpath⟩ := exists_eventually_isClusterLabelling (s := s) hE hD hz hF ht (hcl 0)
    hshort hv hA.toIsShrinking hm hm1 hLT (a := a)
  obtain ⟨ε₃, hε₃, hseq⟩ := exists_holds_of_hasDegrees (s := s) hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT hL hm hm1
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog η hη hη1 hηL hgap μ hμ C =>
    ?_⟩
  obtain ⟨hε₁2, hε₁3⟩ := lt_min_iff.1 hε₁
  refine (hseq ε₁ hε₁3 hfine K hK hK1 hK2 hKlog (I := ℝ → ExactField (-o))
    (fun _ {n _ _ _ _} _ _ _ _ _ G' r D => (IsMildPath G' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G' t) L μ) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ b,
        (G' t).IsZeroEnergy m b → ∀ (P : DataPath Y) t',
          P.frame t' = (fun k y => -(G' t).frame k y) → P.direction = m →
            (P.datum t').IsClusterLabelling
              ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)
              (fun _ => r • (G' t).field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r))
    fun φ hφ N G G₀ Q G' D e hG hQ hdeg ⟨_, hdegs⟩ => Eventually.frequently ?_).elim fun _ hseq =>
      hseq.mono fun ξ N _ h G G₀ Q hG hQm hmild hs G' hG' hvar =>
        (h G G₀ Q hG hQm hmild hs G').mono fun r h => ⟨h.1, fun D hD => h.2 D hD ⟨hG', hvar⟩⟩
  filter_upwards [hpath ε₁ hε₁2 hfine K hK hK1 hK2 η hη hη1 hηL hgap μ hμ C φ hφ _ D e hdegs, hdeg]
    with j hpath hdeg
  rw [eventually_imp_distrib_left]
  rintro ⟨hG', hvar⟩
  filter_upwards [hpath _ hG' hvar (G₀ j) (fun y hy k => (congrFun₂ (hG j).frame_eq k y).trans
    ((N j).field.frame_eq y hy k)) (Q j) (hG j).isFieldPath (hQ j).1 (hQ j).2.2, hdeg]
    with r h hdeg using h hdeg

/-- **The labels of the monopoles** for the field of the plug and for the fields that lead the lines
of the generators to the handles. -/
theorem exists_holds_isClusterLabelling {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) : ∃ ε₀ > 0, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ η₀ > 0, ∀ C : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ b, G₀.IsZeroEnergy m b →
            ∀ N₀, (Q.datum 0).HasDegreePeriod N₀ → ∃ (d : E.spinGenerators s × ℕ → ZMod N₀)
              (b' : E.spinGenerators s → ℝ → ℝ), (∀ x k, d (x, k + 1) = d (x, k) + 2) ∧
              (∀ x, b' x 0 = b) ∧ ∀ᶠ r in atTop, (∃ D, (F n).HasLabelDegrees Q
                (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D) ∧
              ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
                (fun x => (G x).field) ε₁ r K D →
              let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
              (∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N₀) = d l.label) ∧
              (Q.opposite.datum r).IsClusterLabelling lab (fun _ => r • G₀.field) (Real.pi * r)⁻¹
                (fun _ => b) a η₀ (C * r) ∧
              ∀ x, (Q.opposite.datum r).IsClusterLabelling lab
                (fun t => r • (G₀.field + t • ((G x).field - G₀.field))) (Real.pi * r)⁻¹ (b' x) a η₀
                  (C * r) ∧
              ∀ (q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (hq : ∀ i, IsTame
                (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (q i)),
                (Q.opposite.datum r).TendsToForm q (r • (G x).field) → ∀ᶠ i in atTop,
                  ∀ l deg,
                    (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).HasClusters lab a l deg →
                      ∃ y : ℕ → (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).CriticalClass,
                        ∀ k : ℕ, (F 0).action x.1.1 + k ≤ a → l (y k) = (x, k) ∧ deg (y k) = 0 ∧
                          ∀ z, l z = (x, k) → z = y k := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgen : Function.Injective fun x : E.spinGenerators s => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₁, hε₁, hclust⟩ := exists_holds_forall_isClusterLabelling (s := s) hE hD hz hF ht hcl
    hshort hwind hv hw hA hx' hLT (fun x => (hx x).trans_lt haL) hm hm1 (a := a)
  obtain ⟨ε₂, hε₂, huniq⟩ := exists_holds_exists_monopole (s := s) hE hD hz hF hcl ht hv hwind hm
    hm1 hw hA
  refine ⟨min ε₁ ε₂, by positivity, fun ε' hε' hfine K hK hK1 hK2 hKlog η₀ hη₀ C => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  obtain ⟨η₁, hη₁, hη₁0, hη₁1, hη₁L, hgap⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL hη₀
  obtain ⟨μ, hμ, hμη⟩ : ∃ μ > 0, (E.genus + 1 - 1 : ℕ) * μ < η₁ := by
    obtain ⟨μ, hμ, h1⟩ := exists_pos_mul_lt hη₁ (E.genus + 1 - 1 : ℕ)
    exact ⟨μ, hμ, h1⟩
  have hT : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : ((k + 1 : ℕ) : ℝ) < T) =>
      (Nat.lt_succ_self k).trans (Nat.lt_ceil.2 hk)).to_subtype
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  have hseg := HoldsForFineFields.finite_forall fun x : E.spinGenerators s =>
    hA.holds_exists_isMildSegment hF hD ht hv hw (hgT x) (hx' x) hμ
  have hpage := HoldsForFineFields.finite_forall
    fun i : E.spinGenerators s × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} => holds_isReference_succ
      (s := s) hE hD hz hF ht hcl hv hwind hm hm1 hw hA hx' hfine hK hK1 hK2 i.1 i.2.2
  refine ((hclust ε' hε'1 hfine K hK hK1 hK2 hKlog η₁ hη₁ hη₁1 hη₁L hgap μ hμη C).and
    ((hA.holds_isVariant_of_form_eq hF hD hv hμ.le).and (hseg.and (hpage.and
      ((huniq ε' hε'2 hfine x' hx').and hthin))))).mono fun {n _ _ _ _} η N _ h G G₀ Q hG hQm hmild
        hs b hb N₀ hN₀ => ?_
  obtain ⟨hclust, hvar₀, hseg, hpage, hU, hthin⟩ := h
  specialize hclust G G₀ Q hG hQm hmild hs
  specialize hU G G₀ Q hG hQm hs
  have hdir (y : Y) : Q.direction y ⬝ᵥ Q.direction y = 1 := by rw [hQm, hm1]
  choose G' hG' hGf hvar hzero using fun x => hseg x (G x) G₀ (hG.isStill x) hG.frame_eq hG.form_eq
  choose β hβ hβ0 using fun x => (hG' x).exists_isZeroEnergy hm hm1
  have hG0 (x) : (G' x 0).field = G₀.field := by rw [(hGf x 0).2, zero_smul, add_zero]
  have hG1 (x) : (G' x 1).field = (G x).field := by rw [(hGf x 1).2, one_smul, add_sub_cancel]
  have hQ' (x) : IsFieldPath Q (G' x 0) :=
    ⟨fun t => (hG.isFieldPath.frame_eq t).trans (hG.frame_eq.trans (hGf x 0).1.symm),
      fun t y => hG0 x ▸ hG.isFieldPath.form_eq t y⟩
  have htame (x : E.spinGenerators s) (r t : ℝ) : IsTame (Q.opposite.datum r).isLocalFrameOn
      (Q.opposite.datum r).field fun _ => (r • (G' x t).field, 0) := by
    borelize Y
    exact ExactField.isTame_opposite (Q.opposite.isLocalFrameOn r)
      ((hG' x).frame_opposite (hQ' x) r t) _ r
  obtain ⟨d, hd⟩ := hG.isFieldPath.exists_degree_eq ((hF.isFine_iff _).2 hfine) hK1 hK2 hdir hgen
    hgT (v := fun x => (G x).field) (fun x r => hG1 x ▸ htame x r 1) (by
      rw [hQm]
      refine hU.mono fun r hr x k hk => ?_
      obtain ⟨z, hz, ⟨_, hzn⟩, h⟩ := hr x k hk
      exact ⟨z, hz, hzn, h⟩) hN₀
  have hdk (x : E.spinGenerators s) (k : ℕ) (hk : (k : ℝ) < T) :
      d (x, k) = d (x, 0) + 2 * (k : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨r, ⟨z₀, z₁, i, h0, h1, -⟩, h2, -⟩ :=
        ((hpage (x, ⟨k, hk⟩) _ _ _ hG hQm hs).and hd).exists
      have h3 := h2 x k z₀ i h0
      have h4 := h2 x (k + 1) z₁ (i - 2) h1
      rw [ih ((Nat.cast_lt.2 k.lt_succ_self).trans hk)] at h3
      rw [← h4, neg_sub, sub_eq_neg_add, Int.cast_add, h3]
      push_cast
      ring
  refine ⟨fun i => d (i.1, 0) + 2 * (i.2 : ℕ), β, fun x k => ?_, fun x => ?_, ?_⟩
  · push_cast
    ring
  · exact ExactField.IsZeroEnergy.eq ((hG' x).hasMildZeros 0 ⟨le_rfl, zero_le_one⟩) hm
      (fun y h => by simpa [h] using hm1 y) (hβ0 x 0 ⟨le_rfl, zero_le_one⟩) (hzero x m hm hm1 _ hb)
  have h0 := hclust (fun _ => G₀) hmild.isMildPath_const fun _ _ =>
    hvar₀ G₀ hG.frame_eq hG.form_eq hmild
  have h1 (x : E.spinGenerators s) : ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q
      (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε' r K D →
        (Q.opposite.datum r).IsClusterLabelling
          ((F n).gradedSet m ε' r a D fun x : E.spinGenerators s => x.1.1)
          (fun t => r • (G' x t).field) (Real.pi * r)⁻¹ (β x) a η₁ (C * r) := by
    filter_upwards [hclust (G' x) (hG' x).toIsMildPath (hvar x)] with r h D hD
    exact .of_forall_mem_Icc (htame x r) (hβ x) fun t ht =>
      h.2 D hD t ht _ (hβ0 x t ht) Q.opposite r ((hG' x).frame_opposite (hQ' x) r t) hQm
  have h2 (x : E.spinGenerators s) : ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q
      (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε' r K D →
        (Q.opposite.datum r).IsClusterLabelling
          ((F n).gradedSet m ε' r a D fun x : E.spinGenerators s => x.1.1)
          (fun t => r • (G' x t).field) (Real.pi * r)⁻¹ (β x) a η₁ (C * r) →
        ∀ (q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (hq : ∀ i, IsTame
          (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (q i)),
          (Q.opposite.datum r).TendsToForm q (r • (G x).field) → ∀ᶠ i in atTop,
            ∀ l deg, (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).HasClusters
              ((F n).gradedSet m ε' r a D fun x : E.spinGenerators s => x.1.1) a l deg →
              ∃ y : ℕ → (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).CriticalClass, ∀ k : ℕ,
                (F 0).action x.1.1 + k ≤ a → l (y k) = (x, k) ∧ deg (y k) = 0 ∧
                  ∀ z, l z = (x, k) → z = y k := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ x)
    have h2 := (hG' x).eventually_exists_criticalClass (hQ' x) hdir hthin
      ((hF.isFine_iff _).2 hfine) hK1 hK2 hgT (v := fun x => (G x).field) (j := x) (hG1 x).symm
      (c₀ := a)
      (by rw [hF.action_eq]; exact hx x) (fun k hk => hkT x k (by rwa [hF.action_eq] at hk)) B η₁
    rw [hQm] at h2
    filter_upwards [h2, hU] with r h2 hU D hD hlab q hq hqr
    rw [← hG1 x] at hqr
    filter_upwards [h2 (fun k hk => hU x k hk) D hD (β x) hB _ hlab q hq hqr] with i h3 l deg hl
    exact (h3 l deg hl).imp fun y hy k hk => hy k (by rwa [hF.action_eq])
  filter_upwards [h0, eventually_all.2 h1, eventually_all.2 h2, hd] with r h0 h1 h2 h3
  refine ⟨h0.1, fun D hD => ⟨fun l z hz hzs => ?_, (h0.2 D hD 0 (left_mem_Icc.2 zero_le_one)
    b hb Q.opposite r ?_ hQm).mono le_rfl hη₁0 le_rfl, fun x => ⟨?_, h2 x D hD (h1 x D hD)⟩⟩⟩
  · have h4 : (l.label.2 : ℝ) < T := by
      have h4 : (F n).action l.label.1.1.1 + l.label.2 ≤ a := hz.1
      exact hkT l.label.1 _ (hF.action_eq n ▸ h4)
    rw [← hQm] at hz
    exact (h3.2 D hD a l z h4 hz hzs).trans (hdk l.label.1 l.label.2 h4)
  · exact congrArg (fun f k y => -f k y) (hG.isFieldPath.frame_eq r)
  · have h4 : (fun t => r • (G' x t).field) =
        fun t => r • (G₀.field + t • ((G x).field - G₀.field)) :=
      funext fun t => by rw [(hGf x t).2]
    exact h4 ▸ (h1 x D hD).mono le_rfl hη₁0 le_rfl

end SeibergWitten.HeegaardPlug
