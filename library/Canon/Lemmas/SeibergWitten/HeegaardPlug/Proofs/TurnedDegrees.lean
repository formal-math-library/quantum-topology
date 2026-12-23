/-
Degrees of monopoles near the generators, for fields that are joined to the same field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterEquiv
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LoweredNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMaps

/-!
# Degrees of the monopoles for two fields

Let segments lead from two fields to the same field.  Then the clusters of their monopoles are
equivalent.  If there is only one monopole with a given label for each of the two fields, both have
the same degree in their clusters.  So the degrees of these monopoles differ like the numbers of any
labels.

## Main result

* `SeibergWitten.HeegaardPlug.exists_eventually_add_eq`
-/

open Filter FloerAnalysis Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The degrees in the clusters** agree for two fields that are joined to the same field, if the
monopoles are nondegenerate and alone with their label. -/
private theorem eventually_sub_degree_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {G : Fin 2 → ℝ → ExactField o}
    (hG : ∀ i, IsMildSegment (G i)) {Q : DataPath M} (hQ : ∀ i, IsFieldPath Q (G i 0))
    (hd : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1) {Λ : Type*} {A : Λ → ℝ} {a γ η C : ℝ}
    (hγ : 0 < γ) (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l)
    (hη : 10 * η ≤ γ) (hη1 : 2 * η ≤ 1) (hC : 5 * Real.pi * (|a| + 4) + 1 ≤ C) (h₀ : ∃ l, a < A l)
    (B : ℝ) : ∀ᶠ r in atTop,
      ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : Fin 2 → ℝ → ℝ),
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |b i t| ≤ B) → (∀ i, (Q.opposite.datum r).IsClusterLabelling lab
          (fun t => r • (G i t).field) (Real.pi * r)⁻¹ (b i) a η (C * r)) →
        ∀ (z : Fin 2 → MonopoleFloer.Field M) (m : Fin 2 → GradedLabel A) (d : Fin 2 → ℤ),
          (m 1).label = (m 0).label → A (m 0).label ≤ a →
          (∀ i, z i ∈ lab (m i) ∧ (Q.opposite.datum r).HasDegree (z i) (d i) ∧
            (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • (G i 1).field, 0))
              h).IsNondegenerate (z i)) ∧ ∀ y l, IsStationary (Q.opposite.datum r).isLocalFrameOn
                (Q.opposite.datum r).field (fun _ => (r • (G i 1).field, 0)) y → y ∈ lab l →
                l.label = (m i).label → ∃ g ∈ gaugeGroup M, gaugeField
                  (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field g y = z i) →
          d 0 - (m 0).degree = d 1 - (m 1).degree := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  filter_upwards [eventually_all.2 fun i =>
      (hG i).eventually_isOfficial (hQ i) hd hγ hA hη hη1 hC h₀ B,
    eventually_all.2 fun i => (hG i).eventually_exists_labelledDatum (hQ i) hd h₀ B]
    with r h1 h2 lab b hb h z m d hm ha hz
  choose ξ ξ' hξ hξ' h1 using h1
  replace h1 (i) := (h1 i).2 lab (b i) (hb i) (h i)
  choose q hq hX using fun i => h2 i lab (b i) (hb i) (h i) 1 h11
  obtain ⟨p, hp, hXp⟩ := h2 0 lab (b 0) (hb 0) (h 0) 0 h01
  have hp' : (Q.opposite.datum r).TendsToForm p (r • (G 1 0).field) := by
    have h3 : (G 1 0).field = (G 0 0).field := funext fun y => by
      simpa using ((hQ 1).form_eq 1 y).symm.trans ((hQ 0).form_eq 1 y)
    rwa [h3]
  have h3 (i) : ∀ᶠ n in atTop, ∀ X : (Q.opposite.datum r).LabelledDatum lab a,
      X.perturbation = q i n → ∃ σ, X.label σ = (m i).label ∧
        (∀ g, X.label g = (m i).label → g = σ) ∧ X.degree σ = d i - (m i).degree := by
    obtain ⟨hzm, hzd, ⟨_, hzN⟩, hu⟩ := hz i
    filter_upwards [(h i).eventually_exists_isRepresentedBy h11 (hq i) hzN hzm (by
      fin_cases i
      exacts [ha, hm ▸ ha]) (hu _ _) one_pos] with n h3 X hX
    obtain ⟨σ, h4, h5, h6, -⟩ := h3 X hX
    exact ⟨σ, h4, h5, h6 _ ((SliceDatum.hasDegree_iff_of_const rfl ((h i).isTame 1)
      hzN.1.smooth).2 hzd)⟩
  obtain ⟨n, h4, h5, h6, h7, h8, ⟨X, hXp⟩⟩ := ((h1 0).1 1 h11 _ (hq 0)).and
    (((h1 0).2 (fun _ => 1) (fun _ _ => one_pos) 1 h11 0 h01 _ _ (hq 0) hp).and
      (((h1 1).2 (fun _ => 1) (fun _ _ => one_pos) 0 h01 1 h11 _ _ hp' (hq 1)).and
        ((eventually_all.2 h3).and ((eventually_all.2 hX).and hXp)))) |>.exists
  choose X' hX' using h8
  obtain ⟨F, hF⟩ := h5 _ X (hX' 0) hXp
  obtain ⟨F', hF'⟩ := h6 X _ hXp (hX' 1)
  obtain ⟨_, h9⟩ := (hF'.isEquiv.comp hF.isEquiv).exists_inverse
  obtain ⟨σ, h10, h11, h12⟩ := h7 0 _ (hX' 0)
  obtain ⟨σ', h13, h14, h15⟩ := h7 1 _ (hX' 1)
  rw [← h12, ← h15]
  exact (h9.degree_eq (h4 _ (hX' 0)).1 (y := σ) (y' := σ') (h10 ▸ ha) (fun y hy => h11 y
    (hy.trans h10)) fun y hy => h14 y (hy.trans (h10.trans hm.symm))).symm

/-- **The actions are discrete.** There are gaps at a number slightly above `a`. -/
private theorem exists_gap_above {J : Type*} [Finite J] (A : J → ℝ) {a L : ℝ} (ha : a < L) :
    ∃ a' γ, a < a' ∧ 0 < γ ∧ γ ≤ 1 ∧ a' + γ ≤ L ∧ ∀ l : J × ℕ,
      (A l.1 + l.2 ≤ a' → A l.1 + l.2 + γ ≤ a' ∧
        ∀ l' : J × ℕ, A l'.1 + l'.2 < A l.1 + l.2 + γ → A l'.1 + l'.2 ≤ A l.1 + l.2) ∧
      (A l.1 + l.2 ≤ a' ∨ a' + γ < A l.1 + l.2) := by
  let A' (j : Option J) : ℝ := j.elim a A
  obtain ⟨b, hb, hab⟩ := ((countable_range fun l : Option J × ℕ => A' l.1 + l.2).dense_compl
    ℝ).exists_gt a
  obtain ⟨γ, hγ, h⟩ := exists_gap A' (a := b) fun j k h => hb ⟨(j, k), h⟩
  have h1 (l : J × ℕ) (hl : A l.1 + l.2 < a + γ) : A l.1 + l.2 ≤ a := by
    simpa [A'] using (h (none, 0) (by simpa [A'] using hab.le)).2 (some l.1, l.2)
      (by simpa [A'] using hl)
  obtain ⟨δ, hδ, hδγ, hδ1, hδL⟩ : ∃ δ > 0, 3 * δ ≤ γ ∧ δ ≤ 1 ∧ 2 * δ ≤ L - a := by
    refine ⟨min (γ / 3) (min 1 ((L - a) / 2)), by
      have := sub_pos.2 ha
      positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (γ / 3) (min 1 ((L - a) / 2))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (γ / 3) (min 1 ((L - a) / 2))).trans (min_le_right _ _)]
  refine ⟨a + δ, δ, by linarith, hδ, hδ1, by linarith, fun l => ⟨fun hl => ?_, ?_⟩⟩
  · have h2 := h1 l (by linarith)
    exact ⟨by linarith, fun l' hl' => (h (some l.1, l.2) (h2.trans hab.le)).2 (some l'.1, l'.2)
      (hl'.trans_le (by simp only [A', Option.elim_some]; linarith))⟩
  · by_contra! h2
    linarith [h1 l (by linarith)]

/-- **The monopoles near a generator for two fields** that are joined to the same field: their
degrees differ like the numbers of any labels. -/
theorem exists_eventually_add_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {A : ℕ → Set Y}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hLT : L ≤ T) {a : ℝ} (haL : a < L) (hA : IsShrinking F A) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      ∃ μ > 0, ∀ᶠ n in atTop, ∀ G : Fin 2 → ℝ → ExactField (-o), (∀ i, IsMildSegment (G i)) →
        (G 1 0).frame = (G 0 0).frame → (G 1 0).field = (G 0 0).field →
        (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G i t) L μ) →
        ∀ Q, IsFieldPath Q (G 0 0) → Q.direction = m →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop,
            ∀ (x : E.spinGenerators s) (k : ℕ), (F 0).action x.1.1 + k ≤ a →
            ∀ (z : Fin 2 → MonopoleFloer.Field Y) (d : Fin 2 → ℤ),
              (∀ i, z i ∈ (F n).labelSet m ε₁ r x.1.1 k ∧
                (Q.opposite.datum r).HasDegree (z i) (d i) ∧
                (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • (G i 1).field, 0))
                  h).IsNondegenerate (z i)) ∧ ∀ z' ∈ (F n).labelSet m ε₁ r x.1.1 k,
                    IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                      (fun _ => (r • (G i 1).field, 0)) z' → ∃ γ ∈ gaugeGroup Y,
                        gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ
                          (z i) = z') →
              ∀ (J : Type) (x₀ : J → E.SymProduct) v D, (F n).HasLabelDegrees Q x₀ v ε₁ r K D →
                d 0 + D (x.1.1, k) ((z 0).1, (√r)⁻¹ • (z 0).2) =
                  d 1 + D (x.1.1, k) ((z 1).1, (√r)⁻¹ • (z 1).2) := by
  have := AnalyticBridge.finite_generator E
  obtain ⟨a', γ, haa', hγ, hγ1, haL', hgap⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL
  obtain ⟨ε₀, hε₀, h1⟩ := exists_eventually_isClusterLabelling_add (s := s) hD hz hF ht hcl
    hshort hv hm hm1 hLT (a := a') hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 => ⟨γ / 10 / (E.genus + 1), by positivity, ?_⟩⟩
  filter_upwards [h1 ε₁ hε₁ hfine K hK hK1 hK2 (γ / 10) (by positivity) (by linarith) (by linarith)
    (fun x k => (hgap (x, k)).2.imp_right fun h => by linarith) (γ / 10 / (E.genus + 1))
    (by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
      push_cast [Nat.add_sub_cancel]
      nlinarith)
    (5 * Real.pi * (|a'| + 4) + 1)]
    with n h1 G hG hframe hfield hGv Q hQ hQm hover
  have hQ' (i) : IsFieldPath Q (G i 0) := by
    fin_cases i
    exacts [hQ, ⟨fun t => (hQ.frame_eq t).trans hframe.symm, fun t y =>
      (hQ.form_eq t y).trans (hfield ▸ rfl)⟩]
  obtain hJ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty (E.spinGenerators s)
  · exact .of_forall fun _ x => isEmptyElim x
  choose β hβ hβE using fun i => (hG i).exists_isZeroEnergy hm hm1
  choose B₀ hB₀ using fun i => isCompact_Icc.exists_bound_of_continuousOn (hβ i)
  obtain ⟨B, hB⟩ := Finite.exists_le B₀
  replace hgap (l : E.spinGenerators s × ℕ) := (hgap l).1
  simp only [← hF.action_eq n] at hgap
  filter_upwards [eventually_all.2 fun i => h1 (G i) (hG i) (hGv i) Q (hQ' i) hQm hover (β i) (hβ i)
      (hβE i), eventually_sub_degree_eq hG hQ' (hQm ▸ hm1) hγ hgap (η := γ / 10) (by linarith)
        (by linarith) le_rfl (by
          obtain ⟨k, hk⟩ := exists_nat_gt (a' - (F n).action x₀.1.1)
          exact ⟨(x₀, k), by linarith⟩) B] with r h2 h3 x k hk z d hz J v₀ v D hD
  choose b hb using fun i => h2 i J v₀ v D hD
  rw [← hF.action_eq n] at hk hb
  let N : ℤ := |b 0| + |b 1|
  let f (q : E.SymProduct × ℕ) : ℤ := -⌊N / γ * ((F n).action q.1 + q.2)⌋
  have hf (i) := hb i f fun x y k l hxy hy => by
    have h4 : b i ≤ N := by
      fin_cases i
      exacts [(le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)),
        (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))]
    have h5 : (F n).action x.1.1 + k + γ ≤ (F n).action y.1.1 + l := by
      by_contra! h5
      exact hxy.not_ge ((hgap (x, k) (hxy.le.trans hy)).2 (y, l) h5)
    have h6 : N + ⌊N / γ * ((F n).action x.1.1 + k)⌋ ≤ ⌊N / γ * ((F n).action y.1.1 + l)⌋ := by
      have hN : (0 : ℝ) ≤ N / γ := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 hN
      rw [mul_add, div_mul_cancel₀ _ hγ.ne'] at h7
      rw [Int.le_floor]
      push_cast
      linarith [Int.floor_le (N / γ * ((F n).action x.1.1 + k))]
    simp only [f]
    linarith
  have hka : (F n).action x.1.1 + k ≤ a' := hk.trans haa'.le
  have h4 := h3 _ β (fun i t ht => (hB₀ i t ht).trans (hB i)) hf z
    (fun i => ⟨(x, k), -(D (x.1.1, k) ((z i).1, (√r)⁻¹ • (z i).2) + f (x.1.1, k))⟩) d rfl hka
    fun i => ⟨⟨hka, (hz i).1, (neg_neg _).symm⟩, (hz i).2.1, (hz i).2.2.1, fun y l hy hyl hl => ?_⟩
  · simp only at h4
    linarith
  · obtain ⟨-, hyl, -⟩ := hyl
    rw [hl] at hyl
    obtain ⟨g, hg, rfl⟩ := (hz i).2.2.2 y hyl hy
    exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField
      (Q.opposite.datum r).field_ne_zero hg _⟩

end SeibergWitten.HeegaardPlug
