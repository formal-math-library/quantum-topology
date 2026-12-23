/-
The clusters of stationary pairs for a path of exact fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues

/-!
# Clusters for a path of fields

For large multiples of the fields of a path the stationary pairs of low level are near generators of
the Heegaard diagram, and their levels are nearly the actions of the generators. The labels are the
same for all fields of the path, also if their frames differ.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.of_forall_mem_Icc`: clusters for a
  path from those for its points.
* `SeibergWitten.HeegaardPlug.PlugField.action_nonneg`: the actions of tuples.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_isVacuumData`: the vacua.
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.isLabelling_of_det_pos`: labels with
  degrees, in all frames.
* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_isClusterLabelling`: the clusters.
* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_isClusterLabelling`: segments of fields.
* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_value_le`: the values of pairs with labels.
-/

open EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FarTopology.InstantonClosed (symmOps)
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Clusters for a path of one-forms** from clusters for its points. -/
theorem IsClusterLabelling.of_forall_mem_Icc {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
    {κ a η E : ℝ} {b : ℝ → ℝ} (hw : ∀ t, IsTame D.isLocalFrameOn D.field fun _ => (w t, 0))
    (hb : ContinuousOn b (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1,
      D.IsClusterLabelling lab (fun _ => w t) κ (fun _ => b t) a η E) :
    D.IsClusterLabelling lab w κ b a η E :=
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  ⟨h0.isLabelling, h0.gaugeField_mem, hw, fun hs => (h _ hs).keepsLabels hs, hb,
    fun hs => (h _ hs).neg_one_le hs, fun hs => (h _ hs).exists_mem hs,
    fun hs => (h _ hs).abs_level_sub_le hs⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.HeegaardPlug

section Action

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- The one-form is positive on the lines through the plug. -/
theorem PlugField.lineLength_nonneg (hF : F.HasMildZeros) {p : S} (hp : p ≠ c.symm 0) :
    0 ≤ F.lineLength p := by
  rw [PlugField.lineLength, intervalIntegral.integral_of_le one_le_two,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
  obtain ⟨k, hk, hv⟩ := F.vector_page (p, t)
    (F.mk_mem_source hp ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h1 := hF.density_nonneg (F.page (p, t))
  rw [ExactField.density, hv] at h1
  have h2 := map_smul ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (0 : Fin 1)).symm (F.form (F.page (p, t)))) k
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) ((0 : ℂ), (1 : ℝ)))
  exact (mul_nonneg_iff_of_pos_left hk).1 (h1.trans_eq h2)

/-- **The actions of tuples** without the basepoint are not negative. -/
theorem PlugField.action_nonneg (hF : F.HasMildZeros) {x : SymmetricProductSpace S g}
    (hx : c.symm 0 ∉ points x) : 0 ≤ F.action x := by
  refine Multiset.sum_nonneg fun l hl => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hl
  exact PlugField.lineLength_nonneg hF fun h => hx (h ▸ hp)

end Action

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε μ η : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ℝ → ExactField o} {Q : DataPath M}

omit [ConnectedSpace M] in
/-- **The vacua** of the fields of a path. -/
theorem IsMildPath.exists_isVacuumData (hG : IsMildPath G) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ), ∀ s,
      IsVacuumData (G s).isFrame (fun y => (G s).vector (m y) y) (G s).field (W s) (τ s) := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hm1
  have hd : IsSmoothFunctionFamily fun s =>
      direction (G s).isFrame fun y => (G s).vector (m y) y := by
    simpa only [hdir] using SeibergWitten.LargeField.isSmoothFunctionFamily_const (P := ℝ) hm
  obtain ⟨W, τ, hW, -⟩ := SeibergWitten.LargeField.exists_isVacuumData hG.isFrameFamily hd
    (fun s y => by rw [hdir, hm1]) hG.isSmoothFunctionFamily_field fun s =>
      (G s).codifferential_eq_zero
  exact ⟨W, τ, hW⟩

/-- **Pairs with labels have small values**, for large multiples of the fields of a path. -/
theorem IsMildPath.eventually_value_le (hG : IsMildPath G) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 1)) {Λ : Type*} {A : Λ → ℝ} (a η : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ r in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t',
      P.frame t' = (fun k y => -(G t).frame k y) → P.direction = m →
      HasFlatConnection (P.isLocalFrameOn t') (P.datum t').field →
      ∀ {lab : GradedLabel A → Set (MonopoleFloer.Field M)} {C : ℝ}
        (h : (P.datum t').IsClusterLabelling lab (fun _ => r • (G t).field) (Real.pi * r)⁻¹
          (fun _ => b t) a η C) {x},
        IsStationary (P.datum t').isLocalFrameOn (P.datum t').field
          (fun _ => (r • (G t).field, 0)) x → ∀ {l}, x ∈ lab l → A l.label ≤ a →
            ((P.datum t').perturb (h.isTame 0)).value x 0 ≤ β * r ^ 2 := by
  borelize M
  obtain ⟨b₀, hb₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  filter_upwards [hG.eventually_abs_degree_le hm hm1 (Real.pi * (a + η + b₀)) hβ,
    eventually_gt_atTop 0] with r hr hr0 t ht P t' hP hPm hflat lab C h x hx l hl hla
  have hT := SliceDatum.zeroPart_mem_symmOps (D := P.datum t') hx.smooth
  have hTx : ‖(P.datum t').zeroPart x - (P.datum t').zeroPart x‖ ≤ 1 := by
    rw [sub_self, ContinuousLinearMap.opNorm_zero]
    exact zero_le_one
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow hT
  refine (hr t ht P t' hP hPm hflat (h.isTame 0) x hx _ hT hTx k hk ?_).2
  have h1 := (abs_le.1 (h.abs_level_sub_le (left_mem_Icc.2 zero_le_one) hx hT hTx hk hl)).2
  have h2 := (abs_le.1 (hb₀ t ht)).1
  have h3 : (Real.pi * r)⁻¹ * ((P.datum t').perturb (h.isTame 0)).value x k ≤ a + η + b₀ := by
    linarith
  rwa [inv_mul_le_iff₀ (by positivity), mul_right_comm] at h3

variable (hD : IsPlugDiagram a b c T) (hF : F.IsThin) (hε : F.IsFine ε)
  (hd1 : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) {K : Set S} (hK : IsClosed K)
  (hK1 : Disjoint K (c.symm '' closedBall 0 1))
  (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
  {J : Type*} {y : J → SymmetricProductSpace S g} (hy : Function.Injective y)
  (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include hD hF hε hd1 hK hK1 hK2 hy hyT

omit [RiemannSurface S] in
/-- **Labels with degrees**, in all frames of one orientation: the numbers of the pairs are degrees
of labels, and gauge transformations change them like the degrees of the pairs. -/
theorem PlugField.HasLabelDegrees.isLabelling_of_det_pos {r : ℝ} {J₀ : Type*}
    {x₀ : J₀ → SymmetricProductSpace S g} {v : J₀ → M → Fin 3 → ℝ}
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : F.HasLabelDegrees Q x₀ v ε r K E) (hr : 0 < r) (c₀ : ℝ) {P : DataPath M} {t : ℝ}
    (hP : P.direction = Q.direction)
    (h : ∀ z, 0 < (frameMatrix (Q.opposite.isLocalFrameOn r) (P.frame t) z).det) :
    IsLabelling (P.datum t).isLocalFrameOn (P.datum t).field
        (F.gradedSet Q.direction ε r c₀ E y) ∧
      ∀ {γ}, γ ∈ gaugeGroup M → ∀ {m x}, x ∈ F.gradedSet Q.direction ε r c₀ E y m →
        IsSmoothField x → ∀ {i l}, (P.datum t).HasDegree x i →
        (P.datum t).HasDegree (gaugeField (P.datum t).isLocalFrameOn (P.datum t).field γ x) l →
          gaugeField (P.datum t).isLocalFrameOn (P.datum t).field γ x ∈
            F.gradedSet Q.direction ε r c₀ E y ⟨m.label, m.degree + l - i⟩ := by
  borelize M
  have hn := Q.contMDiff_direction
  obtain ⟨k, e, -, hk, -, hE⟩ := hE
  have hE' q z w hz hw := (hE q z w hz hw).2
  have hu : (P.datum t).field = fun z => ∑ k, Q.direction z k • P.frame t k z := hP ▸ rfl
  refine ⟨hu ▸ hF.isLabelling hd1 hn hK1 hK2 hE' (P.isLocalFrameOn t) hyT hD hε hK hr c₀ hy,
    fun {γ} hγ {m x} hx hx' {i l} hi hl => ?_⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field M) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨i₀, hi₀⟩ := (Q.opposite.datum r).exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h0)
  have h1 := SeibergWitten.VortexSurface.sub_eq_sub_of_hasDegree (P := Q.opposite) (P' := P)
    (s := r) hP h hγ h0 hx' hi₀ (hk γ hγ 0 i₀ h0 hi₀) hi hl
  have h2 := hF.gaugeField_mem_gradedSet hd1 hn hK1 hK2 hE' (P.isLocalFrameOn t) hyT hε hγ hx' hx
  rw [show m.degree - k γ = m.degree + l - i by omega] at h2
  exact hu ▸ h2

omit [RiemannSurface S] in
/-- **Labels with degrees** for the data of the numbers. -/
theorem PlugField.HasLabelDegrees.isLabelling {r : ℝ} {J₀ : Type*}
    {x₀ : J₀ → SymmetricProductSpace S g} {v : J₀ → M → Fin 3 → ℝ}
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : F.HasLabelDegrees Q x₀ v ε r K E) (hr : 0 < r) (c₀ : ℝ) :
    IsLabelling (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
        (F.gradedSet Q.direction ε r c₀ E y) ∧
      ∀ {γ}, γ ∈ gaugeGroup M → ∀ {m x}, x ∈ F.gradedSet Q.direction ε r c₀ E y m →
        IsSmoothField x → ∀ {i l}, (Q.opposite.datum r).HasDegree x i →
        (Q.opposite.datum r).HasDegree
          (gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x) l →
          gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x ∈
            F.gradedSet Q.direction ε r c₀ E y ⟨m.label, m.degree + l - i⟩ :=
  hE.isLabelling_of_det_pos hD hF hε hd1 hK hK1 hK2 hy hyT hr c₀ rfl fun z => by
    rw [frameMatrix_self, Matrix.det_one]
    exact one_pos

variable [MeasurableSpace M] [BorelSpace M]

/-- **The clusters of a path of fields**, in all frames: stationary pairs of low level have
labels. -/
theorem IsMildPath.eventually_isClusterLabelling (hF0 : F.HasMildZeros) (hG : IsMildPath G)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) L μ) (hμ : g * μ < η) (hη0 : 0 < η) (hη : η ≤ 1)
    {N : ExactField o} (hQ : IsFieldPath Q N) {W : ℝ → M → Fin 3 → ℝ}
    {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun z => (G s).vector (Q.direction z) z) (G s).field
      (W s) (τ s)) {β : ℝ → ℝ}
    (hβ0 : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsZeroEnergy Q.direction (β s)) {c₀ C C' : ℝ}
    (hL : c₀ + η ≤ L) (hgap : ∀ j, ∀ k : ℕ, F.action (y j) + k ≤ c₀ ∨ c₀ + η < F.action (y j) + k)
    (hlab : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = Q.direction → ∀ x,
      IsStationary (P.datum t).isLocalFrameOn (P.datum t).field (fun _ => (r • (G s).field, 0)) x →
      ∀ j, ∀ k : ℕ, F.action (y j) + k ≤ c₀ → x ∈ F.labelSet Q.direction ε r (y j) k →
        F.HasLabel Q.direction ε (y j) k (-x.1, (√r)⁻¹ • x.2) ∧
          VortexLine.energy (G s).isFrame (fun z => (G s).vector (Q.direction z) z)
            (fun z k => (G s).form z fun _ => (G s).frame k z) (W s) (-x.1, (√r)⁻¹ • x.2) ≤ C')
    (hgen : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsPath (G s).isFrame (fun z => (G s).vector (Q.direction z) z) (G s).field 0 r (fun _ => x) →
        VortexLine.energy (G s).isFrame (fun z => (G s).vector (Q.direction z) z)
          (fun z k => (G s).form z fun _ => (G s).frame k z) (W s) x ≤ L →
        ∀ y' ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ,
          F.HasLabel Q.direction ε y' k x → y' ∈ range y) :
    ∀ᶠ r in atTop, ∀ {J₀ : Type*} {x₀ : J₀ → SymmetricProductSpace S g} {v : J₀ → M → Fin 3 → ℝ}
      {E}, F.HasLabelDegrees Q x₀ v ε r K E → ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
        P.frame t = (fun k x => -(G s).frame k x) → P.direction = Q.direction →
        (∀ (B : ℕ → ℝ) (N : ℕ), KeepsLabels (P.datum t).isLocalFrameOn (P.datum t).field
          (F.gradedSet Q.direction ε r c₀ E y) (fun (_ : Unit) _ => (r • (G s).field, 0)) B N 0
            (C * r)) →
        (P.datum t).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y)
          (fun _ => r • (G s).field) (Real.pi * r)⁻¹ (fun _ => β s) c₀ η (C * r) := by
  borelize M
  have hn := Q.contMDiff_direction
  obtain ⟨δ, hδ, hδη, hδη', hδ2⟩ : ∃ δ > 0, g * μ + 2 * δ ≤ η ∧ δ ≤ η ∧ δ ≤ 1 / 2 := by
    refine ⟨min ((η - g * μ) / 2) (η / 2), lt_min (by linarith) (by linarith), ?_, ?_, ?_⟩
    · linarith [min_le_left ((η - g * μ) / 2) (η / 2)]
    all_goals linarith [min_le_right ((η - g * μ) / 2) (η / 2)]
  have hv' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : F.IsVariant A (G s) (max L (-1 / 2)) μ :=
    { hv s hs with
      lt_integral := fun w => max_lt ((hv s hs).lt_integral w) <|
        (by norm_num : (-1 / 2 : ℝ) < 0).trans_le <|
          intervalIntegral.integral_nonneg (by linarith [hD.lt]) fun t _ => hF0.density_nonneg _ }
  obtain ⟨R, hR⟩ := PlugField.exists_hasLabel_of_isMildPath hD hG hv' hn hd1 hW hε hδ
  obtain ⟨R', hR'⟩ := PlugField.exists_abs_energy_sub_le_of_hasLabel hD hG hv hn hd1 hW hε hδ C'
  filter_upwards [hlab, hgen, hG.exists_abs_level_sub_le hn hd1 hW hβ0 (max (c₀ + 1) 0) hδ,
    eventually_ge_atTop R, eventually_ge_atTop R', eventually_gt_atTop 0]
    with r hlab hgen hlev hrR hrR' hr J₀ x₀ v E hE s hs P t hP hPQ hkeep
  have ht' := ExactField.isTame_opposite (P.isLocalFrameOn t) hP (P.datum t).field r
  have hlab' := hE.isLabelling_of_det_pos hD hF hε hd1 hK hK1 hK2 hy hyT hr c₀ hPQ
    (ExactField.det_frameMatrix_opposite_pos (Q.opposite.isLocalFrameOn r)
      (congrArg (fun f k x => -f k x) (hQ.frame_eq r)) hP)
  have hp {x} (hx : IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
      (fun _ => (r • (G s).field, 0)) x) :
      IsPath (G s).isFrame (fun z => (G s).vector (Q.direction z) z) (G s).field 0 r
        fun _ => (-x.1, (√r)⁻¹ • x.2) :=
    hPQ ▸ ExactField.isPath_of_isStationary (P.isLocalFrameOn t) hP hr hx
  have hlev' {x T' i} (hx : IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
      (fun _ => (r • (G s).field, 0)) x) (hT : T' ∈ symmOps _)
      (hTx : ‖T' - (P.datum t).zeroPart x‖ ≤ 1) (hi : (P.datum t).HasFlow T' i) (w : ℝ)
      (hw : w = (Real.pi * r)⁻¹ * ((P.datum t).perturb ht').value x i + β s) :=
    hw ▸ hlev s hs P t hP hPQ ht' x hx T' hT hTx i hi
  refine ⟨hlab'.1, hlab'.2, fun _ => ht', fun _ => hkeep, continuousOn_const,
    fun {_} _ {x T' i} hx hT hTx hi => ?_, fun {_} _ {x T' i} hx hT hTx hi ha => ?_,
    fun {_} _ {x T' i} hx hT hTx hi {m} hm => ?_⟩
  · by_contra! h0
    obtain ⟨w, hw, h0⟩ : ∃ w, w = (Real.pi * r)⁻¹ * ((P.datum t).perturb ht').value x i + β s ∧
      w < -1 := ⟨_, rfl, h0⟩
    have h1 := hlev' hx hT hTx hi w hw (.inl (by linarith [le_max_right (c₀ + 1) 0]))
    obtain ⟨y', hy', k', h2, -⟩ := hR s hs r hrR _ (hp hx)
      ((le_sub_comm.1 (abs_le.1 h1).1).trans (.trans (by linarith) (le_max_right L (-1 / 2))))
    have h3 : 0 ≤ F.action y' := PlugField.action_nonneg hF0 fun hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points hy' hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith [(abs_le.1 ((abs_sub_le _ _ _).trans (add_le_add h1 h2))).1,
      (Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]
  · obtain ⟨w, hw, ha⟩ : ∃ w, w = (Real.pi * r)⁻¹ * ((P.datum t).perturb ht').value x i + β s ∧
      w ≤ c₀ := ⟨_, rfl, ha⟩
    have h1 := hlev' hx hT hTx hi w hw (.inl (by linarith [le_max_left (c₀ + 1) 0]))
    have h2 := (le_sub_comm.1 (abs_le.1 h1).1).trans (by linarith : _ ≤ L)
    obtain ⟨y', hy', k', h3, h4⟩ := hR s hs r hrR _ (hp hx) (h2.trans (le_max_left L (-1 / 2)))
    obtain ⟨j, rfl⟩ := hgen s hs _ (hp hx) h2 y' hy' k' h4
    have h5 : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun z : M => ((0 : ℝ), z) :=
      contMDiff_const.prodMk contMDiff_id
    exact ⟨⟨(j, k'), -E (y j, k') (x.1, (√r)⁻¹ • x.2)⟩, (hgap j k').resolve_right <| not_lt.2 <|
      by linarith [(abs_le.1 ((abs_sub_le _ _ _).trans (add_le_add h1 h3))).1],
      ⟨_, ⟨(hp hx).smooth.1.comp h5, (hp hx).smooth.2.comp h5⟩, h4,
        fun z => (norm_sub_eq_zero_iff.2 rfl).trans_lt (by norm_num)⟩, (neg_neg _).symm⟩
  · obtain ⟨h1, h2⟩ := hlab s hs P t hP hPQ x hx _ _ hm.1 hm.2.1
    have h3 := hR' s hs r hrR' _ (hp hx) h2 _ (hyT _) _ h1
    have h4 := hlev' hx hT hTx hi _ rfl (.inr
      ((sub_le_iff_le_add.1 (abs_le.1 h3).2).trans (by linarith [le_max_left (c₀ + 1) 0, hm.1])))
    exact (abs_sub_le _ _ _).trans ((add_le_add h4 h3).trans (by linarith))

/-- **The clusters of a segment of fields**, for data in one frame. -/
theorem IsMildSegment.eventually_isClusterLabelling (hF0 : F.HasMildZeros) (hG : IsMildSegment G)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) L μ) (hμ : g * μ < η) (hη0 : 0 < η) (hη : η ≤ 1)
    (hQ : IsFieldPath Q (G 0)) {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun z => (G s).vector (Q.direction z) z) (G s).field
      (W s) (τ s)) {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ0 : ∀ s ∈ Icc (0 : ℝ) 1, (G s).IsZeroEnergy Q.direction (β s)) {c₀ C C' : ℝ}
    (hL : c₀ + η ≤ L) (hgap : ∀ j, ∀ k : ℕ, F.action (y j) + k ≤ c₀ ∨ c₀ + η < F.action (y j) + k)
    (hlab : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = Q.direction → ∀ x,
      IsStationary (P.datum t).isLocalFrameOn (P.datum t).field (fun _ => (r • (G s).field, 0)) x →
      ∀ j, ∀ k : ℕ, F.action (y j) + k ≤ c₀ → x ∈ F.labelSet Q.direction ε r (y j) k →
        F.HasLabel Q.direction ε (y j) k (-x.1, (√r)⁻¹ • x.2) ∧
          VortexLine.energy (G s).isFrame (fun z => (G s).vector (Q.direction z) z)
            (fun z k => (G s).form z fun _ => (G s).frame k z) (W s) (-x.1, (√r)⁻¹ • x.2) ≤ C')
    (hgen : ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      IsPath (G s).isFrame (fun z => (G s).vector (Q.direction z) z) (G s).field 0 r (fun _ => x) →
        VortexLine.energy (G s).isFrame (fun z => (G s).vector (Q.direction z) z)
          (fun z k => (G s).form z fun _ => (G s).frame k z) (W s) x ≤ L →
        ∀ y' ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ,
          F.HasLabel Q.direction ε y' k x → y' ∈ range y) :
    ∀ᶠ r in atTop, ∀ {J₀ : Type*} {x₀ : J₀ → SymmetricProductSpace S g} {v : J₀ → M → Fin 3 → ℝ}
      {E}, F.HasLabelDegrees Q x₀ v ε r K E → (∀ s ∈ Icc (0 : ℝ) 1, ∀ (B : ℕ → ℝ) (N : ℕ),
        KeepsLabels (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (F.gradedSet Q.direction ε r c₀ E y) (fun (_ : Unit) _ => (r • (G s).field, 0)) B N 0
            (C * r)) →
        (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y)
          (fun s => r • (G s).field) (Real.pi * r)⁻¹ β c₀ η (C * r) := by
  borelize M
  filter_upwards [hG.toIsMildPath.eventually_isClusterLabelling hD hF hε hd1 hK hK1 hK2 hy hyT hF0
    hv hμ hη0 hη hQ hW hβ0 hL hgap hlab hgen] with r hr J₀ x₀ v E hE hkeep
  exact .of_forall_mem_Icc (fun s => ExactField.isTame_opposite (Q.opposite.isLocalFrameOn r)
    (hG.frame_opposite hQ r s) (Q.opposite.datum r).field r) hβ fun s hs =>
      hr hE s hs Q.opposite r (hG.frame_opposite hQ r s) rfl (hkeep s hs)

end SeibergWitten.HeegaardPlug
