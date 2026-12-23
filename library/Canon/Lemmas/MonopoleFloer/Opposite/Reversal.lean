/-
The cylinder over a three-manifold read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Mirror
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.RegaugeEquation

/-!
# The cylinder read backwards

The cylinder over a three-manifold is that over the manifold with the opposite frame, if the time
runs backwards.  So pairs of a one-form and a spinor over the two cylinders correspond to each
other, with all their derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isReversal`: **the cylinder can be read
  backwards**.
* `FurtherProofs.MonopoleKnot.SliceDatum.deriv_reverse`: the derivatives of pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.isJet`: smooth pairs of class `L²_1`.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Spinors

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- Spinors are smooth at a point if and only if their sections are. -/
theorem isSmoothAt_toSpinor {Φ : Y → ℍ[ℝ]} {y : Y} :
    (sliceSpinors he hu h0).toMetricBundle.IsSmoothAt (toSpinor he hu h0 Φ) y ↔
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ y := by
  have h1 (q : ℍ[ℝ]) := ((isSmooth_toSpinor he hu h0 (Φ := fun _ => q)).2
    contMDiff_const).isSmoothAt y
  set F := (sliceSpinors he hu h0).toMetricBundle
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  choose r _ hr using exists_toSpinor_eq he hu h0
  have h2 (q : ℍ[ℝ]) (z : Y) : ⟪q, Φ z⟫ =
      ⟪toSpinor he hu h0 (fun _ => q) z, toSpinor he hu h0 Φ z⟫ := by
    rw [hr, hr]
    exact ((Unitary.mulRight ℝ (r z)).inner_map_map q (Φ z)).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 (q : ℍ[ℝ]) : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun z => ⟪q, Φ z⟫) y := by
      simp only [h2]
      exact MetricBundle.isSmoothAt_trivial.1 (F.isParallelPairing_inner.isSmoothAt (h1 q) h)
    have h4 : Φ = fun z => ∑ a, ⟪b a, Φ z⟫ • b a := funext fun z => (b.sum_repr' (Φ z)).symm
    rw [h4]
    exact contMDiffAt_finsetSum fun a _ => (h3 (b a)).smul contMDiffAt_const
  · have h4 : toSpinor he hu h0 Φ =
        fun z => ∑ a, ⟪b a, Φ z⟫ • toSpinor he hu h0 (fun _ => b a) z := by
      funext z
      simp only [hr, ← smul_mul_assoc, ← Finset.sum_mul, b.sum_repr']
    rw [h4]
    exact MetricBundle.isSmoothAt_sum _ fun a _ => MetricBundle.IsSmoothAt.smul
      (((contDiff_const (c := b a)).inner ℝ contDiff_id).comp_contMDiffAt h) (h1 (b a))

end Spinors

/-- Derivatives along the opposite frame. -/
private theorem neg_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : MetricBundle T V) (i : Fin n) (f : N → V)
    (x : N) : F.neg.deriv i f x = -F.deriv i f x := by
  have h1 : frameDeriv T.neg.frame i (F.read (T.index x) f) x =
      -frameDeriv T.frame i (F.read (T.index x) f) x :=
    map_neg (mfderiv I 𝓘(ℝ, V) (F.read (T.index x) f) x) _
  refine Eq.trans (congrArg (F.turn (T.index x) x).symm ?_) (map_neg (F.turn (T.index x) x).symm _)
  exact (congrArg (· + _) h1).trans (neg_add _ _).symm

/-- The frames of a cylinder are turned to the opposite ones. -/
private theorem mirrorTurn_one {N : Type*} (p : ℝ × N) : mirrorTurn (fun _ => 1) p = -1 := by
  refine congrArg Neg.neg ?_
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Sections over two four-manifolds which are identified after the frames of one of them are
turned. -/
private theorem exists_jetEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [T2Space M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
    [SigmaCompactSpace N] [T2Space N] [CompleteSpace E] {T : MetricFrame I M 4}
    {T' : MetricFrame I N 4} {S : SpincBundle T} {S' : SpincBundle T'} {A : SpinTurn M}
    {j : OpenPartialHomeomorph N M} (h : S'.pairs.IsIdentification (S.regauge A).pairs j)
    (hs : j.source = univ) (ht : j.target = univ) {P : PairSpace ≃ₗᵢ[ℝ] PairSpace}
    (hP : ∀ x, A.pair x = P) : ∃ (a : S.pairs.jets ≃L[ℝ] S'.pairs.jets)
      (b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume),
    (∀ f, b f =ᵐ[T'.volume] fun x => P (f (j x))) ∧
    (∀ K, S'.pairs.jetValue (a K) = b (S.pairs.jetValue K)) ∧
    ∀ (K : S.pairs.jets) (u : M → PairSpace), S.pairs.IsJet K.1 u →
      S'.pairs.IsJet (a K).1 fun x => P (u (j x)) := by
  obtain ⟨Φ, hΦ⟩ := S.exists_jetEquiv_regauge A
  have hv := T.volume_regauge A.mem A.measurable_matrix
  have ha {Q : M → Prop} (hQ : ∀ᵐ x ∂T.volume, Q x) :
      ∀ᵐ x ∂(T.regauge A.matrix A.mem A.measurable_matrix).volume, Q x := by rwa [hv]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2
      (T.regauge A.matrix A.mem A.measurable_matrix).volume,
      ∀ f, Ψ f =ᵐ[(T.regauge A.matrix A.mem A.measurable_matrix).volume] fun x => P (f x) := by
    rw [hv]
    exact ⟨P.toContinuousLinearEquiv.compLpL T.volume 2,
      P.toContinuousLinearEquiv.coeFn_compLpL T.volume 2⟩
  have h1 (K : S.pairs.jets) (u : M → PairSpace) (hu : S.pairs.IsJet K.1 u) :
      (S.regauge A).pairs.IsJet (Φ K).1 fun p => P (u p) := by
    simpa only [hP] using (hΦ K u).2 hu
  have h2 (K : S.pairs.jets) : (S.regauge A).pairs.jetValue (Φ K) = Ψ (S.pairs.jetValue K) := by
    refine MetricBundle.jets_induction (P := fun K => (S.regauge A).pairs.jetValue (Φ K) =
      Ψ (S.pairs.jetValue K)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun K u _ hu =>
        Lp.ext ?_) K
    filter_upwards [(h1 K u hu).fst_ae_eq, hΨ (S.pairs.jetValue K), ha hu.fst_ae_eq] with x h3 h4 h5
    exact h3.trans (h4.trans (congrArg P h5)).symm
  refine ⟨Φ.trans (h.jetEquiv hs ht).toContinuousLinearEquiv,
    Ψ.trans (h.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv,
      fun f => ?_, fun K => ?_, fun K u hu => ?_⟩
  · filter_upwards [h.toIsIdentification.coeFn_lpEquiv hs ht (Ψ f),
      h.toIsIdentification.ae_comp (hΨ f)] with p h3 h4
    exact h3.trans (h4 (hs ▸ mem_univ p))
  · show S'.pairs.jetValue (h.jetEquiv hs ht (Φ K)) =
      h.toIsIdentification.lpEquiv PairSpace hs ht (Ψ (S.pairs.jetValue K))
    rw [h.jetValue_jetEquiv, h2]
  · show S'.pairs.IsJet (h.jetEquiv hs ht (Φ K)).1 ((fun p => P (u p)) ∘ j)
    exact h.isJet_jetEquiv hs ht (h1 K u hu)

namespace SliceDatum

variable {D : SliceDatum}

/-! ### Spinors over the slice -/

/-- The section of a spinor does not depend on the orientation. -/
theorem toSpinor_opposite (Φ : D.Slice → ℍ[ℝ]) :
    toSpinor D.opposite.isLocalFrameOn D.opposite.contMDiff_field D.opposite.field_ne_zero Φ =
      toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero Φ := by
  let f (n : D.Slice → Fin 3 → ℝ) (hn : ∀ y, ∃ b, IsLifted b (n y)) (y : D.Slice) : ℍ[ℝ] :=
    Φ y * hopfLift (Function.argminOn (Countable.exists_injective_nat Bool).choose
      {b | IsLifted b (n y)} (hn y)) (n y)
  have h {n n' : D.Slice → Fin 3 → ℝ} (h : n = n') {hn : ∀ y, ∃ b, IsLifted b (n y)}
      {hn' : ∀ y, ∃ b, IsLifted b (n' y)} : f n hn = f n' hn' := by
    subst h
    rfl
  exact h (D.areOpposite.direction D.isLocalFrameOn D.opposite.isLocalFrameOn)
    (hn := (sliceCover D.opposite.isLocalFrameOn D.opposite.contMDiff_field
      D.opposite.field_ne_zero).exists_mem_source) (hn' := (sliceCover D.isLocalFrameOn
        D.contMDiff_field D.field_ne_zero).exists_mem_source)

/-- **The section of a triple** in the opposite frame. -/
theorem toSection_opposite (w : Extended D.Slice) (y : D.Slice) :
    D.opposite.toSection (oppositeExtended w) y = slicePairReverse (D.toSection w y) := by
  refine ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))) ?_)
  · exact neg_div _ _
  · exact congrFun (toSpinor_opposite w.2.2) y

variable (D)

/-- The spinors over the slice for the opposite frame. -/
private theorem isIdentification_spinors :
    (sliceSpinors D.opposite.isLocalFrameOn D.opposite.contMDiff_field
      D.opposite.field_ne_zero).toMetricBundle.IsIdentification
      ((sliceSpinors D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero).toMetricBundle.neg.regauge (S := fun _ => 1) (fun _ => one_mem _)
          (fun _ _ => @measurable_const _ _ (borel _) (borel _) _) (fun _ => .refl ℝ ℍ[ℝ])
            (MetricBundle.measurable_turn _)) (.refl D.Slice) := by
  set F := (sliceSpinors D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).toMetricBundle
  have h0 (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
      ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j • v j = v i := by simp [Matrix.one_apply]
  refine MetricBundle.isIdentification_of_forall (MetricFrame.isIdentification_refl_iff.2
    (funext₂ fun i x => (h0 (fun j => -D.frame j x) i).symm)) fun φ x _ hφ => ?_
  obtain ⟨Φ, rfl⟩ := (bijective_toSpinor D.isLocalFrameOn D.contMDiff_field
    D.field_ne_zero).surjective φ
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ x := (isSmoothAt_toSpinor _ _ _).1 hφ
  have h2 := h1.mdifferentiableAt (by simp)
  have h3 := toSpinor_opposite Φ
  refine ⟨(congrArg (MetricBundle.IsSmoothAt _ · x) h3).mp ((isSmoothAt_toSpinor _ _ _).2 h1),
    fun i => (congrArg (MetricBundle.deriv _ i · x) h3).symm.trans ?_⟩
  have h4 : (fun y => SeibergWitten.spinorDeriv D.opposite.isLocalFrameOn D.opposite.field y 0
      (Φ y) (frameDeriv D.opposite.frame · Φ y) i) = fun y => -SeibergWitten.spinorDeriv
        D.isLocalFrameOn D.field y 0 (Φ y) (frameDeriv D.frame · Φ y) i := funext fun y => by
    rw [← D.areOpposite.spinorDeriv D.isLocalFrameOn D.opposite.isLocalFrameOn, neg_zero]
    exact congrArg (SeibergWitten.spinorDeriv _ _ y 0 (Φ y) · i)
      (funext fun i => D.areOpposite.frameDeriv i Φ y)
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero x
  rw [deriv_toSpinor _ _ _ h2, h4, toSpinor_opposite, hr]
  refine (neg_mul _ _).trans ((congrArg Neg.neg ((hr _).symm.trans
    (deriv_toSpinor _ _ _ h2 i).symm)).trans ?_)
  refine (neg_deriv F i _ x).symm.trans (Eq.trans ?_
    (F.neg.deriv_regauge _ _ _ _ i (toSpinor _ _ _ Φ) x).symm)
  simp [Matrix.one_apply]

/-! ### Pairs over the cylinder -/

/-- The frames of the cylinder are turned to the opposite ones, and the negative spinors change
their signs. -/
private def reverseTurn : SpinTurn (ℝ × D.Slice) where
  matrix := mirrorTurn fun _ => 1
  mem := mirrorTurn_mem fun _ => one_mem _
  measurable_matrix := measurable_mirrorTurn fun _ _ => @measurable_const _ _ (borel _) (borel _) _
  left _ := 1
  measurable_left := @measurable_const _ _ (borel _) (borel _) _
  right _ := -1
  measurable_right := @measurable_const _ _ (borel _) (borel _) _
  toQuaternion_mulVec p v := by
    have h1 : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := rfl
    have h2 : toQuaternion (-v) = -toQuaternion v :=
      map_neg Quaternion.linearIsometryEquivTuple.symm v
    simp [mirrorTurn_one, h1, h2, Matrix.neg_mulVec]

private theorem pair_reverseTurn (x : ℝ × D.Slice) : D.reverseTurn.pair x = pairReverse := by
  refine LinearIsometryEquiv.ext fun p => ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_)
    (one_mul _))
  show ∑ j, mirrorTurn (fun _ => 1) x i j • p.fst j = -p.fst i
  simp [mirrorTurn_one, Matrix.one_apply]

/-- **The cylinder over the slice with the opposite frame** is the cylinder over the slice whose
time runs backwards. -/
private theorem exists_isIdentification_pairs :
    ∃ j : OpenPartialHomeomorph (ℝ × D.Slice) (ℝ × D.Slice),
      j.source = univ ∧ j.target = univ ∧ (∀ p, j p = (-p.1, p.2)) ∧
        D.opposite.spinc.pairs.IsIdentification (D.spinc.regauge D.reverseTurn).pairs j := by
  set F := (sliceSpinors D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).toMetricBundle
  have h1 := D.isIdentification_spinors.cylinder.trans
    (F.isIdentification_mirror (S := fun _ => 1) (fun _ => one_mem _)
      (fun _ _ => @measurable_const _ _ (borel _) (borel _) _) 0)
  have h2 : (fun _ : ℝ × D.Slice => Unitary.mulLeft ℝ ℍ[ℝ] 1) = fun _ => .refl ℝ ℍ[ℝ] :=
    funext fun _ => LinearIsometryEquiv.ext fun p => one_mul p
  have h3 {U U' : ℝ × D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : U = U') {hU hU'} :
      F.cylinder.regauge D.reverseTurn.mem D.reverseTurn.measurable_matrix U hU =
        F.cylinder.regauge D.reverseTurn.mem D.reverseTurn.measurable_matrix U' hU' := by
    subst h
    rfl
  exact ⟨_, by simp, by simp, by simp, h1.toIsIdentification.trivial.forms.prod
    (G' := D.opposite.spinc.plus) (G := (D.spinc.regauge D.reverseTurn).plus)
      ((congrArg (MetricBundle.IsIdentification _ · _) (h3 h2)).mpr h1)⟩

variable {D}

/-- What holds almost everywhere over the cylinder holds almost everywhere at the opposite times. -/
theorem ae_reverse {Q : ℝ × D.Slice → Prop} (hQ : ∀ᵐ p ∂D.metric.cylinder.volume, Q p) :
    ∀ᵐ p ∂D.opposite.metric.cylinder.volume, Q (-p.1, p.2) := by
  obtain ⟨j, hs, -, hj, h⟩ := D.exists_isIdentification_pairs
  have h1 : ∀ᵐ p ∂(D.metric.cylinder.regauge D.reverseTurn.matrix D.reverseTurn.mem
      D.reverseTurn.measurable_matrix).volume, Q p := by rwa [D.metric.cylinder.volume_regauge]
  filter_upwards [h.toIsIdentification.ae_comp h1] with p hp
  exact hj p ▸ hp (hs ▸ mem_univ p)

section Smooth

variable {u : ℝ × D.Slice → PairSpace} (hu : D.spinc.pairs.IsSmooth u)
include hu

/-- Smooth pairs over the cylinder can be read backwards. -/
theorem isSmooth_reverse :
    D.opposite.spinc.pairs.IsSmooth fun p => pairReverse (u (-p.1, p.2)) := by
  obtain ⟨j, hs, -, hj, h⟩ := D.exists_isIdentification_pairs
  have h1 := (D.spinc.isSmooth_pairs_regauge D.reverseTurn).2 hu
  have h2 := MetricBundle.isSmooth_iff.2 fun p =>
    (h.isSmoothAt_comp_iff (hs ▸ mem_univ p)).2 (h1.isSmoothAt (j p))
  refine (congrArg D.opposite.spinc.pairs.IsSmooth (funext fun p => ?_)).mp h2
  rw [Function.comp_apply, hj, D.pair_reverseTurn]

/-- **The derivatives** of pairs which are read backwards. -/
theorem deriv_reverse (i : Fin 4) (p : ℝ × D.Slice) :
    D.opposite.spinc.pairs.deriv i (fun p => pairReverse (u (-p.1, p.2))) p =
      -pairReverse (D.spinc.pairs.deriv i u (-p.1, p.2)) := by
  obtain ⟨j, hs, -, hj, h⟩ := D.exists_isIdentification_pairs
  have h1 := (D.spinc.isSmooth_pairs_regauge D.reverseTurn).2 hu
  have h2 := h.deriv_comp (hs ▸ mem_univ p) (h1.isDiffAt _) i
  rw [D.spinc.pairs_regauge D.reverseTurn, MetricBundle.deriv_regauge, D.pair_reverseTurn] at h2
  refine Eq.trans (congrArg (D.opposite.spinc.pairs.deriv i · p) (funext fun p => ?_)) (h2.trans ?_)
  · rw [Function.comp_apply, hj, D.pair_reverseTurn]
  · rw [hj, ← map_neg]
    refine congrArg pairReverse ?_
    show ∑ l, mirrorTurn (fun _ : D.Slice => 1) (-p.1, p.2) i l •
      D.spinc.pairs.deriv l u (-p.1, p.2) = -D.spinc.pairs.deriv i u (-p.1, p.2)
    simp [mirrorTurn_one, Matrix.one_apply]

end Smooth

/-! ### The isomorphisms -/

private theorem exists_toSection_eq (s : SmoothSection D.pairs) :
    ∃ w, IsSmoothExtended w ∧ D.toSection w = s := by
  obtain ⟨v, hv⟩ := D.sectionEquiv.surjective s
  exact ⟨extendedSection.symm ⇑v, isSmoothExtended_symm v.contMDiff, congrArg DFunLike.coe hv⟩

/-- Smooth triples in the opposite frame. -/
theorem isSmoothExtended_opposite {w : Extended D.Slice} (hw : IsSmoothExtended w) :
    IsSmoothExtended (oppositeExtended w) := ⟨hw.1.neg, hw.2.1.neg, hw.2.2⟩

variable (D)

/-- Sections over the slice can be read in the opposite frame. -/
private theorem exists_sectionReverse :
    ∃ U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs,
      ∀ v y, U v y = slicePairReverse (v y) := by
  have h1 (v : SmoothSection D.pairs) :
      D.opposite.pairs.IsSmooth fun y => slicePairReverse (v y) := by
    obtain ⟨w, hw, hv⟩ := exists_toSection_eq v
    simp only [← hv, ← toSection_opposite]
    exact D.opposite.isSmooth_toSection (isSmoothExtended_opposite hw)
  have h2 : D.opposite.metric.volume = D.metric.volume :=
    PropertyP.frameVolume_neg_frame D.isLocalFrameOn
  let U : SmoothSection D.pairs →ₗᵢ[ℝ] SmoothSection D.opposite.pairs :=
    { toFun := fun v => .mk D.opposite.pairs (fun y => slicePairReverse (v y)) (h1 v)
      map_add' := fun v w => DFunLike.ext _ _ fun y => map_add slicePairReverse (v y) (w y)
      map_smul' := fun c v => DFunLike.ext _ _ fun y => map_smul slicePairReverse c (v y)
      norm_map' := fun v => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        have h (y : D.Slice) : ⟪slicePairReverse (v y), slicePairReverse (v y)⟫ = ⟪v y, v y⟫ :=
          slicePairReverse.inner_map_map (v y) (v y)
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
          SmoothSection.inner_def, h2]
        exact integral_congr_ae (μ := D.metric.volume) (ae_of_all _ h) }
  refine ⟨.ofSurjective U fun s => ?_, fun v y => rfl⟩
  obtain ⟨w, hw, hs⟩ := exists_toSection_eq s
  refine ⟨.mk D.pairs (D.toSection (oppositeExtended w))
    (D.isSmooth_toSection (isSmoothExtended_opposite hw)), DFunLike.ext _ _ fun y => ?_⟩
  show slicePairReverse (D.toSection (oppositeExtended w) y) = s y
  rw [← toSection_opposite, oppositeExtended_oppositeExtended, hs]

private theorem exists_isReversal_and_isJet : ∃ U a b, D.IsReversal U a b ∧
    ∀ (K : D.spinc.pairs.jets) (u : ℝ × D.Slice → PairSpace), D.spinc.pairs.IsJet K.1 u →
      D.opposite.spinc.pairs.IsJet (a K).1 fun p => pairReverse (u (-p.1, p.2)) := by
  obtain ⟨U, hU⟩ := D.exists_sectionReverse
  obtain ⟨j, hs, ht, hj, h⟩ := D.exists_isIdentification_pairs
  obtain ⟨a, b, h1, h2, h3⟩ := exists_jetEquiv h hs ht D.pair_reverseTurn
  simp only [hj] at h1 h3
  exact ⟨U, a, b, ⟨hU, h1, h2⟩, h3⟩

/-- **The cylinder can be read backwards.** -/
theorem exists_isReversal : ∃ U a b, D.IsReversal U a b := by
  obtain ⟨U, a, b, h, -⟩ := D.exists_isReversal_and_isJet
  exact ⟨U, a, b, h⟩

variable {D} in
/-- Smooth pairs of class `L²_1` which are read backwards. -/
theorem IsReversal.isJet {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
    {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
    {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
      Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)
    {K : D.spinc.pairs.jets} {u : ℝ × D.Slice → PairSpace} (hu : D.spinc.pairs.IsJet K.1 u) :
    D.opposite.spinc.pairs.IsJet (a K).1 fun p => pairReverse (u (-p.1, p.2)) := by
  obtain ⟨U', a', b', h', h1⟩ := D.exists_isReversal_and_isJet
  have h2 : b' (D.spinc.pairs.jetValue K) = b (D.spinc.pairs.jetValue K) :=
    Lp.ext ((h'.coeFn_lp _).trans (h.coeFn_lp _).symm)
  rw [← h'.jetValue_jets, ← h.jetValue_jets] at h2
  exact D.opposite.spinc.pairs.injective_jetValue h2 ▸ h1 K u hu

end SliceDatum

end FurtherProofs.MonopoleKnot
