/-
Fields of linear maps which are constant far out on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ComplexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLimits

/-!
# Fields of linear maps which are constant far out

Let a field of linear maps on the fibres of a bundle over a manifold with cylindrical ends carry
smooth sections to smooth sections, and be constant far out.  Then it acts on the sections of class
`L²_1`.  If it is a complex structure which commutes with the symbol of an operator of first order,
then operators with this symbol and with complex linear limits at the ends are complex linear up to
limits of operators of finite rank.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_jetValue_eq`: the action.
* `FurtherProofs.InstantonKnot.IsEndSystem.eventually_isComplex`: sections are cut far out.
* `FurtherProofs.InstantonKnot.IsEndSystem.isAlmostComplex_of_field`: complex linear limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The term `R` of order zero is what the covariant derivatives of `Y u` have besides the images of
those of `u`. -/
private structure IsProductTerm (F : MetricBundle T V) (Y : M → V →L[ℝ] V)
    (R : Fin n → M → V →L[ℝ] V) : Prop where
  isDiffAt {u : M → V} {x : M} : F.IsDiffAt u x → F.IsDiffAt (fun y => Y y (u y)) x
  deriv {u : M → V} {x : M} : F.IsDiffAt u x → ∀ i,
    F.deriv i (fun y => Y y (u y)) x = Y x (F.deriv i u x) + R i x (u x)

variable [FiniteDimensional ℝ E] {F : MetricBundle T V} {Y : M → V →L[ℝ] V}
  {R : Fin n → M → V →L[ℝ] V}

private theorem exists_isProductTerm [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [FiniteDimensional ℝ V]
    (hY : ∀ u, F.IsSmooth u → F.IsSmooth fun x => Y x (u x)) : ∃ R : Fin n → M → V →L[ℝ] V,
      (∀ i, StronglyMeasurable (R i)) ∧ (∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i, ‖R i x‖ ≤ C) ∧
        IsProductTerm F Y R := by
  obtain ⟨R, h1, h2, h3⟩ := MetricBundle.exists_deriv_field (F := F) (F' := F) (S := fun _ => 1)
    (fun i x => by simp [Matrix.one_apply]) (fun i l => stronglyMeasurable_const)
    (fun K hK => ⟨1, fun x _ i l => by rw [Matrix.one_apply]; split_ifs <;> simp⟩) hY
  refine ⟨R, h1, h2, fun hu => (h3 _ _ hu).1, fun hu i => ((h3 _ _ hu).2 i).trans ?_⟩
  simp [Matrix.one_apply]

/-- The terms of order zero agree on parts of two manifolds which are identified. -/
private theorem IsProductTerm.apply_eq [T2Space M] [FiniteDimensional ℝ V] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : MetricBundle T' V} {Y' : N → V →L[ℝ] V}
    {R' : Fin n → N → V →L[ℝ] V} {j : OpenPartialHomeomorph N M} (h : IsProductTerm F Y R)
    (h' : IsProductTerm F' Y' R') (hj : F'.IsIdentification F j) {x : N} (hx : x ∈ j.source)
    (hY : ∀ᶠ y in 𝓝 x, Y (j y) = Y' y) (i : Fin n) : R i (j x) = R' i x := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, hu, h1⟩ := F.exists_read_eventuallyEq (T.mem_source_index (j x))
    (F.turn (T.index (j x)) (j x) v)
  have h2 : u (j x) = v := (F.turn (T.index (j x)) (j x)).injective h1.self_of_nhds
  have h3 := hu.isDiffAt (j x)
  have h4 := (hj.deriv_comp hx (h.isDiffAt h3) i).symm.trans
    ((MetricBundle.deriv_congr_of_eventuallyEq (hY.mono fun y hy => congrArg (· (u (j y))) hy)
      i).trans (h'.deriv ((hj.isDiffAt_comp_iff hx).2 h3) i))
  rw [h.deriv h3, hj.deriv_comp hx h3, hY.self_of_nhds, add_right_inj] at h4
  exact h2 ▸ h4

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {B : ℝ≥0}

private theorem IsProductTerm.exists_isJetField (h : IsProductTerm F Y R)
    (hY : ∀ u, F.IsSmooth u → F.IsSmooth fun x => Y x (u x)) (hB : ∀ x, ‖Y x‖ ≤ B)
    (hR : ∀ i x, ‖R i x‖ ≤ B) : ∃ C, MetricBundle.IsJetField F F Y C := by
  refine ⟨1 + (NNReal.sqrt n + 1) * B, ?_, le_self_add, fun hu => hY _ hu, fun x => ?_,
    fun {u} x hu => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add)
  · refine (hB x).trans ?_
    push_cast
    nlinarith [B.coe_nonneg, Real.sqrt_nonneg n]
  · refine (MetricBundle.norm_le_of_forall (c := B * (‖F.gradient u x‖ + ‖u x‖)) (by positivity)
      fun i => ?_).trans ?_
    · refine (congrArg norm (h.deriv (hu.isDiffAt x) i)).trans_le ((norm_add_le _ _).trans ?_)
      rw [mul_add]
      exact add_le_add (((Y x).le_of_opNorm_le (hB x) _).trans (mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le (F.gradient u x) i) B.coe_nonneg)) ((R i x).le_of_opNorm_le (hR i x) _)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast
      nlinarith [B.coe_nonneg, Real.sqrt_nonneg n]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {L : W →L[ℝ] W}
  {a : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

/-- Operators of first order commute with the field up to a term of order zero if their symbol
does. -/
private theorem IsProductTerm.exists_metricOperator_sub_eq [FiniteDimensional ℝ V]
    (h : IsProductTerm F Y R) (hR : ∀ i, StronglyMeasurable (R i)) (hB : ∀ i x, ‖R i x‖ ≤ B)
    (ha : Continuous a) (G : T.Metric) {φ : F.jets →L[ℝ] F.jets}
    (hφ : ∀ (K : F.jets) w, F.IsJet K.1 w → F.IsJet (φ K).1 fun x => Y x (w x))
    (hL : ∀ x v, a (G.toFun x) (WithLp.toLp 2 fun i => Y x (v i)) = L (a (G.toFun x) v)) :
    ∃ Q : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, F.metricOperator ha G ∘L φ -
      L.compLpL 2 T.volume ∘L F.metricOperator ha G = Q ∘L F.jetValue := by
  let C (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm ∘L .pi fun i => R i x
  have h1 : MemLp C ∞ T.volume := by
    refine memLp_top_of_bound (StronglyMeasurable.aestronglyMeasurable ?_) (√n * B)
      (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound (C x)
        (mul_nonneg (Real.sqrt_nonneg _) B.coe_nonneg) fun v => ?_)
    · have h2 : Continuous fun r : Fin n → V →L[ℝ] V =>
          ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
            .pi fun i => r i : V →L[ℝ] PiLp 2 fun _ : Fin n => V) :=
        continuous_const.clm_comp (continuous_clm_apply.2 fun v => continuous_pi fun i =>
          (continuous_apply i).clm_apply continuous_const)
      exact h2.comp_stronglyMeasurable (measurable_pi_lambda _ fun i =>
        (hR i).measurable).stronglyMeasurable
    · rw [mul_assoc]
      exact MetricBundle.norm_le_of_forall (by positivity) fun i =>
        (R i x).le_of_opNorm_le (hB i x) v
  have hG : MemLp (fun x => a (G.toFun x)) ∞ T.volume := G.memLp (a := a) ha T.volume
  refine ⟨fieldMulL T.volume _ hG ∘L fieldMulL T.volume _ h1, ContinuousLinearMap.ext <|
    MetricBundle.jets_induction (isClosed_eq (by fun_prop) (by fun_prop)) fun K w _ hK =>
      Lp.ext ?_⟩
  filter_upwards [coeFn_fieldMulL hG (F.jetGradient (φ K)), coeFn_fieldMulL hG (F.jetGradient K),
    coeFn_fieldMulL hG (fieldMulL T.volume _ h1 (F.jetValue K)), coeFn_fieldMulL h1 (F.jetValue K),
    L.coeFn_compLpL (p := 2) (F.metricOperator ha G K), (hφ K w hK).snd_ae_eq, hK.snd_ae_eq,
    hK.fst_ae_eq, Lp.coeFn_sub (F.metricOperator ha G (φ K))
      (L.compLpL 2 T.volume (F.metricOperator ha G K))] with x h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h11 : F.gradient (fun y => Y y (w y)) x =
      WithLp.toLp 2 (fun i => Y x (F.gradient w x i)) + C x (w x) :=
    PiLp.ext fun i => h.deriv (hK.isSmooth.isDiffAt x) i
  have h12 : F.metricOperator ha G (φ K) x =
    a (G.toFun x) (F.gradient (fun y => Y y (w y)) x) := h2.trans (congrArg _ h7)
  have h13 : F.metricOperator ha G K x = a (G.toFun x) (F.gradient w x) :=
    h3.trans (congrArg _ h8)
  have h14 : F.jetValue K x = w x := h9
  refine h10.trans (Eq.trans ?_ h4.symm)
  rw [h5, Pi.sub_apply, h6, h12, h13, h11, map_add, hL, add_sub_cancel_left, h14]

end Product

/-- A complex structure is an isomorphism. -/
private def complexEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}
    (h : J ∘L J = -.id ℝ E) : E ≃L[ℝ] E :=
  have h1 (x : E) : J (J x) = -x := DFunLike.congr_fun h x
  .equivOfInverse J (-J) (fun x => by simp [h1]) fun x => by simp [h1]

namespace IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hF : ∀ k, (F' k).IsIdentification F (Φ k).map) {Y : M → V →L[ℝ] V} {L : V →L[ℝ] V} {K : Set M}
  (hY : ∀ u, F.IsSmooth u → F.IsSmooth fun x => Y x (u x)) {B : ℝ} (hB : ∀ x, ‖Y x‖ ≤ B)
  (hL : ∀ k u, (F' k).IsSmooth u → (F' k).IsSmooth fun p => L (u p)) (hK : IsCompact K)
  (hYL : ∀ x ∉ K, Y x = L)
include h hF' hF hY hL hK hYL

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The product rule for a field which is constant far out. -/
private theorem exists_isProductTerm : ∃ R : Fin (n + 1) → M → V →L[ℝ] V,
    (∀ i, StronglyMeasurable (R i)) ∧ (∃ C : ℝ≥0, ∀ i x, ‖R i x‖ ≤ C) ∧ IsProductTerm F Y R := by
  obtain ⟨R, hR, h1, h2⟩ := InstantonKnot.exists_isProductTerm hY
  choose R' _ h3 h4 using fun k => InstantonKnot.exists_isProductTerm (hL k)
  choose C hC using fun k => h3 k ({0} ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
  obtain ⟨C', hC'⟩ := h1 (K ∪ {x | τ x ≤ 0}) (hK.union (h.isCompact_le 0))
  have h5 (k i) (p : ℝ × (Φ k).Slice) : ‖R' k i p‖ ≤ C k := by
    have h6 := (h4 k).apply_eq (h4 k) (hF' k p.1) (x := (0, p.2)) (mem_univ _)
      (.of_forall fun _ => rfl) i
    have h7 : translate (Φ k).Slice p.1 (0, p.2) = p := Prod.ext (zero_add p.1) rfl
    rw [h7] at h6
    rw [h6]
    exact hC k _ ⟨mem_singleton _, mem_univ _⟩ i
  refine ⟨R, hR, ⟨(|C'| + ∑ k, |C k|).toNNReal, fun i x => ?_⟩, h2⟩
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  by_cases hx : x ∈ K ∪ {x | τ x ≤ 0}
  · exact (hC' x hx i).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  · rw [mem_union, not_or, mem_ofPred_eq, not_le] at hx
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx.2
    have h6 : ∀ᶠ q in 𝓝 p, Y ((Φ k).map q) = L :=
      (((Φ k).map.continuousAt hp).eventually (hK.isClosed.isOpen_compl.mem_nhds hx.1)).mono
        fun q hq => hYL _ hq
    rw [h2.apply_eq (h4 k) (hF k) hp h6]
    exact (h5 k i p).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (fun k _ => abs_nonneg (C k)) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (abs_nonneg C'))))

include hB

private theorem exists_isJet {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    ∃ A : F.jets →L[ℝ] F.jets, (∀ u, F.jetValue (A u) =ᵐ[T.volume] fun x => Y x (F.jetValue u x)) ∧
      ∀ {a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (PiLp 2 fun _ : Fin (n + 1) => V) →L[ℝ] W}
        (ha : Continuous a) (G : T.Metric) (A' : W →L[ℝ] W),
        (∀ x v, a (G.toFun x) (WithLp.toLp 2 fun i => Y x (v i)) = A' (a (G.toFun x) v)) →
        ∃ Q : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, F.metricOperator ha G ∘L A -
          A'.compLpL 2 T.volume ∘L F.metricOperator ha G = Q ∘L F.jetValue := by
  obtain ⟨R, hR, ⟨C, hC⟩, h1⟩ := h.exists_isProductTerm hF' hF hY hL hK hYL
  obtain ⟨D, h2⟩ := h1.exists_isJetField hY (B := max B.toNNReal C)
    (fun x => (hB x).trans ((Real.le_coe_toNNReal B).trans (NNReal.coe_le_coe.2 (le_max_left _ _))))
    fun i x => (hC i x).trans (NNReal.coe_le_coe.2 (le_max_right _ _))
  obtain ⟨A, -, h3, h4⟩ := h2.exists_jetMap
  exact ⟨A, h4, fun ha G A' => h1.exists_metricOperator_sub_eq hR hC ha G h3⟩

/-- **Fields of linear maps which are constant far out** act on the sections of class `L²_1`. -/
theorem exists_jetValue_eq : ∃ A : F.jets →L[ℝ] F.jets,
    ∀ u, F.jetValue (A u) =ᵐ[T.volume] fun x => Y x (F.jetValue u x) :=
  (h.exists_isJet hF' hF hY hB hL hK hYL (W := ℝ)).imp fun _ => And.left

variable [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (PiLp 2 fun _ : Fin (n + 1) => V) →L[ℝ] W}
  {A : F.jets →L[ℝ] F.jets} {A' : W →L[ℝ] W} {A₀ : ∀ k, (F' k).jets →L[ℝ] (F' k).jets}
  {S : ∀ k, (F' k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}
  {R : F.jets →L[ℝ] Lp W 2 T.volume}

omit [Fintype κ] hY hB hL in
/-- **Sections are cut by complex linear maps** far out on the ends, if the complex structure is
constant there. -/
theorem eventually_isComplex
    (hA : ∀ u, F.jetValue (A u) =ᵐ[T.volume] fun x => Y x (F.jetValue u x))
    (hA₀ : ∀ k u, (F' k).jetValue (A₀ k u) =ᵐ[(Φ k).frame.cylinder.volume]
      fun p => L ((F' k).jetValue u p))
    (hAA : A ∘L A = -.id ℝ F.jets) (hAA' : A' ∘L A' = -.id ℝ W)
    (hAA₀ : ∀ k, A₀ k ∘L A₀ k = -.id ℝ (F' k).jets) (k : κ) :
    ∀ᶠ b in atTop, (h.pieces k W (hF' k) (hF k) b).IsComplex A (A'.compLpL 2 T.volume)
      (A.prodMap (A₀ k)) ((A'.compLpL 2 T.volume).prodMap (A'.compLpL 2 _)) := by
  obtain ⟨r, hr⟩ := (hK.image h.contMDiff.continuous).bddAbove
  have h1 (p : ℝ × (Φ k).Slice) (hp : max r 0 < (Φ k).sign * p.1) : Y ((Φ k).map p) = L :=
    hYL _ fun h2 => by
      have h3 := hr (mem_image_of_mem τ h2)
      rw [h.apply_map k p (((Φ k).mem_source_map p).2 ((le_max_right _ _).trans_lt hp))] at h3
      linarith [le_max_left r 0]
  exact (h.eventually_isCarried (hF' k) (hF k) (a := complexEquiv hAA)
    (b := complexEquiv (compLpL_comp_self hAA')) (a₀ := complexEquiv (hAA₀ k))
    (b₀ := complexEquiv (compLpL_comp_self hAA')) (A₀ := fun _ => L) (B := fun _ => A')
    (B₀ := fun _ => A') hA (fun f => A'.coeFn_compLpL f) (hA₀ k) (fun f => A'.coeFn_compLpL f) h1
    fun _ _ => rfl).mono fun b hb => ⟨hb.cut, hb.cutF, hb.glue, hb.glueF⟩

/-- **Operators with complex linear limits** are complex linear up to limits of operators of finite
rank, if the complex structure is constant far out and commutes with the symbol. -/
theorem isAlmostComplex_of_field
    (hA : ∀ u, F.jetValue (A u) =ᵐ[T.volume] fun x => Y x (F.jetValue u x))
    (hA₀ : ∀ k u, (F' k).jetValue (A₀ k u) =ᵐ[(Φ k).frame.cylinder.volume]
      fun p => L ((F' k).jetValue u p))
    (hAA : A ∘L A = -.id ℝ F.jets) (hAA' : A' ∘L A' = -.id ℝ W)
    (hAA₀ : ∀ k, A₀ k ∘L A₀ k = -.id ℝ (F' k).jets) (ha : Continuous a) (G : T.Metric)
    (hYA : ∀ x v, a (G.toFun x) (WithLp.toLp 2 fun i => Y x (v i)) = A' (a (G.toFun x) v))
    (hS : ∀ k, S k ∘L A₀ k = A'.compLpL 2 _ ∘L S k)
    (hR : R ∈ endClass atTop (fun k => h.pieces k W (hF' k) (hF k)) (F.metricOperator ha G) S) :
    PropertyP.IsAlmostComplex A (A'.compLpL 2 T.volume) R := by
  refine isAlmostComplex_of_mem_endClass (fun k => h.isExhausting_pieces k W (hF' k) (hF k))
    (h.eventually_isComplex hF' hF hK hYL hA hA₀ hAA hAA' hAA₀) (.of_forall fun b => ?_) hS hR
  obtain ⟨A₁, h1, h2⟩ := h.exists_isJet hF' hF hY hB hL hK hYL (W := W)
  obtain rfl : A = A₁ := ContinuousLinearMap.ext fun u =>
    F.injective_jetValue (Lp.ext ((hA u).trans (h1 u).symm))
  obtain ⟨Q, hQ⟩ := h2 ha G A' hYA
  rw [hQ]
  exact h.comp_core_mem hF' hF Q b

end IsEndSystem

end FurtherProofs.InstantonKnot
