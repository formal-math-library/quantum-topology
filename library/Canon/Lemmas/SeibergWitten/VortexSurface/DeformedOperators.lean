/-
The deformed linearised equations of surfaces as operators between Hilbert spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper

/-!
# The deformed equations of surfaces

The linearised equation of a surface that is a graph over a holomorphic curve is deformed by a
function `θ` of the height: where `θ` is one, the part of the equation that is not complex linear is
subtracted.  This part is continuous, so it is bounded when it is bounded near the punctures.  Then
the deformed equations are operators from the functions of class `L²_1` to the square integrable
ones, which depend continuously on `θ`, and changes of `θ` at finite heights are compact.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_graphPart_le`: the part is bounded.
* `SeibergWitten.VortexSurface.isBoundedTerm_graphsTerm`: the deformed equations.
* `SeibergWitten.VortexSurface.exists_norm_graphsOperator_sub_le`,
  `SeibergWitten.VortexSurface.graphsOperator_sub_mem_approximable`: changes of the deformation.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory MonopoleFloer Metric Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (approximable mem_approximable_of_isCompactOperator)
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Operators

variable {M : Type u} {C : Parametrisation M} [T1Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain]
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ} (hX : IsSurfaceField C ς q X)
  {B B' : C.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : IsBoundedTerm C B) (hB' : IsBoundedTerm C B')
  {P : C.Domain → ℂ →L[ℝ] ℂ}
  (h : ∀ z ∈ C.interior, B' z - B z = (P z).comp (.fst ℝ ℂ (ℂ × ℂ)))
include h

/-- The difference of the operators of equations with the same terms of order one is the product
with a bounded field. -/
theorem exists_termOperator_sub_eq :
    ∃ hP : MemLp (fun z : surface C => P z) ∞ (surfaceMetric hX).volume,
      termOperator hX hB - termOperator hX hB' = fieldMulL _ _ hP ∘L
        (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue := by
  set μ := (surfaceMetric hX).volume
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have h1 (z : surface C) : P z = (B' z - B z).comp (.inl ℝ ℂ (ℂ × ℂ)) := by
    rw [h z z.2]
    rfl
  obtain ⟨K, hK⟩ := hB.exists_norm_le
  obtain ⟨K', hK'⟩ := hB'.exists_norm_le
  have hP : MemLp (fun z : surface C => P z) ∞ μ := by
    simp only [h1]
    refine memLp_top_of_bound (C := K' + K) (Continuous.aestronglyMeasurable ?_) (ae_of_all _
      fun z => ?_)
    · exact ((hB'.continuousOn.sub hB.continuousOn).comp_continuous continuous_subtype_val
        fun z => z.2).clm_comp continuous_const
    · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inl_le_one ℝ ℂ (ℂ × ℂ)))).trans ?_
      exact (norm_sub_le _ _).trans (add_le_add (hK' z z.2) (hK z z.2))
  refine ⟨hP, ContinuousLinearMap.ext fun J => Lp.ext ?_⟩
  have h2 := (exists_termMap hX hB.continuousOn hB.exists_norm_le).choose_spec J
  have h3 := (exists_termMap hX hB'.continuousOn hB'.exists_norm_le).choose_spec J
  set T := (exists_termMap hX hB.continuousOn hB.exists_norm_le).choose
  set T' := (exists_termMap hX hB'.continuousOn hB'.exists_norm_le).choose
  have h4 : (termOperator hX hB - termOperator hX hB') J = T' J - T J :=
    sub_sub_sub_cancel_left _ _ _
  rw [h4]
  filter_upwards [h2, h3, Lp.coeFn_sub (T' J) (T J), coeFn_fieldMulL hP (F.jetValue J)]
    with z h5 h6 h7 h8
  rw [h7, Pi.sub_apply, h5, h6]
  exact (DFunLike.congr_fun (h z z.2) _).trans h8.symm

theorem norm_termOperator_sub_le {c : ℝ} (hc : 0 ≤ c) (hP : ∀ z ∈ C.interior, ‖P z‖ ≤ c) :
    ‖termOperator hX hB - termOperator hX hB'‖ ≤ c := by
  obtain ⟨hA, h1⟩ := exists_termOperator_sub_eq hX hB hB' h
  rw [h1]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun J =>
    (norm_fieldMulL_apply_le hA _ (ae_of_all _ fun z _ => hP z z.2)).trans
      (mul_le_mul_of_nonneg_left (norm_jetPart_le hX 0 J) hc)

/-- Changes over a compact part of the surface are compact. -/
theorem termOperator_sub_mem_approximable [CompactSpace C.Domain] [T2Space C.Domain]
    {L : Set C.Domain} (hL : IsCompact L) (hLC : L ⊆ C.interior)
    (hP : ∀ z ∈ C.interior, z ∉ L → P z = 0) : termOperator hX hB - termOperator hX hB' ∈
      approximable (SobolevField hX) (SquareField hX) := by
  obtain ⟨hA, h1⟩ := exists_termOperator_sub_eq hX hB hB' h
  rw [h1]
  refine mem_approximable_of_isCompactOperator (MetricBundle.isCompactOperator_fieldMulL _ hA
    (K := Subtype.val ⁻¹' L) (Subtype.isCompact_iff.2 ?_) fun z hz => hP z z.2 hz)
  rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hLC hz⟩, rfl⟩]

end Operators

section Union

variable {M W : Type*} {n : ℕ} {C : Fin n → Parametrisation M} {f : (k : Fin n) → (C k).Domain → W}

/-- Functions on a union of curves are continuous when they are continuous on the curves. -/
theorem continuousOn_onSum [TopologicalSpace W] [∀ k, T1Space (C k).Domain]
    (hf : ∀ k, ContinuousOn (f k) (C k).interior) :
    ContinuousOn (onSum (.refl _) f) (sumCurve (.refl _) C).interior := by
  rintro ⟨k, z⟩ hz
  have h1 : ContinuousAt (onSum (.refl _) f ∘ toSum (.refl _) C k) z :=
    (hf k).continuousAt (isOpen_punctured.mem_nhds (toSum_mem_interior.1 hz))
  have h2 : ContinuousAt (onSum (.refl _) f) (toSum (.refl _) C k z) :=
    isOpenEmbedding_toSum.continuousAt_iff.1 h1
  exact h2.continuousWithinAt

private theorem forall_onSum {p : (sumCurve (.refl _) C).Domain → W → Prop}
    (h : ∀ k, ∀ z ∈ (C k).interior, p (toSum (.refl _) C k z) (f k z)) :
    ∀ z ∈ (sumCurve (.refl _) C).interior, p z (onSum (.refl _) f z) :=
  fun ⟨k, z⟩ hz => h k z (toSum_mem_interior.1 hz)

end Union

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

section Surface

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (C : NormalGraph α J (leftMul he v) E)
include hv

/-- Near each point there are coordinates of the surface in which the structure and the derivative
of the height along the surface and the normal discs are smooth. -/
private theorem exists_isCoordinate {z : C.curve.Domain} (hz : z ∈ C.curve.interior) :
    ∃ (κ : ℂ → C.curve.Domain) (b : ℂ → ℂ) (U : Set ℂ),
      IsCoordinate C.curve C.field κ b U ∧ (∃ ζ ∈ U, κ ζ = z) ∧
      ContDiffOn ℝ ∞ (fun ζ => normalStructure α J (leftMul he v) E C.curve C.frame C.field (κ ζ)
        (C.function (κ ζ))) U ∧ ContDiffOn ℝ ∞ (fun ζ => (ContinuousLinearMap.fst ℝ ℝ Space).comp
          (normalDeriv α J E C.curve C.frame C.field (κ ζ) (C.function (κ ζ)))) U := by
  have := C.t2Space
  have := C.isManifold
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨b, hκ, -⟩ := (hbox j).exists_isCoordinate
  have h1 : ContDiffOn ℝ ∞ (fun ζ => (ζ, C.function (κ j ζ))) (U j) :=
    contDiffOn_id.prodMk (hκ.contDiffOn_comp C.contMDiffOn)
  have h2 : MapsTo (fun ζ => (ζ, C.function (κ j ζ))) (U j) (U j ×ˢ ball 0 C.radius) :=
    fun ζ hζ => ⟨hζ, mem_ball_zero_iff.2 (C.norm_function_lt (hκ.mem_interior hζ))⟩
  have h3 := ((hbox j).contDiffOn_normalStructure
    (Flat.contDiffOn_chartStructure_leftMul he hv _)).comp h1 h2
  have h4 := (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).clm_comp
    ((hbox j).isBoundedMap.contDiffOn.comp h1 h2).snd
  exact ⟨κ j, b, U j, hκ, ⟨ζ, hζ, rfl⟩, h3, h4⟩

/-- The complex structure of the normal planes is smooth. -/
theorem contMDiffOn_graphTurn (w : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
    (fun z => graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z w)
      C.curve.interior := by
  have := C.t2Space
  have := C.isManifold
  intro z hz
  obtain ⟨κ, b, U, hκ, ⟨ζ, hζ, rfl⟩, h1, -⟩ := exists_isCoordinate hv C hz
  have h2 : ContDiffOn ℝ ∞ (fieldJet C.field C.function ∘ κ) U :=
    hκ.contDiffOn_comp (contMDiffOn_fieldJet C.isFramedCurve.isSurfaceField C.contMDiffOn)
  have h3 := h1.clm_apply (contDiffOn_const (c := ((0 : ℂ), w)))
  refine (hκ.contMDiffAt hζ (ContDiffOn.contDiffAt (s := U) ?_
    (hκ.isOpen.mem_nhds hζ))).contMDiffWithinAt
  exact (h3.snd.sub (((reCLM.contDiff.comp_contDiffOn h3.fst).smul h2.snd.fst).add
    ((imCLM.contDiff.comp_contDiffOn h3.fst).smul h2.snd.snd))).congr fun ζ _ =>
      congrArg (_ - ·) (C.mfderiv_function_mul _)

/-- The linearised equation of a smooth function is continuous. -/
private theorem continuousOn_graphOperator {g : C.curve.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.curve.interior) : ContinuousOn
      (graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g)
        C.curve.interior := by
  have := C.t2Space
  have := C.isManifold
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  have h1 := (contMDiffOn_fieldJet C.isFramedCurve.isSurfaceField hg).continuousOn
  exact ((h1.snd.fst.add (continuousOn_const.mul h1.snd.snd)).sub
    ((exists_norm_graphTerm_le (he := he) hv C.isFramedCurve.isSurfaceField hbox hcover
      C.contMDiffOn C.exists_lt).1.clm_apply h1)).congr fun z hz =>
        congrArg (· - _) (surfaceOperator_zero_eq C.field g hz)

/-- The heights of the tangent vector and of its product with the structure are continuous. -/
private theorem continuousOn_height :
    let h z := curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (C.field z)
    ContinuousOn (fun z => (h z).1) C.curve.interior ∧ ContinuousOn (fun z => (leftMul he v
      ((constantMove α J E C.curve C.frame (C.function z)).map z).2 (h z)).1)
        C.curve.interior := by
  intro h
  have := C.t2Space
  have := C.isManifold
  have h1 {z : C.curve.Domain} (hz : z ∈ C.curve.interior) : h z =
      normalDeriv α J E C.curve C.frame C.field z (C.function z)
        (1, (fieldJet C.field C.function z).2.1) :=
    (congrArg (curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z)
      (mul_one (C.field z)).symm).trans ((C.curveDeriv_mul hz 1).trans
        (congrArg _ (Prod.ext rfl (by simp))))
  -- functions that are continuous in coordinates
  have key {g : C.curve.Domain → ℝ} (hg : ∀ z ∈ C.curve.interior, ∃ (κ : ℂ → C.curve.Domain)
      (b : ℂ → ℂ) (U : Set ℂ), IsCoordinate C.curve C.field κ b U ∧ (∃ ζ ∈ U, κ ζ = z) ∧
        ContinuousOn (g ∘ κ) U) : ContinuousOn g C.curve.interior := by
    intro z hz
    obtain ⟨κ, b, U, hκ, ⟨ζ, hζ, rfl⟩, h2⟩ := hg z hz
    obtain ⟨Φ, h3, h4, h5⟩ := hκ.exists_inverse hζ
    have h6 := h2.continuousAt (hκ.isOpen.mem_nhds hζ)
    rw [← h3] at h6
    exact ((ContinuousAt.comp (f := Φ) (g := g ∘ κ) h6 h4.continuousAt).congr
      (h5.mono fun z hz => congrArg g hz)).continuousWithinAt
  constructor <;> refine key fun z hz => ?_ <;>
    obtain ⟨κ, b, U, hκ, hz', h2, h3⟩ := exists_isCoordinate hv C hz <;>
    refine ⟨κ, b, U, hκ, hz', ?_⟩ <;>
    have h4 := (continuousOn_const (c := (1 : ℂ))).prodMk (hκ.contDiffOn_comp (contMDiffOn_fieldJet
      C.isFramedCurve.isSurfaceField C.contMDiffOn)).continuousOn.snd.fst
  · exact (h3.continuousOn.clm_apply h4).congr fun ζ hζ =>
      congrArg Prod.fst (h1 (hκ.mem_interior hζ))
  · refine (h3.continuousOn.clm_apply (h2.continuousOn.clm_apply h4)).congr fun ζ hζ => ?_
    change (leftMul he v _ (h (κ ζ))).1 = _
    rw [h1 (hκ.mem_interior hζ)]
    exact congrArg Prod.fst
      ((C.isInvertible_normalDeriv (hκ.mem_interior hζ)).self_apply_inverse _).symm

/-- The part of the linearised equation that is not complex linear is continuous. -/
theorem continuousOn_graphPart (δ : ℝ) : ContinuousOn
    (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ) C.curve.interior := by
  set j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function
  set D := graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function
  have h0 (w : ℂ) : ContinuousOn (fun z => j z w) C.curve.interior :=
    (contMDiffOn_graphTurn hv C w).continuousOn
  have h1 {k : C.curve.Domain → ℂ} (hk : ContinuousOn k C.curve.interior) :
      ContinuousOn (fun z => j z (k z)) C.curve.interior := by
    refine (((reCLM.continuous.comp_continuousOn hk).smul (h0 1)).add
      ((imCLM.continuous.comp_continuousOn hk).smul (h0 I))).congr fun z _ => ?_
    have h2 : k z = (k z).re • (1 : ℂ) + (k z).im • I := by simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul]
    rfl
  obtain ⟨h2, h3⟩ := continuousOn_height hv C
  have h4 (w : ℂ) : ContinuousOn (D fun _ => w) C.curve.interior :=
    continuousOn_graphOperator hv C contMDiffOn_const
  have h5 (w : ℂ) : ContinuousOn (D fun z => j z w) C.curve.interior :=
    continuousOn_graphOperator hv C (contMDiffOn_graphTurn hv C w)
  have h6 (w : ℂ) := (((h4 w).sub ((continuousOn_const (c := I)).mul
    (h1 ((continuousOn_const (c := I)).mul (h5 w))))).const_smul (1 / 2 : ℝ)).add
      (((continuousOn_const (c := I)).mul ((h3.smul (continuousOn_const (c := w))).sub
        (h2.smul (h0 w)))).const_smul δ)
  exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).continuous.comp_continuousOn (h6 1)).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).continuous.comp_continuousOn (h6 I))

/-- **The part that is not complex linear is bounded** if it is bounded near the punctures. -/
theorem exists_norm_graphPart_le (δ : ℝ) (hC : ∀ p ∈ C.curve.punctures, ∃ K, ∀ᶠ z in 𝓝[≠] p,
      ‖graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z‖ ≤ K) :
    ∃ K, ∀ z ∈ C.curve.interior,
      ‖graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z‖ ≤ K := by
  have := C.t2Space
  have := C.compactSpace
  have h1 := continuousOn_graphPart hv C δ
  set g := graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ
  obtain ⟨K, hK⟩ := isCompact_univ.induction_on (p := fun U : Set C.curve.Domain =>
    ∃ K, ∀ z ∈ U, z ∈ C.curve.interior → ‖g z‖ ≤ K) ⟨0, fun z hz => hz.elim⟩
    (fun U V hUV ⟨K, hK⟩ => ⟨K, fun z hz => hK z (hUV hz)⟩)
    (fun U V ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun z hz hz' => hz.elim
      (fun h => (hK z h hz').trans (le_max_left _ _))
      fun h => (hK' z h hz').trans (le_max_right _ _)⟩) fun p _ => by
    by_cases hp : p ∈ C.curve.punctures
    · obtain ⟨K, hK⟩ := hC p hp
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 hK), K, fun z hz hz' =>
        hz fun h => hz' (h ▸ hp)⟩
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds ((h1.continuousAt
        (isOpen_punctured.mem_nhds hp)).norm.eventually_lt_const (lt_add_one ‖g p‖)), ‖g p‖ + 1,
          fun z hz _ => le_of_lt hz⟩
  exact ⟨K, fun z hz => hK z (mem_univ z) hz⟩

end Surface

variable {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E) {δ : ℝ}

/-- The change of the deformed equations when `φ` is added to the function of the height. -/
private def graphsChange (δ : ℝ) (φ : ℝ → ℝ) : (graphsCurve G).Domain → ℂ →L[ℝ] ℂ :=
  onSum (.refl _) fun k z => φ ((G k).map z).1 •
    graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function δ z

private theorem graphsTerm_sub (θ θ' : ℝ → ℝ) (z : (graphsCurve G).Domain) :
    graphsTerm G δ θ' z - graphsTerm G δ θ z =
      (graphsChange G δ (fun t => θ' t - θ t) z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
  have h1 (a b : ℝ) (A : ℂ × ℂ × ℂ →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) :
      A + a • L.comp (.fst ℝ ℂ (ℂ × ℂ)) - (A + b • L.comp (.fst ℝ ℂ (ℂ × ℂ))) =
        ((a - b) • L).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    simp
    ring
  obtain ⟨k, z⟩ := z
  exact h1 _ _ _ _

private theorem graphsOperator_sub {θ θ' : ℝ → ℝ}
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    (h' : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ')) :
    graphsOperator h - graphsOperator h' =
      termOperator (isSurfaceField_graphs G) h - termOperator (isSurfaceField_graphs G) h' := by
  rw [show graphsOperator h = termOperator (isSurfaceField_graphs G) h from rfl,
    show graphsOperator h' = termOperator (isSurfaceField_graphs G) h' from rfl]

section Bounds

variable (hB : ∀ k, ∃ K, ∀ z ∈ (G k).curve.interior, ‖graphPart α J (leftMul he v) E
  (G k).curve (G k).frame (G k).field (G k).function δ z‖ ≤ K)
include hB

private theorem exists_norm_graphsChange_le : ∃ K, 0 ≤ K ∧ ∀ (φ : ℝ → ℝ) (c : ℝ),
    (∀ t, |φ t| ≤ c) → ∀ z ∈ (graphsCurve G).interior, ‖graphsChange G δ φ z‖ ≤ K * c := by
  choose B hB using hB
  obtain ⟨K, hK⟩ := (finite_range B).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK
  refine ⟨|K|, abs_nonneg K, fun φ c hc => forall_onSum
    (p := fun _ (A : ℂ →L[ℝ] ℂ) => ‖A‖ ≤ |K| * c) fun k z hz => ?_⟩
  rw [norm_smul, mul_comm]
  exact mul_le_mul ((hB k z hz).trans ((hK k).trans (le_abs_self K))) (hc _) (norm_nonneg _)
    (abs_nonneg K)

/-- **The deformed equations** are continuous and bounded. -/
theorem isBoundedTerm_graphsTerm (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hb : ∃ C, ∀ t, |θ t| ≤ C) :
    IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ) := by
  have (k : Fin n) := (G k).t2Space
  have (k : Fin n) := (G k).isManifold
  have h1 (k : Fin n) : ContinuousOn (fun z => fderiv ℝ (graphTerm α J (leftMul he v) E (G k).curve
      (G k).frame (G k).field z) (fieldJet (G k).field (G k).function z)) (G k).curve.interior ∧
        ∃ K, ∀ z ∈ (G k).curve.interior, ‖fderiv ℝ (graphTerm α J (leftMul he v) E (G k).curve
          (G k).frame (G k).field z) (fieldJet (G k).field (G k).function z)‖ ≤ K := by
    obtain ⟨_, x₀, κ, U, hbox, hcover⟩ := (G k).exists_isNormalBox
    obtain ⟨h1, K, hK⟩ := exists_norm_graphTerm_le (he := he) hv
      (G k).isFramedCurve.isSurfaceField hbox hcover (G k).contMDiffOn (G k).exists_lt
    exact ⟨h1, K, fun z hz => (hK z hz).1⟩
  choose K hK using fun k => (h1 k).2
  obtain ⟨D, hD⟩ := (finite_range K).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hD
  obtain ⟨A, hA⟩ := hb
  obtain ⟨B, -, hB⟩ := exists_norm_graphsChange_le G hB
  refine ⟨continuousOn_onSum fun k => (h1 k).1.add ((hθ.comp_continuousOn
    (G k).contMDiffOn_map.continuousOn.fst).smul
      ((continuousOn_graphPart hv (G k) δ).clm_comp continuousOn_const)), D + B * A, fun z hz => ?_⟩
  have h2 : ‖graphsTerm G δ 0 z‖ ≤ D := by
    refine forall_onSum (p := fun _ (L : ℂ × ℂ × ℂ →L[ℝ] ℂ) => ‖L‖ ≤ D) (fun k z hz => ?_) z hz
    refine (congrArg norm ?_).trans_le ((hK k z hz).trans (hD k))
    exact ContinuousLinearMap.ext fun w => (congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)
  rw [← sub_add_cancel (graphsTerm G δ θ z) (graphsTerm G δ 0 z), graphsTerm_sub, add_comm D]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le _ _ _))).trans (hB _ A (fun t => by simpa using hA t) z hz)

/-- **Small changes of the deformation** are small. -/
theorem exists_norm_graphsOperator_sub_le : ∃ K, ∀ (θ θ' : ℝ → ℝ) (c : ℝ)
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    (h' : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ')), (∀ t, |θ t - θ' t| ≤ c) →
      ‖graphsOperator h - graphsOperator h'‖ ≤ K * c := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_graphsChange_le G hB
  refine ⟨K, fun θ θ' c h h' hc => ?_⟩
  rw [graphsOperator_sub]
  exact norm_termOperator_sub_le _ h h' (fun z _ => graphsTerm_sub G θ θ' z)
    (mul_nonneg hK0 ((abs_nonneg _).trans (hc 0))) (hK _ c fun t => abs_sub_comm (θ t) _ ▸ hc t)

end Bounds

/-- **Changes of the deformation at finite heights** are compact. -/
theorem graphsOperator_sub_mem_approximable [T2Space Y] [CompactSpace Y]
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {θ θ' : ℝ → ℝ}
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    (h' : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ'))
    (hθ : HasCompactSupport fun t => θ t - θ' t) :
    graphsOperator h - graphsOperator h' ∈ approximable (GraphsSobolev G) (GraphsSquare G) := by
  set Q : Set (ℝ × Y) := tsupport (fun t => θ t - θ' t) ×ˢ univ
  have h1 (k : Fin n) : IsCompact (toSum (.refl _) (fun k => (G k).curve) k ''
      {z ∈ (G k).curve.interior | (G k).map z ∈ Q}) :=
    ((G k).isCompact_setOf_map_mem hv (hθ.isCompact.prod isCompact_univ)).image
      isOpenEmbedding_toSum.continuous
  rw [graphsOperator_sub]
  refine termOperator_sub_mem_approximable _ h h' (fun z _ => graphsTerm_sub G θ θ' z)
    (isCompact_iUnion h1) (iUnion_subset fun k => ?_) (forall_onSum
      (p := fun z (A : ℂ →L[ℝ] ℂ) => z ∉ ⋃ k, toSum (.refl _) (fun k => (G k).curve) k ''
        {z ∈ (G k).curve.interior | (G k).map z ∈ Q} → A = 0) fun k z hz hzL => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact toSum_mem_interior.2 hz.1
  · have h2 : θ ((G k).map z).1 - θ' ((G k).map z).1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun t => θ t - θ' t) fun h =>
        hzL (mem_iUnion.2 ⟨k, z, ⟨hz, h, mem_univ _⟩, rfl⟩)
    have h3 (A : ℂ →L[ℝ] ℂ) {a : ℝ} (ha : a = 0) : a • A = 0 :=
      ha ▸ ContinuousLinearMap.ext fun w => zero_smul ℝ (A w)
    exact h3 _ (sub_eq_zero.2 (sub_eq_zero.1 h2).symm)

end SeibergWitten.VortexSurface
