/-
The pairs of a diagram and of its decomposed diagram over a nice picture.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Canon.Lemmas.Sutured.Decomposition.LiftedPair
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# The two pairs over a nice picture

The surface of the diagram lies over the picture by the inclusion, with the circles of the
diagram.  A surface identified with the surface with the region doubled lies over it by the
projection followed by the inclusion, with the lower circles lifted to the first copy and the
upper to the second, the sheets being the two copies.

## Main definitions and results

* `FloerAnalysis.Sheet.liftPair`: continuous lifts of the curves of a pair form a pair.
* `Sutured.BalancedDiagram.NicePicture.surfacePair`
* `Sutured.BalancedDiagram.NicePicture.decomposedPair`
* `Sutured.BalancedDiagram.NicePicture.sep_decomposedPair`: its sheets are apart over the inside.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace FloerAnalysis.Sheet

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {d : ℕ} {π : T → S}
  (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π) {P : CurvePair S d} {a : Bool → Fin d → Circle → T}
  (ha : ∀ c i, Continuous (a c i)) (hlift : ∀ c i, π ∘ a c i = P.curve c i)
include hπ ha hlift

/-- A continuous lift of a continuously differentiable curve is continuously differentiable. -/
theorem contMDiff_lift (c : Bool) (i : Fin d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a c i (Circle.exp θ) := fun θ => by
  obtain ⟨e, hz, heq, -, he⟩ := IND.exists_sheet hπ (a c i (Circle.exp θ))
  have hc : Continuous fun φ : ℝ => a c i (Circle.exp φ) := (ha c i).comp Circle.exp.continuous
  have ht : P.curve c i (Circle.exp θ) ∈ e.target := by
    rw [← hlift, Function.comp_apply, heq hz]
    exact e.map_source hz
  have hsymm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm (P.curve c i (Circle.exp θ)) :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_target
      (he.mdifferentiableOn (by simp))).of_le (by exact_mod_cast le_top)).contMDiffAt
        (e.open_target.mem_nhds ht)
  refine (hsymm.comp θ ((P.isCurveFamily c).contMDiff i θ)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with φ hφ
  rw [Function.comp_apply, ← hlift, Function.comp_apply, heq hφ, e.left_inv hφ]

/-- **The pair of the lifts.** -/
def liftPair : CurvePair T d where
  curve := a
  isCurveFamily c :=
    { injective := fun i s t h => (P.isCurveFamily c).injective i <| by
        rw [← hlift, Function.comp_apply, Function.comp_apply, h]
      disjoint := fun i j hij => Set.disjoint_left.2 fun z ⟨s, hs⟩ ⟨t, ht⟩ => by
        refine Set.disjoint_left.1 ((P.isCurveFamily c).disjoint hij)
          (show π z ∈ range (P.curve c i) from ⟨s, ?_⟩) ⟨t, ?_⟩
        · rw [← hlift, Function.comp_apply, hs]
        · rw [← hlift, Function.comp_apply, ht]
      contMDiff := contMDiff_lift hπ ha hlift c
      velocity_ne_zero := fun i s h => (P.isCurveFamily c).velocity_ne_zero i s <| by
        rw [← hlift, IND.velocity_comp hπ (contMDiff_lift hπ ha hlift c i), h, mul_zero] }
  crosses i j s t h := fun h0 => by
    refine P.crosses i j s t ?_ ?_
    · rw [← hlift, ← hlift, Function.comp_apply, Function.comp_apply, h]
    · rw [← hlift, ← hlift, IND.velocity_comp hπ (contMDiff_lift hπ ha hlift false i),
        IND.velocity_comp hπ (contMDiff_lift hπ ha hlift true j), h, map_mul, mul_mul_mul_comm,
        ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul, h0, mul_zero]

theorem liftPair_curve : (liftPair hπ ha hlift).curve = a := rfl

end FloerAnalysis.Sheet

namespace Sutured

namespace SurfaceCut

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] (C : SurfaceCut S)

/-- The projection of the surface with the region doubled is a local biholomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω C.proj := by
  intro z
  obtain ⟨w, rfl⟩ := C.gluing.surjective_proj z
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (C.isLocalDiffeomorph_glue w) ?_
  rw [proj_comp_glue]
  exact isLocalDiffeomorph_sum_iff.2
    ⟨Manifold.isLocalDiffeomorph_subtype_val C.pieceA,
      Manifold.isLocalDiffeomorph_subtype_val C.pieceB⟩ w

omit [ChartedSpace ℂ S] [RiemannSurface S] in
instance : Nonempty C.pieceA := ⟨C.intoPieceA C.nonempty_outside.choose⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
instance : Nonempty C.pieceB := ⟨C.intoPieceB C.nonempty_outside.choose⟩

end SurfaceCut

namespace BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  (N : NicePicture D C)

/-- A circle of the diagram by colour. -/
def circle (D : BalancedDiagram γ) (c : Bool) (i : Fin D.size) : Circle → D.Surface :=
  bif c then D.upper i else D.lower i

theorem continuous_circle (D : BalancedDiagram γ) (c : Bool) (i : Fin D.size) :
    Continuous (circle D c i) := by
  cases c
  exacts [D.isCurveFamily_lower.continuous i, D.isCurveFamily_upper.continuous i]

theorem inclusion_circle (c : Bool) (i : Fin D.size) (t : Circle) :
    N.inclusion (circle D c i t) = N.coarse.curve c i t := by
  cases c
  exacts [(N.coarse_false i t).symm, (N.coarse_true i t).symm]

/-- **The pair of the diagram.** -/
def surfacePair [Nonempty D.Surface] : N.LiftedPair D.Surface where
  proj := N.inclusion
  isLocalDiffeomorph := N.isLocalDiffeomorph
  pair := Sheet.liftPair N.isLocalDiffeomorph (fun c i => continuous_circle D c i) fun c i =>
    funext fun t => N.inclusion_circle c i t
  curve_eq c i := funext fun t => N.inclusion_circle c i t
  mem_range z := ⟨z, rfl⟩
  exists_singleton p _ := ⟨p, Set.ext fun _ => ⟨fun h => N.injective h, fun h => h ▸ rfl⟩⟩
  sheet _ := N.isOpenEmbedding.toOpenPartialHomeomorph N.inclusion
  sheet_eqOn _ _ _ := rfl
  mem_target _ p _ := by simp
  sheet_curve b i t _ := by
    rw [← inclusion_circle, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rfl
  exists_sheet _ _ _ _ := ⟨false, by simp⟩

theorem injective_surfacePair [Nonempty D.Surface] : Function.Injective N.surfacePair.proj :=
  N.injective

theorem range_surfacePair [Nonempty D.Surface] :
    (N.surfacePair.pair.circles false = range ∘ D.lower) ∧
      N.surfacePair.pair.circles true = range ∘ D.upper :=
  ⟨rfl, rfl⟩

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  (ε : T ≃ₜ C.Decomposed) (hε : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ ε))
  (hlow : ∀ k, Disjoint (range (D.lower k)) C.edgeB)
  (hup : ∀ k, Disjoint (range (D.upper k)) C.edgeA)

/-- The lift of the first piece. -/
def copyA : C.pieceA → T := ε.symm ∘ C.liftA

/-- The lift of the second piece. -/
def copyB : C.pieceB → T := ε.symm ∘ C.liftB

omit [ChartedSpace ℂ T] [RiemannSurface T] in
theorem isOpenEmbedding_copyA : IsOpenEmbedding (copyA ε) :=
  ε.symm.isOpenEmbedding.comp C.gluing.isOpenEmbedding_inl

omit [ChartedSpace ℂ T] [RiemannSurface T] in
theorem isOpenEmbedding_copyB : IsOpenEmbedding (copyB ε) :=
  ε.symm.isOpenEmbedding.comp C.gluing.isOpenEmbedding_inr

/-- The sheet of a colour: the lift of its piece, followed by the inclusion. -/
def copySheet : Bool → OpenPartialHomeomorph T N.Closed
  | false => ((isOpenEmbedding_copyA ε).toOpenPartialHomeomorph _).symm.trans
      ((N.isOpenEmbedding.comp C.pieceA.isOpenEmbedding').toOpenPartialHomeomorph _)
  | true => ((isOpenEmbedding_copyB ε).toOpenPartialHomeomorph _).symm.trans
      ((N.isOpenEmbedding.comp C.pieceB.isOpenEmbedding').toOpenPartialHomeomorph _)

/-- A circle of the diagram lifted to the copy of its colour. -/
def liftedCircle : Bool → Fin D.size → Circle → T
  | false, i, t => copyA ε ⟨D.lower i t, Set.disjoint_left.1 (hlow i) (mem_range_self t)⟩
  | true, i, t => copyB ε ⟨D.upper i t, Set.disjoint_left.1 (hup i) (mem_range_self t)⟩

omit [ChartedSpace ℂ T] [RiemannSurface T] in
theorem continuous_liftedCircle (c : Bool) (i : Fin D.size) :
    Continuous (liftedCircle ε hlow hup c i) := by
  cases c
  exacts [(isOpenEmbedding_copyA ε).continuous.comp
      ((D.isCurveFamily_lower.continuous i).subtype_mk _),
    (isOpenEmbedding_copyB ε).continuous.comp ((D.isCurveFamily_upper.continuous i).subtype_mk _)]

omit [ChartedSpace ℂ T] [RiemannSurface T] in
theorem inclusion_liftedCircle (c : Bool) (i : Fin D.size) :
    (N.inclusion ∘ C.proj ∘ ε) ∘ liftedCircle ε hlow hup c i = N.coarse.curve c i := by
  funext t
  cases c <;> simp [liftedCircle, copyA, copyB, N.coarse_false, N.coarse_true]

/-- **The pair of the decomposed diagram.** -/
def decomposedPair : N.LiftedPair T where
  proj := N.inclusion ∘ C.proj ∘ ε
  isLocalDiffeomorph := fun z => (hε z).comp _ _ (N.isLocalDiffeomorph _)
  pair := Sheet.liftPair (fun z => (hε z).comp _ _ (N.isLocalDiffeomorph _))
    (continuous_liftedCircle ε hlow hup) (N.inclusion_liftedCircle ε hlow hup)
  curve_eq := N.inclusion_liftedCircle ε hlow hup
  mem_range z := ⟨C.proj (ε z), rfl⟩
  exists_singleton p hp := by
    obtain ⟨w, hw, huniq⟩ := C.existsUnique_proj_eq hp
    refine ⟨ε.symm w, Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · exact (ε.symm_apply_apply z).symm.trans (congrArg ε.symm (huniq _ (N.injective hz)))
    · obtain rfl : z = ε.symm w := hz
      simp [hw]
  sheet := N.copySheet ε
  sheet_eqOn b z hz := by
    cases b
    · simp only [copySheet, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff] at hz
      obtain ⟨⟨x, rfl⟩, -⟩ := hz
      show (N.inclusion ∘ C.proj ∘ ε) (copyA ε x) = (N.inclusion ∘ Subtype.val)
        (((isOpenEmbedding_copyA ε).toOpenPartialHomeomorph _).symm (copyA ε x))
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      simp [copyA]
    · simp only [copySheet, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff] at hz
      obtain ⟨⟨x, rfl⟩, -⟩ := hz
      show (N.inclusion ∘ C.proj ∘ ε) (copyB ε x) = (N.inclusion ∘ Subtype.val)
        (((isOpenEmbedding_copyB ε).toOpenPartialHomeomorph _).symm (copyB ε x))
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      simp [copyB]
  mem_target b p hp := by
    cases b
    · simp only [copySheet, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨p, hp⟩, rfl⟩
    · simp only [copySheet, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨p, hp⟩, rfl⟩
  sheet_curve b i t _ := by
    cases b
    · rw [N.coarse_false]
      show copyA ε (((N.isOpenEmbedding.comp C.pieceA.isOpenEmbedding').toOpenPartialHomeomorph
        _).symm (N.inclusion (D.lower i t))) = liftedCircle ε hlow hup false i t
      exact congrArg (copyA ε) (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _
        (N.isOpenEmbedding.comp C.pieceA.isOpenEmbedding') (x := (⟨D.lower i t, _⟩ : C.pieceA)))
    · rw [N.coarse_true]
      show copyB ε (((N.isOpenEmbedding.comp C.pieceB.isOpenEmbedding').toOpenPartialHomeomorph
        _).symm (N.inclusion (D.upper i t))) = liftedCircle ε hlow hup true i t
      exact congrArg (copyB ε) (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _
        (N.isOpenEmbedding.comp C.pieceB.isOpenEmbedding') (x := (⟨D.upper i t, _⟩ : C.pieceB)))
  exists_sheet z _ _ _ := by
    rcases C.exists_lift (ε z) with ⟨x, hx⟩ | ⟨y, hy⟩
    · refine ⟨false, ?_⟩
      simp only [copySheet, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨x, by simp [copyA, hx]⟩
    · refine ⟨true, ?_⟩
      simp only [copySheet, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨y, by simp [copyB, hy]⟩

/-- The two sheets of the decomposed pair are apart over the inside. -/
theorem sep_decomposedPair :
    ∀ z ∈ ((N.decomposedPair ε hε hlow hup).sheet false).source ∩
        ((N.decomposedPair ε hε hlow hup).sheet true).source,
      ∀ p ∈ interior C.region, (N.decomposedPair ε hε hlow hup).proj z ≠ N.inclusion p := by
  rintro z ⟨hA, hB⟩ p hp hz
  simp only [decomposedPair, copySheet, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hA hB
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, hy⟩ := hB
  have hout := (C.liftA_eq_liftB_iff.1 (ε.symm.injective hy).symm).2
  have : (x : D.Surface) = p := N.injective (by simpa [decomposedPair, copyA] using hz)
  exact hout (this ▸ interior_subset hp)

/-- The circles of the decomposed pair are the lifts of the circles. -/
theorem circles_decomposedPair (k : Fin D.size) :
    ε '' (N.decomposedPair ε hε hlow hup).pair.circles false k =
        C.liftA '' (Subtype.val ⁻¹' range (D.lower k)) ∧
      ε '' (N.decomposedPair ε hε hlow hup).pair.circles true k =
        C.liftB '' (Subtype.val ⁻¹' range (D.upper k)) := by
  constructor
  · ext w
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨D.lower k t, Set.disjoint_left.1 (hlow k) (mem_range_self t)⟩, ⟨t, rfl⟩,
        by simp [decomposedPair, Sheet.liftPair, liftedCircle, copyA]⟩
    · rintro ⟨x, ⟨t, ht⟩, rfl⟩
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      simp [decomposedPair, Sheet.liftPair, liftedCircle, copyA, ht]
  · ext w
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨D.upper k t, Set.disjoint_left.1 (hup k) (mem_range_self t)⟩, ⟨t, rfl⟩,
        by simp [decomposedPair, Sheet.liftPair, liftedCircle, copyB]⟩
    · rintro ⟨x, ⟨t, ht⟩, rfl⟩
      refine ⟨_, ⟨t, rfl⟩, ?_⟩
      simp [decomposedPair, Sheet.liftPair, liftedCircle, copyB, ht]

end BalancedDiagram.NicePicture

end Sutured
