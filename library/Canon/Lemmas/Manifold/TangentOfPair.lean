/-
Tangent vectors given by pairs of points of a compact manifold.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Tangent vectors of pairs of points

Embed a compact manifold `M` in a Euclidean space.  For points `x` and `y` of `M` the difference
`y - x`, projected orthogonally to the tangent space at `x`, is a tangent vector at `x`.  It is zero
for `y = x`, and `(x, y)` is sent to the tangent bundle by an open embedding near the diagonal.

## Main results

* `Manifold.exists_tangent_of_pair`
-/

open Topology Manifold ContDiff ContinuousLinearMap

noncomputable section

namespace Manifold

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The left inverse of an injective linear map that vanishes on the orthogonal complement of the
image. -/
def orthLeftInverse (L : E →L[ℝ] V) : V →L[ℝ] E :=
  inverse (adjoint L ∘L L) ∘L adjoint L

/-- The composite of an injective linear map with its adjoint is invertible. -/
theorem exists_equiv_eq_adjoint_comp_self {L : E →L[ℝ] V} (hL : Function.Injective L) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = adjoint L ∘L L := by
  have hinj : Function.Injective (adjoint L ∘L L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hL ?_
    have h : inner ℝ (adjoint L (L v)) v = 0 := by
      rw [show adjoint L (L v) = 0 from hv, inner_zero_left]
    rw [adjoint_inner_left, inner_self_eq_zero] at h
    rw [h, map_zero]
  exact ⟨(LinearEquiv.ofInjectiveEndo ((adjoint L ∘L L : E →L[ℝ] E) : E →ₗ[ℝ] E)
    hinj).toContinuousLinearEquiv, rfl⟩

/-- The value of the left inverse is given by inner products with the image. -/
theorem orthLeftInverse_eq_iff {L : E →L[ℝ] V} (hL : Function.Injective L) {v : E} {w : V} :
    orthLeftInverse L w = v ↔ ∀ u, inner ℝ (L v) (L u) = inner ℝ w (L u) := by
  obtain ⟨e, he⟩ := exists_equiv_eq_adjoint_comp_self hL
  have h1 : orthLeftInverse L w = e.symm (adjoint L w) := by
    rw [orthLeftInverse, ← he, inverse_equiv]
    rfl
  rw [h1, e.symm_apply_eq, show e v = adjoint L (L v) from congrArg (fun f => f v) he]
  constructor
  · intro h u
    rw [← adjoint_inner_left, ← adjoint_inner_left, h]
  · intro h
    refine ext_inner_right ℝ fun u => ?_
    rw [adjoint_inner_left, adjoint_inner_left, h]

/-- It is a left inverse. -/
theorem orthLeftInverse_apply_self {L : E →L[ℝ] V} (hL : Function.Injective L) (v : E) :
    orthLeftInverse L (L v) = v :=
  (orthLeftInverse_eq_iff hL).2 fun _ => rfl

/-- The left inverse after a change of coordinates of the source. -/
theorem apply_orthLeftInverse_comp {L : E →L[ℝ] V} (hL : Function.Injective L) {T : E →L[ℝ] E}
    (hT : Function.Bijective T) (w : V) : T (orthLeftInverse (L ∘L T) w) = orthLeftInverse L w := by
  refine ((orthLeftInverse_eq_iff hL).2 fun u => ?_).symm
  obtain ⟨u, rfl⟩ := hT.2 u
  exact (orthLeftInverse_eq_iff (L := L ∘L T) (hL.comp hT.1)).1 rfl u

/-- The left inverse depends smoothly on the injective map. -/
theorem contDiffAt_orthLeftInverse {L : E →L[ℝ] V} (hL : Function.Injective L) {k : ℕ∞ω} :
    ContDiffAt ℝ k (orthLeftInverse : (E →L[ℝ] V) → V →L[ℝ] E) L := by
  obtain ⟨e, he⟩ := exists_equiv_eq_adjoint_comp_self hL
  have hadj : ContDiff ℝ k fun A : E →L[ℝ] V => (adjoint A : V →L[ℝ] E) :=
    (AddMonoidHom.toRealLinearMap
      ((adjoint : (E →L[ℝ] V) ≃ₗᵢ⋆[ℝ] (V →L[ℝ] E)).toLinearEquiv.toAddEquiv.toAddMonoidHom)
      (adjoint : (E →L[ℝ] V) ≃ₗᵢ⋆[ℝ] (V →L[ℝ] E)).continuous).contDiff
  have h1 : ContDiffAt ℝ k (fun A : E →L[ℝ] V => (adjoint A ∘L A : E →L[ℝ] E)) L :=
    (hadj.clm_comp contDiff_id).contDiffAt
  have h2 : ContDiffAt ℝ k (inverse : (E →L[ℝ] E) → E →L[ℝ] E) (adjoint L ∘L L) :=
    he ▸ contDiffAt_map_inverse e
  exact (ContDiffAt.comp (f := fun A : E →L[ℝ] V => (adjoint A ∘L A : E →L[ℝ] E)) L h2 h1).clm_comp
    hadj.contDiffAt

/-- The map `(a, b) ↦ (a, b - a)`. -/
def subEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) ≃L[ℝ] (E × E) :=
  ContinuousLinearEquiv.equivOfInverse ((fst ℝ E E).prod (snd ℝ E E - fst ℝ E E))
    ((fst ℝ E E).prod (snd ℝ E E + fst ℝ E E)) (fun _ => by simp) (fun _ => by simp)

/-- In coordinates, the tangent vectors of pairs of points have the derivative `(a, b) ↦ (a, b - a)`
on the diagonal. -/
theorem hasStrictFDerivAt_pair {f : E → V} {a : E} (hf : ContDiffAt ℝ 2 f a)
    (ha : Function.Injective (fderiv ℝ f a)) :
    HasStrictFDerivAt (fun p : E × E => (p.1, orthLeftInverse (fderiv ℝ f p.1) (f p.2 - f p.1)))
      (subEquiv E : E × E →L[ℝ] E × E) (a, a) := by
  have h1 : ContDiffAt ℝ 1 (fun p : E × E => orthLeftInverse (fderiv ℝ f p.1)) (a, a) :=
    (contDiffAt_orthLeftInverse ha).comp (a, a)
      ((hf.fderiv_right (m := 1) (by norm_num)).comp (a, a) contDiffAt_fst)
  have h2 := h1.hasStrictFDerivAt one_ne_zero
  have h3 := hf.hasStrictFDerivAt two_ne_zero
  have h4 : HasStrictFDerivAt (fun p : E × E => f p.2 - f p.1)
      (fderiv ℝ f a ∘L snd ℝ E E - fderiv ℝ f a ∘L fst ℝ E E) (a, a) :=
    (h3.comp (a, a) hasStrictFDerivAt_snd).sub (h3.comp (a, a) hasStrictFDerivAt_fst)
  have h5 := hasStrictFDerivAt_fst.prodMk (h2.clm_apply h4)
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_)
  · simp [subEquiv]
  · simp [subEquiv, orthLeftInverse_apply_self ha]

/-! ### The tangent vectors of pairs of points -/

section Tangent

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}

/-- The change of coordinates of the tangent bundle is bijective. -/
theorem bijective_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    Function.Bijective (tangentCoordChange (𝓡 n) x x₀ x) := by
  have h1 : x ∈ (extChartAt (𝓡 n) x).source := mem_extChartAt_source x
  have h2 : x ∈ (extChartAt (𝓡 n) x₀).source := by rwa [extChartAt_source]
  refine Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange (𝓡 n) x₀ x x, fun v => ?_,
    fun v => ?_⟩
  · rw [tangentCoordChange_comp ⟨⟨h1, h2⟩, h1⟩, tangentCoordChange_self h1]
  · rw [tangentCoordChange_comp ⟨⟨h2, h1⟩, h2⟩, tangentCoordChange_self h2]

/-- A smooth map is smooth in the coordinates of a chart. -/
theorem contDiffAt_comp_chart_symm (hι : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    {x₀ x : M} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    ContDiffAt ℝ 2 (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x) := by
  have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target :=
    hι.comp_contMDiffOn contMDiffOn_chart_symm
  have h2 := (contMDiffOn_iff_contDiffOn.1 h1).contDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x₀).map_source hx))
  exact h2.of_le (by norm_cast)

/-- The derivative in the coordinates of a chart. -/
theorem mfderiv_eq_comp_tangentCoordChange
    (hι : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    {x₀ x : M} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ (ι ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x₀ x) ∘L tangentCoordChange (𝓡 n) x x₀ x := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have h1 : ι =ᶠ[𝓝 x] (ι ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    exact congrArg ι (φ.left_inv hy).symm
  have h2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (ι ∘ φ.symm) (φ x) :=
    ((contDiffAt_comp_chart_symm hι hx).differentiableAt two_ne_zero).mdifferentiableAt
  have h3 : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
    mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas _) hx
  rw [h1.mfderiv_eq, mfderiv_comp x h2 h3, mfderiv_eq_fderiv,
    mfderiv_chartAt_eq_tangentCoordChange hx]
  rfl

end Tangent

/-- **Tangent vectors of pairs of points.**  On a compact manifold, pairs of points give tangent
vectors at the first point, zero on the diagonal, and this is an open embedding near each point of
the diagonal. -/
theorem exists_tangent_of_pair {n : ℕ} (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ g : ∀ x : M, M → TangentSpace (𝓡 n) x, (∀ x, g x x = 0) ∧
      Continuous (fun p : M × M => (⟨p.1, g p.1 p.2⟩ : TangentBundle (𝓡 n) M)) ∧
        ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
          IsOpenEmbedding fun p : ↥W × ↥W => (⟨p.1, g p.1 p.2⟩ : TangentBundle (𝓡 n) M) := by
  obtain ⟨N, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  let E := EuclideanSpace ℝ (Fin n)
  let V := EuclideanSpace ℝ (Fin N)
  let D : M → E →L[ℝ] V := fun x => mfderiv (𝓡 n) 𝓘(ℝ, V) ι x
  let g : ∀ x : M, M → TangentSpace (𝓡 n) x := fun x y => orthLeftInverse (D x) (ι y - ι x)
  have hD : ∀ {x₀ x : M}, x ∈ (chartAt E x₀).source →
      Function.Injective (fderiv ℝ (ι ∘ (chartAt E x₀).symm) (chartAt E x₀ x)) := by
    intro x₀ x hx v w h
    obtain ⟨v, rfl⟩ := (bijective_tangentCoordChange hx).2 v
    obtain ⟨w, rfl⟩ := (bijective_tangentCoordChange hx).2 w
    have h1 : D x v = D x w := by
      rw [show D x = _ from mfderiv_eq_comp_tangentCoordChange hι hx]
      exact h
    exact congrArg _ (hinj x h1)
  have hg : ∀ {x₀ x : M}, x ∈ (chartAt E x₀).source → ∀ y,
      trivializationAt E (TangentSpace (𝓡 n)) x₀ (⟨x, g x y⟩ : TangentBundle (𝓡 n) M) =
        (x, orthLeftInverse (fderiv ℝ (ι ∘ (chartAt E x₀).symm) (chartAt E x₀ x)) (ι y - ι x)) := by
    intro x₀ x hx y
    refine Prod.ext rfl ?_
    show tangentCoordChange (𝓡 n) x x₀ x (orthLeftInverse (D x) (ι y - ι x)) = _
    rw [show D x = _ from mfderiv_eq_comp_tangentCoordChange hι hx]
    exact apply_orthLeftInverse_comp (hD hx) (bijective_tangentCoordChange hx) _
  refine ⟨g, fun x => ?_, continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ =>
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_fst, ?_⟩, fun x₀ => ?_⟩
  · show orthLeftInverse (D x) (ι x - ι x) = 0
    rw [sub_self, map_zero]
  · have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
    have h1 : (fun p : M × M => (trivializationAt E (TangentSpace (𝓡 n)) x₀
        (⟨p.1, g p.1 p.2⟩ : TangentBundle (𝓡 n) M)).2) =ᶠ[𝓝 (x₀, y₀)] fun p =>
          orthLeftInverse (fderiv ℝ (ι ∘ (chartAt E x₀).symm) (chartAt E x₀ p.1))
            (ι p.2 - ι p.1) := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        ((chartAt E x₀).open_source.mem_nhds hx₀)] with p hp
      rw [hg hp]
    refine ContinuousAt.congr ?_ h1.symm
    have h2 : ContinuousAt (fderiv ℝ (ι ∘ (chartAt E x₀).symm)) (chartAt E x₀ x₀) :=
      ((contDiffAt_comp_chart_symm hι hx₀).fderiv_right (m := 1) (by norm_num)).continuousAt
    have h3 : ContinuousAt (fun x => orthLeftInverse
        (fderiv ℝ (ι ∘ (chartAt E x₀).symm) (chartAt E x₀ x))) x₀ :=
      ContinuousAt.comp (f := fun x => fderiv ℝ (ι ∘ (chartAt E x₀).symm) (chartAt E x₀ x))
        (x := x₀) (contDiffAt_orthLeftInverse (hD hx₀) (k := 0)).continuousAt
        (ContinuousAt.comp (f := chartAt E x₀) (x := x₀) h2 ((chartAt E x₀).continuousAt hx₀))
    exact (ContinuousAt.comp (f := Prod.fst) (x := (x₀, y₀)) h3 continuousAt_fst).clm_apply
      ((hι.continuous.comp continuous_snd).sub (hι.continuous.comp continuous_fst)).continuousAt
  · have hx₀ : x₀ ∈ (chartAt E x₀).source := mem_chart_source E x₀
    let φ := chartAt E x₀
    let T := trivializationAt E (TangentSpace (𝓡 n)) x₀
    have hs := hasStrictFDerivAt_pair (contDiffAt_comp_chart_symm hι hx₀) (hD hx₀)
    let e := HasStrictFDerivAt.toOpenPartialHomeomorph _ hs
    let e₁ : OpenPartialHomeomorph (M × M) (E × E) := (φ.prod φ).trans e
    let e₂ : OpenPartialHomeomorph (TangentBundle (𝓡 n) M) (E × E) :=
      T.toOpenPartialHomeomorph.trans (φ.prod (OpenPartialHomeomorph.refl E))
    have he : ∀ p ∈ e₁.source, (⟨p.1, g p.1 p.2⟩ : TangentBundle (𝓡 n) M) ∈ e₂.source ∧
        e₂ ⟨p.1, g p.1 p.2⟩ = e₁ p := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, -⟩
      have h1 : (⟨x, g x y⟩ : TangentBundle (𝓡 n) M) ∈ T.source := T.mem_source.2 hx
      have h2 : T ⟨x, g x y⟩ = _ := hg hx y
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · show T ⟨x, g x y⟩ ∈ φ.source ×ˢ Set.univ
        rw [h2]
        exact ⟨hx, trivial⟩
      · show (φ (T ⟨x, g x y⟩).1, (T ⟨x, g x y⟩).2) = e (φ x, φ y)
        rw [h2]
        refine Prod.ext rfl ?_
        show _ = orthLeftInverse (fderiv ℝ (ι ∘ φ.symm) (φ x)) (ι (φ.symm (φ y)) - ι (φ.symm (φ x)))
        rw [φ.left_inv hx, φ.left_inv hy]
    let e₃ := e₁.trans e₂.symm
    have he₃ : ∀ p ∈ e₁.source, p ∈ e₃.source ∧ e₃ p = ⟨p.1, g p.1 p.2⟩ := fun p hp => by
      obtain ⟨h1, h2⟩ := he p hp
      refine ⟨⟨hp, ?_⟩, ?_⟩
      · show e₁ p ∈ e₂.target
        exact h2 ▸ e₂.map_source h1
      · show e₂.symm (e₁ p) = _
        rw [← h2, e₂.left_inv h1]
    have hmem : (x₀, x₀) ∈ e₁.source :=
      ⟨⟨hx₀, hx₀⟩, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs⟩
    obtain ⟨W, hW, hxW, hWs⟩ := exists_nhds_square (e₁.open_source.mem_nhds hmem)
    refine ⟨W, hW, hxW, ?_⟩
    have hj : IsOpenEmbedding (Prod.map Subtype.val Subtype.val : ↥W × ↥W → M × M) :=
      hW.isOpenEmbedding_subtypeVal.prodMap hW.isOpenEmbedding_subtypeVal
    have : Nonempty (↥W × ↥W) := ⟨⟨⟨x₀, hxW⟩, ⟨x₀, hxW⟩⟩⟩
    have hsrc : ((hj.toOpenPartialHomeomorph _).trans e₃).source = Set.univ :=
      Set.eq_univ_of_forall fun p => ⟨trivial, (he₃ _ (hWs ⟨p.1.2, p.2.2⟩)).1⟩
    have h := ((hj.toOpenPartialHomeomorph _).trans e₃).isOpenEmbedding hsrc
    convert h using 1
    exact funext fun p => (he₃ (p.1, p.2) (hWs ⟨p.1.2, p.2.2⟩)).2.symm

end Manifold
