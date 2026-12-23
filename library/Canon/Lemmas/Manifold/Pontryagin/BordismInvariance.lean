/-
The Pontryagin integral as a homomorphism on the bordism group of dimension four.
-/
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Pontryagin.DataConnection
import Canon.Lemmas.Manifold.Pontryagin.DataExists

/-!
# The Pontryagin integral is a bordism invariant

On a closed oriented four-manifold the integral of the Pontryagin form of tangent data does not
depend on the data, as two forms differ by an exact one.  Data on the boundary of a bordism are
continued over it by the differential of the coordinate and the projection of a collar, so the
boundary form is the restriction of a closed form and has integral zero by Stokes.  With
additivity for disjoint unions this gives a homomorphism on the bordism group.

## Main definitions

* `Manifold.TangentData.inlData`, `inrData`: the data of the two summands of a disjoint union.
* `BordismB.pontryaginHom`: the Pontryagin integral on `BordismGroup 4`.

## Main results

* `Manifold.TangentData.integral_form_eq`: independence of the data.
* `BordismB.integral_form_eq_zero_of_bordism`: the integral of a boundary vanishes.
* `BordismB.pontryaginHom_mk`: the value on the class of a manifold.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TangentData

section Closed

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- **The Pontryagin integral of a closed manifold does not depend on the data.** -/
theorem integral_form_eq (o : Orientation I M) (hE : finrank ℝ E = 4) (D : TangentData I M F)
    (D' : TangentData I M F') : integral I o D.form = integral I o D'.form := by
  obtain ⟨η, hη, heq, -⟩ := D.exists_form_sub_eq_extDeriv D'
  have hD' : (fun x => D.form x + extDeriv I η x) = D'.form := funext fun x => by
    rw [← heq]
    exact add_sub_cancel (D.form x) (D'.form x)
  have h := integral_add_of_continuousInCharts I o D.isSmoothForm_form.continuousInCharts
    hη.extDeriv.continuousInCharts hE.symm
  rw [hD', integral_extDeriv_eq_zero o hE.symm hη, add_zero] at h
  exact h.symm

end Closed

section Summands

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  (D : TangentData I (M ⊕ M') F)

/-- The data of the left summand. -/
def inlData : TangentData I M F where
  incl x := D.incl (Sum.inl x)
  proj x := D.proj (Sum.inl x)
  proj_incl x v := D.proj_incl (Sum.inl x) v
  smooth_incl x₀ := by
    refine ((D.smooth_incl (Sum.inl x₀)).comp x₀ ContMDiff.inl.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [comp_apply, tangentCoordChange_inl]
  smooth_proj x₀ := by
    refine ((D.smooth_proj (Sum.inl x₀)).comp x₀ ContMDiff.inl.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [comp_apply, tangentCoordChange_inl]

/-- The data of the right summand. -/
def inrData : TangentData I M' F where
  incl x := D.incl (Sum.inr x)
  proj x := D.proj (Sum.inr x)
  proj_incl x v := D.proj_incl (Sum.inr x) v
  smooth_incl x₀ := by
    refine ((D.smooth_incl (Sum.inr x₀)).comp x₀ ContMDiff.inr.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [comp_apply, tangentCoordChange_inr]
  smooth_proj x₀ := by
    refine ((D.smooth_proj (Sum.inr x₀)).comp x₀ ContMDiff.inr.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [comp_apply, tangentCoordChange_inr]

variable [FiniteDimensional ℝ F]

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- The differential of the inclusion of the left summand is the identity. -/
theorem mfderiv_inl_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I (Sum.inl : M → M ⊕ M') x v = v := by
  have h := mfderiv_inl_comp (I := I) (I₂ := I) (M' := M') (id : M → M) x
  rw [mfderiv_id] at h
  exact DFunLike.congr_fun h v

omit [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- The differential of the inclusion of the right summand is the identity. -/
theorem mfderiv_inr_apply (x : M') (v : TangentSpace I x) :
    mfderiv I I (Sum.inr : M' → M ⊕ M') x v = v := by
  have h := mfderiv_inr_comp (I := I) (I₂ := I) (M := M) (id : M' → M') x
  rw [mfderiv_id] at h
  exact DFunLike.congr_fun h v

/-- The form of the left summand is the restriction of the form. -/
theorem pullback_inl_form : pullback I I Sum.inl D.form = D.inlData.form := by
  funext x
  ext v
  rw [pullback_apply]
  simp only [mfderiv_inl_apply]
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector (Sum.inl x))
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector (Sum.inl x) (v i)) =
    -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector (Sum.inl x))
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) (D.projector ∘ Sum.inl) x (v i))
  rw [mfderiv_comp_inl]
  rfl

/-- The form of the right summand is the restriction of the form. -/
theorem pullback_inr_form : pullback I I Sum.inr D.form = D.inrData.form := by
  funext x
  ext v
  rw [pullback_apply]
  simp only [mfderiv_inr_apply]
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector (Sum.inr x))
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector (Sum.inr x) (v i)) =
    -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector (Sum.inr x))
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) (D.projector ∘ Sum.inr) x (v i))
  rw [mfderiv_comp_inr]
  rfl

end Summands

end TangentData

section DisjointUnion

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M']

/-- The integral over a disjoint union is the sum of the integrals over the two summands. -/
theorem integral_orientation_sum (o : Orientation I M) (o' : Orientation I M') {k : ℕ}
    (hk : k = finrank ℝ E) {a : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ}
    (ha : IsSmoothForm I a) :
    integral I (o.sum o') a =
      integral I o (pullback I I Sum.inl a) + integral I o' (pullback I I Sum.inr a) := by
  classical
  let aL : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ := fun p =>
    if p.isLeft then a p else 0
  let aR : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ := fun p =>
    if p.isLeft then 0 else a p
  have hid : ∀ p : M ⊕ M', pullback I I id a p = a p := fun p => by
    ext v
    simp [pullback_apply, mfderiv_id]
  have hL : IsSmoothForm I aL := isSmoothForm_of_pullback_on_open (f := id) isOpen_range_inl
    isClosed_range_inl Subset.rfl contMDiff_id.contMDiffOn ha
    (by rintro _ ⟨x, rfl⟩; exact (hid _).symm)
    (by rintro (x | x) hx
        exacts [absurd (mem_range_self x) hx, rfl])
  have hR : IsSmoothForm I aR := isSmoothForm_of_pullback_on_open (f := id) isOpen_range_inr
    isClosed_range_inr Subset.rfl contMDiff_id.contMDiffOn ha
    (by rintro _ ⟨x, rfl⟩; exact (hid _).symm)
    (by rintro (x | x) hx
        exacts [rfl, absurd (mem_range_self x) hx])
  have hadd : (fun p => aL p + aR p) = a := funext fun p => by cases p <;> simp [aL, aR]
  have h := integral_add_of_continuousInCharts I (o.sum o') hL.continuousInCharts
    hR.continuousInCharts hk
  rw [hadd] at h
  rw [h]
  congr 1
  · exact (integral_eq_integral_of_injOn o (o.sum o') isOpen_univ isCompact_univ Subset.rfl
      (fun x _ => BoundarylessManifold.isInteriorPoint) ContMDiff.inl.contMDiffOn
      Sum.inl_injective.injOn (fun x _ => Orientation.preserves_inl o o' x) hL
      (fun x _ => rfl) (fun x hx => absurd (mem_univ x) hx)
      (by rintro (x | x) hx
          exacts [absurd (mem_image_of_mem _ (mem_univ x)) hx, rfl])).symm
  · exact (integral_eq_integral_of_injOn o' (o.sum o') isOpen_univ isCompact_univ Subset.rfl
      (fun x _ => BoundarylessManifold.isInteriorPoint) ContMDiff.inr.contMDiffOn
      Sum.inr_injective.injOn (fun x _ => Orientation.preserves_inr o o' x) hR
      (fun x _ => rfl) (fun x hx => absurd (mem_univ x) hx)
      (by rintro (x | x) hx
          exacts [rfl, absurd (mem_image_of_mem _ (mem_univ x)) hx])).symm

end DisjointUnion

section Continuation

variable (I)
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]

/-- The differentials of a function and of a map, side by side. -/
def differentialPair (t : M → ℝ) (π : M → S) (y : M) : E →L[ℝ] ℝ × E' :=
  (show E →L[ℝ] ℝ from mvfderiv I t y).prod (show E →L[ℝ] E' from mfderiv I J π y)

variable {I J}

/-- **Data continuing the product with a line.**  If `(t, π)` has injective differential on the
open set `U` and `W` has one dimension more than `S`, then data on `S` give data on `W` whose
projection over a closed subset of `U` is `1 × Π`, constant in the first factor. -/
theorem exists_tangentData_projector_eq [IsManifold J ∞ S] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [T2Space M] [CompactSpace M] (D : TangentData J S F)
    {t : M → ℝ} {π : M → S} {U C : Set M} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (ht : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ t x) (hπ : ∀ x ∈ U, ContMDiffAt I J ∞ π x)
    (hA : ∀ x ∈ U, Injective (differentialPair I J t π x))
    (hdim : finrank ℝ E = finrank ℝ E' + 1) :
    ∃ (n : ℕ) (D' : TangentData I M ((ℝ × F) × (Fin n → E))), ∀ x ∈ C,
      D'.projector x =
        ((ContinuousLinearMap.inl ℝ (ℝ × F) (Fin n → E)).comp
            (ContinuousLinearMap.inr ℝ ℝ F)).comp ((D.projector (π x)).comp
          ((ContinuousLinearMap.snd ℝ ℝ F).comp
            (ContinuousLinearMap.fst ℝ (ℝ × F) (Fin n → E)))) +
        ((ContinuousLinearMap.inl ℝ (ℝ × F) (Fin n → E)).comp
            (ContinuousLinearMap.inl ℝ ℝ F)).comp
          ((ContinuousLinearMap.fst ℝ ℝ F).comp
            (ContinuousLinearMap.fst ℝ (ℝ × F) (Fin n → E))) := by
  set A := differentialPair I J t π
  have hequiv : ∀ y ∈ U, ∃ e : E ≃L[ℝ] ℝ × E', (e : E →L[ℝ] ℝ × E') = A y := fun y hy => by
    have hd : finrank ℝ E = finrank ℝ (ℝ × E') := by
      rw [Module.finrank_prod, finrank_self, hdim, add_comm]
    refine ⟨(LinearEquiv.ofBijective (A y).toLinearMap
      ⟨hA y hy, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 (hA y hy)⟩
      ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩
  let id₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Φ : M → E →L[ℝ] ℝ × F := fun y => (id₁.prodMap (D.incl (π y))).comp (A y)
  let Ψ : M → (ℝ × F) →L[ℝ] E := fun y => (A y).inverse.comp (id₁.prodMap (D.proj (π y)))
  have hΨΦ : ∀ x ∈ U, ∀ v, Ψ x (Φ x v) = v := fun x hx v => by
    obtain ⟨e, he⟩ := hequiv x hx
    simp only [Ψ, Φ, ContinuousLinearMap.comp_apply, ← he, ContinuousLinearMap.inverse_equiv]
    have h : (id₁.prodMap (D.proj (π x))) ((id₁.prodMap (D.incl (π x))) (e v)) = e v :=
      Prod.ext rfl (D.proj_incl (π x) (e v).2)
    exact (congrArg e.symm h).trans (e.symm_apply_apply v)
  -- the pair of differentials read in the charts at `x` and at `π x`
  have hread : ∀ x ∈ U, ∃ B : M → E →L[ℝ] ℝ × E',
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ × E') ∞ B x ∧ ∀ᶠ y in 𝓝 x,
        π y ∈ (extChartAt J (π x)).source ∧ y ∈ U ∧ y ∈ (extChartAt I x).source ∧
        B y = (id₁.prodMap (tangentCoordChange J (π y) (π x) (π y))).comp
          ((A y).comp (tangentCoordChange I x y y)) := fun x hx => by
    have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (inTangentCoordinates I 𝓘(ℝ) id t (fun y => mfderiv I 𝓘(ℝ) t y) x) x :=
      (ht x hx).mfderiv_const (by simp)
    have h2 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞
        (inTangentCoordinates I J id π (fun y => mfderiv I J π y) x) x :=
      (hπ x hx).mfderiv_const (by simp)
    refine ⟨fun y => (ContinuousLinearMap.inl ℝ ℝ E').comp
        (show E →L[ℝ] ℝ from inTangentCoordinates I 𝓘(ℝ) id t (fun y => mfderiv I 𝓘(ℝ) t y) x y) +
      (ContinuousLinearMap.inr ℝ ℝ E').comp
        (show E →L[ℝ] E' from inTangentCoordinates I J id π (fun y => mfderiv I J π y) x y),
      (contMDiffAt_const.clm_comp h1).add (contMDiffAt_const.clm_comp h2), ?_⟩
    filter_upwards [(hπ x hx).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := J) (π x)), hU.mem_nhds hx,
      extChartAt_source_mem_nhds (I := I) x] with y hy hyU hyx
    refine ⟨hy, hyU, hyx, ?_⟩
    have hyx' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
    have hy' : π y ∈ (chartAt H' (π x)).source := by rwa [← extChartAt_source J]
    have e1 := inTangentCoordinates_mvfderiv (I := I) t hyx'
    have e2 := inTangentCoordinates_eq (I := I) (I' := J) id π (fun y => mfderiv I J π y) hyx' hy'
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero]
      exact DFunLike.congr_fun e1 v
    · simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add]
      exact DFunLike.congr_fun e2 v
  have hΦ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ × F) ∞
      (fun y => (Φ y).comp (tangentCoordChange I x y y)) x := fun x hx => by
    obtain ⟨B, hB, hev⟩ := hread x hx
    have hJ : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] F) ∞
        (fun y => D.inclIn (π x) (π y)) x := (D.smooth_incl (π x)).comp x (hπ x hx)
    refine (((contMDiffAt_const (c := id₁)).clm_prodMap hJ).clm_comp hB).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y ⟨hy, _, _, hBy⟩
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Φ, hBy, ContinuousLinearMap.comp_apply]
    exact Prod.ext rfl
      (congrArg (D.incl (π y)) (TangentData.coordChange_coordChange hy _)).symm
  have hΨ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, (ℝ × F) →L[ℝ] E) ∞
      (fun y => (tangentCoordChange I y x y).comp (Ψ y)) x := fun x hx => by
    obtain ⟨B, hB, hev⟩ := hread x hx
    have hL : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] E') ∞
        (fun y => D.projIn (π x) (π y)) x := (D.smooth_proj (π x)).comp x (hπ x hx)
    have hBe : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∃ e : E ≃L[ℝ] ℝ × E', (e : E →L[ℝ] ℝ × E') = B y ∧
        ∀ w, e.symm ((id₁.prodMap (D.projIn (π x) (π y))) w) =
          tangentCoordChange I y x y (Ψ y w) := by
      filter_upwards [hev] with y ⟨hy, hyU, hyx, hBy⟩
      obtain ⟨e, he⟩ := hequiv y hyU
      let TI : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x y y)
        (tangentCoordChange I y x y)
        (fun v => (tangentCoordChange_comp ⟨⟨hyx, mem_extChartAt_source y⟩, hyx⟩).trans
          (tangentCoordChange_self hyx))
        fun v => TangentData.coordChange_coordChange hyx v
      let TJ : E' ≃L[ℝ] E' := ContinuousLinearEquiv.equivOfInverse
        (tangentCoordChange J (π y) (π x) (π y)) (tangentCoordChange J (π x) (π y) (π y))
        (fun v => TangentData.coordChange_coordChange hy v)
        fun v => (tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source (π y)⟩, hy⟩).trans
          (tangentCoordChange_self hy)
      refine ⟨hyU, (TI.trans e).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr TJ), ?_,
        fun w => ?_⟩
      · rw [hBy, ← he]
        exact ContinuousLinearMap.ext fun v => rfl
      · simp only [Ψ, ← he, ContinuousLinearMap.inverse_equiv]
        show tangentCoordChange I y x y (e.symm (w.1,
          tangentCoordChange J (π x) (π y) (π y) (D.projIn (π x) (π y) w.2))) = _
        simp only [TangentData.projIn, ContinuousLinearMap.comp_apply,
          TangentData.coordChange_coordChange hy]
        rfl
    obtain ⟨-, e₀, he₀, -⟩ := hBe.self_of_nhds
    have hinv : ContMDiffAt I 𝓘(ℝ, ℝ × E' →L[ℝ] E) ∞ (fun y => (B y).inverse) x :=
      (by rw [← he₀]; exact contDiffAt_map_inverse e₀ : ContDiffAt ℝ ∞
        (ContinuousLinearMap.inverse : (E →L[ℝ] ℝ × E') → ℝ × E' →L[ℝ] E) (B x)
        ).contMDiffAt.comp x hB
    refine (hinv.clm_comp ((contMDiffAt_const (c := id₁)).clm_prodMap hL)).congr_of_eventuallyEq ?_
    filter_upwards [hBe] with y ⟨_, e, he, hw⟩
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ← he, ContinuousLinearMap.inverse_equiv]
    exact (hw w).symm
  obtain ⟨n, D', hD'⟩ := exists_tangentData_eq_of_isClosed hU hC hCU hΦ hΨ hΨΦ
  refine ⟨n, D', fun x hx => ?_⟩
  obtain ⟨hi, hp⟩ := hD'.self_of_nhdsSet x hx
  obtain ⟨e, he⟩ := hequiv x (hCU hx)
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [TangentData.projector, hi, hp, Φ, Ψ, ← he, ContinuousLinearMap.inverse_equiv]
  simp [id₁]
  rfl

end Continuation

/-- The universal form does not see a constant summand orthogonal to the tangent vectors. -/
theorem idemForm_add_eq_of_mul_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (T : A →L[ℝ] ℝ) {a q : A} {h : Fin 4 → A} (hq : ∀ k, q * h k = 0) :
    idemForm T (a + q) h = idemForm T a h := by
  have h0 : idemForm T q h = 0 := by
    rw [idemForm_apply]
    exact Finset.sum_eq_zero fun σ _ => by simp [hq]
  rw [map_add, ContinuousAlternatingMap.add_apply, h0, add_zero]

/-- The form of data which along `j` are those of another manifold plus a constant orthogonal
summand pulls back to the form of those data. -/
theorem TangentData.pullback_form_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ F] (D' : TangentData I M G) (D : TangentData J S F) {j : S → M}
    (i : F →L[ℝ] G) (p : G →L[ℝ] F) (q : G →L[ℝ] G) (hpi : ∀ u, p (i u) = u)
    (hqi : ∀ u, q (i u) = 0) {x : S} (hj : MDifferentiableAt J I j x)
    (hP : ∀ y, D'.projector (j y) = i.comp ((D.projector y).comp p) + q) :
    pullback J I j D'.form x = D.form x := by
  ext v
  set P := D.projector
  have hPd : MDifferentiableAt J 𝓘(ℝ, F →L[ℝ] F) P x :=
    (D.contMDiff_projector x).mdifferentiableAt (by simp)
  let C : (F →L[ℝ] F) →L[ℝ] (G →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ G F G i).comp ((ContinuousLinearMap.compL ℝ G F F).flip p)
  have hC : ∀ X, C X = i.comp (X.comp p) := fun X => rfl
  have hcomp : D'.projector ∘ j = (fun X => C X + q) ∘ P := funext hP
  have h1 : HasMFDerivAt J 𝓘(ℝ, G →L[ℝ] G) ((fun X => C X + q) ∘ P) x
      (C.comp (show E' →L[ℝ] F →L[ℝ] F from mfderiv J 𝓘(ℝ, F →L[ℝ] F) P x)) :=
    (C.hasFDerivAt.add_const q).hasMFDerivAt.comp x hPd.hasMFDerivAt
  have hd : ∀ u : TangentSpace J x, (show G →L[ℝ] G from mfderiv I 𝓘(ℝ, G →L[ℝ] G) D'.projector
      (j x) (mfderiv J I j x u)) = C (mfderiv J 𝓘(ℝ, F →L[ℝ] F) P x u) := fun u => by
    have h2 := mfderiv_comp x ((D'.contMDiff_projector (j x)).mdifferentiableAt (by simp)) hj
    rw [hcomp, h1.mfderiv] at h2
    exact (DFunLike.congr_fun h2 u).symm
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace G) (D'.projector (j x))
      (fun k => show G →L[ℝ] G from mfderiv I 𝓘(ℝ, G →L[ℝ] G) D'.projector (j x)
        (mfderiv J I j x (v k))) =
    -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (P x)
      (fun k => mfderiv J 𝓘(ℝ, F →L[ℝ] F) P x (v k))
  congr 1
  simp only [hd, hP x]
  rw [idemForm_add_eq_of_mul_eq_zero _ fun k => ContinuousLinearMap.ext fun w => hqi _,
    TangentData.idemForm_compress i p (ContinuousLinearMap.ext fun w => congrArg i (hpi _))
      fun k => ContinuousLinearMap.ext fun w => congrArg i (hpi _)]
  congr 1
  · exact congrArg (fun a => idemForm (clmTrace F) a)
      (ContinuousLinearMap.ext fun w => by simp [hpi])
  · exact funext fun k => ContinuousLinearMap.ext fun w => (hpi _).trans
      (congrArg (show F →L[ℝ] F from mfderiv J 𝓘(ℝ, F →L[ℝ] F) P x (v k)) (hpi w))

/-- The differential of the coordinate of the half line is injective. -/
theorem injective_mvfderiv_halfLineCoord (s : EuclideanHalfSpace 1) :
    Injective (mvfderiv (𝓡∂ 1) halfLineCoord s) := by
  have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord s
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp s
        ((𝓡∂ 1).hasMFDerivAt)
  intro u v huv
  rw [mvfderiv, h.mfderiv] at huv
  exact PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact huv

end Manifold

namespace BordismB

open Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Stokes: the Pontryagin integral of a boundary vanishes.** -/
theorem integral_form_eq_zero_of_bordism {S : ClosedOrientedManifold 4}
    (Z : BordismB (ClosedOrientedManifold.empty 4) S) (D : TangentData (𝓡 4) S.carrier F) :
    integral (𝓡 4) S.orientation D.form = 0 := by
  rcases isEmpty_or_nonempty S.carrier with hS | hS
  · rw [Manifold.integral, dif_pos finrank_euclideanSpace_fin.symm, finsum_of_isEmpty]
  set c := Z.outCollar
  set ρ := invFun c
  have hρ : ∀ p, ρ (c p) = p := leftInverse_invFun Z.injective_outCollar
  have hopen : IsOpen (range c) := Z.isLocalDiffeomorph_outCollar.isOpenMap.isOpen_range
  have hρs : ∀ y ∈ range c, ContMDiffAt (𝓡∂ 5) ((𝓡∂ 1).prod (𝓡 4)) ∞ ρ y := by
    rintro _ ⟨p, rfl⟩
    have hp := Z.isLocalDiffeomorph_outCollar p
    refine hp.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
    have h1 : c (hp.localInverse y) = y := hp.localInverse_right_inv hy
    exact (congrArg ρ h1).symm.trans (hρ _)
  set t : Z.carrier → ℝ := fun y => halfLineCoord (ρ y).1
  set π : Z.carrier → S.carrier := fun y => (ρ y).2
  have ht : ∀ y ∈ range c, ContMDiffAt (𝓡∂ 5) 𝓘(ℝ) ∞ t y := fun y hy =>
    (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt.comp y (hρs y hy)
  have hπ : ∀ y ∈ range c, ContMDiffAt (𝓡∂ 5) (𝓡 4) ∞ π y := fun y hy =>
    contMDiff_snd.contMDiffAt.comp y (hρs y hy)
  have hinj : ∀ y ∈ range c, Injective (differentialPair (𝓡∂ 5) (𝓡 4) t π y) := by
    rintro _ ⟨p, rfl⟩
    have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 4)) (𝓡∂ 5) c p :=
      (Z.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)
    set e := (Z.isLocalDiffeomorph_outCollar p).mfderivToContinuousLinearEquiv (by simp)
    have he : ∀ u, e u = mfderiv ((𝓡∂ 1).prod (𝓡 4)) (𝓡∂ 5) c p u := fun u =>
      DFunLike.congr_fun
        ((Z.isLocalDiffeomorph_outCollar p).mfderivToContinuousLinearEquiv_coe (by simp)) u
    have h1 := mfderiv_comp p ((ht _ (mem_range_self p)).mdifferentiableAt (by simp)) hc
    rw [show t ∘ c = halfLineCoord ∘ Prod.fst from funext fun r => by simp [t, hρ],
      mfderiv_comp p ((contMDiff_halfLineCoord (n := ∞) p.1).mdifferentiableAt (by simp))
        mdifferentiableAt_fst, mfderiv_fst] at h1
    have h2 := mfderiv_comp p ((hπ _ (mem_range_self p)).mdifferentiableAt (by simp)) hc
    rw [show π ∘ c = Prod.snd from funext fun r => by simp [π, hρ], mfderiv_snd] at h2
    intro u v huv
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    refine congrArg e (Prod.ext (injective_mvfderiv_halfLineCoord p.1 ?_) ?_)
    · have h := congrArg Prod.fst huv
      rw [he, he] at h
      exact ((DFunLike.congr_fun h1 u).trans h).trans (DFunLike.congr_fun h1 v).symm
    · have h := congrArg Prod.snd huv
      rw [he, he] at h
      exact ((DFunLike.congr_fun h2 u).trans h).trans (DFunLike.congr_fun h2 v).symm
  have hsub : range Z.outEnd ⊆ range c := range_subset_iff.2 fun x => mem_range_self _
  have hπj : ∀ x, π (Z.outEnd x) = x := fun x => congrArg Prod.snd (hρ (halfLineMk 0, x))
  obtain ⟨n, D', hD'⟩ := exists_tangentData_projector_eq D hopen
    (isCompact_range Z.outEnd.continuous).isClosed hsub ht hπ hinj (by simp)
  have hj : ContMDiff (𝓡 4) (𝓡∂ 5) ∞ Z.outEnd := Z.contMDiff_outEnd
  have hpull : pullback (𝓡 4) (𝓡∂ 5) Z.outEnd D'.form = D.form := funext fun x =>
    TangentData.pullback_form_eq D' D
      ((ContinuousLinearMap.inl ℝ (ℝ × F) (Fin n → EuclideanSpace ℝ (Fin 5))).comp
        (ContinuousLinearMap.inr ℝ ℝ F))
      ((ContinuousLinearMap.snd ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ (ℝ × F) _))
      (((ContinuousLinearMap.inl ℝ (ℝ × F) _).comp (ContinuousLinearMap.inl ℝ ℝ F)).comp
        ((ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.fst ℝ (ℝ × F) _)))
      (fun u => rfl) (fun u => rfl) ((hj x).mdifferentiableAt (by simp))
      fun y => by rw [hD' _ (mem_range_self y), hπj]
  have hz : integral (𝓡∂ 5) Z.orientation
      (fun x => (0 : TangentSpace (𝓡∂ 5) x [⋀^Fin 5]→L[ℝ] ℝ)) = 0 := by
    rw [Manifold.integral]
    split_ifs <;> simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero,
      MeasureTheory.integral_zero, finsum_zero]
  have hstokes := Z.isBoundary_outEnd_of_empty.integral_extDeriv_eq hj D'.isSmoothForm_form
  rw [hpull, D'.extDeriv_form] at hstokes
  exact hstokes.symm.trans hz

/-- The Pontryagin integral of a closed oriented four-manifold, computed by chosen data. -/
def pontryaginIntegral (M : ClosedOrientedManifold 4) : ℝ :=
  integral (𝓡 4) M.orientation
    (nonempty_tangentData (𝓡 4) M.carrier).choose_spec.some.form

/-- The Pontryagin integral is computed by any data. -/
theorem pontryaginIntegral_eq (M : ClosedOrientedManifold 4) (D : TangentData (𝓡 4) M.carrier F) :
    pontryaginIntegral M = integral (𝓡 4) M.orientation D.form :=
  TangentData.integral_form_eq _ finrank_euclideanSpace_fin _ D

/-- The Pontryagin integral is additive for disjoint unions. -/
theorem pontryaginIntegral_sum (M N : ClosedOrientedManifold 4) :
    pontryaginIntegral (M.sum N) = pontryaginIntegral M + pontryaginIntegral N := by
  obtain ⟨n, ⟨D⟩⟩ := nonempty_tangentData (𝓡 4) (M.carrier ⊕ N.carrier)
  rw [pontryaginIntegral_eq (M.sum N) D, pontryaginIntegral_eq M D.inlData,
    pontryaginIntegral_eq N D.inrData]
  show integral (𝓡 4) (M.orientation.sum N.orientation) D.form = _
  rw [integral_orientation_sum _ _ finrank_euclideanSpace_fin.symm D.isSmoothForm_form,
    TangentData.pullback_inl_form, TangentData.pullback_inr_form]

/-- Reversing the orientation changes the sign of the Pontryagin integral. -/
theorem pontryaginIntegral_reverse (M : ClosedOrientedManifold 4) :
    pontryaginIntegral M.reverse = -pontryaginIntegral M := by
  obtain ⟨n, ⟨D⟩⟩ := nonempty_tangentData (𝓡 4) M.carrier
  rw [pontryaginIntegral_eq M.reverse D, pontryaginIntegral_eq M D]
  show integral (𝓡 4) (-M.orientation) D.form = _
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm, dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_neg_orientation _ _ _ _ _ _ _ _

/-- The Pontryagin integral takes the same value on cobordant manifolds. -/
theorem pontryaginIntegral_eq_of_bordism {M N : ClosedOrientedManifold 4} (W : BordismB M N) :
    pontryaginIntegral M = pontryaginIntegral N := by
  have h : pontryaginIntegral (N.sum M.reverse) = 0 :=
    integral_form_eq_zero_of_bordism W.bendIn _
  rw [pontryaginIntegral_sum, pontryaginIntegral_reverse] at h
  linarith

/-- **The Pontryagin integral as a homomorphism on the bordism group.** -/
def pontryaginHom : BordismGroup 4 →+ ℝ :=
  BordismGroup.lift pontryaginIntegral (fun _ _ h => h.elim pontryaginIntegral_eq_of_bordism)
    pontryaginIntegral_sum

/-- The homomorphism sends the class of a manifold to the integral of the form of any data. -/
theorem pontryaginHom_mk (M : ClosedOrientedManifold 4) (D : TangentData (𝓡 4) M.carrier F) :
    pontryaginHom (BordismGroup.mk M) = integral (𝓡 4) M.orientation D.form :=
  (BordismGroup.lift_mk _ _ _ M).trans (pontryaginIntegral_eq M D)

end BordismB

end
