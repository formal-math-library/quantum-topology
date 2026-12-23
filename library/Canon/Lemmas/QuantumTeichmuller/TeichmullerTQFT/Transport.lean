/-
Partition functions of isomorphic triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Canon.QuantumTeichmuller.LeveledMoves

/-!
# Transport along isomorphisms of triangulations

An isomorphism of triangulations carries faces, constraint measure and partition function of one
to those of the other, with the shape pulled back.

## Main results

* `OrderedTriangulation.Shape.partitionFunction_pullback`
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation} (e : X.Tet ≃ Y.Tet)
  (he : ∀ s : X.Tet × Fin 4, Y.partner (e s.1, s.2) = (e (X.partner s).1, (X.partner s).2))

/-- The bijection of faces of an isomorphism. -/
def faceEquiv : X.Face ≃ Y.Face :=
  Quot.congr (Equiv.prodCongr e (Equiv.refl (Fin 4))) fun s s' => by
    constructor
    · rintro rfl
      exact he s
    · intro h
      have h' : (e (X.partner s).1, (X.partner s).2) = (e s'.1, s'.2) := (he s).symm.trans h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
      exact Prod.ext h'.1 h'.2

theorem faceEquiv_face (t : X.Tet) (i : Fin 4) : faceEquiv e he (X.face t i) = Y.face (e t) i :=
  rfl

/-- The values of the faces of `X` as values of the faces of `Y`. -/
def pushFace : (X.Face → ℝ) ≃ₗ[ℝ] (Y.Face → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (faceEquiv e he).symm

theorem pushFace_face (x : X.Face → ℝ) (t : X.Tet) (i : Fin 4) :
    pushFace e he x (Y.face (e t) i) = x (X.face t i) := by
  simp only [pushFace, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    ← faceEquiv_face e he, Equiv.symm_apply_apply]

theorem measurePreserving_pushFace :
    MeasurePreserving (pushFace e he) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Y.Face => ℝ) (faceEquiv e he) using 1
  funext x a
  obtain ⟨a, rfl⟩ := (faceEquiv e he).surjective a
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp [pushFace, LinearEquiv.funCongrLeft_apply]

theorem faceForms_pushFace (x : X.Face → ℝ) (t : X.Tet) :
    Y.faceForms (pushFace e he x) (e t) = X.faceForms x t := by
  change pushFace e he x (Y.face (e t) 0) - pushFace e he x (Y.face (e t) 1) +
    pushFace e he x (Y.face (e t) 2) = _
  rw [pushFace_face, pushFace_face, pushFace_face]
  rfl

/-- The isomorphism carries the constraint measure to the constraint measure. -/
theorem constraintMeasure_pushFace (hY : Function.Surjective Y.faceForms) :
    Function.Surjective X.faceForms ∧
      Y.constraintMeasure = X.constraintMeasure.map (pushFace e he) := by
  set π := pushFace e he
  have hf : ∀ x, Y.faceForms (π x) = fun t' => X.faceForms x (e.symm t') := by
    intro x
    funext t'
    rw [← faceForms_pushFace e he x (e.symm t'), Equiv.apply_symm_apply]
  have hX : Function.Surjective X.faceForms := fun u => by
    obtain ⟨y, hy⟩ := hY fun t' => u (e.symm t')
    obtain ⟨x, rfl⟩ := π.surjective y
    refine ⟨x, funext fun t => ?_⟩
    simpa [hf] using congrFun hy (e t)
  refine ⟨hX, ?_⟩
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX
  have := hμ.sfinite
  rw [hμ.eq_constraintMeasure hX]
  have hπm : Measurable π := π.toLinearMap.continuous_of_finiteDimensional.measurable
  obtain ⟨s, hs⟩ := X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  let r : (X.Tet → ℝ) ≃ₗ[ℝ] (Y.Tet → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hr : MeasurePreserving r volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Y.Tet => ℝ) e using 1
    funext x a
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [r, LinearEquiv.funCongrLeft_apply]
  let s' : (Y.Tet → ℝ) →ₗ[ℝ] Y.Face → ℝ := π.toLinearMap ∘ₗ s ∘ₗ r.symm.toLinearMap
  have hs' : Y.faceForms ∘ₗ s' = LinearMap.id := LinearMap.ext fun u => by
    obtain ⟨u, rfl⟩ := r.surjective u
    simp only [s', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hf,
      show X.faceForms (s u) = u from LinearMap.congr_fun hs u]
    rfl
  refine IsSliceMeasure.eq_constraintMeasure hY (IsSliceMeasure.of_section
    ((ae_map_iff hπm.aemeasurable (measurableSet_eq_fun
      Y.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2 ?_) hs' ?_)
  · filter_upwards [hμ.ae_eq_zero] with x hx
    rw [hf, hx]
    rfl
  · have h := (measurePreserving_pushFace e he).comp (hμ.measurePreserving s hs)
    have hp : MeasurePreserving (Prod.map π r) (μ.prod volume) ((μ.map π).prod volume) :=
      MeasurePreserving.prod ⟨hπm, rfl⟩ hr
    have hm : Measurable fun p : (Y.Face → ℝ) × (Y.Tet → ℝ) => p.1 + s' p.2 :=
      measurable_fst.add (s'.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← hp.map_eq, Measure.map_map hm hp.measurable, ← h.map_eq]
    congr 1
    funext p
    simp [s', π]

/-- The shape pulled back along an isomorphism. -/
def Shape.pullback (β : Y.Shape) : X.Shape :=
  ⟨fun t => β.angle (e t), fun t => β.angle_pos (e t), fun t => β.sum_angle (e t)⟩

variable (hsign : ∀ t, Y.sign (e t) = X.sign t) (B : X.BoundaryFace ≃ Y.BoundaryFace)
  (hB : ∀ s : X.BoundaryFace, (B s).1 = (e s.1.1, s.1.2))

include hsign in
theorem Shape.integrand_pushFace (β : Y.Shape) (b : ℂ) (x : X.Face → ℝ) :
    β.integrand b (pushFace e he x) = (β.pullback e).integrand b x := by
  rw [Shape.integrand, Shape.integrand, ← e.prod_comp]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Shape.pullback, hsign, pushFace_face]

include hB in
theorem boundaryValues_pushFace (x : X.Face → ℝ) :
    Y.boundaryValues (pushFace e he x) = fun s => X.boundaryValues x (B.symm s) := by
  funext s
  obtain ⟨s, rfl⟩ := B.surjective s
  simp only [boundaryValues, hB, pushFace_face, Equiv.symm_apply_apply]

include he hsign hB in
/-- The partition function is that of the pulled back shape. -/
theorem Shape.partitionFunction_pullback (β : Y.Shape) (b : ℂ)
    (hY : Function.Surjective Y.faceForms) (ψ : (Y.BoundaryFace → ℝ) → ℂ) :
    β.partitionFunction b ψ =
      (β.pullback e).partitionFunction b fun x => ψ fun s => x (B.symm s) := by
  obtain ⟨-, hμ⟩ := constraintMeasure_pushFace e he hY
  set π := (pushFace e he).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hd : ∀ (ε : ℝ) (x : X.Face → ℝ),
      gaussianDamping ε (pushFace e he x) = gaussianDamping ε x := fun ε x => by
    simp only [gaussianDamping, pushFace, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    congr 2
    exact Equiv.sum_comp (faceEquiv e he).symm fun f => x f ^ 2
  unfold Shape.partitionFunction
  refine congrArg (Filter.limUnder _) (funext fun ε => ?_)
  rw [hμ, show (pushFace e he : (X.Face → ℝ) → Y.Face → ℝ) = π from rfl, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change β.integrand b (pushFace e he x) * ψ (Y.boundaryValues (pushFace e he x)) *
    gaussianDamping ε (pushFace e he x) = _
  rw [Shape.integrand_pushFace e he hsign, boundaryValues_pushFace e he B hB, hd]

end OrderedTriangulation

end QuantumTeichmuller

end
